/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.Divisor.Degree
public import PaperLib.AlgebraicGeometry.Arithmetic.HermitianLatticeDegree.ExactCovolumeScaling
public import PaperLib.NumberTheory.GeometryOfNumbers.LatticeTheta

import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.InnerProductSpace.Nondegenerate

/-!
# Gillet–Soulé Arithmetic Degree of Twists, Duality, and Higher-Rank Riemann–Roch

Building on `ExactCovolumeScaling`, this module proves:

* **Fractional-ideal, sublattice-index, and Arakelov-divisor scaling**:
  `covolume_smulFractionalIdeal`, `chiHat_smulFractionalIdeal`, `arakelovDeg_smulFractionalIdeal`,
  `covolume_twistDivisor`, `arakelovDeg_twistDivisor`, `covolume_of_lattice_le`,
  `arakelovDeg_of_lattice_le`, product-formula invariance (`covolume_scaleMetric_of_prod_eq_one`,
  `covolume_scaleMetric_of_unit`, `covolume_twistDivisor_of_degree_eq_zero`,
  `covolume_principalScale`), and rank-one compatibility (`covolume_trivial`, `arakelovDeg_trivial`,
  `covolume_ofArakelovDivisor`, `arakelovDeg_ofArakelovDivisor`, `chiHat_ofArakelovDivisor`).
* **Duality**: `covolume_serreDual`, `covolume_dual`, `arakelovDeg_serreDual`, and
  `arakelovDeg_dual`.
* **Arbitrary-rank Poisson–Theta Riemann–Roch**: `thetaCount`, `h0Hat`, `h1Hat`, the functional
  equation `thetaCount_eq_inv_covolume_mul_serreDual`, and
  `h0Hat_sub_h1Hat : E.h0Hat - E.h1Hat = E.arakelovDeg - E.rank * ((1 / 2 : ℝ) * Real.log |Δ_K|)`.

## Main definitions

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.thetaCount`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.h0Hat`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.h1Hat`: theta series count and
  Gillet–Soulé cohomology dimensions.

## Main results

- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_smulFractionalIdeal`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.chiHat_smulFractionalIdeal`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.arakelovDeg_smulFractionalIdeal`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_twistDivisor`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.arakelovDeg_twistDivisor`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_of_lattice_le`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.chiHat_of_lattice_le`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.arakelovDeg_of_lattice_le`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_scaleMetric_of_prod_eq_one`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_scaleMetric_of_unit`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_principalScale`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_serreDual`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_dual`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_trivial`,
  `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.covolume_ofArakelovDivisor`.
- `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.thetaCount_eq_inv_covolume_mul_serreDual`
  and `PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.h0Hat_sub_h1Hat`.

## References

* H. Gillet and C. Soulé, *On the number of lattice points in convex symmetric bodies and their
  duals*, Israel J. Math. **74** (1991), 347--357.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. **8** (1995),
  187--221.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

noncomputable section

public section

open scoped Pointwise nonZeroDivisors
open MeasureTheory Module NumberField NumberField.InfinitePlace
open IsDedekindDomain
open LinearMap (BilinForm)

namespace PaperLib.AlgebraicGeometry.Hermitian

namespace HermitianLattice

section IdealHelpers

private lemma smul_fractionalIdeal_mk0_eq (K V : Type*) [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (a : (Ideal (𝓞 K))⁰) (M : Submodule (𝓞 K) V) :
    ((FractionalIdeal.mk0 K a : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) • M =
      (a : Ideal (𝓞 K)) • M := by
  refine le_antisymm ?_ ?_ <;> rw [Submodule.smul_le]
  · intro x hx m hm
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.mem_coeIdeal] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    rw [algebraMap_smul]
    exact Submodule.smul_mem_smul hr hm
  · intro r hr m hm
    rw [← algebraMap_smul K r m]
    refine Submodule.smul_mem_smul ?_ hm
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_coeIdeal]
    exact ⟨r, hr, rfl⟩

private noncomputable def addQuotientEquivOfEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (A' : AddSubgroup A) (B' : AddSubgroup B) (e : A ≃+ B)
    (h : ∀ x : A, x ∈ A' ↔ e x ∈ B') : (A ⧸ A') ≃ (B ⧸ B') where
  toFun := QuotientAddGroup.lift A' ((QuotientAddGroup.mk' B').comp e.toAddMonoidHom)
    fun x hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr ((h x).mp hx)
  invFun := QuotientAddGroup.lift B' ((QuotientAddGroup.mk' A').comp e.symm.toAddMonoidHom)
    fun y hy ↦ (QuotientAddGroup.eq_zero_iff _).mpr (by
      have := (h (e.symm y)).mpr (by simpa using hy)
      exact this)
  left_inv x := by induction x using Quotient.inductionOn; simp
  right_inv y := by induction y using Quotient.inductionOn; simp

private lemma natCard_fractionalIdeal_quotient (K : Type*) [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : (Ideal (𝓞 K))⁰) :
    Nat.card (I.val.coeToSubmodule ⧸
        ((a : Ideal (𝓞 K)) • I.val.coeToSubmodule).submoduleOf I.val.coeToSubmodule) =
      Ideal.absNorm (a : Ideal (𝓞 K)) := by
  classical
  let aF : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FractionalIdeal.mk0 K a
  have haF_le : (aF : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    change ((a : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1
    exact FractionalIdeal.coeIdeal_le_one
  have hIa_le : (I * aF : FractionalIdeal (𝓞 K)⁰ K) ≤ I := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left haF_le (FractionalIdeal.zero_le _)
  have hsub_coe : (I * aF : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule =
      (a : Ideal (𝓞 K)) • (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule := by
    rw [mul_comm, ← coeToSubmodule_smul_eq_mul, smul_fractionalIdeal_mk0_eq]
  let T := mixedEmbedding.euclidean.toMixed K
  let L₁ := ZLattice.comap ℝ (mixedEmbedding.idealLattice K (I * aF)) T.toLinearMap
  let L₂ := ZLattice.comap ℝ (mixedEmbedding.idealLattice K I) T.toLinearMap
  have hL : L₁ ≤ L₂ := fun z hz ↦ by
    rw [← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage, SetLike.mem_coe,
      mixedEmbedding.mem_idealLattice] at hz ⊢
    obtain ⟨x, hx, hzx⟩ := hz
    exact ⟨x, hIa_le hx, hzx⟩
  have _ : DiscreteTopology L₁ :=
    ZLattice.comap_discreteTopology ℝ (mixedEmbedding.idealLattice K (I * aF))
      T.continuous T.injective
  have _ : IsZLattice ℝ L₁ :=
    ⟨ZLattice.comap_span_top ℝ (mixedEmbedding.idealLattice K (I * aF))
      (inferInstance : IsZLattice ℝ (mixedEmbedding.idealLattice K (I * aF))).span_top
      fun x _ ↦ ⟨T.symm x, T.apply_symm_apply x⟩⟩
  have _ : DiscreteTopology L₂ :=
    ZLattice.comap_discreteTopology ℝ (mixedEmbedding.idealLattice K I) T.continuous T.injective
  have _ : IsZLattice ℝ L₂ :=
    ⟨ZLattice.comap_span_top ℝ (mixedEmbedding.idealLattice K I)
      (inferInstance : IsZLattice ℝ (mixedEmbedding.idealLattice K I)).span_top
      fun x _ ↦ ⟨T.symm x, T.apply_symm_apply x⟩⟩
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex' L₁ L₂ hL
  rw [ZLattice.covolume_comap _ volume volume (mixedEmbedding.euclidean.volumePreserving_toMixed K),
    ZLattice.covolume_comap _ volume volume (mixedEmbedding.euclidean.volumePreserving_toMixed K),
    mixedEmbedding.covolume_idealLattice K (I * aF),
    mixedEmbedding.covolume_idealLattice K I] at hdiv
  have hnorm_mul : (FractionalIdeal.absNorm ((I * aF : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (Ideal.absNorm (a : Ideal (𝓞 K)) : ℝ) := by
    rw [Units.val_mul, map_mul FractionalIdeal.absNorm]; push_cast; congr 1
    change (FractionalIdeal.absNorm ((a : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = _
    rw [FractionalIdeal.coeIdeal_absNorm]; norm_cast
  have hΔ : 0 < |(NumberField.discr K : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  have hpos_cov : 0 < (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
      (2⁻¹) ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)| := by
    have h1 : 0 < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) :=
      lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
        (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.ne.mpr (Units.ne_zero I)))
    positivity
  have hsqrt_ne : Real.sqrt |(NumberField.discr K : ℝ)| ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  rw [hnorm_mul] at hdiv
  have hrel_real : (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) =
      (Ideal.absNorm (a : Ideal (𝓞 K)) : ℝ) := by
    rw [← hdiv]; field_simp [hpos_cov.ne', hsqrt_ne]
  have hrel : L₁.toAddSubgroup.relIndex L₂.toAddSubgroup = Ideal.absNorm (a : Ideal (𝓞 K)) := by
    exact_mod_cast hrel_real
  have hrel_card : L₁.toAddSubgroup.relIndex L₂.toAddSubgroup =
      Nat.card (L₂ ⧸ L₁.submoduleOf L₂) := by
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card]; rfl
  have hzL : ∀ z : L₂, T z.1 ∈ mixedEmbedding.idealLattice K I := fun z ↦ by
    have hz := z.2
    rwa [← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage, SetLike.mem_coe] at hz
  let e : I.val.coeToSubmodule ≃+ L₂ :=
    { toFun := fun x ↦
        ⟨T.symm (mixedEmbedding K x.1), by
          rw [← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage, SetLike.mem_coe,
            mixedEmbedding.mem_idealLattice]
          exact ⟨x.1, x.2, (T.apply_symm_apply _).symm⟩⟩
      invFun := fun z ↦
        ⟨Classical.choose ((mixedEmbedding.mem_idealLattice K I).mp (hzL z)),
         (Classical.choose_spec ((mixedEmbedding.mem_idealLattice K I).mp (hzL z))).1⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [map_add])
      left_inv := fun x ↦ Subtype.ext <| NumberField.mixedEmbedding_injective K <| by
        have hxL : T (T.symm (mixedEmbedding K x.1)) ∈ mixedEmbedding.idealLattice K I := by
          rw [T.apply_symm_apply, mixedEmbedding.mem_idealLattice]; exact ⟨x.1, x.2, rfl⟩
        exact (Classical.choose_spec ((mixedEmbedding.mem_idealLattice K I).mp hxL)).2.trans
          (T.apply_symm_apply _)
      right_inv := fun z ↦ Subtype.ext <| by
        have hspec := (Classical.choose_spec ((mixedEmbedding.mem_idealLattice K I).mp (hzL z))).2
        dsimp only; rw [hspec]; exact T.symm_apply_apply z.1 }
  have he_sub : ∀ x : I.val.coeToSubmodule,
      x ∈ ((a : Ideal (𝓞 K)) • I.val.coeToSubmodule).submoduleOf I.val.coeToSubmodule ↔
        e x ∈ L₁.submoduleOf L₂ := fun x ↦ by
    change (x : K) ∈ (a : Ideal (𝓞 K)) • I.val.coeToSubmodule ↔
      T (e x : mixedEmbedding.euclidean.mixedSpace K) ∈ mixedEmbedding.idealLattice K (I * aF)
    have hTe : T (e x : mixedEmbedding.euclidean.mixedSpace K) = mixedEmbedding K x.1 :=
      T.apply_symm_apply _
    rw [← hsub_coe, hTe, mixedEmbedding.mem_idealLattice]
    exact ⟨fun hx ↦ ⟨x.1, hx, rfl⟩,
      fun ⟨y, hy, hy_eq⟩ ↦ NumberField.mixedEmbedding_injective K hy_eq ▸ hy⟩
  let eQ : (I.val.coeToSubmodule ⧸
        ((a : Ideal (𝓞 K)) • I.val.coeToSubmodule).submoduleOf I.val.coeToSubmodule) ≃
      (L₂ ⧸ L₁.submoduleOf L₂) :=
    addQuotientEquivOfEquiv
      (((a : Ideal (𝓞 K)) • I.val.coeToSubmodule).submoduleOf I.val.coeToSubmodule).toAddSubgroup
      (L₁.submoduleOf L₂).toAddSubgroup e (fun x ↦ he_sub x)
  rw [Nat.card_congr eQ, ← hrel_card, hrel]

private lemma exists_denom_mul_mem_one {K : Type*} [Field K] [NumberField K]
    (L : Submodule (𝓞 K) K) (hfg : L.FG) :
    ∃ d : (𝓞 K)⁰, ∀ x ∈ L, algebraMap (𝓞 K) K (d : 𝓞 K) * x ∈ (1 : Submodule (𝓞 K) K) := by
  classical
  obtain ⟨S, hS⟩ := hfg
  have hfrac : ∀ g ∈ S, ∃ p : 𝓞 K × (𝓞 K)⁰, IsLocalization.mk' K p.1 p.2 = g := fun g _ ↦
    IsLocalization.mk'_surjective (𝓞 K)⁰ g
  choose p hp using hfrac
  refine ⟨∏ g ∈ S.attach, (p g.1 g.2).2, fun x hx ↦ ?_⟩
  rw [← hS] at hx
  induction hx using Submodule.span_induction with
  | mem g hg =>
    let d : (𝓞 K)⁰ := ∏ g ∈ S.attach, (p g.1 g.2).2
    let dp : (𝓞 K)⁰ := ∏ h ∈ S.attach.erase ⟨g, hg⟩, (p h.1 h.2).2
    have hdg : (algebraMap (𝓞 K) K (d : 𝓞 K)) * g =
        algebraMap (𝓞 K) K ((p g hg).1 * (dp : 𝓞 K)) := by
      have hpd : (d : 𝓞 K) = ((p g hg).2 : 𝓞 K) * (dp : 𝓞 K) := by
        dsimp only [d, dp]
        rw [← Submonoid.coe_mul, ← Finset.mul_prod_erase S.attach (fun h ↦ (p h.1 h.2).2)
          (Finset.mem_attach S ⟨g, hg⟩)]
      have hpg : algebraMap (𝓞 K) K ((p g hg).2 : 𝓞 K) * g = algebraMap (𝓞 K) K (p g hg).1 := by
        conv_lhs => rhs; rw [← hp g hg]
        rw [IsLocalization.mk'_spec']
      rw [hpd, map_mul, mul_assoc, mul_comm (algebraMap (𝓞 K) K (dp : 𝓞 K)), ← mul_assoc, hpg,
        ← map_mul]
    rw [hdg]; exact Submodule.mem_one.mpr ⟨_, rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [Algebra.smul_def, ← mul_assoc, mul_comm (algebraMap (𝓞 K) K _), mul_assoc,
      ← Algebra.smul_def]
    exact (1 : Submodule (𝓞 K) K).smul_mem r hx

private lemma natCard_submodule_quotient_ideal_rank_one (K : Type*) [Field K] [NumberField K]
    (V : Type*) [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (E : HermitianLattice K V) (h1 : E.rank = 1) (a : (Ideal (𝓞 K))⁰) :
    Nat.card (E.lattice ⧸ ((a : Ideal (𝓞 K)) • E.lattice).submoduleOf E.lattice) =
      Ideal.absNorm (a : Ideal (𝓞 K)) := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [rank_def] at h1
  have _ : Nontrivial V := (Module.finrank_pos_iff (R := K)).mp (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let f : K →ₗ[K] V := LinearMap.toSpanSingleton K V v₀
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton K hv₀)
  have hbij : Function.Bijective f :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_self, h1])).mp hinj⟩
  let eV : V ≃ₗ[K] K := (LinearEquiv.ofBijective f hbij).symm
  let L : Submodule (𝓞 K) K := E.lattice.map (eV.toLinearMap.restrictScalars (𝓞 K))
  have hL_lat : L.IsFullLattice K :=
    Submodule.isFullLattice_map E.lattice eV.toLinearMap eV.surjective
  obtain ⟨d, hd_mem⟩ := exists_denom_mul_mem_one L hL_lat.fg
  let J0 : FractionalIdeal (𝓞 K)⁰ K :=
    ⟨L, (d : 𝓞 K), d.2, fun x hx ↦ by
      obtain ⟨b, hb⟩ := Submodule.mem_one.mp (hd_mem x hx); exact ⟨b, by rw [hb, Algebra.smul_def]⟩⟩
  have hJ0_ne : J0 ≠ 0 := fun h0 ↦ by
    have hLbot : L = ⊥ :=
      (congrArg FractionalIdeal.coeToSubmodule h0).trans FractionalIdeal.coeToSubmodule_zero
    have h1mem : (1 : K) ∈ Submodule.span K (L : Set K) :=
      hL_lat.span_eq_top ▸ Submodule.mem_top
    have hbot1 : (1 : K) ∈ (⊥ : Submodule K K) :=
      (Submodule.span_le.mpr fun x hx ↦ by
        rw [hLbot, SetLike.mem_coe, Submodule.mem_bot] at hx
        exact hx ▸ SetLike.mem_coe.mpr (Submodule.zero_mem _)) h1mem
    exact one_ne_zero ((Submodule.mem_bot K).mp hbot1)
  let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 J0 hJ0_ne
  have hJ_coe : (J : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule = L := rfl
  let eL : E.lattice ≃ₗ[𝓞 K] J.val.coeToSubmodule :=
    { toFun := fun v ↦ ⟨eV v.1, hJ_coe ▸ ⟨v.1, v.2, rfl⟩⟩
      invFun := fun x ↦ ⟨eV.symm x.1, by
        obtain ⟨v, hv, hvx⟩ := (hJ_coe ▸ x.2 : x.1 ∈ L)
        rw [← hvx]
        change eV.symm (eV v) ∈ E.lattice
        rwa [eV.symm_apply_apply]⟩
      map_add' := fun a b ↦ Subtype.ext (map_add eV a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (map_smul (eV.restrictScalars (𝓞 K)) r a.1)
      left_inv := fun v ↦ Subtype.ext (eV.symm_apply_apply v.1)
      right_inv := fun x ↦ Subtype.ext (eV.apply_symm_apply x.1) }
  have he_sub : ∀ v : E.lattice,
      v ∈ ((a : Ideal (𝓞 K)) • E.lattice).submoduleOf E.lattice ↔
        eL v ∈ ((a : Ideal (𝓞 K)) • J.val.coeToSubmodule).submoduleOf J.val.coeToSubmodule := by
    intro v
    change (v : V) ∈ (a : Ideal (𝓞 K)) • E.lattice ↔ eV (v : V) ∈ (a : Ideal (𝓞 K)) • L
    have hmap : Submodule.map (eV.toLinearMap.restrictScalars (𝓞 K))
        ((a : Ideal (𝓞 K)) • E.lattice) = (a : Ideal (𝓞 K)) • L := by
      rw [Submodule.map_smul'']
    rw [← hmap]
    exact ⟨fun hv ↦ ⟨v.1, hv, rfl⟩, fun ⟨w, hw, heq⟩ ↦ by rwa [← eV.injective heq]⟩
  let eQ : (E.lattice ⧸ ((a : Ideal (𝓞 K)) • E.lattice).submoduleOf E.lattice) ≃
      (J.val.coeToSubmodule ⧸
        ((a : Ideal (𝓞 K)) • J.val.coeToSubmodule).submoduleOf J.val.coeToSubmodule) :=
    addQuotientEquivOfEquiv
      (((a : Ideal (𝓞 K)) • E.lattice).submoduleOf E.lattice).toAddSubgroup
      (((a : Ideal (𝓞 K)) • J.val.coeToSubmodule).submoduleOf
        J.val.coeToSubmodule).toAddSubgroup eL.toAddEquiv he_sub
  rw [Nat.card_congr eQ, natCard_fractionalIdeal_quotient]

private lemma submoduleOf_smul_eq_smul_top {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : Ideal R) (L : Submodule R M) :
    (a • L).submoduleOf L = a • (⊤ : Submodule R L) := by
  ext ⟨x, hx⟩
  change x ∈ a • L ↔ ⟨x, hx⟩ ∈ a • (⊤ : Submodule R L)
  constructor
  · intro h
    have hmap : Submodule.map L.subtype (a • (⊤ : Submodule R L)) = a • L := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    rw [← hmap] at h
    obtain ⟨⟨y, hy⟩, hy_mem, hyx⟩ := h
    obtain rfl : y = x := hyx
    exact hy_mem
  · intro h
    have hmem : L.subtype ⟨x, hx⟩ ∈ Submodule.map L.subtype (a • (⊤ : Submodule R L)) :=
      Submodule.mem_map_of_mem h
    rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at hmem

private lemma map_smul_top_le {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (a : Ideal R) (f : A →ₗ[R] B) :
    Submodule.map f (a • ⊤) ≤ a • ⊤ := by
  rw [Submodule.map_smul'', Submodule.smul_le]
  exact fun r hr _ _ ↦ Submodule.smul_mem_smul hr Submodule.mem_top

private lemma natCard_lattice_quotient_ideal {K : Type*} [Field K] [NumberField K] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
      [IsScalarTower (𝓞 K) K V] (E : HermitianLattice K V),
      E.rank = n → ∀ (a : (Ideal (𝓞 K))⁰),
        Nat.card (E.lattice ⧸ ((a : Ideal (𝓞 K)) • E.lattice).submoduleOf E.lattice) =
          Ideal.absNorm (a : Ideal (𝓞 K)) ^ n
  | 0, V, _, _, _, _, E, hrk, a => by
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    rw [rank_def, Module.finrank_zero_iff] at hrk
    have _ : Subsingleton (E.lattice ⧸ ((a : Ideal (𝓞 K)) • E.lattice).submoduleOf E.lattice) :=
      inferInstance
    simp [Nat.card_unique]
  | n + 1, V, _, _, _, _, E, hrk, a => by
    classical
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    rw [rank_def] at hrk
    have _ : Nontrivial V := (Module.finrank_pos_iff (R := K)).mp (by omega)
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    let U : Submodule K V := K ∙ v₀
    have hU_rk : (E.subspace U).rank = 1 := by
      rw [rank_def]; exact finrank_span_singleton hv₀
    have hQ_rk : (E.quotient U).rank = n := by
      rw [rank_def]
      have hU' : Module.finrank K U = 1 := by rwa [rank_def] at hU_rk
      have hadd := Submodule.finrank_quotient_add_finrank U
      omega
    let e_split := latticeSplittingEquiv E U
    let LU := (E.subspace U).lattice
    let LQ := (E.quotient U).lattice
    let AU : Submodule (𝓞 K) LU := (a : Ideal (𝓞 K)) • ⊤
    let AQ : Submodule (𝓞 K) LQ := (a : Ideal (𝓞 K)) • ⊤
    let AE : Submodule (𝓞 K) E.lattice := (a : Ideal (𝓞 K)) • ⊤
    have he_map : ∀ p : LU × LQ, p.1 ∈ AU ∧ p.2 ∈ AQ ↔ e_split p ∈ AE := by
      intro p
      have htop : Submodule.map e_split.toLinearMap (AU.prod AQ) = AE := by
        have hprod : AU.prod AQ = (a : Ideal (𝓞 K)) • (⊤ : Submodule (𝓞 K) (LU × LQ)) := by
          ext ⟨u, q⟩
          simp only [Submodule.mem_prod, AU, AQ]
          constructor
          · rintro ⟨hu, hq⟩
            simpa using Submodule.add_mem _
              (map_smul_top_le (a : Ideal (𝓞 K)) (LinearMap.inl (𝓞 K) LU LQ) ⟨u, hu, rfl⟩)
              (map_smul_top_le (a : Ideal (𝓞 K)) (LinearMap.inr (𝓞 K) LU LQ) ⟨q, hq, rfl⟩)
          · intro h
            exact ⟨map_smul_top_le (a : Ideal (𝓞 K)) (LinearMap.fst (𝓞 K) LU LQ) ⟨(u, q), h, rfl⟩,
              map_smul_top_le (a : Ideal (𝓞 K)) (LinearMap.snd (𝓞 K) LU LQ) ⟨(u, q), h, rfl⟩⟩
        rw [hprod, Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
      rw [← htop]
      exact ⟨fun h ↦ ⟨p, h, rfl⟩, fun ⟨q, hq, hqp⟩ ↦ by rwa [← e_split.injective hqp]⟩
    let q_equiv1 : ((LU × LQ) ⧸ AU.prod AQ) ≃ (LU ⧸ AU) × (LQ ⧸ AQ) :=
      { toFun := QuotientAddGroup.lift (AU.prod AQ).toAddSubgroup
          { toFun := fun p ↦ (QuotientAddGroup.mk p.1, QuotientAddGroup.mk p.2)
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
          (fun _ hp ↦ Prod.ext ((QuotientAddGroup.eq_zero_iff _).mpr hp.1)
            ((QuotientAddGroup.eq_zero_iff _).mpr hp.2))
        invFun := fun pair ↦
          QuotientAddGroup.lift AU.toAddSubgroup
              ((QuotientAddGroup.mk' (AU.prod AQ).toAddSubgroup).comp (AddMonoidHom.inl LU LQ))
              (fun _ hu ↦ (QuotientAddGroup.eq_zero_iff _).mpr ⟨hu, AQ.zero_mem⟩) pair.1 +
            QuotientAddGroup.lift AQ.toAddSubgroup
              ((QuotientAddGroup.mk' (AU.prod AQ).toAddSubgroup).comp (AddMonoidHom.inr LU LQ))
              (fun _ hq ↦ (QuotientAddGroup.eq_zero_iff _).mpr ⟨AU.zero_mem, hq⟩) pair.2
        left_inv := fun x ↦ QuotientAddGroup.induction_on x fun p ↦ by
          change QuotientAddGroup.mk (p.1, (0 : LQ)) + QuotientAddGroup.mk ((0 : LU), p.2) =
            QuotientAddGroup.mk p
          rw [← QuotientAddGroup.mk_add]
          simp
        right_inv := fun ⟨x, y⟩ ↦
          QuotientAddGroup.induction_on x fun u ↦
            QuotientAddGroup.induction_on y fun q ↦ by
              change (QuotientAddGroup.mk u + QuotientAddGroup.mk 0,
                QuotientAddGroup.mk 0 + QuotientAddGroup.mk q) = _
              simp only [← QuotientAddGroup.mk_add, add_zero, zero_add]
              rfl }
    let q_equiv2 : ((LU × LQ) ⧸ AU.prod AQ) ≃ (E.lattice ⧸ AE) :=
      addQuotientEquivOfEquiv (AU.prod AQ).toAddSubgroup AE.toAddSubgroup e_split.toAddEquiv
        he_map
    have hcard_eq : Nat.card (E.lattice ⧸ AE) = Nat.card (LU ⧸ AU) * Nat.card (LQ ⧸ AQ) := by
      rw [← Nat.card_congr q_equiv2, Nat.card_congr q_equiv1, Nat.card_prod]
    dsimp only [AE, AU, AQ] at hcard_eq
    rw [submoduleOf_smul_eq_smul_top, hcard_eq,
      ← submoduleOf_smul_eq_smul_top (a : Ideal (𝓞 K)) LU,
      ← submoduleOf_smul_eq_smul_top (a : Ideal (𝓞 K)) LQ,
      natCard_submodule_quotient_ideal_rank_one K U (E.subspace U) hU_rk a,
      natCard_lattice_quotient_ideal n (E.quotient U) hQ_rk a, pow_succ']

private lemma isZLattice_map_cast {K V : Type*} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] {M₁ M₂ : HermitianMetric K V} (hM : M₁ = M₂)
    (L : Submodule ℤ (ambientArchSpace M₁)) [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology (L.map
      (((LinearEquiv.cast (R := ℝ) (M := ambientArchSpace) hM).toLinearMap).restrictScalars ℤ))] :
    IsZLattice ℝ (L.map
      (((LinearEquiv.cast (R := ℝ) (M :=
        ambientArchSpace) hM).toLinearMap).restrictScalars ℤ)) := by
  subst hM
  have hid : (((LinearEquiv.cast (R := ℝ) (M := ambientArchSpace)
      (rfl : M₁ = M₁)).toLinearMap).restrictScalars ℤ) = LinearMap.id := rfl
  convert ‹IsZLattice ℝ L›; rw [hid, Submodule.map_id]

private lemma covolume_map_cast {K V : Type*} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {M₁ M₂ : HermitianMetric K V} (hM : M₁ = M₂)
    (L₁ : Submodule ℤ (ambientArchSpace M₁)) :
    ZLattice.covolume L₁ volume =
      ZLattice.covolume
        (L₁.map (((LinearEquiv.cast (R := ℝ) (M :=
          ambientArchSpace) hM).toLinearMap).restrictScalars ℤ)) volume := by
  subst hM
  have hid : (((LinearEquiv.cast (R := ℝ) (M := ambientArchSpace)
      (rfl : M₁ = M₁)).toLinearMap).restrictScalars ℤ) = LinearMap.id := rfl
  rw [hid, Submodule.map_id]

private lemma covolume_smulFractionalIdeal_integral {K : Type*} [Field K] [NumberField K]
    {V' : Type*} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
    (a : (Ideal (𝓞 K))⁰) (F : HermitianLattice K V') :
    (F.smulFractionalIdeal (FractionalIdeal.mk0 K a)).covolume =
      (Ideal.absNorm (a : Ideal (𝓞 K)) : ℝ) ^ F.rank * F.covolume := by
  classical
  have _ : FiniteDimensional K V' := Module.Finite.of_isFullLattice F.lattice
  let F' := F.smulFractionalIdeal (FractionalIdeal.mk0 K a)
  have hmet : F'.metric = F.metric := smulFractionalIdeal_metric _ _
  let L_a : Submodule ℤ (ambientArchSpace F.metric) :=
    F'.realLattice.map
      (((LinearEquiv.cast (R := ℝ) (M := ambientArchSpace) hmet).toLinearMap).restrictScalars ℤ)
  have hL_a_eq : L_a = (((a : Ideal (𝓞 K)) • F.lattice).restrictScalars ℤ).map F.archEmbed := by
    ext z
    simp only [L_a, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      mem_realLattice, smulFractionalIdeal_lattice, smul_fractionalIdeal_mk0_eq, F']
    constructor
    · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨v, hv, ambientArchSpace.ext (funext fun w ↦ ArchRealFiber.ext ?_)
        (funext fun w ↦ WeightedComplexFiber.ext ?_)⟩
      · rw [ambientArchSpace.linearEquivCast_realPart hmet, archEmbed_realPart, archEmbed_realPart]
      · rw [ambientArchSpace.linearEquivCast_complexPart hmet, archEmbed_complexPart,
          archEmbed_complexPart]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨F'.archEmbed v, ⟨v, hv, rfl⟩,
        ambientArchSpace.ext (funext fun w ↦ ArchRealFiber.ext ?_)
          (funext fun w ↦ WeightedComplexFiber.ext ?_)⟩
      · rw [ambientArchSpace.linearEquivCast_realPart hmet, archEmbed_realPart, archEmbed_realPart]
      · rw [ambientArchSpace.linearEquivCast_complexPart hmet, archEmbed_complexPart,
          archEmbed_complexPart]
  have hle : L_a ≤ F.realLattice := by
    rw [hL_a_eq]
    rintro z ⟨v, hv, rfl⟩
    have hsub : (a : Ideal (𝓞 K)) • F.lattice ≤ F.lattice := Submodule.smul_le_right
    exact (F.mem_realLattice _).mpr ⟨v, hsub hv, rfl⟩
  have _ : DiscreteTopology L_a :=
    DiscreteTopology.of_continuous_injective (f := Submodule.inclusion hle)
      (Continuous.subtype_mk continuous_subtype_val _) (Submodule.inclusion_injective hle)
  have _ : IsZLattice ℝ L_a := isZLattice_map_cast hmet F'.realLattice
  have hcast_cov : F'.covolume = ZLattice.covolume L_a volume := by
    rw [covolume_def, ambientVolume_def]
    exact covolume_map_cast hmet F'.realLattice
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex' L_a F.realLattice hle
  have he_sub : ∀ v : F.lattice,
      v ∈ ((a : Ideal (𝓞 K)) • F.lattice).submoduleOf F.lattice ↔
        F.archEmbedEquivRealLattice v ∈ L_a.submoduleOf F.realLattice := fun v ↦ by
    change (v : V') ∈ (a : Ideal (𝓞 K)) • F.lattice ↔
      (F.archEmbedEquivRealLattice v : ambientArchSpace F.metric) ∈ L_a
    rw [archEmbedEquivRealLattice_apply, hL_a_eq]
    simp only [Submodule.mem_map]
    exact ⟨fun hv ↦ ⟨v.1, hv, rfl⟩, fun ⟨w, hw, heq⟩ ↦ by rwa [← F.archEmbed_injective heq]⟩
  let eQ : (F.lattice ⧸ ((a : Ideal (𝓞 K)) • F.lattice).submoduleOf F.lattice) ≃
      (F.realLattice ⧸ L_a.submoduleOf F.realLattice) :=
    addQuotientEquivOfEquiv
      (((a : Ideal (𝓞 K)) • F.lattice).submoduleOf F.lattice).toAddSubgroup
      (L_a.submoduleOf F.realLattice).toAddSubgroup
      F.archEmbedEquivRealLattice.toAddEquiv he_sub
  have hrel_eq : L_a.toAddSubgroup.relIndex F.realLattice.toAddSubgroup =
      Ideal.absNorm (a : Ideal (𝓞 K)) ^ F.rank := by
    have hidx : L_a.toAddSubgroup.relIndex F.realLattice.toAddSubgroup =
        Nat.card (F.realLattice ⧸ L_a.submoduleOf F.realLattice) := by
      rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card]
      rfl
    rw [hidx, ← Nat.card_congr eQ]
    exact natCard_lattice_quotient_ideal F.rank F rfl a
  rw [← hcast_cov, ← ambientVolume_def F.metric, ← covolume_def F, hrel_eq] at hdiv
  have hres := (div_eq_iff F.covolume_pos.ne').mp hdiv
  push_cast at hres
  exact hres

end IdealHelpers

section ScalingAndIdeal

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- Scaling a Hermitian lattice by an invertible fractional ideal `I` multiplies its covolume by
`FractionalIdeal.absNorm I ^ E.rank`. -/
theorem covolume_smulFractionalIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (E : HermitianLattice K V) :
    (E.smulFractionalIdeal I).covolume =
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ E.rank * E.covolume := by
  classical
  obtain ⟨S, hS⟩ := FractionalIdeal.fg_unit I
  obtain ⟨d, hd_mem⟩ := exists_denom_mul_mem_one (I : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule
    ⟨S, hS⟩
  let bId : (Ideal (𝓞 K))⁰ := ⟨Ideal.span {(d : 𝓞 K)},
    mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦ by
      have hm : (d : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := by
        change Ideal.span {(d : 𝓞 K)} = ⊥ at h0
        rw [← h0]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [Submodule.mem_bot] at hm
      exact nonZeroDivisors.ne_zero d.2 hm⟩
  let bF : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FractionalIdeal.mk0 K bId
  have hbI_le_one : ((bF * I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    intro z hz
    rw [Units.val_mul] at hz
    refine FractionalIdeal.mul_induction_on hz ?_ ?_
    · intro x hx y hy
      change x ∈ ((bId : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) at hx
      rw [FractionalIdeal.mem_coeIdeal] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hr
      rw [hc, mul_comm (d : 𝓞 K) c, map_mul, mul_assoc]
      have hdy := hd_mem y hy
      rw [Submodule.mem_one] at hdy
      obtain ⟨a₀, ha₀⟩ := hdy
      rw [← ha₀, ← map_mul]
      exact (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mpr ⟨c * a₀, rfl⟩
    · intro x y hx hy; exact Submodule.add_mem _ hx hy
  let aId_ideal : Ideal (𝓞 K) :=
    Submodule.comap (Algebra.linearMap (𝓞 K) K)
      ((bF * I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule
  have ha_ne : aId_ideal ≠ ⊥ := by
    intro h0
    have hbot : ((bF * I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
      apply FractionalIdeal.coeToSubmodule_injective
      ext z
      simp only [FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_zero_iff]
      refine ⟨fun hz ↦ ?_, fun h ↦ by subst h; exact Submodule.zero_mem _⟩
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp (hbI_le_one hz)
      have hr_mem : r ∈ aId_ideal := hz
      rw [h0, Submodule.mem_bot] at hr_mem
      rw [hr_mem, map_zero]
    exact Units.ne_zero (bF * I) hbot
  let aId : (Ideal (𝓞 K))⁰ := ⟨aId_ideal, mem_nonZeroDivisors_iff_ne_zero.mpr ha_ne⟩
  let aF : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FractionalIdeal.mk0 K aId
  have hba_eq : bF * I = aF := by
    apply Units.ext; apply FractionalIdeal.coeToSubmodule_injective
    ext z; simp only [Units.val_mul, aF, FractionalIdeal.coe_mk0,
      FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_coeIdeal]
    constructor
    · intro hz
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp (hbI_le_one hz)
      exact ⟨r, hz, rfl⟩
    · rintro ⟨r, hr, rfl⟩; exact hr
  have hsmul_assoc : (E.smulFractionalIdeal I).smulFractionalIdeal bF =
      E.smulFractionalIdeal aF := by
    ext1
    · simp only [smulFractionalIdeal_lattice]
      rw [← coeToSubmodule_smul_mul, ← Units.val_mul, hba_eq]
    · simp only [smulFractionalIdeal_metric]
  have hcov_eq := congrArg HermitianLattice.covolume hsmul_assoc
  rw [covolume_smulFractionalIdeal_integral bId (E.smulFractionalIdeal I),
    covolume_smulFractionalIdeal_integral aId E] at hcov_eq
  have hb_pos : (0 : ℝ) < (Ideal.absNorm (bId : Ideal (𝓞 K)) : ℝ) ^ E.rank := by
    have : 0 < Ideal.absNorm (bId : Ideal (𝓞 K)) :=
      Ideal.absNorm_pos_of_nonZeroDivisors bId
    exact pow_pos (Nat.cast_pos.mpr this) _
  have hrk_eq : (E.smulFractionalIdeal I).rank = E.rank := by
    rw [rank_def, rank_def]
  rw [hrk_eq] at hcov_eq
  have habs_mul : (Ideal.absNorm (bId : Ideal (𝓞 K)) : ℝ) *
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      (Ideal.absNorm (aId : Ideal (𝓞 K)) : ℝ) := by
    have hmul := congrArg (fun u : (FractionalIdeal (𝓞 K)⁰ K)ˣ ↦
      (FractionalIdeal.absNorm (u : FractionalIdeal (𝓞 K)⁰ K) : ℝ)) hba_eq
    rw [Units.val_mul, map_mul FractionalIdeal.absNorm] at hmul
    push_cast at hmul
    have hb_norm : (FractionalIdeal.absNorm (bF : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
        (Ideal.absNorm (bId : Ideal (𝓞 K)) : ℝ) := by
      change (FractionalIdeal.absNorm ((bId : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = _
      rw [FractionalIdeal.coeIdeal_absNorm]; norm_cast
    have ha_norm : (FractionalIdeal.absNorm (aF : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
        (Ideal.absNorm (aId : Ideal (𝓞 K)) : ℝ) := by
      change (FractionalIdeal.absNorm ((aId : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = _
      rw [FractionalIdeal.coeIdeal_absNorm]; norm_cast
    rw [hb_norm, ha_norm] at hmul
    exact hmul
  apply mul_left_cancel₀ hb_pos.ne'
  rw [hcov_eq, ← mul_assoc, ← mul_pow, habs_mul]

/-- Scaling law for `chiHat` under multiplication by an invertible fractional ideal `I`. -/
theorem chiHat_smulFractionalIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (E : HermitianLattice K V) :
    (E.smulFractionalIdeal I).chiHat =
      E.chiHat -
        (E.rank : ℝ) * Real.log (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
  have hI_pos : (0 : ℝ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.ne.mpr (Units.ne_zero I)))
  rw [chiHat_def, chiHat_def, covolume_smulFractionalIdeal,
    Real.log_mul (pow_pos hI_pos _).ne' E.covolume_pos.ne', Real.log_pow]
  ring

/-- Scaling law for `arakelovDeg` under multiplication by an invertible fractional ideal `I`. -/
theorem arakelovDeg_smulFractionalIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (E : HermitianLattice K V) :
    (E.smulFractionalIdeal I).arakelovDeg =
      E.arakelovDeg -
        (E.rank : ℝ) * Real.log (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
  rw [arakelovDeg_def, arakelovDeg_def, chiHat_smulFractionalIdeal, rank_def, rank_def]; ring

/-- Twisting an adelic Hermitian lattice `E` by an Arakelov divisor `D` multiplies its covolume
by `exp (-E.rank * D.degree)`. -/
theorem covolume_twistDivisor (D : ArakelovDivisor K) (E : HermitianLattice K V) :
    (E.twistDivisor D).covolume = Real.exp (-(E.rank : ℝ) * D.degree) * E.covolume := by
  have htw : E.twistDivisor D =
      (E.smulFractionalIdeal D.fractionalIdeal).scaleMetric
        (fun w ↦ Real.exp (-D.infPart w)) (fun _ ↦ Real.exp_pos _) := by
    ext1 <;> [simp [twistDivisor_lattice, smulFractionalIdeal_lattice];
      simp [twistDivisor_metric, scaleMetric_metric, HermitianMetric.twistDivisor_def,
        smulFractionalIdeal_metric]]
  rw [htw, covolume_scaleMetric, covolume_smulFractionalIdeal, rank_def, rank_def, ← mul_assoc]
  congr 1; simp_rw [← Real.exp_nat_mul]; rw [← Real.exp_sum]
  have hid := ArakelovDivisor.absNorm_fractionalIdeal_mul_norm D
  rw [ArakelovDivisor.norm_def] at hid
  have hideal : (FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      Real.exp ((∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w) - D.degree) := by
    rw [Real.exp_sub, ← hid, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  rw [hideal, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1
  have hsum : ∑ w : InfinitePlace K, ((w.mult * Module.finrank K V : ℕ) : ℝ) * -D.infPart w =
      -(Module.finrank K V : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) * D.infPart w := by
    simp only [Nat.cast_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Arakelov-degree twist formula: $\widehat{\deg}(\overline{E}(D)) = \widehat{\deg}(\overline{E})
+ \mathrm{rk}(\overline{E})\,\widehat{\deg}(D)$. -/
theorem arakelovDeg_twistDivisor (D : ArakelovDivisor K) (E : HermitianLattice K V) :
    (E.twistDivisor D).arakelovDeg = E.arakelovDeg + (E.rank : ℝ) * D.degree := by
  rw [arakelovDeg_def, arakelovDeg_def, chiHat_def, chiHat_def, covolume_twistDivisor,
    Real.log_mul (Real.exp_pos _).ne' E.covolume_pos.ne', Real.log_exp, rank_def, rank_def]; ring

private lemma innerProductCore_ext {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    {c₁ c₂ : InnerProductSpace.Core 𝕜 F} (h : ∀ x y, c₁.inner x y = c₂.inner x y) :
    c₁ = c₂ := by
  rcases c₁ with ⟨⟨⟨f₁⟩, _⟩, _⟩; rcases c₂ with ⟨⟨⟨f₂⟩, _⟩, _⟩
  obtain rfl : f₁ = f₂ := funext fun x ↦ funext (h x); rfl

private noncomputable def serreDualArchIsometry (E : HermitianLattice K V)
    [FiniteDimensional K V] :
    ambientArchSpace E.serreDual.metric ≃ₗᵢ[ℝ] ambientArchSpace E.metric.dual where
  toLinearEquiv := LinearEquiv.cast (R := ℝ) (M := ambientArchSpace) E.serreDual_metric
  norm_map' x := by
    classical
    let _ : Fintype {w : InfinitePlace K // w.IsReal} :=
      @Subtype.fintype _ _ (Classical.decPred _) inferInstance
    let _ : Fintype {w : InfinitePlace K // w.IsComplex} :=
      @Subtype.fintype _ _ (Classical.decPred _) inferInstance
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ambientArchSpace.norm_sq_eq,
      ambientArchSpace.norm_sq_eq]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real,
        RCLike.re_to_real, ArchRealFiber.inner_of_eq, ArchRealFiber.inner_of_eq,
        ambientArchSpace.linearEquivCast_realPart E.serreDual_metric]
      let v0 := (x.realPart w).val
      change (E.metric.dual.realCore w).inner v0 v0 = (E.serreDual.metric.realCore w).inner v0 v0
      rw [E.serreDual_metric]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [WeightedComplexFiber.norm_of_sq_eq, WeightedComplexFiber.norm_of_sq_eq,
        norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        ArchComplexFiber.inner_of_eq, ArchComplexFiber.inner_of_eq,
        ambientArchSpace.linearEquivCast_complexPart E.serreDual_metric]
      let v0 := (x.complexPart w).val
      change 2 * RCLike.re ((E.metric.dual.complexCore w).inner v0 v0) =
        2 * RCLike.re ((E.serreDual.metric.complexCore w).inner v0 v0)
      rw [E.serreDual_metric]

/-- Covolume duality for Serre dual: $\mathrm{covol}(\overline{E}^\vee \otimes \overline{\omega}_K)
= \mathrm{covol}(\overline{E})^{-1}$. -/
@[simp] theorem covolume_serreDual (E : HermitianLattice K V) :
    E.serreDual.covolume = E.covolume⁻¹ := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let Φ := HermitianMetric.dualArchIsometry E.metric
  let Ψ := (serreDualArchIsometry E).toLinearEquiv
  have hcov1 : E.serreDual.covolume =
      ZLattice.covolume (ZLattice.comap ℝ (ZLattice.dual E.realLattice) Φ.toLinearEquiv.toLinearMap)
        volume := by
    rw [covolume_def, ambientVolume_def, ← E.serreDual_realLattice_eq_comap_dual]
    simpa [Ψ] using covolume_map_cast E.serreDual_metric E.serreDual.realLattice
  have hcov2 : ZLattice.covolume (ZLattice.comap ℝ (ZLattice.dual E.realLattice)
        Φ.toLinearEquiv.toLinearMap) volume =
      ZLattice.covolume (ZLattice.dual E.realLattice) volume :=
    ZLattice.covolume_comap (ZLattice.dual E.realLattice) volume volume
      (e := Φ.toContinuousLinearEquiv) Φ.measurePreserving
  rw [hcov1, hcov2, ZLattice.covolume_dual E.realLattice, covolume_def, ambientVolume_def]

/-- Covolume duality for the naive dual:
$\mathrm{covol}(\overline{E}^\vee) = \lvert \Delta_K \rvert^{\mathrm{rk}(\overline{E})} /
\mathrm{covol}(\overline{E})$. -/
theorem covolume_dual (E : HermitianLattice K V) :
    E.dual.covolume = |(NumberField.discr K : ℝ)| ^ E.rank / E.covolume := by
  have hserre := congrArg HermitianLattice.covolume E.serreDual_def
  rw [covolume_serreDual, covolume_smulFractionalIdeal] at hserre
  have hdiff_norm : (FractionalIdeal.absNorm
      (inverseDifferentIdeal K : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      |(NumberField.discr K : ℝ)|⁻¹ := by
    have hunit : IsUnit (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) := by
      rw [← coe_inverseDifferentIdeal]; exact (inverseDifferentIdeal K).isUnit
    have hdiff_mul : (inverseDifferentIdeal K : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
      rw [coe_inverseDifferentIdeal, coeIdeal_differentIdeal ℤ ℚ K (𝓞 K),
        FractionalIdeal.mul_inv_cancel_iff_isUnit]; exact hunit
    have hnorm_mul : (FractionalIdeal.absNorm
        (inverseDifferentIdeal K : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        (Ideal.absNorm (differentIdeal ℤ (𝓞 K)) : ℝ) = 1 := by
      have h1 := congrArg (fun I ↦ (FractionalIdeal.absNorm I : ℝ)) hdiff_mul
      rw [map_mul FractionalIdeal.absNorm, FractionalIdeal.coeIdeal_absNorm,
        FractionalIdeal.absNorm_one] at h1
      exact_mod_cast h1
    rw [eq_inv_of_mul_eq_one_left hnorm_mul, NumberField.absNorm_differentIdeal (K := K),
      ← Int.cast_natCast (NumberField.discr K).natAbs, Int.natCast_natAbs, Int.cast_abs]
  have hrk : E.dual.rank = E.rank := by
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    rw [rank_def, rank_def, Subspace.dual_finrank_eq]
  rw [hdiff_norm, hrk, inv_pow] at hserre
  have hΔ : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  have hΔpow : (0 : ℝ) < |(NumberField.discr K : ℝ)| ^ E.rank := pow_pos hΔ _
  apply mul_left_cancel₀ (inv_ne_zero hΔpow.ne')
  rw [← hserre, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hΔpow.ne', one_mul]

/-- Arakelov degree of the Serre dual lattice $\overline{E}^\vee \otimes \overline{\omega}_K$. -/
theorem arakelovDeg_serreDual (E : HermitianLattice K V) :
    E.serreDual.arakelovDeg =
      -E.arakelovDeg + (E.rank : ℝ) * Real.log |(NumberField.discr K : ℝ)| := by
  have hrk : E.serreDual.rank = E.rank := by
    have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
    rw [rank_def, rank_def, Subspace.dual_finrank_eq]
  rw [arakelovDeg_def, arakelovDeg_def, chiHat_def, chiHat_def, covolume_serreDual,
    Real.log_inv, hrk]; ring

/-- Arakelov-degree duality for the naive dual: $\widehat{\deg}(\overline{E}^\vee) =
-\widehat{\deg}(\overline{E})$. -/
theorem arakelovDeg_dual (E : HermitianLattice K V) :
    E.dual.arakelovDeg = -E.arakelovDeg := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hrk : E.dual.rank = E.rank := by rw [rank_def, rank_def, Subspace.dual_finrank_eq]
  have hΔ : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  rw [arakelovDeg_def, arakelovDeg_def, chiHat_def, chiHat_def, covolume_dual,
    Real.log_div (pow_pos hΔ _).ne' E.covolume_pos.ne', Real.log_pow, hrk]; ring

end ScalingAndIdeal

section TrivialLattice

private lemma archRealFiber_norm_sq {K V : Type*} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] (M : HermitianMetric K V)
    (w : {w : InfinitePlace K // w.IsReal}) (x : ArchRealFiber M w) :
    ‖x‖ ^ 2 = (M.realCore w).inner x.val x.val := by
  have hx : x = ArchRealFiber.of x.val := rfl
  conv_lhs => rw [hx]
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, ArchRealFiber.inner_of_eq]

private lemma weightedComplexFiber_norm_sq {K V : Type*} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] (M : HermitianMetric K V)
    (w : {w : InfinitePlace K // w.IsComplex}) (x : WeightedComplexFiber M w) :
    ‖x‖ ^ 2 = 2 * RCLike.re ((M.complexCore w).inner x.val x.val) := by
  have hx : x = WeightedComplexFiber.of x.val := rfl
  conv_lhs => rw [hx]
  rw [WeightedComplexFiber.norm_of_sq_eq, norm_sq_eq_re_inner (𝕜 :=
    ℂ), ArchComplexFiber.inner_of_eq]

private lemma trivial_realCore_norm_sq (K : Type*) [Field K] [NumberField K]
    (w : {w : InfinitePlace K // w.IsReal})
    (x : PlaceFiber (w.1.embedding_of_isReal w.2) K) :
    ((HermitianLattice.trivial K).metric.realCore w).inner x x =
      ‖placeFiberSelf (w.1.embedding_of_isReal w.2) x‖ ^ 2 := by
  rw [trivial_def, ofArakelovDivisor_metric, HermitianMetric.ofArakelovDivisor_realCore_inner]
  simp

private lemma trivial_complexCore_norm_sq (K : Type*) [Field K] [NumberField K]
    (w : {w : InfinitePlace K // w.IsComplex})
    (x : PlaceFiber w.1.embedding K) :
    2 * RCLike.re (((HermitianLattice.trivial K).metric.complexCore w).inner x x) =
      2 * ‖placeFiberSelf w.1.embedding x‖ ^ 2 := by
  rw [trivial_def, ofArakelovDivisor_metric, HermitianMetric.ofArakelovDivisor_complexCore_inner]
  simp only [ArakelovDivisor.zero_infPart, Pi.zero_apply, neg_zero, Real.exp_zero, one_pow,
    Complex.ofReal_one, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, one_mul,
    RCLike.re_to_complex, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private noncomputable def trivialArchEquiv (K : Type*) [Field K] [NumberField K] :
    ambientArchSpace (HermitianLattice.trivial K).metric ≃ₗ[ℝ]
      mixedEmbedding.euclidean.mixedSpace K where
  toFun z :=
    WithLp.toLp 2
      (WithLp.toLp 2 fun w ↦ placeFiberSelf (w.1.embedding_of_isReal w.2) (z.realPart w).val,
       WithLp.toLp 2 fun w ↦
         (Real.sqrt 2 : ℂ) • placeFiberSelf w.1.embedding (z.complexPart w).val)
  invFun y :=
    ⟨fun w ↦ ArchRealFiber.of
        ((placeFiberSelf (w.1.embedding_of_isReal w.2)).symm ((WithLp.ofLp y).1 w)),
     fun w ↦ WeightedComplexFiber.of
        ((placeFiberSelf w.1.embedding).symm (((Real.sqrt 2)⁻¹ : ℂ) • (WithLp.ofLp y).2 w))⟩
  left_inv z := ambientArchSpace.ext
    (funext fun w ↦ ArchRealFiber.ext ((placeFiberSelf _).symm_apply_apply _))
    (funext fun w ↦ WeightedComplexFiber.ext (by
      have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
      change (placeFiberSelf w.1.embedding).symm (((Real.sqrt 2)⁻¹ : ℂ) •
          ((Real.sqrt 2 : ℂ) • placeFiberSelf w.1.embedding (z.complexPart w).val)) = _
      rw [smul_smul, inv_mul_cancel₀ hr2, one_smul, (placeFiberSelf _).symm_apply_apply]))
  right_inv y := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ?_ <;> apply (WithLp.equiv 2 _).injective <;> funext w <;>
      simp only [WithLp.equiv_apply]
    · change placeFiberSelf _ ((placeFiberSelf _).symm ((WithLp.ofLp y).1 w)) = _
      exact (placeFiberSelf _).apply_symm_apply _
    · have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
      change (Real.sqrt 2 : ℂ) • placeFiberSelf _
          ((placeFiberSelf _).symm (((Real.sqrt 2)⁻¹ : ℂ) • (WithLp.ofLp y).2 w)) = _
      rw [(placeFiberSelf _).apply_symm_apply, smul_smul, mul_inv_cancel₀ hr2, one_smul]
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ?_ <;> apply (WithLp.equiv 2 _).injective <;> funext w <;>
      simp only [WithLp.equiv_apply]
    · change placeFiberSelf _ ((x.realPart w).val + (y.realPart w).val) = _; rw [map_add]; rfl
    · change (Real.sqrt 2 : ℂ) • placeFiberSelf _ ((x.complexPart w).val + (y.complexPart w).val) =
        _; rw [map_add, smul_add]; rfl
  map_smul' c x := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ?_ <;> apply (WithLp.equiv 2 _).injective <;> funext w <;>
      simp only [WithLp.equiv_apply]
    · change placeFiberSelf _ (c • (x.realPart w).val) = _; rw [map_smul]; rfl
    · change (Real.sqrt 2 : ℂ) • placeFiberSelf w.1.embedding ((c : ℂ) • (x.complexPart w).val) =
          c • ((Real.sqrt 2 : ℂ) • placeFiberSelf w.1.embedding (x.complexPart w).val)
      simp only [(placeFiberSelf w.1.embedding).map_smul, Complex.real_smul, smul_eq_mul]; ring

private lemma trivialArchEquiv_fst (K : Type*) [Field K] [NumberField K]
    (z : ambientArchSpace (HermitianLattice.trivial K).metric)
    (w : {w : InfinitePlace K // w.IsReal}) :
    (WithLp.fst (trivialArchEquiv K z)).ofLp w =
      placeFiberSelf (w.1.embedding_of_isReal w.2) (z.realPart w).val := rfl

private lemma trivialArchEquiv_snd (K : Type*) [Field K] [NumberField K]
    (z : ambientArchSpace (HermitianLattice.trivial K).metric)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    (WithLp.snd (trivialArchEquiv K z)).ofLp w =
      (Real.sqrt 2 : ℂ) • placeFiberSelf w.1.embedding (z.complexPart w).val := rfl

private lemma trivialArchEquiv_norm (K : Type*) [Field K] [NumberField K]
    [Fintype {w : InfinitePlace K // w.IsReal}] [Fintype {w : InfinitePlace K // w.IsComplex}]
    (z : ambientArchSpace (HermitianLattice.trivial K).metric) :
    ‖trivialArchEquiv K z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ambientArchSpace.norm_sq_eq]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
    (Finset.sum_congr rfl fun w _ ↦ ?_)
  · rw [trivialArchEquiv_fst, archRealFiber_norm_sq, trivial_realCore_norm_sq]
  · rw [trivialArchEquiv_snd, weightedComplexFiber_norm_sq, trivial_complexCore_norm_sq,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
      Real.sq_sqrt zero_le_two]

/-- Canonical covolume of the trivial rank-one lattice $\overline{\mathcal{O}}_K$:
$\mathrm{covol}(\overline{\mathcal{O}}_K) = \sqrt{\lvert \Delta_K \rvert}$. -/
@[simp] theorem covolume_trivial (K : Type*) [Field K] [NumberField K] :
    (HermitianLattice.trivial K).covolume = Real.sqrt |(NumberField.discr K : ℝ)| := by
  classical
  let _ : Fintype {w : InfinitePlace K // w.IsReal} :=
    @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  let _ : Fintype {w : InfinitePlace K // w.IsComplex} :=
    @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  let r2 : ℝ := Real.sqrt 2
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr zero_lt_two
  have hr2_sq : r2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  let eIso : ambientArchSpace (HermitianLattice.trivial K).metric ≃ₗᵢ[ℝ]
      mixedEmbedding.euclidean.mixedSpace K :=
    { toLinearEquiv := trivialArchEquiv K, norm_map' := trivialArchEquiv_norm K }
  let S_lin : mixedEmbedding.mixedSpace K ≃ₗ[ℝ] mixedEmbedding.mixedSpace K :=
    { toFun := fun p ↦ (p.1, r2 • p.2), invFun := fun p ↦ (p.1, r2⁻¹ • p.2)
      map_add' := fun _ _ ↦ Prod.ext rfl (smul_add _ _ _)
      map_smul' := fun _ _ ↦ Prod.ext rfl (smul_comm _ _ _)
      left_inv := fun _ ↦ Prod.ext rfl (inv_smul_smul₀ hr2_pos.ne' _)
      right_inv := fun _ ↦ Prod.ext rfl (smul_inv_smul₀ hr2_pos.ne' _) }
  let S : mixedEmbedding.mixedSpace K ≃L[ℝ] mixedEmbedding.mixedSpace K :=
    S_lin.toContinuousLinearEquiv
  let T : mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ] mixedEmbedding.mixedSpace K :=
    mixedEmbedding.euclidean.toMixed K
  have hlat : (HermitianLattice.trivial K).realLattice =
      ZLattice.comap ℝ (ZLattice.comap ℝ (mixedEmbedding.idealLattice K 1) S.symm.toLinearMap)
        (eIso.toContinuousLinearEquiv.trans T).toLinearMap := by
    ext z
    rw [mem_realLattice, ← SetLike.mem_coe, ZLattice.coe_comap, ZLattice.coe_comap,
      Set.mem_preimage, Set.mem_preimage, SetLike.mem_coe, mixedEmbedding.mem_idealLattice]
    simp only [trivial_def, ofArakelovDivisor_lattice, ArakelovDivisor.fractionalIdeal_zero]
    have hcomp : ∀ a : K, S.symm (T (eIso ((HermitianLattice.trivial K).archEmbed a))) =
        mixedEmbedding K a := fun a ↦ by
      have hz_real : ∀ w, (S.symm (T (eIso ((HermitianLattice.trivial K).archEmbed a)))).1 w =
          placeFiberSelf (w.1.embedding_of_isReal w.2)
            ((1 : ScalarLift (w.1.embedding_of_isReal w.2)) ⊗ₜ[K] a) := fun w ↦ by
        change (WithLp.fst
            (trivialArchEquiv K ((HermitianLattice.trivial K).archEmbed a))).ofLp w = _
        rw [trivialArchEquiv_fst, archEmbed_realPart]
      have hz_cplx : ∀ w, (S.symm (T (eIso ((HermitianLattice.trivial K).archEmbed a)))).2 w =
          r2⁻¹ • ((r2 : ℂ) • placeFiberSelf w.1.embedding
            ((1 : ScalarLift w.1.embedding) ⊗ₜ[K] a)) := fun w ↦ by
        change r2⁻¹ • (WithLp.snd
            (trivialArchEquiv K ((HermitianLattice.trivial K).archEmbed a))).ofLp w = _
        rw [trivialArchEquiv_snd, archEmbed_complexPart]
      ext w
      · rw [hz_real, placeFiberSelf_tmul, ScalarLift.val_one, one_mul,
          mixedEmbedding.mixedEmbedding_apply_isReal]
      · rw [hz_cplx, placeFiberSelf_tmul, ScalarLift.val_one, one_mul, Complex.real_smul,
          smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr2_pos.ne',
          Complex.ofReal_one, one_mul, mixedEmbedding.mixedEmbedding_apply_isComplex]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, (hcomp a).symm⟩
    · rintro ⟨a, ha, ha_eq⟩
      refine ⟨a, ha, ?_⟩
      apply eIso.injective; apply T.injective; apply S.symm.injective
      exact (hcomp a).trans ha_eq
  have hS_eq : S.toLinearMap =
      LinearMap.id.prodMap
        (r2 • (LinearMap.id : ({w : InfinitePlace K // w.IsComplex} → ℂ) →ₗ[ℝ] _)) := by
    ext ⟨_, _⟩ <;> rfl
  have hdet_S : |S.toLinearMap.det| = 2 ^ InfinitePlace.nrComplexPlaces K := by
    rw [hS_eq, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul,
      LinearMap.det_id, mul_one, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Complex.finrank_real_complex, ← InfinitePlace.nrComplexPlaces, mul_comm,
      pow_mul, hr2_sq, abs_of_pos (pow_pos zero_lt_two _)]
  have hcov : (HermitianLattice.trivial K).covolume =
      (2 ^ InfinitePlace.nrComplexPlaces K) *
        ZLattice.covolume (mixedEmbedding.idealLattice K 1) volume := by
    rw [covolume_def, ambientVolume_def, hlat]
    have hmp : MeasurePreserving
        (eIso.toContinuousLinearEquiv.trans T) volume volume := by
      convert (mixedEmbedding.euclidean.volumePreserving_toMixed K).comp eIso.measurePreserving
      rfl
    rw [ZLattice.covolume_comap _ volume volume
        (e := eIso.toContinuousLinearEquiv.trans T) hmp,
      ZLattice.covolume_comap_continuousLinearEquiv (mixedEmbedding.idealLattice K 1) S.symm volume,
      ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.det_coe_symm, abs_inv, inv_inv,
      hdet_S]
  rw [hcov, mixedEmbedding.covolume_idealLattice K 1, Units.val_one, FractionalIdeal.absNorm_one,
    Rat.cast_one, one_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]

/-- Arithmetic degree of the trivial rank-1 bundle $\overline{\mathcal{O}}_K$ vanishes. -/
@[simp] theorem arakelovDeg_trivial (K : Type*) [Field K] [NumberField K] :
    (HermitianLattice.trivial K).arakelovDeg = 0 := by
  have hΔ : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  rw [arakelovDeg_def, chiHat_def, covolume_trivial, Real.log_sqrt hΔ.le,
    show (HermitianLattice.trivial K).rank = 1 by rw [rank_def, Module.finrank_self],
    Nat.cast_one, one_mul]; ring

end TrivialLattice

section ArakelovDivisorBundle

variable {K : Type*} [Field K] [NumberField K]

/-- Exact covolume formula for $\overline{\mathcal{O}_K(D)}$:
$\mathrm{covol}(\overline{\mathcal{O}_K(D)}) = \exp(-\widehat{\deg}(D)) \sqrt{\lvert \Delta_K
\rvert}$. -/
theorem covolume_ofArakelovDivisor (D : ArakelovDivisor K) :
    (HermitianLattice.ofArakelovDivisor D).covolume =
      Real.exp (-D.degree) * Real.sqrt |(NumberField.discr K : ℝ)| := by
  have htw : HermitianLattice.ofArakelovDivisor D =
    (HermitianLattice.trivial K).twistDivisor D := by
    ext1
    · rw [ofArakelovDivisor_lattice, twistDivisor_lattice, trivial_def, ofArakelovDivisor_lattice,
        ArakelovDivisor.fractionalIdeal_zero, Units.val_one, coeToSubmodule_smul_eq_mul, mul_one]
    · apply HermitianMetric.ext <;> funext w <;> apply innerProductCore_ext <;> intro x y
      · rw [ofArakelovDivisor_metric, twistDivisor_metric, HermitianMetric.twistDivisor_def,
          trivial_def, ofArakelovDivisor_metric, HermitianMetric.scale_realCore_inner,
          HermitianMetric.ofArakelovDivisor_realCore_inner,
          HermitianMetric.ofArakelovDivisor_realCore_inner]; simp
      · rw [ofArakelovDivisor_metric, twistDivisor_metric, HermitianMetric.twistDivisor_def,
          trivial_def, ofArakelovDivisor_metric, HermitianMetric.scale_complexCore_inner,
          HermitianMetric.ofArakelovDivisor_complexCore_inner,
          HermitianMetric.ofArakelovDivisor_complexCore_inner]; simp
  rw [htw, covolume_twistDivisor, covolume_trivial,
    show (HermitianLattice.trivial K).rank = 1 by rw [rank_def, Module.finrank_self],
    Nat.cast_one, neg_one_mul]

/-- Arakelov degree of the Arakelov divisor line bundle $\overline{\mathcal{O}_K(D)}$ equals
`D.degree`. -/
@[simp] theorem arakelovDeg_ofArakelovDivisor (D : ArakelovDivisor K) :
    (HermitianLattice.ofArakelovDivisor D).arakelovDeg = D.degree := by
  have hΔ : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)
  rw [arakelovDeg_def, chiHat_def, covolume_ofArakelovDivisor,
    Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.mpr hΔ).ne', Real.log_exp,
    Real.log_sqrt hΔ.le, show (HermitianLattice.ofArakelovDivisor D).rank = 1 by
      rw [rank_def, Module.finrank_self], Nat.cast_one, one_mul]; ring

/-- Arithmetic Euler characteristic $\widehat{\chi}(\overline{\mathcal{O}_K(D)}) =
\widehat{\deg}(D) - \frac{1}{2}\log\lvert \Delta_K \rvert$. -/
theorem chiHat_ofArakelovDivisor (D : ArakelovDivisor K) :
    (HermitianLattice.ofArakelovDivisor D).chiHat =
      D.degree - (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| := by
  rw [chiHat_eq_arakelovDeg_sub, arakelovDeg_ofArakelovDivisor,
    show (HermitianLattice.ofArakelovDivisor D).rank = 1 by rw [rank_def, Module.finrank_self],
    Nat.cast_one, one_mul]

end ArakelovDivisorBundle

section SublatticeAndScaling

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- Finite-index covolume contribution for a sublattice `E₁.lattice ≤ E₂.lattice` sharing the
same archimedean metric `E₁.metric = E₂.metric`. -/
theorem covolume_of_lattice_le {E₁ E₂ : HermitianLattice K V}
    (hm : E₁.metric = E₂.metric) (hle : E₁.lattice ≤ E₂.lattice) :
    E₁.covolume =
      (Nat.card (E₂.lattice ⧸ E₁.lattice.submoduleOf E₂.lattice) : ℝ) * E₂.covolume := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E₂.lattice
  let L₁ : Submodule ℤ (ambientArchSpace E₂.metric) :=
    E₁.realLattice.map
      (((LinearEquiv.cast (R := ℝ) (M := ambientArchSpace) hm).toLinearMap).restrictScalars ℤ)
  have hcast_embed : ∀ v : V,
      ((LinearEquiv.cast (R := ℝ) (M := ambientArchSpace) hm).toLinearMap.restrictScalars ℤ)
          (E₁.archEmbed v) =
        E₂.archEmbed v := fun v ↦ by
    refine ambientArchSpace.ext (funext fun w ↦ ArchRealFiber.ext ?_)
      (funext fun w ↦ WeightedComplexFiber.ext ?_)
    · rw [LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
        ambientArchSpace.linearEquivCast_realPart hm, archEmbed_realPart, archEmbed_realPart]
    · rw [LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
        ambientArchSpace.linearEquivCast_complexPart hm, archEmbed_complexPart,
        archEmbed_complexPart]
  have hL₁_le : L₁ ≤ E₂.realLattice := by
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (E₁.mem_realLattice x).mp hx
    exact (E₂.mem_realLattice _).mpr ⟨v, hle hv, (hcast_embed v).symm⟩
  have _ : DiscreteTopology L₁ :=
    DiscreteTopology.of_continuous_injective (f := Submodule.inclusion hL₁_le)
      (Continuous.subtype_mk continuous_subtype_val _) (Submodule.inclusion_injective hL₁_le)
  have _ : IsZLattice ℝ L₁ := isZLattice_map_cast hm E₁.realLattice
  have hcast_cov : E₁.covolume = ZLattice.covolume L₁ volume := by
    rw [covolume_def, ambientVolume_def]; exact covolume_map_cast hm E₁.realLattice
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex' L₁ E₂.realLattice hL₁_le
  let e : E₂.lattice ≃+ E₂.realLattice := E₂.archEmbedEquivRealLattice.toAddEquiv
  have he_sub : ∀ v : E₂.lattice,
      v ∈ (E₁.lattice.submoduleOf E₂.lattice).toAddSubgroup ↔
        e v ∈ (L₁.submoduleOf E₂.realLattice).toAddSubgroup := fun v ↦ by
    change v.1 ∈ E₁.lattice ↔ (E₂.archEmbedEquivRealLattice v : ambientArchSpace E₂.metric) ∈ L₁
    rw [archEmbedEquivRealLattice_apply]
    constructor
    · intro hv; exact ⟨E₁.archEmbed v.1, (E₁.mem_realLattice _).mpr ⟨v.1, hv, rfl⟩, hcast_embed v.1⟩
    · rintro ⟨x, hx, hxe⟩
      obtain ⟨u, hu, rfl⟩ := (E₁.mem_realLattice x).mp hx
      rwa [← E₂.archEmbed_injective ((hcast_embed u).symm.trans hxe)]
  let eQ : (E₂.lattice ⧸ E₁.lattice.submoduleOf E₂.lattice) ≃
      (E₂.realLattice ⧸ L₁.submoduleOf E₂.realLattice) :=
    addQuotientEquivOfEquiv (E₁.lattice.submoduleOf E₂.lattice).toAddSubgroup
      (L₁.submoduleOf E₂.realLattice).toAddSubgroup e he_sub
  have hrel : L₁.toAddSubgroup.relIndex E₂.realLattice.toAddSubgroup =
      Nat.card (E₂.lattice ⧸ E₁.lattice.submoduleOf E₂.lattice) := by
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card, Nat.card_congr eQ]; rfl
  rw [← hcast_cov, ← ambientVolume_def E₂.metric, ← covolume_def E₂, hrel] at hdiv
  exact (div_eq_iff E₂.covolume_pos.ne').mp hdiv

/-- Positivity of the finite quotient cardinality `[E₂.lattice : E₁.lattice]` for full lattices. -/
theorem natCard_quotient_pos_of_lattice_le {E₁ E₂ : HermitianLattice K V}
    (hm : E₁.metric = E₂.metric) (hle : E₁.lattice ≤ E₂.lattice) :
    0 < Nat.card (E₂.lattice ⧸ E₁.lattice.submoduleOf E₂.lattice) := by
  by_contra h0
  have hcard : Nat.card (E₂.lattice ⧸ E₁.lattice.submoduleOf E₂.lattice) = 0 := by omega
  have hcov := covolume_of_lattice_le hm hle
  rw [hcard, Nat.cast_zero, zero_mul] at hcov; exact E₁.covolume_pos.ne' hcov

/-- Finite-index `chiHat` shift for an inclusion `E₁.lattice ≤ E₂.lattice`. -/
theorem chiHat_of_lattice_le {E₁ E₂ : HermitianLattice K V}
    (hm : E₁.metric = E₂.metric) (hle : E₁.lattice ≤ E₂.lattice) :
    E₁.chiHat =
      E₂.chiHat - Real.log (Nat.card (E₂.lattice ⧸ E₁.lattice.submoduleOf E₂.lattice) : ℝ) := by
  have hpos : (0 : ℝ) < Nat.card (E₂.lattice ⧸ E₁.lattice.submoduleOf E₂.lattice) :=
    Nat.cast_pos.mpr (natCard_quotient_pos_of_lattice_le hm hle)
  rw [chiHat_def, chiHat_def, covolume_of_lattice_le hm hle,
    Real.log_mul hpos.ne' E₂.covolume_pos.ne']; ring

/-- Finite-index `arakelovDeg` shift for an inclusion `E₁.lattice ≤ E₂.lattice`. -/
theorem arakelovDeg_of_lattice_le {E₁ E₂ : HermitianLattice K V}
    (hm : E₁.metric = E₂.metric) (hle : E₁.lattice ≤ E₂.lattice) :
    E₁.arakelovDeg =
      E₂.arakelovDeg -
        Real.log (Nat.card (E₂.lattice ⧸ E₁.lattice.submoduleOf E₂.lattice) : ℝ) := by
  rw [arakelovDeg_def, arakelovDeg_def, chiHat_of_lattice_le hm hle, rank_def, rank_def]; ring

/-- Product-formula invariance under placewise metric rescaling with
`∏ w, r w ^ w.mult = 1`. -/
theorem covolume_scaleMetric_of_prod_eq_one (E : HermitianLattice K V) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) (hprod : ∏ w : InfinitePlace K, r w ^ w.mult = 1) :
    (E.scaleMetric r hr).covolume = E.covolume := by
  rw [covolume_scaleMetric, show (∏ w : InfinitePlace K, r w ^ (w.mult * E.rank)) =
      (∏ w : InfinitePlace K, r w ^ w.mult) ^ E.rank by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun w _ ↦ pow_mul _ _ _,
    hprod, one_pow, one_mul]

/-- Product-formula invariance of `arakelovDeg` under placewise rescaling with
`∏ w, r w ^ w.mult = 1`. -/
theorem arakelovDeg_scaleMetric_of_prod_eq_one (E : HermitianLattice K V)
    (r : InfinitePlace K → ℝ) (hr : ∀ w, 0 < r w)
    (hprod : ∏ w : InfinitePlace K, r w ^ w.mult = 1) :
    (E.scaleMetric r hr).arakelovDeg = E.arakelovDeg := by
  rw [arakelovDeg_def, arakelovDeg_def, chiHat_def, chiHat_def,
    covolume_scaleMetric_of_prod_eq_one E r hr hprod, rank_def, rank_def]

/-- Twisting by a degree-zero Arakelov divisor preserves `covolume`. -/
@[simp] theorem covolume_twistDivisor_of_degree_eq_zero {D : ArakelovDivisor K}
    (hD : D.degree = 0) (E : HermitianLattice K V) :
    (E.twistDivisor D).covolume = E.covolume := by
  rw [covolume_twistDivisor, hD, mul_zero, Real.exp_zero, one_mul]

/-- Twisting by a degree-zero Arakelov divisor preserves `arakelovDeg`. -/
@[simp] theorem arakelovDeg_twistDivisor_of_degree_eq_zero {D : ArakelovDivisor K}
    (hD : D.degree = 0) (E : HermitianLattice K V) :
    (E.twistDivisor D).arakelovDeg = E.arakelovDeg := by
  rw [arakelovDeg_twistDivisor, hD, mul_zero, add_zero]

/-- Product-formula invariance under placewise metric scaling by a global unit `u : (𝓞 K)ˣ`. -/
theorem covolume_scaleMetric_of_unit (u : (𝓞 K)ˣ) (E : HermitianLattice K V) :
    (E.scaleMetric (fun w ↦ w (u : K))
        (fun _ ↦ InfinitePlace.pos_iff.mpr (FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne
          u.ne_zero))).covolume =
      E.covolume := by
  apply covolume_scaleMetric_of_prod_eq_one
  rw [InfinitePlace.prod_eq_abs_norm ((u : 𝓞 K) : K), ← Algebra.coe_norm_int (u : 𝓞 K)]
  rcases Int.isUnit_iff.mp (IsUnit.map (Algebra.norm ℤ) u.isUnit) with h | h <;> simp [h]

/-- Product-formula invariance of `arakelovDeg` under metric scaling by a global unit. -/
theorem arakelovDeg_scaleMetric_of_unit (u : (𝓞 K)ˣ) (E : HermitianLattice K V) :
    (E.scaleMetric (fun w ↦ w (u : K))
        (fun _ ↦ InfinitePlace.pos_iff.mpr (FaithfulSMul.algebraMap_injective (𝓞 K) K |>.ne
          u.ne_zero))).arakelovDeg =
      E.arakelovDeg := by
  rw [arakelovDeg_def, arakelovDeg_def, chiHat_def, chiHat_def, covolume_scaleMetric_of_unit,
    rank_def, rank_def]

/-- Simultaneous principal scaling by `c : Kˣ` (`c⁻¹` on the lattice and `w c` at every infinite
place `w`) leaves `covolume` and `arakelovDeg` invariant by the product formula. -/
theorem covolume_principalScale (c : Kˣ) (E : HermitianLattice K V) :
    ((E.smulFractionalIdeal (toPrincipalIdeal (𝓞 K) K c)⁻¹).scaleMetric
        (fun w ↦ w (c : K)) (fun _ ↦ InfinitePlace.pos_iff.mpr c.ne_zero)).covolume =
      E.covolume := by
  have hc : (c : K) ≠ 0 := c.ne_zero
  rw [covolume_scaleMetric, covolume_smulFractionalIdeal, rank_def, rank_def, ← mul_assoc]
  have habs_pos : (0 : ℝ) < |(Algebra.norm ℚ (c : K) : ℝ)| := by
    exact_mod_cast abs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hc)
  have hnorm_inv : (FractionalIdeal.absNorm
      (((toPrincipalIdeal (𝓞 K) K c)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) : ℝ) = |(Algebra.norm ℚ (c : K) : ℝ)|⁻¹ := by
    have hmul_one :
        FractionalIdeal.absNorm
            ((toPrincipalIdeal (𝓞 K) K c : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) *
          FractionalIdeal.absNorm
            (((toPrincipalIdeal (𝓞 K) K c)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) = 1 := by
      rw [← map_mul FractionalIdeal.absNorm, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        FractionalIdeal.absNorm_one]
    rw [eq_inv_of_mul_eq_one_right hmul_one, coe_toPrincipalIdeal,
      FractionalIdeal.absNorm_span_singleton, Rat.cast_inv, Rat.cast_abs]
  have hprod_inf : (∏ w : InfinitePlace K, w (c : K) ^ w.mult) =
      |(Algebra.norm ℚ (c : K) : ℝ)| := by
    simpa only [Rat.cast_abs] using InfinitePlace.prod_eq_abs_norm (c : K)
  have hmul : (∏ w : InfinitePlace K, w (c : K) ^ (w.mult * Module.finrank K V)) *
      (FractionalIdeal.absNorm
        (((toPrincipalIdeal (𝓞 K) K c)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ Module.finrank K V = 1 := by
    rw [hnorm_inv, show (∏ w : InfinitePlace K, w (c : K) ^ (w.mult * Module.finrank K V)) =
        (∏ w : InfinitePlace K, w (c : K) ^ w.mult) ^ Module.finrank K V by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun w _ ↦ pow_mul _ _ _,
      hprod_inf, ← mul_pow, mul_inv_cancel₀ habs_pos.ne', one_pow]
  rw [hmul, one_mul]

/-- Invariance of `arakelovDeg` under simultaneous principal scaling by `c : Kˣ`. -/
theorem arakelovDeg_principalScale (c : Kˣ) (E : HermitianLattice K V) :
    ((E.smulFractionalIdeal (toPrincipalIdeal (𝓞 K) K c)⁻¹).scaleMetric
        (fun w ↦ w (c : K)) (fun _ ↦ InfinitePlace.pos_iff.mpr c.ne_zero)).arakelovDeg =
      E.arakelovDeg := by
  rw [arakelovDeg_def, arakelovDeg_def, chiHat_def, chiHat_def, covolume_principalScale,
    rank_def, rank_def]

end SublatticeAndScaling

section RiemannRoch

variable {K V : Type*} [Field K] [NumberField K]
variable [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

/-- Unconditional summability of the Gillet–Soulé theta series
$v \mapsto \exp(-\pi \lVert v \rVert_{\infty}^2)$ over $\Lambda$. -/
theorem summable_thetaCount (E : HermitianLattice K V) :
    Summable fun v : E.lattice ↦ Real.exp (-Real.pi * E.globalNormSq (v : V)) := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  have hsum := ZLattice.summable_shiftedTheta E.realLattice Real.pi_pos 0
  have hbridge := (E.archEmbedEquivRealLattice.toEquiv.summable_iff (f := fun x : E.realLattice ↦
    Real.exp (-Real.pi * ‖(x : ambientArchSpace E.metric) - 0‖ ^ 2))).mpr hsum
  refine hbridge.congr fun v ↦ congrArg Real.exp ?_
  change -Real.pi * ‖(E.archEmbedEquivRealLattice v : ambientArchSpace E.metric) - 0‖ ^ 2 =
    -Real.pi * E.globalNormSq (v : V)
  rw [archEmbedEquivRealLattice_apply, sub_zero, norm_archEmbed_sq]

/-- The Gillet–Soulé theta count $k^0_{\mathrm{GS}}(\overline{E}) := \sum_{v \in \Lambda}
\exp(-\pi \lVert v \rVert_\infty^2)$. -/
noncomputable def thetaCount (E : HermitianLattice K V) : ℝ :=
  ∑' v : E.lattice, Real.exp (-Real.pi * E.globalNormSq (v : V))

lemma thetaCount_def (E : HermitianLattice K V) :
    E.thetaCount = ∑' v : E.lattice, Real.exp (-Real.pi * E.globalNormSq (v : V)) := by
  unfold thetaCount; rfl

lemma thetaCount_eq_shiftedTheta (E : HermitianLattice K V) :
    E.thetaCount = ZLattice.shiftedTheta E.realLattice Real.pi 0 := by
  rw [thetaCount_def, ZLattice.shiftedTheta_def, ← E.archEmbedEquivRealLattice.toEquiv.tsum_eq]
  refine tsum_congr fun v ↦ congrArg Real.exp ?_
  change -Real.pi * E.globalNormSq (v : V) =
    -Real.pi * ‖(E.archEmbedEquivRealLattice v : ambientArchSpace E.metric) - 0‖ ^ 2
  rw [archEmbedEquivRealLattice_apply, sub_zero, norm_archEmbed_sq]

/-- The theta sum $k^0_{\mathrm{GS}}(\overline{E})$ is at least $1$ (from the zero section). -/
theorem one_le_thetaCount (E : HermitianLattice K V) : 1 ≤ E.thetaCount := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [thetaCount_eq_shiftedTheta]; exact ZLattice.one_le_shiftedTheta_zero E.realLattice Real.pi_pos

/-- Strict positivity of `E.thetaCount`. -/
theorem thetaCount_pos (E : HermitianLattice K V) : 0 < E.thetaCount :=
  zero_lt_one.trans_le E.one_le_thetaCount

/-- Strict inequality $1 < k^0_{\mathrm{GS}}(\overline{E})$ when `0 < E.rank`. -/
theorem one_lt_thetaCount (E : HermitianLattice K V) (hrk : 0 < E.rank) : 1 < E.thetaCount := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  rw [rank_def] at hrk
  have _ : Nontrivial V := Module.finrank_pos_iff.mp hrk
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨d, hd0, hdv⟩ := E.exists_nonzero_smul_mem_lattice v₀
  have hdv0 : d • v₀ ≠ 0 := by
    rw [← algebraMap_smul K d v₀]
    exact smul_ne_zero ((FaithfulSMul.algebraMap_injective (𝓞 K) K).ne hd0) hv₀
  let u : E.lattice := ⟨d • v₀, hdv⟩
  have hu0 : u ≠ 0 := fun h ↦ hdv0 (congrArg Subtype.val h)
  have h0_val : Real.exp (-Real.pi * E.globalNormSq ((0 : E.lattice) : V)) = 1 := by simp
  have hu_pos : 0 < Real.exp (-Real.pi * E.globalNormSq (u : V)) := Real.exp_pos _
  have hpair := (E.summable_thetaCount).sum_le_tsum ({0, u} : Finset E.lattice)
    (fun _ _ ↦ (Real.exp_pos _).le)
  rw [Finset.sum_pair hu0.symm, h0_val, ← thetaCount_def] at hpair
  linarith

/-- Gillet–Soulé zeroth arithmetic cohomology $h^0_{\mathrm{GS}}(\overline{E}) :=
\log k^0_{\mathrm{GS}}(\overline{E})$. -/
noncomputable def h0Hat (E : HermitianLattice K V) : ℝ :=
  Real.log E.thetaCount

lemma h0Hat_def (E : HermitianLattice K V) :
    E.h0Hat = Real.log E.thetaCount := by
  unfold h0Hat; rfl

/-- Gillet–Soulé first arithmetic cohomology $h^1_{\mathrm{GS}}(\overline{E}) :=
h^0_{\mathrm{GS}}(\overline{E}^\vee \otimes \overline{\omega}_K)$. -/
noncomputable def h1Hat (E : HermitianLattice K V) : ℝ :=
  E.serreDual.h0Hat

lemma h1Hat_def (E : HermitianLattice K V) :
    E.h1Hat = E.serreDual.h0Hat := by
  unfold h1Hat; rfl

/-- Nonnegativity of $h^0_{\mathrm{GS}}(\overline{E})$. -/
theorem h0Hat_nonneg (E : HermitianLattice K V) : 0 ≤ E.h0Hat := by
  rw [h0Hat_def]; exact Real.log_nonneg E.one_le_thetaCount

/-- Strict positivity of $h^0_{\mathrm{GS}}(\overline{E})$ for `0 < E.rank`. -/
theorem h0Hat_pos (E : HermitianLattice K V) (hrk : 0 < E.rank) : 0 < E.h0Hat := by
  rw [h0Hat_def]; exact Real.log_pos (E.one_lt_thetaCount hrk)

/-- Nonnegativity of $h^1_{\mathrm{GS}}(\overline{E})$. -/
theorem h1Hat_nonneg (E : HermitianLattice K V) : 0 ≤ E.h1Hat :=
  E.serreDual.h0Hat_nonneg

/-- Strict positivity of $h^1_{\mathrm{GS}}(\overline{E})$ for `0 < E.rank`. -/
theorem h1Hat_pos (E : HermitianLattice K V) (hrk : 0 < E.rank) : 0 < E.h1Hat := by
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  apply E.serreDual.h0Hat_pos
  rwa [rank_def, Subspace.dual_finrank_eq, ← rank_def]

/-- **Higher-Rank Poisson–Theta Functional Equation**: for every adelic Hermitian lattice
$\overline{E}$,
$k^0_{\mathrm{GS}}(\overline{E}) = \mathrm{covol}(\overline{E})^{-1}
k^0_{\mathrm{GS}}(\overline{E}^\vee \otimes \overline{\omega}_K)$. -/
theorem thetaCount_eq_inv_covolume_mul_serreDual (E : HermitianLattice K V) :
    E.thetaCount = E.covolume⁻¹ * E.serreDual.thetaCount := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_isFullLattice E.lattice
  let _ : Module.Free ℤ E.realLattice := inferInstance
  let b := Free.chooseBasis ℤ E.realLattice
  let B := b.ofZLatticeBasis ℝ E.realLattice
  let D := BilinForm.dualBasis (innerₗ _) TauCeti.nondegenerate_inner B
  have hdual_span : Submodule.span ℤ (Set.range D) = ZLattice.dual E.realLattice := by
    conv_rhs => rw [← b.ofZLatticeBasis_span ℝ E.realLattice]
    exact (ZLattice.dual_span_basis B).symm
  let bD : Basis (Free.ChooseBasisIndex ℤ E.realLattice) ℤ (ZLattice.dual E.realLattice) :=
    (Basis.span (D.linearIndependent.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hdual_span)
  let G : Matrix (Free.ChooseBasisIndex ℤ E.realLattice)
      (Free.ChooseBasisIndex ℤ E.realLattice) ℝ :=
    Matrix.gram ℝ fun i ↦ (b i : ambientArchSpace E.metric)
  have hB_eq : (fun i ↦ (b i : ambientArchSpace E.metric)) = ⇑B :=
    funext fun i ↦ (b.ofZLatticeBasis_apply ℝ E.realLattice i).symm
  have hG_pos : G.PosDef := by
    dsimp only [G]; rw [hB_eq]; exact Matrix.posDef_gram_of_linearIndependent B.linearIndependent
  have hD_eq : ∀ i, (bD i : ambientArchSpace E.metric) = D i := fun i ↦ by
    simp [bD, Basis.span_apply]
  have hgram_D : Matrix.gram ℝ (fun i ↦ (bD i : ambientArchSpace E.metric)) = G⁻¹ := by
    have hGB : Matrix.gram ℝ B = G := by ext a c; simp [G, Matrix.gram_apply, hB_eq]
    ext i j; rw [Matrix.gram_apply, hD_eq i, hD_eq j]
    change inner ℝ (BilinForm.dualBasis (innerₗ _) TauCeti.nondegenerate_inner B i) (D j) =
      G⁻¹ i j
    rw [Module.Basis.dualBasis_innerₗ_eq_sum B i, sum_inner, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, real_inner_comm, Module.Basis.inner_dualBasis_left B j,
        B.repr_self, Finsupp.single_eq_same, mul_one, hGB]
    · intro k _ hkj
      rw [real_inner_smul_left, real_inner_comm, Module.Basis.inner_dualBasis_left B j,
        B.repr_self, Finsupp.single_eq_of_ne hkj.symm, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hcov_sq : E.covolume ^ 2 = G.det := by
    rw [covolume_def, ambientVolume_def]; exact ZLattice.covolume_sq_eq_det_gram E.realLattice b
  have hsqrt_det : Real.sqrt G.det = E.covolume := by
    rw [← hcov_sq, Real.sqrt_sq E.covolume_pos.le]
  have hrec := Matrix.posDefThetaShift_pi_eq_inv_sqrt_det_mul_posDefThetaChar hG_pos 0
  have h0_char : (Matrix.posDefThetaChar (Real.pi • G⁻¹) ((2 * Real.pi) • (0 : _))).re =
      Matrix.posDefThetaShift
        (Real.pi • Matrix.gram ℝ fun i ↦ (bD i : ambientArchSpace E.metric)) 0 := by
    rw [smul_zero, hgram_D, Matrix.posDefThetaChar_def, Matrix.posDefThetaShift_def]
    have him :
        (∑' m : Free.ChooseBasisIndex ℤ E.realLattice → ℤ,
          Complex.exp (-(((fun i ↦ (m i : ℝ)) ⬝ᵥ
              Matrix.mulVec (Real.pi • G⁻¹) (fun i ↦ (m i : ℝ)) : ℝ) : ℂ) +
            Complex.I * ((∑ i, (0 : EuclideanSpace ℝ _) i * (m i : ℝ) : ℝ) : ℂ))) =
        ((∑' m : Free.ChooseBasisIndex ℤ E.realLattice → ℤ,
          Real.exp (-((fun i ↦ (m i : ℝ)) ⬝ᵥ
              Matrix.mulVec (Real.pi • G⁻¹) (fun i ↦ (m i : ℝ)))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; exact tsum_congr fun m ↦ by simp [Complex.ofReal_exp]
    rw [him, Complex.ofReal_re]; exact tsum_congr fun m ↦ by simp
  have hL_eq_dual : ZLattice.shiftedTheta (ZLattice.dual E.realLattice) Real.pi 0 =
      E.serreDual.thetaCount := by
    rw [thetaCount_eq_shiftedTheta, ZLattice.shiftedTheta_def, ZLattice.shiftedTheta_def]
    let Φ := HermitianMetric.dualArchIsometry E.metric
    let Ψiso := serreDualArchIsometry E
    let e_sd : ambientArchSpace E.serreDual.metric ≃ₗᵢ[ℝ] ambientArchSpace E.metric :=
      Ψiso.trans Φ
    have he_mem : ∀ x : ambientArchSpace E.serreDual.metric,
        e_sd x ∈ ZLattice.dual E.realLattice ↔ x ∈ E.serreDual.realLattice := fun x ↦ by
      have hsub := congrArg (fun L : Submodule ℤ (ambientArchSpace E.metric.dual) ↦
        (Ψiso x : ambientArchSpace E.metric.dual) ∈ L) E.serreDual_realLattice_eq_comap_dual
      have hlhs : (Ψiso x : ambientArchSpace E.metric.dual) ∈
          E.serreDual.realLattice.map (Ψiso.toLinearEquiv.toLinearMap.restrictScalars ℤ) ↔
          x ∈ E.serreDual.realLattice := by
        simp only [Submodule.mem_map, LinearMap.coe_restrictScalars]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ Ψiso.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
      have hrhs : (Ψiso x : ambientArchSpace E.metric.dual) ∈
          ZLattice.comap ℝ (ZLattice.dual E.realLattice) Φ.toLinearEquiv.toLinearMap ↔
          e_sd x ∈ ZLattice.dual E.realLattice := by
        rw [← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage, SetLike.mem_coe]; rfl
      exact hrhs.symm.trans ((eq_iff_iff.mp hsub).symm.trans hlhs)
    let e_lat : E.serreDual.realLattice ≃ ZLattice.dual E.realLattice :=
      { toFun := fun u ↦ ⟨e_sd u.1, (he_mem u.1).mpr u.2⟩
        invFun := fun w ↦
          ⟨e_sd.symm w.1, (he_mem (e_sd.symm w.1)).mp ((e_sd.apply_symm_apply w.1).symm ▸ w.2)⟩
        left_inv := fun u ↦ Subtype.ext (e_sd.symm_apply_apply u.1)
        right_inv := fun w ↦ Subtype.ext (e_sd.apply_symm_apply w.1) }
    rw [← e_lat.tsum_eq]
    refine tsum_congr fun u ↦ congrArg Real.exp ?_
    change -Real.pi * ‖e_sd u.1 - 0‖ ^ 2 =
      -Real.pi * ‖(u : ambientArchSpace E.serreDual.metric) - 0‖ ^ 2
    rw [sub_zero, sub_zero, e_sd.norm_map]
  rw [thetaCount_eq_shiftedTheta, ← hL_eq_dual,
    ZLattice.shiftedTheta_eq_posDefThetaShift_gram E.realLattice b Real.pi 0,
    ZLattice.shiftedTheta_eq_posDefThetaShift_gram (ZLattice.dual E.realLattice) bD Real.pi 0]
  simp only [map_zero, Finsupp.coe_zero, WithLp.toLp_zero]
  rw [hrec, hsqrt_det, ← h0_char]

/-- **Higher-Rank Arithmetic Riemann–Roch Theorem** (Euler characteristic form):
$h^0_{\mathrm{GS}}(\overline{E}) - h^1_{\mathrm{GS}}(\overline{E}) =
\widehat{\chi}(\overline{E})$. -/
theorem h0Hat_sub_h1Hat_eq_chiHat (E : HermitianLattice K V) :
    E.h0Hat - E.h1Hat = E.chiHat := by
  have hlog := congrArg Real.log (thetaCount_eq_inv_covolume_mul_serreDual E)
  rw [← h0Hat_def, Real.log_mul (inv_ne_zero E.covolume_pos.ne') E.serreDual.thetaCount_pos.ne',
    Real.log_inv, ← h0Hat_def, ← h1Hat_def, ← chiHat_def] at hlog
  linarith

/-- **Higher-Rank Arithmetic Riemann–Roch Theorem** (degree-genus form):
$h^0_{\mathrm{GS}}(\overline{E}) - h^1_{\mathrm{GS}}(\overline{E}) =
\widehat{\deg}(\overline{E}) - \mathrm{rk}(\overline{E})\,\frac{1}{2}\log\lvert \Delta_K \rvert$. -/
theorem h0Hat_sub_h1Hat (E : HermitianLattice K V) :
    E.h0Hat - E.h1Hat =
      E.arakelovDeg - (E.rank : ℝ) * ((1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)|) := by
  rw [h0Hat_sub_h1Hat_eq_chiHat, chiHat_eq_arakelovDeg_sub]

/-- Non-degeneracy witness for arithmetic degree, exact-sequence additivity, and higher-rank
Poisson–Theta Riemann–Roch over `ℚ`. -/
private theorem exists_nondegenerate_euler_degree_witness :
    ∃ (E : HermitianLattice ℚ (Fin 2 → ℚ)) (U : Submodule ℚ (Fin 2 → ℚ)),
      E.rank = 2 ∧ E.arakelovDeg = 0 ∧
      E.arakelovDeg = (E.subspace U).arakelovDeg + (E.quotient U).arakelovDeg ∧
      0 < E.h0Hat ∧ E.h0Hat - E.h1Hat = E.chiHat := by
  let E : HermitianLattice ℚ (Fin 2 → ℚ) :=
    ((HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ)).comapEquiv
      (LinearEquiv.finTwoArrow ℚ ℚ)
  let U : Submodule ℚ (Fin 2 → ℚ) := ℚ ∙ ![(1 : ℚ), 0]
  have hE_rk : E.rank = 2 := by
    rw [rank_def, Module.finrank_fin_fun]
  have htriv_cov : (HermitianLattice.trivial ℚ).covolume = 1 := by
    rw [covolume_trivial]; simp
  have horth_cov : ((HermitianLattice.trivial ℚ).orthSum (HermitianLattice.trivial ℚ)).covolume =
      1 := by
    rw [covolume_orthSum, htriv_cov, one_mul]
  have hdeg : E.arakelovDeg = 0 := by
    rw [arakelovDeg_def, chiHat_def, covolume_comapEquiv, horth_cov, Real.log_one, neg_zero,
      NumberField.discr_rat, Int.cast_one, abs_one, Real.log_one, mul_zero, mul_zero, add_zero]
  exact ⟨E, U, hE_rk, hdeg, arakelovDeg_add E U, E.h0Hat_pos (by omega),
    E.h0Hat_sub_h1Hat_eq_chiHat⟩

end RiemannRoch

end HermitianLattice

end PaperLib.AlgebraicGeometry.Hermitian
