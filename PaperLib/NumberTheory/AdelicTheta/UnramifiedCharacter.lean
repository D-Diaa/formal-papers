/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import PaperLib.NumberTheory.AdelicTheta.SLocalIdeles
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Basic

import TauCeti.Analysis.Normed.Algebra.NoSmallSubgroups
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Unramified Idele-Class Characters and `S`-Local Character Correspondences

Let `K` be a number field and `S` a finite set of finite places of `K`. Under standard Lean axioms,
this module establishes the theory of unramified continuous characters of `C_K¹ =
IdeleClassGroup.normOne K` and `C_K = IdeleClassGroup (𝓞 K) K` and their multiplicative
correspondence with continuous characters of the `S`-local quotients `J_{K,S}¹ =
sLocalIdeleClassNormOne K S` and `J_{K,S} = sLocalIdeleClassGroup K S`:

1. **Character groups and density in `Γ_S`**: `NormOneChar K`, `SLocalNormOneChar K S`,
   `UnitaryIdeleClassChar K`, `SLocalUnitaryChar K S`, `SLocalHeckeChar K S`, and the density
   principle `awayIntegralUnitsIdele_eq_one_of_forall_ofAdicCompletion`.
2. **Unramified norm-one characters**: `NormOneChar.IsUnramifiedAwayFrom`, finite ramification
   support `NormOneChar.exists_finset_isUnramifiedAwayFrom` (via the no-small-subgroups property of
   `ℂˣ`), descent `NormOneChar.toSLocalNormOneChar`, lift `SLocalNormOneChar.toNormOneChar`, and
   the group isomorphism `unramifiedNormOneCharEquiv` when `S` generates `ClassGroup (𝓞 K)`.
3. **Unramified unitary and Hecke characters of `C_K`**: `IsUnramifiedIdeleClassHom`, finite
   ramification support for unitary and Hecke characters, and the group isomorphisms
   `unramifiedIdeleClassHomEquiv`, `unramifiedUnitaryCharEquiv`, and `unramifiedHeckeCharEquiv`.

## Main declarations

* `NumberField.AdelicTheta.Global.NormOneChar`,
  `NumberField.AdelicTheta.Global.SLocalNormOneChar`,
  `NumberField.AdelicTheta.Global.UnitaryIdeleClassChar`,
  `NumberField.AdelicTheta.Global.SLocalUnitaryChar`,
  `NumberField.AdelicTheta.Global.SLocalHeckeChar`: character group abbreviations.
* `NumberField.AdelicTheta.Global.awayIntegralUnitsIdele_eq_one_of_forall_ofAdicCompletion`:
  vanishing on local units outside `S` implies vanishing on `Γ_S`.
* `NumberField.AdelicTheta.Global.NormOneChar.IsUnramifiedAwayFrom`,
  `NumberField.AdelicTheta.Global.NormOneChar.exists_finset_isUnramifiedAwayFrom`,
  `NumberField.AdelicTheta.Global.unramifiedNormOneChars`,
  `NumberField.AdelicTheta.Global.unramifiedNormOneCharEquiv`: unramified character theory on
  `C_K¹`.
* `NumberField.AdelicTheta.Global.IsUnramifiedIdeleClassHom`,
  `NumberField.AdelicTheta.Global.UnitaryIdeleClassChar.exists_finset_isUnramifiedAwayFrom`,
  `NumberField.AdelicTheta.Global.exists_finset_isUnramifiedAwayFrom_heckeChar`,
  `NumberField.AdelicTheta.Global.unramifiedIdeleClassHomEquiv`,
  `NumberField.AdelicTheta.Global.unramifiedUnitaryCharEquiv`,
  `NumberField.AdelicTheta.Global.unramifiedHeckeCharEquiv`: unramified character correspondences on
  `C_K`.

## Source correspondence

* Textbook references: J. T. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*
  (1950); J. Neukirch, *Algebraic Number Theory* (Springer, 1999), Ch. VII §6; A. Weil,
  *Basic Number Theory* (Springer, 1974), Ch. VII §3.
* Blueprint labels: `def:unramified-char:char-groups`, `lem:unramified-char:gamma-density`,
  `thm:unramified-char:unramified-norm-one`, `thm:unramified-char:unramified-full`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  Topology Filter TauCeti.GlobalNumberFields
open scoped NumberField NNReal NumberField.AdelicTheta.Global

namespace NumberField.AdelicTheta.Global

variable (K : Type*) [Field K] [NumberField K]

private lemma continuous_units_of_val {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Monoid M] [TopologicalSpace M]
    (f : G →* Mˣ) (hf : Continuous fun x : G ↦ (f x : M)) : Continuous f :=
  Units.continuous_iff.mpr ⟨hf, (hf.comp continuous_inv).congr fun x ↦ by simp⟩

/-! ### 1. Character Groups and Density of Local Units in `Γ_S` -/

/-- A continuous unitary character of the norm-one idele class group `C_K¹`. -/
abbrev NormOneChar := ContinuousMonoidHom (IdeleClassGroup.normOne K) Circle

/-- A continuous unitary character of the norm-one `S`-local idele class group `J_{K,S}¹`. -/
abbrev SLocalNormOneChar (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  ContinuousMonoidHom (sLocalIdeleClassNormOne K S) Circle

/-- A continuous unitary character of the full idele class group `C_K`. -/
abbrev UnitaryIdeleClassChar := ContinuousMonoidHom (IdeleClassGroup (𝓞 K) K) Circle

/-- A continuous unitary character of the full `S`-local idele class group `J_{K,S}`. -/
abbrev SLocalUnitaryChar (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  ContinuousMonoidHom (sLocalIdeleClassGroup K S) Circle

/-- A continuous `ℂˣ`-valued character of the full `S`-local idele class group `J_{K,S}`. -/
abbrev SLocalHeckeChar (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  ContinuousMonoidHom (sLocalIdeleClassGroup K S) ℂˣ

variable {K} in
/-- A local unit `u ∈ 𝒪_vˣ` embedded into `IdeleClassGroup (𝓞 K) K` has idele class norm `1`. -/
theorem ofAdicCompletion_mem_normOne_of_valued_eq_one
    (v : HeightOneSpectrum (𝓞 K)) {u : (v.adicCompletion K)ˣ}
    (hu : Valued.v (u : v.adicCompletion K) = 1) :
    (IdeleGroup.ofAdicCompletion (𝓞 K) K v u : IdeleClassGroup (𝓞 K) K) ∈
      IdeleClassGroup.normOne K := by
  rw [IdeleClassGroup.mk_mem_normOne_iff]
  ext
  rw [coe_ideleNorm_ofAdicCompletion, FinitePlace.norm_def, hu, map_one, NNReal.coe_one,
    Units.val_one, NNReal.coe_one]

variable {K} in
/-- A local unit `u ∈ 𝒪_vˣ` at `v ∉ S` embedded into `IdeleGroup (𝓞 K) K` belongs to `Γ_S`. -/
theorem ofAdicCompletion_mem_awayIntegralUnitsIdele
    {S : Finset (HeightOneSpectrum (𝓞 K))} {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S)
    {u : (v.adicCompletion K)ˣ} (hu : Valued.v (u : v.adicCompletion K) = 1) :
    IdeleGroup.ofAdicCompletion (𝓞 K) K v u ∈ awayIntegralUnitsIdele K S := by
  rw [mem_awayIntegralUnitsIdele_iff]
  refine ⟨fun w ↦ InfinitePlace.ideleInfiniteCoord_ofAdicCompletion w v u,
    fun v' hv' ↦ v'.ideleFiniteCoord_ofAdicCompletion_of_ne (by rintro rfl; exact hv hv') u,
    fun v' _ ↦ ?_⟩
  rcases eq_or_ne v' v with rfl | hne
  · simpa using hu
  · simp [v'.ideleFiniteCoord_ofAdicCompletion_of_ne hne u]

variable {K} in
/-- **Density of finitely supported products of local units outside `S` inside `Γ_S`**:
any continuous homomorphism `f : Γ_S →ₜ* H` into a commutative `T1` group that kills every local
unit `ofAdicCompletion v u` (`v ∉ S`, `v(u) = 1`) is trivial on all of `Γ_S`. -/
theorem awayIntegralUnitsIdele_eq_one_of_forall_ofAdicCompletion
    {H : Type*} [CommGroup H] [TopologicalSpace H] [T1Space H]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (f : awayIntegralUnitsIdele K S →ₜ* H)
    (hf : ∀ v : HeightOneSpectrum (𝓞 K), (hv : v ∉ S) → ∀ u : (v.adicCompletion K)ˣ,
      (hu : Valued.v (u : v.adicCompletion K) = 1) →
        f ⟨IdeleGroup.ofAdicCompletion (𝓞 K) K v u,
          ofAdicCompletion_mem_awayIntegralUnitsIdele hv hu⟩ = 1)
    (x : awayIntegralUnitsIdele K S) : f x = 1 := by
  classical
  have hx_mem := mem_awayIntegralUnitsIdele_iff.mp x.2
  change x ∈ (f.toMonoidHom.ker : Set (awayIntegralUnitsIdele K S))
  rw [← f.isClosed_ker.closure_eq, mem_closure_iff_nhds]
  intro U hU
  rw [nhds_induced, Filter.mem_comap] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  have hV : (fun z : IdeleGroup (𝓞 K) K ↦ x.1 * z) ⁻¹' W ∈ 𝓝 (1 : IdeleGroup (𝓞 K) K) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨𝔪, h𝔪⟩ := exists_ideleCongruenceSubgroup_ofFiniteIdele_mem_of_mem_nhds hV
  let T : Finset (HeightOneSpectrum (𝓞 K)) := 𝔪.support \ S
  have hmemT : ∀ v ∈ T, v ∉ S := fun v hv ↦ (Finset.mem_sdiff.mp hv).2
  let y : awayIntegralUnitsIdele K S :=
    ∏ v ∈ T.attach, ⟨IdeleGroup.ofAdicCompletion (𝓞 K) K v.1 (v.1.ideleFiniteCoord x.1),
      ofAdicCompletion_mem_awayIntegralUnitsIdele (hmemT v.1 v.2) (hx_mem.2.2 v.1 (hmemT v.1 v.2))⟩
  have hy_mem := mem_awayIntegralUnitsIdele_iff.mp y.2
  have hy_val : (y : IdeleGroup (𝓞 K) K) =
      ∏ v ∈ T, IdeleGroup.ofAdicCompletion (𝓞 K) K v (v.ideleFiniteCoord x.1) := by
    simpa [y] using (Finset.prod_attach T fun v ↦
      IdeleGroup.ofAdicCompletion (𝓞 K) K v (v.ideleFiniteCoord x.1))
  have hy_ker : f y = 1 := by
    change f.toMonoidHom y = 1
    rw [map_prod]
    exact Finset.prod_eq_one fun v _ ↦ hf v.1 (hmemT v.1 v.2) _ (hx_mem.2.2 v.1 (hmemT v.1 v.2))
  let z : IdeleGroup (𝓞 K) K := x.1⁻¹ * y.1
  have hz_inf : ∀ w : InfinitePlace K, w.ideleInfiniteCoord z = 1 := fun w ↦ by
    rw [map_mul, map_inv, hx_mem.1 w, hy_mem.1 w, inv_one, one_mul]
  have hz_fin_eq :
      IdeleGroup.ofFiniteIdele (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K z) = z := by
    refine IdeleGroup.ext (fun w ↦ ?_) (fun v ↦ ?_)
    · rw [InfinitePlace.ideleInfiniteCoord_ofFiniteIdele, hz_inf w]
    · apply Units.ext
      rw [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
        IdeleGroup.coe_toFiniteIdele, HeightOneSpectrum.coe_ideleFiniteCoord]
  have hz_cong : z ∈ ideleCongruenceSubgroup 𝔪 := by
    refine mem_ideleCongruenceSubgroup_iff.mpr ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun w _ ↦ ?_⟩
    · have hvT : v ∉ T := fun h ↦
        hv ((Modulus.mem_support_iff 𝔪 v).mp (Finset.mem_sdiff.mp h).1)
      have hy1 : v.ideleFiniteCoord y.1 = 1 := by
        rw [hy_val, HeightOneSpectrum.ideleFiniteCoord_prod_ofAdicCompletion, ite_eq_right hvT]
      rw [map_mul, map_inv, hy1, mul_one, Units.val_inv_eq_inv_val, map_inv₀]
      by_cases hvS : v ∈ S
      · rw [hx_mem.2.1 v hvS, Units.val_one, map_one, inv_one]
      · rw [hx_mem.2.2 v hvS, inv_one]
    · have hv_supp : v ∈ 𝔪.support := (Modulus.mem_support_iff 𝔪 v).mpr hv
      have hcoord1 : v.ideleFiniteCoord z = 1 := by
        by_cases hvS : v ∈ S
        · rw [map_mul, map_inv, hx_mem.2.1 v hvS, hy_mem.2.1 v hvS, inv_one, one_mul]
        · have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨hv_supp, hvS⟩
          rw [map_mul, map_inv, hy_val,
            HeightOneSpectrum.ideleFiniteCoord_prod_ofAdicCompletion,
            ite_eq_left hvT, inv_mul_cancel]
      rw [hcoord1, Units.val_one, sub_self, map_zero]
      exact zero_le
    · rw [hz_inf w.1, Units.val_one, map_one]; exact zero_lt_one
  have hzV : z ∈ (fun t : IdeleGroup (𝓞 K) K ↦ x.1 * t) ⁻¹' W := by
    rw [← hz_fin_eq]; exact h𝔪 z hz_cong
  exact ⟨y, hWU (by simpa [z, mul_inv_cancel_left] using hzV), MonoidHom.mem_ker.mpr hy_ker⟩

/-- Embedding `Circle` into `ℂˣ` as a continuous group homomorphism. -/
private def circleToUnitsHom : Circle →ₜ* ℂˣ where
  toMonoidHom := Circle.toUnits
  continuous_toFun := continuous_units_of_val Circle.toUnits continuous_subtype_val

/-- The continuous homomorphism `FiniteAdeleRing.integralUnits (𝓞 K) K →ₜ* C_K¹` via
`ofFiniteIdele`. -/
private def integralUnitsToNormOne :
    FiniteAdeleRing.integralUnits (𝓞 K) K →ₜ* IdeleClassGroup.normOne K where
  toMonoidHom :=
    ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
      ((IdeleGroup.ofFiniteIdele (𝓞 K) K).comp
        (FiniteAdeleRing.integralUnits (𝓞 K) K).subtype)).codRestrict
      (IdeleClassGroup.normOne K) (by
        intro u
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
          QuotientGroup.mk'_apply, IdeleClassGroup.mk_mem_normOne_iff]
        ext
        rw [coe_ideleNorm]
        have hinf : ∀ w : InfinitePlace K,
            completionNormalizedAbsValue w
              (w.ideleInfiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K u.1)) = 1 :=
          fun w ↦ by simp
        have hfin : ∀ v : HeightOneSpectrum (𝓞 K),
            ‖(v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K u.1) :
              v.adicCompletion K)‖ = 1 := fun v ↦ by
          rw [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
            FinitePlace.norm_def, FiniteAdeleRing.mem_integralUnits_iff.mp u.2 v,
            map_one, NNReal.coe_one]
        rw [Finset.prod_eq_one (fun w _ ↦ hinf w), finprod_congr hfin, finprod_one, mul_one,
          Units.val_one, NNReal.coe_one])
  continuous_toFun :=
    (QuotientGroup.continuous_mk.comp
      ((continuous_ofFiniteIdele K).comp continuous_subtype_val)).subtype_mk _

variable {K} in
private lemma ofFiniteIdele_toFiniteIdele_ofAdicCompletion
    (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    IdeleGroup.ofFiniteIdele (𝓞 K) K
      (IdeleGroup.toFiniteIdele (𝓞 K) K (IdeleGroup.ofAdicCompletion (𝓞 K) K v u)) =
      IdeleGroup.ofAdicCompletion (𝓞 K) K v u :=
  IdeleGroup.ext (fun w ↦ by simp) (fun v' ↦ Units.ext (by
    rw [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
      IdeleGroup.coe_toFiniteIdele, HeightOneSpectrum.coe_ideleFiniteCoord]))

/-! ### 2. Unramified Characters of `C_K¹` and Correspondence with `J_{K,S}¹` -/

namespace NormOneChar

variable {K}

/-- A continuous character `ω : C_K¹ →ₜ* Circle` is **unramified away from `S`** if it is trivial
on every local unit group `𝒪_vˣ` for `v ∉ S`. -/
def IsUnramifiedAwayFrom (S : Finset (HeightOneSpectrum (𝓞 K))) (ω : NormOneChar K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∀ u : (v.adicCompletion K)ˣ,
    (hu : Valued.v (u : v.adicCompletion K) = 1) →
      ω ⟨(IdeleGroup.ofAdicCompletion (𝓞 K) K v u : IdeleClassGroup (𝓞 K) K),
        ofAdicCompletion_mem_normOne_of_valued_eq_one v hu⟩ = 1

/-- Unfolding characterization of `NormOneChar.IsUnramifiedAwayFrom`. -/
theorem isUnramifiedAwayFrom_iff (S : Finset (HeightOneSpectrum (𝓞 K))) (ω : NormOneChar K) :
    ω.IsUnramifiedAwayFrom S ↔
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∀ u : (v.adicCompletion K)ˣ,
        (hu : Valued.v (u : v.adicCompletion K) = 1) →
          ω ⟨(IdeleGroup.ofAdicCompletion (𝓞 K) K v u : IdeleClassGroup (𝓞 K) K),
            ofAdicCompletion_mem_normOne_of_valued_eq_one v hu⟩ = 1 :=
  Iff.rfl

/-- Vanishing on every local unit outside `S` is equivalent to vanishing on the entire compact
subgroup `Γ_S = awayIntegralUnitsIdele K S`. -/
theorem isUnramifiedAwayFrom_iff_trivial_on_awayIntegralUnits
    (S : Finset (HeightOneSpectrum (𝓞 K))) (ω : NormOneChar K) :
    ω.IsUnramifiedAwayFrom S ↔
      ∀ x : IdeleGroup (𝓞 K) K, (hx : x ∈ awayIntegralUnitsIdele K S) →
        ω ⟨(x : IdeleClassGroup (𝓞 K) K),
          IdeleClassGroup.mk_mem_normOne_iff.mpr
            (MonoidHom.mem_ker.mp (awayIntegralUnitsIdele_le_ker_ideleNorm K S hx))⟩ = 1 := by
  constructor
  · intro hω x hx
    let ι : awayIntegralUnitsIdele K S →ₜ* IdeleClassGroup.normOne K :=
      { toMonoidHom :=
          ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
            (awayIntegralUnitsIdele K S).subtype).codRestrict
            (IdeleClassGroup.normOne K) (fun y ↦ IdeleClassGroup.mk_mem_normOne_iff.mpr
              (MonoidHom.mem_ker.mp (awayIntegralUnitsIdele_le_ker_ideleNorm K S y.2)))
        continuous_toFun :=
          (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _ }
    exact awayIntegralUnitsIdele_eq_one_of_forall_ofAdicCompletion S (ω.comp ι)
      (fun v hv u hu ↦ hω v hv u hu) ⟨x, hx⟩
  · intro h v hv u hu
    exact h (IdeleGroup.ofAdicCompletion (𝓞 K) K v u)
      (ofAdicCompletion_mem_awayIntegralUnitsIdele hv hu)

/-- Every continuous character of `C_K¹` is unramified away from some finite set of places `S`. -/
theorem exists_finset_isUnramifiedAwayFrom (ω : NormOneChar K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ω.IsUnramifiedAwayFrom S := by
  let g : FiniteAdeleRing.integralUnits (𝓞 K) K →ₜ* ℂˣ :=
    circleToUnitsHom.comp (ω.comp (integralUnitsToNormOne K))
  obtain ⟨N, hN, hNker⟩ := g.exists_mem_nhds_one_forall_le_ker
  rw [nhds_induced, Filter.mem_comap] at hN
  obtain ⟨M, hM, hMN⟩ := hN
  have hM' : (IdeleGroup.toFiniteIdele (𝓞 K) K) ⁻¹' M ∈ 𝓝 (1 : IdeleGroup (𝓞 K) K) :=
    (continuous_toFiniteIdele K).continuousAt.preimage_mem_nhds (by simpa using hM)
  obtain ⟨𝔪, h𝔪⟩ := exists_ideleCongruenceSubgroup_ofFiniteIdele_mem_of_mem_nhds hM'
  refine ⟨𝔪.support, fun v hv u hu ↦ ?_⟩
  let a : FiniteAdeleRing.integralUnits (𝓞 K) K :=
    ⟨IdeleGroup.toFiniteIdele (𝓞 K) K (IdeleGroup.ofAdicCompletion (𝓞 K) K v u), by
      refine FiniteAdeleRing.mem_integralUnits_iff.mpr fun v' ↦ ?_
      rw [IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord]
      rcases eq_or_ne v' v with rfl | hne
      · simpa using hu
      · simp [v'.ideleFiniteCoord_ofAdicCompletion_of_ne hne u]⟩
  have hsub : (Subgroup.zpowers a : Set (FiniteAdeleRing.integralUnits (𝓞 K) K)) ⊆ N := by
    rintro _ ⟨k, rfl⟩
    refine hMN ?_
    have hpow :
        ((a ^ k : FiniteAdeleRing.integralUnits (𝓞 K) K) : (FiniteAdeleRing (𝓞 K) K)ˣ) =
          IdeleGroup.toFiniteIdele (𝓞 K) K (IdeleGroup.ofAdicCompletion (𝓞 K) K v (u ^ k)) := by
      simp [a, map_zpow]
    rw [Set.mem_preimage, hpow]
    have hv_exp : 𝔪.exponent v = 0 := by
      by_contra hne
      exact hv ((Modulus.mem_support_iff_exponent_ne_zero 𝔪 v).mpr hne)
    have hmem_cong : IdeleGroup.ofAdicCompletion (𝓞 K) K v (u ^ k) ∈
        ideleCongruenceSubgroup 𝔪 := by
      rw [ofAdicCompletion_mem_ideleCongruenceSubgroup_iff, hv_exp,
        HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff,
        Units.val_zpow_eq_zpow_val, map_zpow₀, hu, one_zpow]
    simpa [IdeleGroup.toFiniteIdele_ofFiniteIdele] using h𝔪 _ hmem_cong
  have hga : g a = 1 :=
    MonoidHom.mem_ker.mp (hNker (Subgroup.zpowers a) hsub (Subgroup.mem_zpowers a))
  have ha_eq : integralUnitsToNormOne K a =
      ⟨(IdeleGroup.ofAdicCompletion (𝓞 K) K v u : IdeleClassGroup (𝓞 K) K),
        ofAdicCompletion_mem_normOne_of_valued_eq_one v hu⟩ := by
    apply Subtype.ext
    change (IdeleGroup.ofFiniteIdele (𝓞 K) K a.1 : IdeleClassGroup (𝓞 K) K) = _
    rw [ofFiniteIdele_toFiniteIdele_ofAdicCompletion]
  have h1 : Circle.toUnits (ω (integralUnitsToNormOne K a)) = 1 := hga
  rw [ha_eq] at h1
  exact unitSphereToUnits_injective (by
    change Circle.toUnits _ = Circle.toUnits 1
    rw [map_one]
    exact h1)

/-- Descent of an unramified character `ω : C_K¹ →ₜ* Circle` to `J_{K,S}¹ = C_{K,S}¹ / Γ̄_S`. -/
def toSLocalNormOneChar (ω : NormOneChar K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hω : ω.IsUnramifiedAwayFrom S) : SLocalNormOneChar K S :=
  ContinuousMonoidHom.quotientLift
    (ω.comp (sIdeleClassNormOneToNormOne K S))
    (awayUnitsImageInSClassNormOne K S) (by
      intro c hc
      rw [MonoidHom.mem_ker]
      obtain ⟨x, hx', hxc⟩ := mem_awayUnitsImageInSClass_iff.mp
        (mem_awayUnitsImageInSClassNormOne_iff.mp hc)
      have htriv := (isUnramifiedAwayFrom_iff_trivial_on_awayIntegralUnits S ω).mp hω x.1 hx'
      have hEq : sIdeleClassNormOneToNormOne K S c =
          ⟨(x.1 : IdeleClassGroup (𝓞 K) K), IdeleClassGroup.mk_mem_normOne_iff.mpr
            (MonoidHom.mem_ker.mp (awayIntegralUnitsIdele_le_ker_ideleNorm K S hx'))⟩ := by
        apply Subtype.ext
        rw [coe_sIdeleClassNormOneToNormOne, ← hxc, sIdeleClassToIdeleClass_mk]
      change ω (sIdeleClassNormOneToNormOne K S c) = 1
      rw [hEq, htriv])

/-- `toSLocalNormOneChar` evaluates on the quotient class of `c` as
`ω (sIdeleClassNormOneToNormOne K S c)`. -/
@[simp]
theorem toSLocalNormOneChar_mk (ω : NormOneChar K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hω : ω.IsUnramifiedAwayFrom S) (c : sIdeleClassNormOne K S) :
    ω.toSLocalNormOneChar S hω (c : sLocalIdeleClassNormOne K S) =
      ω (sIdeleClassNormOneToNormOne K S c) :=
  ContinuousMonoidHom.quotientLift_mk _ _ _ c

/-- Uniqueness of the descended character on `J_{K,S}¹`. -/
theorem toSLocalNormOneChar_unique (ω : NormOneChar K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hω : ω.IsUnramifiedAwayFrom S) (η : SLocalNormOneChar K S)
    (hη : ∀ c : sIdeleClassNormOne K S,
      η (c : sLocalIdeleClassNormOne K S) = ω (sIdeleClassNormOneToNormOne K S c)) :
    η = ω.toSLocalNormOneChar S hω :=
  ContinuousMonoidHom.quotientLift_unique _ _ _ η hη

end NormOneChar

namespace SLocalNormOneChar

variable {K}

/-- When `S` generates `ClassGroup (𝓞 K)`, lift a character `η : J_{K,S}¹ →ₜ* Circle` to a
character of `C_K¹` via `C_K¹ ≃ₜ* C_{K,S}¹ → J_{K,S}¹`. -/
def toNormOneChar {S : Finset (HeightOneSpectrum (𝓞 K))} (η : SLocalNormOneChar K S)
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤) : NormOneChar K :=
  (η.comp (Subgroup.quotientMkContinuousMonoidHom (awayUnitsImageInSClassNormOne K S))).comp
    ⟨(sIdeleClassNormOneEquivNormOne K S hS).symm.toMulEquiv.toMonoidHom,
      (sIdeleClassNormOneEquivNormOne K S hS).symm.continuous⟩

/-- `toNormOneChar` agrees with `η` on elements embedded from `sIdeleClassNormOne K S`. -/
@[simp]
theorem toNormOneChar_apply_sIdeleClass {S : Finset (HeightOneSpectrum (𝓞 K))}
    (η : SLocalNormOneChar K S)
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤)
    (c : sIdeleClassNormOne K S) :
    η.toNormOneChar hS (sIdeleClassNormOneToNormOne K S c) =
      η (c : sLocalIdeleClassNormOne K S) := by
  have hinv : (sIdeleClassNormOneEquivNormOne K S hS).symm
      (sIdeleClassNormOneToNormOne K S c) = c := by
    rw [← sIdeleClassNormOneEquivNormOne_apply K S hS]
    exact (sIdeleClassNormOneEquivNormOne K S hS).symm_apply_apply c
  rw [toNormOneChar]
  change η ((Subgroup.quotientMkContinuousMonoidHom (awayUnitsImageInSClassNormOne K S))
    ((sIdeleClassNormOneEquivNormOne K S hS).symm (sIdeleClassNormOneToNormOne K S c))) = _
  rw [Subgroup.quotientMkContinuousMonoidHom_apply, hinv]

/-- Any character of `C_K¹` lifted from `J_{K,S}¹` is unramified away from `S`. -/
theorem isUnramifiedAwayFrom_toNormOneChar {S : Finset (HeightOneSpectrum (𝓞 K))}
    (η : SLocalNormOneChar K S)
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤) :
    (η.toNormOneChar hS).IsUnramifiedAwayFrom S := by
  intro v hv u hu
  let x : TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) :=
    ⟨IdeleGroup.ofAdicCompletion (𝓞 K) K v u,
      awayIntegralUnitsIdele_le_sIdeles K S
        (ofAdicCompletion_mem_awayIntegralUnitsIdele hv hu)⟩
  let c : sIdeleClassNormOne K S := ⟨(x : sIdeleClassGroup K S), by
    rw [mem_sIdeleClassNormOne_iff, sIdeleClassNorm_mk]
    exact MonoidHom.mem_ker.mp (awayIntegralUnitsIdele_le_ker_ideleNorm K S
      (ofAdicCompletion_mem_awayIntegralUnitsIdele hv hu))⟩
  have hc_eq : sIdeleClassNormOneToNormOne K S c =
      ⟨(IdeleGroup.ofAdicCompletion (𝓞 K) K v u : IdeleClassGroup (𝓞 K) K),
        ofAdicCompletion_mem_normOne_of_valued_eq_one v hu⟩ := by
    apply Subtype.ext
    rw [coe_sIdeleClassNormOneToNormOne]
    exact sIdeleClassToIdeleClass_mk K S x
  rw [← hc_eq, toNormOneChar_apply_sIdeleClass]
  have hc_mem : c ∈ awayUnitsImageInSClassNormOne K S :=
    mem_awayUnitsImageInSClassNormOne_iff.mpr
      (mem_awayUnitsImageInSClass_iff.mpr
        ⟨x, ofAdicCompletion_mem_awayIntegralUnitsIdele hv hu, rfl⟩)
  rw [(QuotientGroup.eq_one_iff c).mpr hc_mem, map_one]

end SLocalNormOneChar

/-- The subgroup of continuous characters of `C_K¹` that are unramified away from `S`. -/
def unramifiedNormOneChars (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (NormOneChar K) where
  carrier := {ω | ω.IsUnramifiedAwayFrom S}
  one_mem' _ _ _ _ := rfl
  mul_mem' {ω₁ ω₂} h₁ h₂ v hv u hu := by
    change ω₁ _ * ω₂ _ = 1
    rw [h₁ v hv u hu, h₂ v hv u hu, one_mul]
  inv_mem' {ω} h v hv u hu := by
    change (ω _)⁻¹ = 1
    rw [h v hv u hu, inv_one]

variable {K} in
/-- Membership in `unramifiedNormOneChars K S` is equivalent to `IsUnramifiedAwayFrom S`. -/
@[simp]
theorem mem_unramifiedNormOneChars_iff {S : Finset (HeightOneSpectrum (𝓞 K))}
    {ω : NormOneChar K} :
    ω ∈ unramifiedNormOneChars K S ↔ ω.IsUnramifiedAwayFrom S :=
  Iff.rfl

/-- **Unramified Character Correspondence for `C_K¹`**: when `S` generates `ClassGroup (𝓞 K)`,
continuous characters of `C_K¹` unramified away from `S` correspond isomorphically to continuous
characters of `J_{K,S}¹`. -/
def unramifiedNormOneCharEquiv (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤) :
    unramifiedNormOneChars K S ≃* SLocalNormOneChar K S where
  toFun ω := ω.1.toSLocalNormOneChar S (mem_unramifiedNormOneChars_iff.mp ω.2)
  invFun η := ⟨η.toNormOneChar hS,
    mem_unramifiedNormOneChars_iff.mpr (η.isUnramifiedAwayFrom_toNormOneChar hS)⟩
  left_inv ω := by
    apply Subtype.ext
    ext y
    obtain ⟨c, rfl⟩ := (sIdeleClassNormOneEquivNormOne K S hS).surjective y
    rw [sIdeleClassNormOneEquivNormOne_apply]
    exact congrArg Subtype.val <|
      (SLocalNormOneChar.toNormOneChar_apply_sIdeleClass _ hS c).trans
        (NormOneChar.toSLocalNormOneChar_mk ω.1 S (mem_unramifiedNormOneChars_iff.mp ω.2) c)
  right_inv η := by
    ext q
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg Subtype.val <|
      (NormOneChar.toSLocalNormOneChar_mk _ S _ c).trans
        (SLocalNormOneChar.toNormOneChar_apply_sIdeleClass η hS c)
  map_mul' ω₁ ω₂ := by
    ext q
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
    have hmul : ((ω₁ * ω₂ : unramifiedNormOneChars K S) : NormOneChar K).toSLocalNormOneChar S
        (mem_unramifiedNormOneChars_iff.mp (ω₁ * ω₂).2) (c : sLocalIdeleClassNormOne K S) =
        ω₁.1.toSLocalNormOneChar S (mem_unramifiedNormOneChars_iff.mp ω₁.2)
          (c : sLocalIdeleClassNormOne K S) *
          ω₂.1.toSLocalNormOneChar S (mem_unramifiedNormOneChars_iff.mp ω₂.2)
            (c : sLocalIdeleClassNormOne K S) := by
      rw [NormOneChar.toSLocalNormOneChar_mk, NormOneChar.toSLocalNormOneChar_mk,
        NormOneChar.toSLocalNormOneChar_mk]
      rfl
    exact congrArg Subtype.val hmul

/-- Evaluating `unramifiedNormOneCharEquiv K S hS ω` at `q : J_{K,S}¹` coincides with
`ω.1.toSLocalNormOneChar S (mem_unramifiedNormOneChars_iff.mp ω.2) q`. -/
@[simp]
theorem unramifiedNormOneCharEquiv_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤)
    (ω : unramifiedNormOneChars K S) (q : sLocalIdeleClassNormOne K S) :
    (unramifiedNormOneCharEquiv K S hS ω) q =
      ω.1.toSLocalNormOneChar S (mem_unramifiedNormOneChars_iff.mp ω.2) q := by
  rw [unramifiedNormOneCharEquiv]
  rfl

/-- Evaluating `unramifiedNormOneCharEquiv K S hS ω` on the quotient class of `c` yields
`ω.1 (sIdeleClassNormOneToNormOne K S c)`. -/
theorem unramifiedNormOneCharEquiv_apply_mk (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤)
    (ω : unramifiedNormOneChars K S) (c : sIdeleClassNormOne K S) :
    unramifiedNormOneCharEquiv K S hS ω (c : sLocalIdeleClassNormOne K S) =
      ω.1 (sIdeleClassNormOneToNormOne K S c) :=
  NormOneChar.toSLocalNormOneChar_mk ω.1 S (mem_unramifiedNormOneChars_iff.mp ω.2) c

/-- The inverse of `unramifiedNormOneCharEquiv` lifts `η` via `SLocalNormOneChar.toNormOneChar`. -/
@[simp]
theorem unramifiedNormOneCharEquiv_symm_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤)
    (η : SLocalNormOneChar K S) :
    ((unramifiedNormOneCharEquiv K S hS).symm η : NormOneChar K) = η.toNormOneChar hS := by
  rw [unramifiedNormOneCharEquiv]
  rfl

/-! ### 3. Unramified Unitary and `ℂˣ`-Valued Characters of `C_K` and `J_{K,S}` -/

variable {K} in
/-- A continuous homomorphism `χ : C_K →ₜ* H` is unramified away from `S` if it kills every
local unit `𝒪_vˣ` for `v ∉ S`. -/
def IsUnramifiedIdeleClassHom {H : Type*} [Group H]
    [TopologicalSpace H] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* H) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∀ u : (v.adicCompletion K)ˣ,
    Valued.v (u : v.adicCompletion K) = 1 →
      χ (IdeleGroup.ofAdicCompletion (𝓞 K) K v u : IdeleClassGroup (𝓞 K) K) = 1

variable {K} in
/-- Unfolding characterization of `IsUnramifiedIdeleClassHom`. -/
theorem isUnramifiedIdeleClassHom_iff {H : Type*} [Group H]
    [TopologicalSpace H] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* H) :
    IsUnramifiedIdeleClassHom S χ ↔
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∀ u : (v.adicCompletion K)ˣ,
        Valued.v (u : v.adicCompletion K) = 1 →
          χ (IdeleGroup.ofAdicCompletion (𝓞 K) K v u : IdeleClassGroup (𝓞 K) K) = 1 :=
  Iff.rfl

variable {K} in
/-- Vanishing on every local unit outside `S` is equivalent to vanishing on `Γ_S`. -/
theorem isUnramifiedIdeleClassHom_iff_trivial_on_awayIntegralUnits
    {H : Type*} [CommGroup H] [TopologicalSpace H] [T1Space H]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (χ : IdeleClassGroup (𝓞 K) K →ₜ* H) :
    IsUnramifiedIdeleClassHom S χ ↔
      ∀ x ∈ awayIntegralUnitsIdele K S, χ (x : IdeleClassGroup (𝓞 K) K) = 1 := by
  constructor
  · intro hχ x hx
    let ι : awayIntegralUnitsIdele K S →ₜ* IdeleClassGroup (𝓞 K) K :=
      (Subgroup.quotientMkContinuousMonoidHom (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
        (TauCeti.ContinuousMonoidHom.subgroupSubtype (awayIntegralUnitsIdele K S))
    have hι : ∀ y : awayIntegralUnitsIdele K S, ι y = (y.1 : IdeleClassGroup (𝓞 K) K) :=
      fun y ↦ by
        change (Subgroup.quotientMkContinuousMonoidHom (IdeleGroup.principalSubgroup (𝓞 K) K))
          (TauCeti.ContinuousMonoidHom.subgroupSubtype (awayIntegralUnitsIdele K S) y) = _
        rw [TauCeti.ContinuousMonoidHom.subgroupSubtype_apply,
          Subgroup.quotientMkContinuousMonoidHom_apply]
    have h := awayIntegralUnitsIdele_eq_one_of_forall_ofAdicCompletion S (χ.comp ι)
      (fun v hv u hu ↦ by
        change χ (ι ⟨IdeleGroup.ofAdicCompletion (𝓞 K) K v u, _⟩) = 1
        rw [hι]
        exact hχ v hv u hu) ⟨x, hx⟩
    change χ (ι ⟨x, hx⟩) = 1 at h
    rwa [hι] at h
  · intro h v hv u hu
    exact h _ (ofAdicCompletion_mem_awayIntegralUnitsIdele hv hu)

variable {K} in
/-- Every unitary idele-class character `C_K →ₜ* Circle` is unramified away from some finite `S`. -/
theorem UnitaryIdeleClassChar.exists_finset_isUnramifiedAwayFrom
    (χ : UnitaryIdeleClassChar K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), IsUnramifiedIdeleClassHom S χ := by
  let ω : NormOneChar K :=
    χ.comp (TauCeti.ContinuousMonoidHom.subgroupSubtype (IdeleClassGroup.normOne K))
  obtain ⟨S, hS⟩ := ω.exists_finset_isUnramifiedAwayFrom
  exact ⟨S, fun v hv u hu ↦ hS v hv u hu⟩

variable {K} in
/-- Every Hecke character `C_K →ₜ* ℂˣ` is unramified away from some finite `S`. -/
theorem exists_finset_isUnramifiedAwayFrom_heckeChar
    (χ : HeckeCharacter K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), IsUnramifiedIdeleClassHom S χ := by
  obtain ⟨𝔪, h𝔪⟩ := χ.exists_modulus_finiteComponent_eq_one
  refine ⟨𝔪.support, fun v hv u hu ↦ ?_⟩
  have hv_exp : 𝔪.exponent v = 0 := by
    by_contra hne
    exact hv ((Modulus.mem_support_iff_exponent_ne_zero 𝔪 v).mpr hne)
  have hu_mem : u ∈ TauCeti.unitFiltration (v.adicCompletion K) (𝔪.exponent v) := by
    rw [hv_exp, HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff]
    exact hu
  have hcomp := h𝔪 v u hu_mem
  rwa [HeckeCharacter.finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply] at hcomp

/-- Subgroup of continuous homomorphisms `C_K →ₜ* H` (into a commutative topological group)
that are unramified away from `S`. -/
def unramifiedIdeleClassHoms (H : Type*) [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (IdeleClassGroup (𝓞 K) K →ₜ* H) where
  carrier := {χ | IsUnramifiedIdeleClassHom S χ}
  one_mem' _ _ _ _ := rfl
  mul_mem' {χ₁ χ₂} h₁ h₂ v hv u hu := by
    change χ₁ _ * χ₂ _ = 1
    rw [h₁ v hv u hu, h₂ v hv u hu, one_mul]
  inv_mem' {χ} h v hv u hu := by
    change (χ _)⁻¹ = 1
    rw [h v hv u hu, inv_one]

variable {K} in
/-- Membership in `unramifiedIdeleClassHoms K H S` is equivalent to
`IsUnramifiedIdeleClassHom S`. -/
@[simp]
theorem mem_unramifiedIdeleClassHoms_iff {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* H} :
    χ ∈ unramifiedIdeleClassHoms K H S ↔ IsUnramifiedIdeleClassHom S χ :=
  Iff.rfl

variable {K} in
/-- Descent of an unramified homomorphism `C_K →ₜ* H` to `J_{K,S} →ₜ* H`. -/
def toSLocalIdeleClassHom {H : Type*} [CommGroup H]
    [TopologicalSpace H] [T1Space H] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* H) (hχ : IsUnramifiedIdeleClassHom S χ) :
    sLocalIdeleClassGroup K S →ₜ* H :=
  ContinuousMonoidHom.quotientLift
    (χ.comp (sIdeleClassToIdeleClass K S))
    (awayUnitsImageInSClass K S) (by
      intro c hc
      rw [MonoidHom.mem_ker]
      obtain ⟨x, hx, rfl⟩ := mem_awayUnitsImageInSClass_iff.mp hc
      change χ (sIdeleClassToIdeleClass K S (x : sIdeleClassGroup K S)) = 1
      rw [sIdeleClassToIdeleClass_mk]
      exact (isUnramifiedIdeleClassHom_iff_trivial_on_awayIntegralUnits S χ).mp hχ x.1 hx)

variable {K} in
/-- `toSLocalIdeleClassHom` evaluates on the quotient class of `c` as
`χ (sIdeleClassToIdeleClass K S c)`. -/
@[simp]
theorem toSLocalIdeleClassHom_mk {H : Type*} [CommGroup H]
    [TopologicalSpace H] [T1Space H] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* H) (hχ : IsUnramifiedIdeleClassHom S χ)
    (c : sIdeleClassGroup K S) :
    toSLocalIdeleClassHom S χ hχ (c : sLocalIdeleClassGroup K S) =
      χ (sIdeleClassToIdeleClass K S c) :=
  ContinuousMonoidHom.quotientLift_mk _ _ _ c

/-- **Unramified Character Correspondence for `C_K →ₜ* H`**: when `S` generates
`ClassGroup (𝓞 K)`, continuous homomorphisms `C_K →ₜ* H` unramified away from `S` correspond
isomorphically to continuous homomorphisms `J_{K,S} →ₜ* H`. -/
def unramifiedIdeleClassHomEquiv (H : Type*) [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T1Space H] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤) :
    unramifiedIdeleClassHoms K H S ≃* (sLocalIdeleClassGroup K S →ₜ* H) where
  toFun χ := toSLocalIdeleClassHom S χ.1 (mem_unramifiedIdeleClassHoms_iff.mp χ.2)
  invFun η :=
    ⟨(η.comp (Subgroup.quotientMkContinuousMonoidHom (awayUnitsImageInSClass K S))).comp
        ⟨(sIdeleClassEquivIdeleClass K S hS).symm.toMulEquiv.toMonoidHom,
          (sIdeleClassEquivIdeleClass K S hS).symm.continuous⟩,
      mem_unramifiedIdeleClassHoms_iff.mpr (by
        intro v hv u hu
        let x : TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) :=
          ⟨IdeleGroup.ofAdicCompletion (𝓞 K) K v u,
            awayIntegralUnitsIdele_le_sIdeles K S
              (ofAdicCompletion_mem_awayIntegralUnitsIdele hv hu)⟩
        have hx_eq : sIdeleClassEquivIdeleClass K S hS (x : sIdeleClassGroup K S) =
            (IdeleGroup.ofAdicCompletion (𝓞 K) K v u : IdeleClassGroup (𝓞 K) K) := by
          rw [sIdeleClassEquivIdeleClass_apply, sIdeleClassToIdeleClass_mk]
        change η ((Subgroup.quotientMkContinuousMonoidHom (awayUnitsImageInSClass K S))
          ((sIdeleClassEquivIdeleClass K S hS).symm
            (IdeleGroup.ofAdicCompletion (𝓞 K) K v u : IdeleClassGroup (𝓞 K) K))) = 1
        rw [Subgroup.quotientMkContinuousMonoidHom_apply, ← hx_eq,
          (sIdeleClassEquivIdeleClass K S hS).symm_apply_apply]
        have hx_mem : (x : sIdeleClassGroup K S) ∈ awayUnitsImageInSClass K S :=
          mem_awayUnitsImageInSClass_iff.mpr
            ⟨x, ofAdicCompletion_mem_awayIntegralUnitsIdele hv hu, rfl⟩
        rw [(QuotientGroup.eq_one_iff (x : sIdeleClassGroup K S)).mpr hx_mem, map_one])⟩
  left_inv χ := by
    apply Subtype.ext
    ext y
    obtain ⟨c, rfl⟩ := (sIdeleClassEquivIdeleClass K S hS).surjective y
    change toSLocalIdeleClassHom S χ.1 (mem_unramifiedIdeleClassHoms_iff.mp χ.2)
      ((Subgroup.quotientMkContinuousMonoidHom (awayUnitsImageInSClass K S))
        ((sIdeleClassEquivIdeleClass K S hS).symm (sIdeleClassEquivIdeleClass K S hS c))) = _
    rw [Subgroup.quotientMkContinuousMonoidHom_apply,
      (sIdeleClassEquivIdeleClass K S hS).symm_apply_apply,
      toSLocalIdeleClassHom_mk, sIdeleClassEquivIdeleClass_apply]
  right_inv η := by
    ext q
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
    refine (toSLocalIdeleClassHom_mk S _ _ c).trans ?_
    change η ((Subgroup.quotientMkContinuousMonoidHom (awayUnitsImageInSClass K S))
      ((sIdeleClassEquivIdeleClass K S hS).symm (sIdeleClassToIdeleClass K S c))) = _
    rw [Subgroup.quotientMkContinuousMonoidHom_apply,
      sIdeleClassEquivIdeleClass_symm_apply]
  map_mul' χ₁ χ₂ := by
    ext q
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
    change toSLocalIdeleClassHom S ((χ₁ * χ₂ : unramifiedIdeleClassHoms K H S) :
        IdeleClassGroup (𝓞 K) K →ₜ* H) (mem_unramifiedIdeleClassHoms_iff.mp (χ₁ * χ₂).2)
        (c : sLocalIdeleClassGroup K S) =
      toSLocalIdeleClassHom S χ₁.1 (mem_unramifiedIdeleClassHoms_iff.mp χ₁.2)
        (c : sLocalIdeleClassGroup K S) *
        toSLocalIdeleClassHom S χ₂.1 (mem_unramifiedIdeleClassHoms_iff.mp χ₂.2)
          (c : sLocalIdeleClassGroup K S)
    rw [toSLocalIdeleClassHom_mk, toSLocalIdeleClassHom_mk, toSLocalIdeleClassHom_mk]
    rfl

/-- `unramifiedIdeleClassHomEquiv` sends `χ` to its descended `S`-local homomorphism
`toSLocalIdeleClassHom S χ.1 (mem_unramifiedIdeleClassHoms_iff.mp χ.2)`. -/
@[simp]
theorem unramifiedIdeleClassHomEquiv_apply (H : Type*) [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T1Space H] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤)
    (χ : unramifiedIdeleClassHoms K H S) :
    unramifiedIdeleClassHomEquiv K H S hS χ =
      toSLocalIdeleClassHom S χ.1 (mem_unramifiedIdeleClassHoms_iff.mp χ.2) := by
  rw [unramifiedIdeleClassHomEquiv]
  rfl

/-- Evaluating the inverse of `unramifiedIdeleClassHomEquiv` at an idele class `y` pulls `η`
back along `(sIdeleClassEquivIdeleClass K S hS).symm` and the quotient map to `J_{K,S}`. -/
@[simp]
theorem unramifiedIdeleClassHomEquiv_symm_apply (H : Type*) [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T1Space H] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤)
    (η : sLocalIdeleClassGroup K S →ₜ* H) (y : IdeleClassGroup (𝓞 K) K) :
    ((unramifiedIdeleClassHomEquiv K H S hS).symm η : IdeleClassGroup (𝓞 K) K →ₜ* H) y =
      η (((sIdeleClassEquivIdeleClass K S hS).symm y : sIdeleClassGroup K S) :
        sLocalIdeleClassGroup K S) := by
  rw [unramifiedIdeleClassHomEquiv]
  change η ((Subgroup.quotientMkContinuousMonoidHom (awayUnitsImageInSClass K S))
    ((sIdeleClassEquivIdeleClass K S hS).symm y)) = _
  rw [Subgroup.quotientMkContinuousMonoidHom_apply]

/-- Unramified unitary idele-class characters `C_K →ₜ* Circle` correspond to
`J_{K,S} →ₜ* Circle`. -/
def unramifiedUnitaryCharEquiv (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤) :
    unramifiedIdeleClassHoms K Circle S ≃* SLocalUnitaryChar K S :=
  unramifiedIdeleClassHomEquiv K Circle S hS

/-- `unramifiedUnitaryCharEquiv` sends `χ` to `toSLocalIdeleClassHom S χ.1 _`. -/
@[simp]
theorem unramifiedUnitaryCharEquiv_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤)
    (χ : unramifiedIdeleClassHoms K Circle S) :
    unramifiedUnitaryCharEquiv K S hS χ =
      toSLocalIdeleClassHom S χ.1 (mem_unramifiedIdeleClassHoms_iff.mp χ.2) := by
  rw [unramifiedUnitaryCharEquiv]
  exact unramifiedIdeleClassHomEquiv_apply K Circle S hS χ

/-- Evaluating `(unramifiedUnitaryCharEquiv K S hS).symm η` at `y` pulls `η` back via
`(sIdeleClassEquivIdeleClass K S hS).symm`. -/
@[simp]
theorem unramifiedUnitaryCharEquiv_symm_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤)
    (η : SLocalUnitaryChar K S) (y : IdeleClassGroup (𝓞 K) K) :
    ((unramifiedUnitaryCharEquiv K S hS).symm η : UnitaryIdeleClassChar K) y =
      η (((sIdeleClassEquivIdeleClass K S hS).symm y : sIdeleClassGroup K S) :
        sLocalIdeleClassGroup K S) := by
  rw [unramifiedUnitaryCharEquiv]
  exact unramifiedIdeleClassHomEquiv_symm_apply K Circle S hS η y

/-- Unramified Hecke characters `C_K →ₜ* ℂˣ` correspond to `J_{K,S} →ₜ* ℂˣ`. -/
def unramifiedHeckeCharEquiv (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤) :
    unramifiedIdeleClassHoms K ℂˣ S ≃* SLocalHeckeChar K S :=
  unramifiedIdeleClassHomEquiv K ℂˣ S hS

/-- `unramifiedHeckeCharEquiv` sends `χ` to `toSLocalIdeleClassHom S χ.1 _`. -/
@[simp]
theorem unramifiedHeckeCharEquiv_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤)
    (χ : unramifiedIdeleClassHoms K ℂˣ S) :
    unramifiedHeckeCharEquiv K S hS χ =
      toSLocalIdeleClassHom S χ.1 (mem_unramifiedIdeleClassHoms_iff.mp χ.2) := by
  rw [unramifiedHeckeCharEquiv]
  exact unramifiedIdeleClassHomEquiv_apply K ℂˣ S hS χ

/-- Evaluating `(unramifiedHeckeCharEquiv K S hS).symm η` at `y` pulls `η` back via
`(sIdeleClassEquivIdeleClass K S hS).symm`. -/
@[simp]
theorem unramifiedHeckeCharEquiv_symm_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤)
    (η : SLocalHeckeChar K S) (y : IdeleClassGroup (𝓞 K) K) :
    ((unramifiedHeckeCharEquiv K S hS).symm η : HeckeCharacter K) y =
      η (((sIdeleClassEquivIdeleClass K S hS).symm y : sIdeleClassGroup K S) :
        sLocalIdeleClassGroup K S) := by
  rw [unramifiedHeckeCharEquiv]
  exact unramifiedIdeleClassHomEquiv_symm_apply K ℂˣ S hS η y

end NumberField.AdelicTheta.Global
