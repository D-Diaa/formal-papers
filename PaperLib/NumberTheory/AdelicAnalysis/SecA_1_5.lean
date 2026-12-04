module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_1_5.SAdele
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_1_5.SIdele
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_1_5.SPicard
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One

import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup

/-!
# `S`-Adeles, `S`-Ideles, and Their Class Groups

This module re-exports and connects the complete `S`-adelic, `S`-idelic, and `S`-Picard theory for
a number field `K` and a finite set `S` of finite places (with all Archimedean places implicitly
included in `InfiniteAdeleRing K`):

1. **`S`-adeles and the `S`-adele class group**
   (`PaperLib.NumberTheory.AdelicAnalysis.SecA_1_5.SAdele`):
   * `NumberField.SAdeleRing K S := InfiniteAdeleRing K × ((v : S) → v.1.adicCompletion K)` with
     product topology, local compactness, and the diagonal embedding
     `NumberField.SAdeleRing.sIntegerEmbedding K S : 𝒪_{K,S} →+ SAdeleRing K S`.
   * Strict topological exactness of `0 → 𝒪_{K,S} → A_{K,S} → A_{K,S} / 𝒪_{K,S} → 0`: discreteness
     and closedness of the image, compact Hausdorffness of `SAdeleClassGroup K S`.
   * Proper open quotient map `(A_{K,S} × ∏_{v ∉ S} 𝒪_v) / 𝒪_{K,S} → SAdeleClassGroup K S`,
     topological isomorphism `(A_{K,S} × ∏_{v ∉ S} 𝒪_v) / 𝒪_{K,S} ≃ₜ+ 𝔸[K] / K`, divisibility of
     `SAdeleClassGroup K S`, and the torsion counterexample for `K = ℚ, S = ∅` showing that
     `SAdeleClassGroup ℚ ∅` admits no `ℚ`-vector space structure.

2. **`S`-ideles, `S`-idelic norm, and the `S`-idele class group**
   (`PaperLib.NumberTheory.AdelicAnalysis.SecA_1_5.SIdele`):
   * `NumberField.SIdeleGroup K S := (SAdeleRing K S)ˣ` with the units topology agreeing with the
     subspace topology in `SAdeleRing K S` and the product topology of local unit groups.
   * The continuous open surjective `S`-idelic norm `NumberField.sIdeleNorm K S : GL₁(A_{K,S}) →*
     ℝ≥0ˣ`, its kernel `NumberField.SIdeleGroup.normOne K S`, and its continuous section.
   * The `S`-idele class group `NumberField.SIdeleClassGroup K S := I_{K,S} / 𝒪_{K,S}ˣ`, its open
     and closed embedding `NumberField.sIdeleClassToIdeleClass K S : C_{K,S} →ₜ* C_K`, the
     descended norm `NumberField.sIdeleClassNorm K S`, the splitting `C_{K,S} ≃ₜ* C_{K,S}¹ × ℝ≥0ˣ`,
     the quotient identification `(GL₁(A_{K,S})¹ × ∏_{v ∉ S} 𝒪_vˣ) / 𝒪_{K,S}ˣ ≃ₜ* C_{K,S}¹`, and
     compact Hausdorffness of `NumberField.SIdeleClassGroup.normOne K S`.

3. **`S`-units, `S`-Picard groups, exact sequences, and uniformization**
   (`PaperLib.NumberTheory.AdelicAnalysis.SecA_1_5.SPicard`):
   * Finite generation and rank `r₁ + r₂ + |S| - 1` of the `S`-units `𝒪_{K,S}ˣ`, and finiteness
     of `ClassGroup (𝒪_{K,S})`.
   * Classical finite-idele and off-`S` restricted-product descriptions of `ClassGroup (𝒪_{K,S})`.
   * Short exact sequence `1 → (∏_{v ∈ S' \ S} K_vˣ / 𝒪_vˣ) / 𝒪_{K,S'}ˣ → ClassGroup (𝒪_{K,S}) →
     ClassGroup (𝒪_{K,S'}) → 1` for `S ⊆ S'`.
   * Uniformization (`exists_superset_subsingleton_sClassGroup`), enlargement compatibility of the
     identification `(∏_{v ∈ S} K_vˣ / 𝒪_vˣ) / 𝒪_{K,S}ˣ ≃* ClassGroup (𝒪_K)`, and compatibility
     with `GL₁(𝔸_K)¹ / (Kˣ · (GL₁(𝔸_{K,S∞})¹ × 𝒪̂_Kˣ)) ≃* ClassGroup (𝒪_K)`.

4. **Cross-module bridges** (proved in this module):
   * `NumberField.ideleClassQuotientSIdeleClassEquivSClassGroup`: exact cokernel identification
     `C_K / C_{K,S} ≃* ClassGroup (𝒪_{K,S})`, via
     `NumberField.AdelicAnalysis.ideleClassToSClassGroup`.
   * `NumberField.sIdeleClassEquivIdeleClass` and
     `NumberField.SIdeleClassGroup.normOneEquivIdeleClassNormOne`: when `ClassGroup (𝒪_{K,S})` is
     trivial, `C_{K,S} ≃ₜ* C_K` and `C_{K,S}¹ ≃ₜ* C_K¹`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology
open scoped NNReal

namespace NumberField

/-! ### Exact sequence relating `C_{K,S}`, `C_K`, and `ClassGroup (𝒪_{K,S})` -/

section CokernelBridge

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

namespace AdelicAnalysis

/-- The canonical surjective homomorphism from the full idele class group `C_K` onto the `S`-class
group `ClassGroup (𝒪_{K,S})`, obtained by passing from an idele to its finite part and taking the
`S`-ideal class. -/
def ideleClassToSClassGroup :
    IdeleClassGroup (𝓞 K) K →* ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) :=
  QuotientGroup.lift (IdeleGroup.principalSubgroup (𝓞 K) K)
    ((toSClassGroup K S).comp (IdeleGroup.toFiniteIdele (𝓞 K) K))
    (by
      rintro _ ⟨a, rfl⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, IdeleGroup.toFiniteIdele_unitEmbedding,
        ← MonoidHom.mem_ker, ker_toSClassGroup]
      exact Subgroup.mem_sup_right ⟨a, rfl⟩)

@[simp]
theorem ideleClassToSClassGroup_mk (x : IdeleGroup (𝓞 K) K) :
    ideleClassToSClassGroup K S (x : IdeleClassGroup (𝓞 K) K) =
      toSClassGroup K S (IdeleGroup.toFiniteIdele (𝓞 K) K x) :=
  QuotientGroup.lift_mk _ _ x

/-- The homomorphism `C_K →* ClassGroup (𝒪_{K,S})` is surjective. -/
theorem ideleClassToSClassGroup_surjective :
    Function.Surjective (ideleClassToSClassGroup K S) := by
  intro c
  obtain ⟨xf, rfl⟩ := toSClassGroup_surjective K S c
  refine ⟨(IdeleGroup.ofFiniteIdele (𝓞 K) K xf : IdeleClassGroup (𝓞 K) K), ?_⟩
  rw [ideleClassToSClassGroup_mk, IdeleGroup.toFiniteIdele_ofFiniteIdele]

end AdelicAnalysis

/-- Exactness of `1 → C_{K,S} → C_K → ClassGroup (𝒪_{K,S}) → 1`: the image of `C_{K,S}` in `C_K`
equals the kernel of `AdelicAnalysis.ideleClassToSClassGroup K S`. -/
theorem range_sIdeleClassToIdeleClass_eq_ker :
    (sIdeleClassToIdeleClass K S : SIdeleClassGroup K S →* IdeleClassGroup (𝓞 K) K).range =
      (AdelicAnalysis.ideleClassToSClassGroup K S).ker := by
  ext c
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  rw [MonoidHom.mem_ker, AdelicAnalysis.ideleClassToSClassGroup_mk, ← MonoidHom.mem_ker,
    ker_toSClassGroup]
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective d
    change sIdeleClassToIdeleClass K S (y : SIdeleClassGroup K S) =
      (x : IdeleClassGroup (𝓞 K) K) at hd
    rw [sIdeleClassToIdeleClass_mk, QuotientGroup.eq] at hd
    obtain ⟨a, ha⟩ := hd
    have hmul : IdeleGroup.toFiniteIdele (𝓞 K) K y.1 *
        IdeleGroup.toFiniteIdele (𝓞 K) K (IdeleGroup.unitEmbedding (𝓞 K) K a) =
        IdeleGroup.toFiniteIdele (𝓞 K) K x := by
      rw [← map_mul, ha, mul_inv_cancel_left]
    rw [← hmul, IdeleGroup.toFiniteIdele_unitEmbedding]
    refine Subgroup.mul_mem_sup ?_ ⟨a, rfl⟩
    rw [FiniteAdeleRing.mem_sIntegralUnits_iff]
    intro v hv
    have hy_v := mem_sIntegralIdeles_iff.mp y.2 v (Finset.mem_coe.not.mp hv)
    simpa only [← IdeleGroup.coe_toFiniteIdele] using hy_v
  · intro hx
    obtain ⟨u, hu, _, ⟨a, rfl⟩, hux⟩ := Subgroup.mem_sup.mp hx
    let y : IdeleGroup (𝓞 K) K := x * (IdeleGroup.unitEmbedding (𝓞 K) K a)⁻¹
    have hy : y ∈ sIntegralIdeles K S := by
      rw [mem_sIntegralIdeles_iff]
      intro v hv
      have hfin : IdeleGroup.toFiniteIdele (𝓞 K) K y = u := by
        rw [map_mul, map_inv, IdeleGroup.toFiniteIdele_unitEmbedding, ← hux, mul_inv_cancel_right]
      have hu_v := FiniteAdeleRing.mem_sIntegralUnits_iff.mp hu v (Finset.mem_coe.not.mp hv)
      simpa only [← IdeleGroup.coe_toFiniteIdele, hfin] using hu_v
    refine ⟨((⟨y, hy⟩ : sIntegralIdeles K S) : SIdeleClassGroup K S), ?_⟩
    change sIdeleClassToIdeleClass K S ((⟨y, hy⟩ : sIntegralIdeles K S) : SIdeleClassGroup K S) =
      (x : IdeleClassGroup (𝓞 K) K)
    rw [sIdeleClassToIdeleClass_mk]
    exact QuotientGroup.mk_mul_of_mem x (inv_mem ⟨a, rfl⟩)

/-- **Cokernel of `C_{K,S} ↪ C_K`**: the quotient `C_K / C_{K,S}` is canonically isomorphic to
`ClassGroup (𝒪_{K,S})`. -/
def ideleClassQuotientSIdeleClassEquivSClassGroup :
    IdeleClassGroup (𝓞 K) K ⧸
        (sIdeleClassToIdeleClass K S : SIdeleClassGroup K S →* IdeleClassGroup (𝓞 K) K).range ≃*
      ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) :=
  (QuotientGroup.quotientMulEquivOfEq (range_sIdeleClassToIdeleClass_eq_ker K S)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (AdelicAnalysis.ideleClassToSClassGroup K S)
      (AdelicAnalysis.ideleClassToSClassGroup_surjective K S))

@[simp]
theorem ideleClassQuotientSIdeleClassEquivSClassGroup_mk (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassQuotientSIdeleClassEquivSClassGroup K S (QuotientGroup.mk c) =
      AdelicAnalysis.ideleClassToSClassGroup K S c := by
  simp only [ideleClassQuotientSIdeleClassEquivSClassGroup, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk, QuotientGroup.quotientKerEquivOfSurjective,
    QuotientGroup.quotientKerEquivOfRightInverse_apply, QuotientGroup.kerLift_mk]

/-- When `ClassGroup (𝒪_{K,S})` is trivial, the canonical open-and-closed embedding
`C_{K,S} →ₜ* C_K` is surjective. -/
theorem sIdeleClassToIdeleClass_surjective
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))) :
    Function.Surjective (sIdeleClassToIdeleClass K S) := by
  intro c
  have hc : c ∈ (AdelicAnalysis.ideleClassToSClassGroup K S).ker := by
    rw [MonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  rw [← range_sIdeleClassToIdeleClass_eq_ker K S] at hc
  exact hc

/-- When `ClassGroup (𝒪_{K,S})` is trivial, `C_{K,S}` is topologically isomorphic to the full
idele class group `C_K`. -/
def sIdeleClassEquivIdeleClass
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))) :
    SIdeleClassGroup K S ≃ₜ* IdeleClassGroup (𝓞 K) K :=
  let e : SIdeleClassGroup K S ≃* IdeleClassGroup (𝓞 K) K :=
    MulEquiv.ofBijective (sIdeleClassToIdeleClass K S).toMonoidHom
      ⟨sIdeleClassToIdeleClass_injective K S, sIdeleClassToIdeleClass_surjective K S hS⟩
  { e with
    continuous_toFun := (sIdeleClassToIdeleClass K S).continuous
    continuous_invFun := by
      rw [continuous_def]
      intro U hU
      have hpre : e.invFun ⁻¹' U = (sIdeleClassToIdeleClass K S) '' U := by
        ext c
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · intro hc
          refine ⟨e.symm c, hc, ?_⟩
          exact e.apply_symm_apply c
        · rintro ⟨x, hx, rfl⟩
          change e.symm (e x) ∈ U
          rwa [e.symm_apply_apply]
      rw [hpre]
      exact (isOpenEmbedding_sIdeleClassToIdeleClass K S).isOpenMap U hU }

@[simp]
theorem sIdeleClassEquivIdeleClass_apply
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)))
    (c : SIdeleClassGroup K S) :
    sIdeleClassEquivIdeleClass K S hS c = sIdeleClassToIdeleClass K S c :=
  MulEquiv.ofBijective_apply _ _ c

namespace SIdeleClassGroup

/-- When `ClassGroup (𝒪_{K,S})` is trivial, `C_{K,S}¹` is topologically isomorphic to the full
norm-one idele class group `C_K¹`. -/
def normOneEquivIdeleClassNormOne
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))) :
    SIdeleClassGroup.normOne K S ≃ₜ* TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K where
  toFun c :=
    ⟨sIdeleClassEquivIdeleClass K S hS c.1, by
      rw [TauCeti.GlobalNumberFields.IdeleClassGroup.mem_normOne_iff,
        sIdeleClassEquivIdeleClass_apply, ← sIdeleClassNorm_eq_ideleClassNorm_comp]
      exact SIdeleClassGroup.mem_normOne_iff.mp c.2⟩
  invFun d :=
    ⟨(sIdeleClassEquivIdeleClass K S hS).symm d.1, by
      rw [SIdeleClassGroup.mem_normOne_iff, sIdeleClassNorm_eq_ideleClassNorm_comp,
        ← sIdeleClassEquivIdeleClass_apply K S hS, ContinuousMulEquiv.apply_symm_apply]
      exact TauCeti.GlobalNumberFields.IdeleClassGroup.mem_normOne_iff.mp d.2⟩
  left_inv c := Subtype.ext ((sIdeleClassEquivIdeleClass K S hS).symm_apply_apply c.1)
  right_inv d := Subtype.ext ((sIdeleClassEquivIdeleClass K S hS).apply_symm_apply d.1)
  map_mul' c₁ c₂ := Subtype.ext (map_mul (sIdeleClassEquivIdeleClass K S hS) c₁.1 c₂.1)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (sIdeleClassEquivIdeleClass K S hS).continuous.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (sIdeleClassEquivIdeleClass K S hS).symm.continuous.comp continuous_subtype_val

@[simp]
theorem coe_normOneEquivIdeleClassNormOne_apply
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)))
    (c : SIdeleClassGroup.normOne K S) :
    (normOneEquivIdeleClassNormOne K S hS c : IdeleClassGroup (𝓞 K) K) =
      sIdeleClassToIdeleClass K S c.1 :=
  sIdeleClassEquivIdeleClass_apply K S hS c.1

end SIdeleClassGroup

end CokernelBridge

/-! ### Triviality of the `S`-class group and specialization to `ℚ` -/

section RationalSpecialization

/-- If `ClassGroup (𝓞 K)` is trivial, then `ClassGroup (𝒪_{K,S})` is also trivial for every
finite set `S` of finite places. -/
theorem subsingleton_sClassGroup_of_subsingleton_classGroup
    (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hK : Subsingleton (ClassGroup (𝓞 K))) :
    Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a₀, rfl⟩ :=
    IsDedekindDomain.integer_extendedHom_surjective K
      (S : Set (HeightOneSpectrum (𝓞 K))) a
  obtain ⟨b₀, rfl⟩ :=
    IsDedekindDomain.integer_extendedHom_surjective K
      (S : Set (HeightOneSpectrum (𝓞 K))) b
  rw [@Subsingleton.elim _ hK a₀ b₀]

/-- For `K = ℚ` and any finite set `S` of finite places, `ClassGroup (𝒪_{ℚ,S})` is trivial. -/
theorem subsingleton_sClassGroup_rat (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)) := by
  have hpid : IsPrincipalIdealRing (𝓞 ℚ) :=
    IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm
      Rat.ringOfIntegersEquiv.symm.surjective
  exact subsingleton_sClassGroup_of_subsingleton_classGroup ℚ S
    ((TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup).mp hpid)

/-- Topological isomorphism `C_{ℚ,S} ≃ₜ* C_ℚ` for every finite set `S` of finite places of `ℚ`. -/
def sIdeleClassEquivIdeleClassRat (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    SIdeleClassGroup ℚ S ≃ₜ* IdeleClassGroup (𝓞 ℚ) ℚ :=
  sIdeleClassEquivIdeleClass ℚ S (subsingleton_sClassGroup_rat S)

/-- Isomorphism `(∏_{v ∈ S} ℚ_vˣ / 𝒪_vˣ) / 𝒪_{ℚ,S}ˣ ≃* ClassGroup (𝒪_ℚ)` for every finite set `S`
of finite places of `ℚ`. -/
def sValueQuotientEquivClassGroupRat (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    SValueQuotient ℚ S ≃* ClassGroup (𝓞 ℚ) :=
  sValueQuotientEquivClassGroup ℚ (subsingleton_sClassGroup_rat S)

end RationalSpecialization

end NumberField
