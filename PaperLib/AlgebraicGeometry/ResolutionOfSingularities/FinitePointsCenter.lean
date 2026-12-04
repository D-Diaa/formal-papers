/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.EquimultipleLocus

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Finite Closed-Points Blowup Centers and Stalk Equidimensionality

This module provides the global finite-closed-points center infrastructure and stalk
equidimensionality permanence under regular-center blowups:

1. **Finite closed-points vanishing ideal**:
   - `isFinite_of_isClosed_forall_isClosed_singleton`,
   - `stalkIdeal_vanishingIdeal_finiteClosedPoints_of_mem`,
   - `stalkIdeal_vanishingIdeal_finiteClosedPoints_of_notMem`,
   - `isRegular_subscheme_vanishingIdeal_finiteClosedPoints`,
   - `coheight_genericPoint_le_one`,
   - `comap_ne_bot_of_forall_coheight_ge_two`,
   - `comap_ne_bot_vanishingIdeal_of_subset_equimultipleLocus`,
   - `permissible_vanishingIdeal_finiteClosedPoints`.
2. **Stalk equidimensionality**:
   - `EquidimThree`, `EquidimThree.ofSpecLocal`, `EquidimThree.blowup`,
   - `EquidimThree.of_embeddedBlowupTower`,
   - `comap_ne_bot_vanishingIdeal_finiteClosedPoints`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing TauCeti
open TauCeti.AlgebraicGeometry reesAlgebra

namespace AlgebraicGeometry

/-! ### Section 1: Finite Closed-Points Vanishing Ideal -/

section FiniteClosedPoints

/-- In a Noetherian quasi-sober topological space `W`, any closed subset `Z` consisting entirely
of closed points is finite. -/
theorem isFinite_of_isClosed_forall_isClosed_singleton {W : Type*} [TopologicalSpace W]
    [NoetherianSpace W] [QuasiSober W] {Z : Set W} (hZ_closed : IsClosed Z)
    (hZ_pt : ∀ z ∈ Z, IsClosed ({z} : Set W)) : Z.Finite := by
  classical
  have _ : NoetherianSpace Z := hZ_closed.isClosedEmbedding_subtypeVal.isInducing.noetherianSpace
  have hcomp_fin : (irreducibleComponents Z).Finite := NoetherianSpace.finite_irreducibleComponents
  have hex : ∀ K ∈ irreducibleComponents Z, ∃ z ∈ Z, Subtype.val '' K = {z} := fun K hK ↦ by
    have hK_irr : IsIrreducible (Subtype.val '' K) :=
      hK.1.image Subtype.val continuous_subtype_val.continuousOn
    have hK_cl : IsClosed (Subtype.val '' K) :=
      hZ_closed.isClosedEmbedding_subtypeVal.isClosedMap K
        (isClosed_of_mem_irreducibleComponents K hK)
    obtain ⟨z, hz_gen⟩ := QuasiSober.sober hK_irr hK_cl
    have hzK : z ∈ Subtype.val '' K := hz_gen.mem
    have hzZ : z ∈ Z := by obtain ⟨⟨y, hy⟩, _, rfl⟩ := hzK; exact hy
    refine ⟨z, hzZ, ?_⟩
    rw [← hz_gen.def, (hZ_pt z hzZ).closure_eq]
  let f : irreducibleComponents Z → W := fun K ↦ (hex K.1 K.2).choose
  have hf_eq : ∀ K : irreducibleComponents Z, Subtype.val '' K.1 = {f K} := fun K ↦
    (hex K.1 K.2).choose_spec.2
  have hsub : Z ⊆ Set.range f := fun z hz ↦ by
    have hmem : (⟨z, hz⟩ : Z) ∈ ⋃₀ irreducibleComponents Z := by
      rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨K, hK, hzK⟩ := Set.mem_sUnion.mp hmem
    refine ⟨⟨K, hK⟩, ?_⟩
    have hzimg : z ∈ Subtype.val '' K := ⟨⟨z, hz⟩, hzK, rfl⟩
    rw [hf_eq ⟨K, hK⟩, Set.mem_singleton_iff] at hzimg
    exact hzimg.symm
  have _ : Finite (irreducibleComponents Z) := hcomp_fin.to_subtype
  exact (Set.finite_range f).subset hsub

/-- Outside `Z`, the stalk ideal of `vanishingIdeal Z` is `⊤`. -/
theorem stalkIdeal_vanishingIdeal_finiteClosedPoints_of_notMem {W : Scheme.{u}}
    (Z : Closeds W) {w : W} (hw : w ∉ (Z : Set W)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).stalkIdeal w = ⊤ := by
  by_contra hne
  have hmem : w ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set W) :=
    (mem_support_iff_stalkIdeal_ne_top _ w).mpr hne
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
  exact hw hmem

/-- At any point `w` of a closed subset `Z` of closed points on a Noetherian scheme `W`, the stalk
ideal of `vanishingIdeal Z` is the maximal ideal of `𝒪_{W, w}`. -/
theorem stalkIdeal_vanishingIdeal_finiteClosedPoints_of_mem {W : Scheme.{u}} [IsNoetherian W]
    (Z : Closeds W) (hZ : ∀ z ∈ (Z : Set W), IsClosed ({z} : Set W))
    {w : W} (hw : w ∈ (Z : Set W)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).stalkIdeal w =
      IsLocalRing.maximalIdeal (W.presheaf.stalk w) := by
  have hZ_fin : (Z : Set W).Finite :=
    isFinite_of_isClosed_forall_isClosed_singleton Z.isClosed hZ
  have hdiff_cl : IsClosed ((Z : Set W) \ {w}) := by
    have h1 : (Z : Set W) \ {w} = ⋃ z ∈ (Z : Set W) \ {w}, ({z} : Set W) := by
      ext y; simp
    rw [h1]
    exact hZ_fin.sdiff.isClosed_biUnion fun z hz ↦ hZ z hz.1
  let V : W.Opens := ⟨((Z : Set W) \ {w})ᶜ, hdiff_cl.isOpen_compl⟩
  have hwV : w ∈ V := by change w ∉ (Z : Set W) \ {w}; simp
  obtain ⟨U, hU, hwU, hUV⟩ := exists_isAffineOpen_mem_and_subset hwV
  let pw : PrimeSpectrum Γ(W, U) := hU.primeIdealOf ⟨w, hwU⟩
  have hpre : ∀ q : PrimeSpectrum Γ(W, U), hU.fromSpec q ∈ (Z : Set W) ↔ q = pw := fun q ↦ by
    constructor
    · intro hqZ
      have hqU : hU.fromSpec q ∈ (U : Set W) := by
        rw [← hU.range_fromSpec]; exact ⟨q, rfl⟩
      have hqV : hU.fromSpec q ∈ (V : Set W) := hUV hqU
      have hqw : hU.fromSpec q = w := by
        by_contra hne
        exact hqV ⟨hqZ, hne⟩
      have heq : hU.fromSpec q = hU.fromSpec pw :=
        hqw.trans (hU.fromSpec_primeIdealOf ⟨w, hwU⟩).symm
      exact hU.fromSpec.isOpenEmbedding.injective heq
    · rintro rfl
      rwa [hU.fromSpec_primeIdealOf ⟨w, hwU⟩]
  have hideal : (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨U, hU⟩ = pw.asIdeal := by
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
    ext r
    simp only [PrimeSpectrum.mem_vanishingIdeal]
    exact ⟨fun h ↦ h pw ((hpre pw).mpr rfl), fun hr q hq ↦ (hpre q).mp hq ▸ hr⟩
  rw [(Scheme.IdealSheafData.vanishingIdeal Z).stalkIdeal_eq_map_germ ⟨U, hU⟩ w hwU, hideal]
  let _ := W.presheaf.algebra_section_stalk ⟨w, hwU⟩
  have _ : IsLocalization.AtPrime (W.presheaf.stalk w) pw.asIdeal :=
    hU.isLocalization_stalk ⟨w, hwU⟩
  exact IsLocalization.AtPrime.map_eq_maximalIdeal pw.asIdeal (W.presheaf.stalk w)

/-- The reduced closed subscheme on a closed set of closed points of a Noetherian scheme is
regular. -/
theorem isRegular_subscheme_vanishingIdeal_finiteClosedPoints {W : Scheme.{u}} [IsNoetherian W]
    (Z : Closeds W) (hZ : ∀ z ∈ (Z : Set W), IsClosed ({z} : Set W)) :
    IsRegular (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  rw [isRegular_subscheme_iff_forall_stalk_quotient]
  intro w hw
  have hwZ : w ∈ (Z : Set W) := by
    have : w ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set W) := hw
    rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
  rw [stalkIdeal_vanishingIdeal_finiteClosedPoints_of_mem Z hZ hwZ]
  let _ : Field (W.presheaf.stalk w ⧸ maximalIdeal (W.presheaf.stalk w)) :=
    Ideal.Quotient.field (maximalIdeal (W.presheaf.stalk w))
  exact (isRegularLocalRing_iff _).mpr (by
    rw [IsLocalRing.maximalIdeal_eq_bot, Submodule.spanFinrank_bot, ringKrullDim_eq_zero_of_field]
    rfl)

/-- On an embedded hypersurface `H : EmbeddedHypersurface W X ι`, the image `ι (genericPoint X)`
has coheight at most `1` in `W`. -/
theorem coheight_genericPoint_le_one {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) :
    have _ := H.isIntegralX
    Order.coheight (ι (genericPoint X)) ≤ 1 := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let η : X := genericPoint X
  let w₀ : W := ι η
  have _ : IsRegularLocalRing (W.presheaf.stalk w₀) := H.isRegularW.isRegularLocalRing_stalk w₀
  let _ : Field (X.presheaf.stalk η) := inferInstanceAs (Field X.functionField)
  let e : (W.presheaf.stalk w₀ ⧸ ι.ker.stalkIdeal w₀) ≃+* X.presheaf.stalk η := stalkQuotEquiv ι η
  have hfield : IsField (W.presheaf.stalk w₀ ⧸ ι.ker.stalkIdeal w₀) :=
    e.toMulEquiv.isField (Field.toIsField (X.presheaf.stalk η))
  have hmax_ker : (ι.ker.stalkIdeal w₀).IsMaximal :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr hfield
  have hker_eq : ι.ker.stalkIdeal w₀ = maximalIdeal (W.presheaf.stalk w₀) :=
    IsLocalRing.eq_maximalIdeal hmax_ker
  obtain ⟨f, hf⟩ := H.locallyPrincipal w₀
  have hsf : (maximalIdeal (W.presheaf.stalk w₀)).spanFinrank ≤ 1 := by
    rw [← hker_eq, hf]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton f)).trans (by simp)
  have hdim : ringKrullDim (W.presheaf.stalk w₀) ≤ (1 : WithBot ℕ∞) := by
    rw [← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := W.presheaf.stalk w₀)]
    exact_mod_cast hsf
  rw [ringKrullDim_stalk_eq_coheight w₀] at hdim
  exact WithBot.coe_le_coe.mp hdim

/-- Any ideal sheaf `I` on `W` whose support consists only of points of coheight `≥ 2` has
`I.comap ι ≠ ⊥` on an embedded hypersurface `H : EmbeddedHypersurface W X ι`. -/
theorem comap_ne_bot_of_forall_coheight_ge_two {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData)
    (hco : ∀ w ∈ (I.support : Set W), 2 ≤ Order.coheight w) :
    I.comap ι ≠ ⊥ := by
  have _ := H.isIntegralX
  intro hbot
  have hsupp_top : ((I.comap ι).support : Set X) = Set.univ := by
    rw [hbot]; simp
  have hmem : genericPoint X ∈ ((I.comap ι).support : Set X) := by
    rw [hsupp_top]; trivial
  rw [Scheme.IdealSheafData.support_comap] at hmem
  have h2 := hco (ι (genericPoint X)) hmem
  have h1 := coheight_genericPoint_le_one H
  exact absurd (h2.trans h1) (by decide)

/-- If a closed subset `Z ⊆ equimultipleLocus H m` (`m ≥ 2`), then
`(vanishingIdeal Z).comap ι ≠ ⊥`. -/
theorem comap_ne_bot_vanishingIdeal_of_subset_equimultipleLocus {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {m : ℕ} (hm : 2 ≤ m) (Z : Closeds W)
    (hZ : (Z : Set W) ⊆ equimultipleLocus H m) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap ι ≠ ⊥ := by
  refine comap_ne_bot_of_forall_coheight_ge_two H
    (Scheme.IdealSheafData.vanishingIdeal Z) fun w hw ↦ ?_
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hw
  exact PaperLib.AlgebraicGeometry.coheight_ge_two_of_mem_equimultipleLocus H hm (hZ hw)

/-- Any closed set `Z` of closed points is automatically permissible for `H`. -/
theorem permissible_vanishingIdeal_finiteClosedPoints {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (Z : Closeds W)
    (hZ : ∀ z ∈ (Z : Set W), IsClosed ({z} : Set W)) :
    ∀ w ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set W),
      ι.ker.stalkIdeal w ≤ (Scheme.IdealSheafData.vanishingIdeal Z).stalkIdeal w ^ multAt H w := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  intro w hw
  have hwZ : w ∈ (Z : Set W) := by
    rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hw
  rw [stalkIdeal_vanishingIdeal_finiteClosedPoints_of_mem Z hZ hwZ]
  have _ : IsRegularLocalRing (W.presheaf.stalk w) := H.isRegularW.isRegularLocalRing_stalk w
  obtain ⟨f, hf⟩ := H.locallyPrincipal w
  have hf0 : f ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
  rw [hf, Ideal.span_singleton_le_iff_mem, multAt_eq_ordMax H w hf]
  exact mem_maximalIdeal_pow_ordMax hf0

end FiniteClosedPoints

/-! ### Section 2: Stalk Equidimensionality (`EquidimThree`) -/

section EquidimThreeSection

/-- A scheme `W` is equidimensional of stalk dimension 3 at all closed points if every closed point
`w : W` has `ringKrullDim (W.presheaf.stalk w) = 3`. -/
def EquidimThree (W : Scheme.{u}) : Prop :=
  ∀ w : W, IsClosed ({w} : Set W) → ringKrullDim (W.presheaf.stalk w) = 3

/-- The spectrum of any 3-dimensional local ring satisfies `EquidimThree`. -/
theorem EquidimThree.ofSpecLocal {S : Type u} [CommRing S] [IsLocalRing S]
    (hdim : ringKrullDim S = 3) : EquidimThree (Spec (.of S)) := by
  intro w hw
  have hmax : w.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal w).mp hw
  have hweq : w.asIdeal = maximalIdeal S := IsLocalRing.eq_maximalIdeal hmax
  have _ : w.asIdeal.IsPrime := w.2
  have hbij : Function.Bijective (algebraMap S (Localization.AtPrime w.asIdeal)) :=
    (IsLocalization.atUnits S w.asIdeal.primeCompl fun t ht ↦ by
      have ht' : t ∉ maximalIdeal S := hweq ▸ ht
      exact IsLocalRing.notMem_maximalIdeal.mp ht').bijective
  let e1 : S ≃+* Localization.AtPrime w.asIdeal := RingEquiv.ofBijective _ hbij
  let e2 : (Spec (.of S)).presheaf.stalk w ≃+* S :=
    (Spec.stalkIso (.of S) w).commRingCatIsoToRingEquiv.trans e1.symm
  rw [ringKrullDim_eq_of_ringEquiv e2, hdim]

/-- In a Noetherian ring `B`, for a non-zero-divisor `xB` lying in a prime `P`,
`ringKrullDim (Localization.AtPrime P) = ringKrullDim (Localization.AtPrime Q) + 1`, where
`Q = P.map (Ideal.Quotient.mk (Ideal.span {xB}))`. -/
private theorem ringKrullDim_localization_atPrime_eq_quot_add_one {B : Type u} [CommRing B]
    [IsNoetherianRing B] {xB : B} (hxB : xB ∈ nonZeroDivisors B)
    (P : Ideal B) [P.IsPrime] (hxP : xB ∈ P)
    (Q : Ideal (B ⧸ Ideal.span {xB})) [Q.IsPrime]
    (hQ : Q = P.map (Ideal.Quotient.mk (Ideal.span {xB}))) :
    ringKrullDim (Localization.AtPrime P) = ringKrullDim (Localization.AtPrime Q) + 1 := by
  have hle : Ideal.span {xB} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hxP
  let xP : Localization.AtPrime P := algebraMap B (Localization.AtPrime P) xB
  have hxP_mem : xP ∈ maximalIdeal (Localization.AtPrime P) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)) ▸
      Ideal.mem_map_of_mem _ hxP
  have hxP_reg : xP ∈ nonZeroDivisors (Localization.AtPrime P) :=
    mem_nonZeroDivisors_iff_left.mpr fun z hz ↦ by
      obtain ⟨⟨b, s⟩, hzs⟩ := IsLocalization.surj P.primeCompl z
      have h0 : algebraMap B (Localization.AtPrime P) (xB * b) = 0 := by
        rw [map_mul, ← hzs]; linear_combination hz * algebraMap B (Localization.AtPrime P) s.1
      obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ _).mp h0
      have htb : (t : B) * b = 0 :=
        (mem_nonZeroDivisors_iff_left.mp hxB) _ (by linear_combination ht)
      have hzb : algebraMap B (Localization.AtPrime P) b = 0 :=
        (IsLocalization.map_eq_zero_iff P.primeCompl _ _).mpr ⟨t, htb⟩
      rw [hzb] at hzs
      exact (IsLocalization.map_units (Localization.AtPrime P) s).mul_left_eq_zero.mp hzs
  have hsucc : ringKrullDim (Localization.AtPrime P ⧸ Ideal.span {xP}) + 1 =
      ringKrullDim (Localization.AtPrime P) :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      hxP_reg hxP_mem
  let qMap : B →+* Localization.AtPrime Q :=
    (algebraMap (B ⧸ Ideal.span {xB}) (Localization.AtPrime Q)).comp
      (Ideal.Quotient.mk (Ideal.span {xB}))
  have hqMap_units : ∀ s : P.primeCompl, IsUnit (qMap s.1) := fun s ↦ by
    have hsQ : Ideal.Quotient.mk (Ideal.span {xB}) s.1 ∈ Q.primeCompl := by
      rw [Ideal.mem_primeCompl_iff]
      intro hmem
      have h1 : s.1 ∈ Q.comap (Ideal.Quotient.mk (Ideal.span {xB})) := hmem
      rw [hQ, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at h1
      change s.1 ∈ P ⊔ RingHom.ker (Ideal.Quotient.mk (Ideal.span {xB})) at h1
      rw [Ideal.mk_ker, sup_eq_left.mpr hle] at h1
      exact s.2 h1
    exact IsLocalization.map_units (Localization.AtPrime Q) ⟨_, hsQ⟩
  let φ : Localization.AtPrime P →+* Localization.AtPrime Q := IsLocalization.lift hqMap_units
  have hφ_ker : RingHom.ker φ = Ideal.span {xP} := by
    apply le_antisymm
    · intro z hz
      obtain ⟨⟨b, s⟩, hzs⟩ := IsLocalization.surj P.primeCompl z
      have hφb : φ (algebraMap B _ b) = 0 := by
        rw [← hzs, map_mul, RingHom.mem_ker.mp hz, zero_mul]
      have hqb : algebraMap (B ⧸ Ideal.span {xB}) (Localization.AtPrime Q)
          (Ideal.Quotient.mk (Ideal.span {xB}) b) = 0 := by
        simpa [φ, qMap] using hφb
      obtain ⟨⟨tbar, htbar⟩, htb⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ _).mp hqb
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective tbar
      have htP : t ∈ P.primeCompl := fun ht ↦ htbar (hQ ▸ Ideal.mem_map_of_mem _ ht)
      have htb_mem : t * b ∈ Ideal.span {xB} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact htb
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp htb_mem
      obtain ⟨u, hu⟩ :=
        IsLocalization.map_units (Localization.AtPrime P) ⟨t * s.1, P.primeCompl.mul_mem htP s.2⟩
      have hmul : algebraMap B (Localization.AtPrime P) (t * s.1) * z =
          xP * algebraMap B (Localization.AtPrime P) c := by
        calc algebraMap B (Localization.AtPrime P) (t * s.1) * z
            = algebraMap B (Localization.AtPrime P) t *
                (z * algebraMap B (Localization.AtPrime P) s.1) := by rw [map_mul]; ring
          _ = algebraMap B (Localization.AtPrime P) (t * b) := by rw [hzs, map_mul]
          _ = xP * algebraMap B (Localization.AtPrime P) c := by rw [hc, map_mul]
      rw [Ideal.mem_span_singleton]
      refine ⟨(u⁻¹ : _) * algebraMap B (Localization.AtPrime P) c, ?_⟩
      calc z = (u⁻¹ : _) * ((u : _) * z) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (u⁻¹ : _) * (xP * algebraMap B (Localization.AtPrime P) c) := by rw [hu, hmul]
        _ = xP * ((u⁻¹ : _) * algebraMap B (Localization.AtPrime P) c) := by ring
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp [φ, qMap, xP, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self xB)]
  have hφ_surj : Function.Surjective φ := by
    intro w
    obtain ⟨⟨bbar, sbar⟩, hws⟩ := IsLocalization.surj Q.primeCompl w
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective bbar
    obtain ⟨s, hs_eq⟩ := Ideal.Quotient.mk_surjective sbar.1
    have hsP : s ∈ P.primeCompl := fun hs ↦ sbar.2 (hQ ▸ hs_eq ▸ Ideal.mem_map_of_mem _ hs)
    refine ⟨IsLocalization.mk' (Localization.AtPrime P) b ⟨s, hsP⟩, ?_⟩
    have hmul : w * algebraMap (B ⧸ Ideal.span {xB}) (Localization.AtPrime Q) sbar.1 =
        φ (IsLocalization.mk' (Localization.AtPrime P) b ⟨s, hsP⟩) *
          algebraMap (B ⧸ Ideal.span {xB}) (Localization.AtPrime Q) sbar.1 := by
      rw [hws]
      have h1 : φ (IsLocalization.mk' (Localization.AtPrime P) b ⟨s, hsP⟩ *
          algebraMap B (Localization.AtPrime P) s) =
          φ (algebraMap B (Localization.AtPrime P) b) :=
        congrArg φ (IsLocalization.mk'_spec _ b ⟨s, hsP⟩)
      rw [map_mul] at h1
      simpa [φ, qMap, hs_eq] using h1.symm
    exact (IsLocalization.map_units (Localization.AtPrime Q) sbar).mul_right_cancel hmul.symm
  let eQ : (Localization.AtPrime P ⧸ Ideal.span {xP}) ≃+* Localization.AtPrime Q :=
    (Ideal.quotEquivOfEq hφ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
  rw [← hsucc, ringKrullDim_eq_of_ringEquiv eQ]

/-- Quotient of `MvPolynomial σ R₀` by `Ideal.span {MvPolynomial.C π₀}` is isomorphic to
`MvPolynomial σ (R₀ ⧸ Ideal.span {π₀})`. -/
private noncomputable def mvPolynomialQuotientSpanC {σ R₀ : Type*} [CommRing R₀] (π₀ : R₀) :
    (MvPolynomial σ R₀ ⧸ Ideal.span {MvPolynomial.C π₀}) ≃+*
      MvPolynomial σ (R₀ ⧸ Ideal.span {π₀}) := by
  classical
  let φ : MvPolynomial σ R₀ →+* MvPolynomial σ (R₀ ⧸ Ideal.span {π₀}) :=
    MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {π₀}))
  have hsurj : Function.Surjective φ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker φ = Ideal.span {MvPolynomial.C π₀} := by
    apply le_antisymm
    · intro p hp
      rw [p.as_sum]
      refine Ideal.sum_mem _ fun d _ ↦ ?_
      have hc0 : Ideal.Quotient.mk (Ideal.span {π₀}) (p.coeff d) = 0 := by
        have h1 := congrArg (fun q : MvPolynomial σ (R₀ ⧸ Ideal.span {π₀}) ↦ q.coeff d)
          (RingHom.mem_ker.mp hp)
        simpa [φ, MvPolynomial.coeff_map] using h1
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc0)
      rw [hc, Ideal.mem_span_singleton]
      refine ⟨MvPolynomial.monomial d c, ?_⟩
      ext e
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp [φ, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self π₀)]
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

/-- Transport `ringKrullDim (Localization.AtPrime _)` across a ring equivalence via `Ideal.comap`.
-/
private theorem ringKrullDim_localization_comap_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (Q : Ideal S) [Q.IsPrime] :
    ringKrullDim (Localization.AtPrime (Q.comap e.toRingHom)) =
      ringKrullDim (Localization.AtPrime Q) := by
  let M : Ideal R := Q.comap e.toRingHom
  have _ : M.IsPrime := inferInstance
  let eLoc : Localization.AtPrime M ≃+* Localization.AtPrime Q :=
    IsLocalization.ringEquivOfRingEquiv (M := M.primeCompl) (T := Q.primeCompl) _ _ e
      (by
        ext t
        simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, M, Ideal.mem_comap]
        exact ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ hs, fun ht ↦ ⟨e.symm t, by simpa using ht, by simp⟩⟩)
  exact ringKrullDim_eq_of_ringEquiv eLoc

/-- Transport `ringKrullDim (Localization.AtPrime _)` across a ring equivalence via `Ideal.map`. -/
private theorem ringKrullDim_localization_map_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (M : Ideal R) [M.IsPrime] :
    have _ : (M.map e.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv e
    ringKrullDim (Localization.AtPrime M) =
      ringKrullDim (Localization.AtPrime (M.map e.toRingHom)) := by
  have _ : (M.map e.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv e
  have hmap : M.primeCompl.map e.toRingHom = (M.map e.toRingHom).primeCompl := by
    ext t
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩ hmem
      have h1 : s ∈ (M.map e.toRingHom).comap e.toRingHom := hmem
      rw [Ideal.comap_map_of_bijective e.toRingHom e.bijective] at h1
      exact hs h1
    · intro ht
      exact ⟨e.symm t, fun hs ↦ ht (by simpa using Ideal.mem_map_of_mem e.toRingHom hs), by simp⟩
  exact ringKrullDim_eq_of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (M := M.primeCompl)
      (T := (M.map e.toRingHom).primeCompl) _ _ e hmap)

/-- Pure-algebra equidimensionality on an affine blowup chart of a 3D regular local ring `A` along
a regular parameter ideal `I = (x₀, ..., x_{r-1})`: every maximal ideal `P` of `B = A[I / x_k]`
lying over `maximalIdeal A` satisfies `ringKrullDim (Localization.AtPrime P) = 3`. -/
private theorem ringKrullDim_localization_affineBlowup_eq_three {A : Type u} [CommRing A]
    [IsRegularLocalRing A] {r : ℕ} (hr : r ≤ 3) {x : Fin 3 → A}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal A)
    (hx_rank : (maximalIdeal A).spanFinrank = 3)
    {I : Ideal A} (hI : I = Ideal.span (x '' {j : Fin 3 | (j : ℕ) < r}))
    (k : Fin r)
    (P : Ideal (I.affineBlowup (x (Fin.castLE hr k)) (Localization.Away (x (Fin.castLE hr k)))))
    (hP_max : P.IsMaximal)
    (hP_over : P.comap (algebraMap A _) = maximalIdeal A) :
    ringKrullDim (Localization.AtPrime P) = 3 := by
  classical
  let a := x (Fin.castLE hr k)
  let B := I.affineBlowup a (Localization.Away a)
  have _ : P.IsPrime := hP_max.isPrime
  have ha_mem : a ∈ I := by rw [hI]; exact Ideal.subset_span ⟨Fin.castLE hr k, k.2, rfl⟩
  have hB_fg : B.FG := by
    dsimp only [B, a]; rw [IsRegularLocalRing.affineBlowup_eq_adjoin_ne hr x hI k]
    exact ⟨Finset.univ.image (fun j : {j : Fin r // j ≠ k} ↦
      (TauCeti.Localization.divBy (x (Fin.castLE hr j.1)) a : Localization.Away a)),
      by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  have _ : Algebra.FiniteType A B := ⟨B.fg_top.mpr hB_fg⟩
  have _ : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have hreg_a : algebraMap A B a ∈ nonZeroDivisors B :=
    Ideal.isRegular_algebraMap_affineBlowup.mem_nonZeroDivisors
  have ha_max : a ∈ maximalIdeal A := hx_span ▸ Ideal.subset_span (Set.mem_range_self _)
  have haP : algebraMap A B a ∈ P := by rwa [← Ideal.mem_comap, hP_over]
  let Q : Ideal (B ⧸ Ideal.span {algebraMap A B a}) :=
    P.map (Ideal.Quotient.mk (Ideal.span {algebraMap A B a}))
  have hle_a : Ideal.span {algebraMap A B a} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr haP
  have _ : P.IsMaximal := hP_max
  have hQ_max : Q.IsMaximal :=
    isMaximal_map_of_surjective_ker_le Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have _ : Q.IsPrime := hQ_max.isPrime
  rw [ringKrullDim_localization_atPrime_eq_quot_add_one hreg_a P haP Q rfl]
  let Poly := MvPolynomial {j : Fin r // j ≠ k} (A ⧸ I)
  have he_ex : ∃ e : Poly ≃+* (B ⧸ Ideal.span {algebraMap A B a}),
      ∀ t : A, e (MvPolynomial.C (Ideal.Quotient.mk I t)) =
        Ideal.Quotient.mk (Ideal.span {algebraMap A B a}) (algebraMap A B t) := by
    let _ : Algebra (A ⧸ I) (B ⧸ Ideal.span {algebraMap A B a}) :=
      IsRegularLocalRing.affineBlowupQuotientAlgebra ha_mem
    let eAlg : Poly ≃ₐ[A ⧸ I] (B ⧸ Ideal.span {algebraMap A B a}) :=
      IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient hr hx_span hx_rank hI k
    exact ⟨eAlg.toRingEquiv, fun t ↦ eAlg.commutes (Ideal.Quotient.mk I t)⟩
  obtain ⟨eAlg, heAlg_C⟩ := he_ex
  let M : Ideal Poly := Q.comap eAlg.toRingHom
  have hM_max : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ eAlg.surjective
  have _ : M.IsPrime := hM_max.isPrime
  rw [← ringKrullDim_localization_comap_ringEquiv eAlg Q]
  have _ : IsRegularLocalRing (A ⧸ I) :=
    IsRegularLocalRing.isRegularLocalRing_quotient_of_regularSystem hr hx_span hx_rank hI
  have hdim_quot : ringKrullDim (A ⧸ I) = ((3 - r : ℕ) : WithBot ℕ∞) :=
    IsRegularLocalRing.ringKrullDim_quotient_of_regularSystem hr hx_span hx_rank hI
  have hr_pos : 1 ≤ r := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt k.2)
  have hM_comap_C : ∀ t ∈ maximalIdeal (A ⧸ I), MvPolynomial.C t ∈ M := fun t ht ↦ by
    obtain ⟨t₀, rfl⟩ := Ideal.Quotient.mk_surjective t
    have ht₀_max : t₀ ∈ maximalIdeal A := by
      by_contra hnt₀
      exact (IsLocalRing.mem_maximalIdeal _).mp ht
        ((IsLocalRing.notMem_maximalIdeal.mp hnt₀).map (Ideal.Quotient.mk I))
    have ht₀_P : algebraMap A B t₀ ∈ P := by rwa [← Ideal.mem_comap, hP_over]
    change eAlg (MvPolynomial.C (Ideal.Quotient.mk I t₀)) ∈ Q
    rw [heAlg_C t₀]
    exact Ideal.mem_map_of_mem _ ht₀_P
  suffices hM_dim : ringKrullDim (Localization.AtPrime M) = 2 by
    rw [hM_dim]; rfl
  rcases (show r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl
  · have _ : IsEmpty {j : Fin 1 // j ≠ k} := ⟨fun ⟨j, hj⟩ ↦ hj (Fin.ext (by omega))⟩
    let eEmpty : Poly ≃+* (A ⧸ I) := MvPolynomial.isEmptyRingEquiv (A ⧸ I) _
    let M₀ : Ideal (A ⧸ I) := M.map eEmpty.toRingHom
    have hM₀_max : M₀.IsMaximal := Ideal.map_isMaximal_of_equiv eEmpty
    have hM₀_eq : M₀ = maximalIdeal (A ⧸ I) := IsLocalRing.eq_maximalIdeal hM₀_max
    have hbij : Function.Bijective (algebraMap (A ⧸ I) (Localization.AtPrime M₀)) :=
      (IsLocalization.atUnits (A ⧸ I) M₀.primeCompl fun t ht ↦ by
        have ht' : t ∉ maximalIdeal (A ⧸ I) := hM₀_eq ▸ ht
        exact IsLocalRing.notMem_maximalIdeal.mp ht').bijective
    rw [ringKrullDim_localization_map_ringEquiv eEmpty M,
      ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective _ hbij).symm]
    simpa using hdim_quot
  · have hdim1 : ringKrullDim (A ⧸ I) = 1 := by simpa using hdim_quot
    have hsf1 : (maximalIdeal (A ⧸ I)).spanFinrank = 1 := by
      have h := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := A ⧸ I)).trans hdim1
      exact_mod_cast h
    obtain ⟨s₀, hs₀_card, hs₀_span⟩ :=
      Submodule.FG.exists_span_finset_card_eq_spanFinrank
        (maximalIdeal (A ⧸ I)).fg_of_isNoetherianRing
    rw [hsf1] at hs₀_card
    obtain ⟨π₀, rfl⟩ := Finset.card_eq_one.mp hs₀_card
    have hπ₀_span : Ideal.span {π₀} = maximalIdeal (A ⧸ I) := by simpa using hs₀_span
    have hπ₀_ne0 : π₀ ≠ 0 := fun h0 ↦ by
      have hbot : maximalIdeal (A ⧸ I) = ⊥ := by rw [← hπ₀_span, h0, Ideal.span_singleton_zero]
      have hsf0 : (maximalIdeal (A ⧸ I)).spanFinrank = 0 := by
        rw [hbot, Submodule.spanFinrank_bot]
      omega
    have hCπ₀_reg : (MvPolynomial.C π₀ : Poly) ∈ nonZeroDivisors Poly :=
      mem_nonZeroDivisors_of_ne_zero (by simp [hπ₀_ne0])
    have hCπ₀_mem : (MvPolynomial.C π₀ : Poly) ∈ M :=
      hM_comap_C π₀ (hπ₀_span ▸ Ideal.mem_span_singleton_self π₀)
    have _ : IsNoetherianRing Poly := MvPolynomial.isNoetherianRing
    let M₁ := M.map (Ideal.Quotient.mk (Ideal.span {MvPolynomial.C π₀}))
    have _ : M.IsMaximal := hM_max
    have hM₁_max : M₁.IsMaximal :=
      isMaximal_map_of_surjective_ker_le Ideal.Quotient.mk_surjective (by
        rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact hCπ₀_mem)
    have _ : M₁.IsPrime := hM₁_max.isPrime
    rw [ringKrullDim_localization_atPrime_eq_quot_add_one hCπ₀_reg M hCπ₀_mem M₁ rfl]
    let eQ : (Poly ⧸ Ideal.span {MvPolynomial.C π₀}) ≃+*
        MvPolynomial {j : Fin 2 // j ≠ k} ((A ⧸ I) ⧸ Ideal.span {π₀}) :=
      mvPolynomialQuotientSpanC π₀
    let _ : Field ((A ⧸ I) ⧸ Ideal.span {π₀}) := by
      have _ : (Ideal.span {π₀} : Ideal (A ⧸ I)).IsMaximal :=
        hπ₀_span.symm ▸ IsLocalRing.maximalIdeal.isMaximal (A ⧸ I)
      exact Ideal.Quotient.field (Ideal.span {π₀})
    let M₂ := M₁.map eQ.toRingHom
    have hM₂_max : M₂.IsMaximal := Ideal.map_isMaximal_of_equiv eQ
    have _ : M₂.IsPrime := hM₂_max.isPrime
    rw [ringKrullDim_localization_map_ringEquiv eQ M₁,
      IsLocalization.AtPrime.ringKrullDim_eq_height M₂ (Localization.AtPrime M₂),
      MvPolynomial.height_eq_natCard_of_isMaximal M₂]
    have hcard : Nat.card {j : Fin 2 // j ≠ k} = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_unique]
    rw [hcard]; rfl
  · have hdim0 : ringKrullDim (A ⧸ I) = 0 := by simpa using hdim_quot
    have hsf0 : (maximalIdeal (A ⧸ I)).spanFinrank = 0 := by
      have h := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := A ⧸ I)).trans hdim0
      exact_mod_cast h
    have hbot : maximalIdeal (A ⧸ I) = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot
        (maximalIdeal (A ⧸ I)).fg_of_isNoetherianRing).mp hsf0
    let _ : Field (A ⧸ I) := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot).toField
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height M (Localization.AtPrime M),
      MvPolynomial.height_eq_natCard_of_isMaximal M]
    have hcard : Nat.card {j : Fin 3 // j ≠ k} = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_unique]
    rw [hcard]; rfl

/-- If `w' = (affineBlowupι _ ha ≫ blowupStalkChart I w) q` is a closed point of `I.blowup`, then
`q.asIdeal` is a maximal ideal of the affine blowup chart ring. -/
theorem isMaximal_of_closed_blowupStalkChart {W : Scheme.{u}} (I : W.IdealSheafData)
    (w : W) {a : W.presheaf.stalk w} (ha : a ∈ I.stalkIdeal w)
    (q : PrimeSpectrum ((I.stalkIdeal w).affineBlowup a (Localization.Away a)))
    (hw'_cl : IsClosed ({(affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I w) q} :
      Set I.blowup)) :
    q.asIdeal.IsMaximal := by
  let ψ := affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I w
  obtain ⟨M, hM_max, hqM⟩ := Ideal.exists_le_maximal q.asIdeal q.2.ne_top
  let qM : PrimeSpectrum ((I.stalkIdeal w).affineBlowup a (Localization.Away a)) :=
    ⟨M, hM_max.isPrime⟩
  have hsp : q ⤳ qM := (PrimeSpectrum.le_iff_specializes q qM).mp hqM
  have hsp_ψ : ψ q ⤳ ψ qM := hsp.map ψ.continuous
  have heq_ψ : ψ qM = ψ q := by
    have hmem : ψ qM ∈ closure ({ψ q} : Set I.blowup) := specializes_iff_mem_closure.mp hsp_ψ
    rwa [hw'_cl.closure_eq, Set.mem_singleton_iff] at hmem
  have hψ_inj : Function.Injective ψ :=
    (blowupStalkChart_injective I w).comp
      (affineBlowupι (Localization.Away a) ha).isOpenEmbedding.injective
  have hqqM : qM = q := hψ_inj heq_ψ
  have : q.asIdeal = M := (congrArg PrimeSpectrum.asIdeal hqqM).symm
  rwa [this]

/-- Any point `q` of the affine blowup chart over `w = I.blowupToBase w'` mapping to `w'` lies
over the maximal ideal of `𝒪_{W, w}`. -/
theorem comap_eq_maximalIdeal_of_blowupStalkChart {W : Scheme.{u}} (I : W.IdealSheafData)
    {w' : I.blowup} {a : W.presheaf.stalk (I.blowupToBase w')}
    (ha : a ∈ I.stalkIdeal (I.blowupToBase w'))
    (q : PrimeSpectrum ((I.stalkIdeal (I.blowupToBase w')).affineBlowup a (Localization.Away a)))
    (hq : (affineBlowupι (Localization.Away a) ha ≫
      blowupStalkChart I (I.blowupToBase w')) q = w') :
    q.asIdeal.comap (algebraMap (W.presheaf.stalk (I.blowupToBase w'))
      ((I.stalkIdeal (I.blowupToBase w')).affineBlowup a (Localization.Away a))) =
      maximalIdeal (W.presheaf.stalk (I.blowupToBase w')) := by
  let w := I.blowupToBase w'
  let A := W.presheaf.stalk w
  let B := (I.stalkIdeal w).affineBlowup a (Localization.Away a)
  have hcomp : affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I w ≫ I.blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ W.fromSpecStalk w := by
    rw [blowupStalkChart_comp_blowupToBase, ← Category.assoc, toSpecCoeff_reesAlgebra,
      affineBlowupι_toSpecZero]
  have hpt : (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ W.fromSpecStalk w) q = w := by
    rw [← hcomp]
    change I.blowupToBase ((affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I w) q) = w
    rw [hq]
  have hinj : Function.Injective (W.fromSpecStalk w) := (W.fromSpecStalk w).isEmbedding.injective
  have heq : Spec.map (CommRingCat.ofHom (algebraMap A B)) q =
      IsLocalRing.closedPoint A :=
    hinj (by rw [Scheme.fromSpecStalk_closedPoint]; exact hpt)
  exact congrArg PrimeSpectrum.asIdeal heq

/-- **Equidimensionality permanence under regular-center blowups**: blowing up any regular closed
subscheme `I.subscheme` on a regular scheme `W` satisfying `EquidimThree W` preserves
`EquidimThree`. -/
theorem EquidimThree.blowup {W : Scheme.{u}} [IsRegular W]
    (hEq : EquidimThree W) (I : W.IdealSheafData) [IsRegular I.subscheme] :
    EquidimThree I.blowup := by
  intro w' hw'_cl
  let w : W := I.blowupToBase w'
  have hw_cl : IsClosed ({w} : Set W) := by
    have h := isClosedMap_blowupToBase I {w'} hw'_cl
    simpa [Set.image_singleton, w] using h
  have hdim_w : ringKrullDim (W.presheaf.stalk w) = 3 := hEq w hw_cl
  by_cases hw_supp : w ∈ (I.support : Set W)
  · have _ : IsRegularLocalRing (W.presheaf.stalk w) := ‹IsRegular W›.isRegularLocalRing_stalk w
    have _ : IsRegularLocalRing (W.presheaf.stalk w ⧸ I.stalkIdeal w) :=
      (isRegular_subscheme_iff_forall_stalk_quotient I).mp ‹IsRegular I.subscheme› w hw_supp
    obtain ⟨m, r, x, hr, hx_span, hx_rank, hJ⟩ :=
      Ideal.exists_regularSystem_of_quotient (I.stalkIdeal w)
    have hm_eq : m = 3 := by
      have h1 : (m : WithBot ℕ∞) = 3 := by
        rw [← hx_rank,
          _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := W.presheaf.stalk w), hdim_w]
      exact_mod_cast h1
    subst hm_eq
    let s : Fin r → W.presheaf.stalk w := fun k ↦ x (Fin.castLE hr k)
    have hs_span : Ideal.span (Set.range s) = I.stalkIdeal w := by
      rw [hJ]; congr 1; ext t
      simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, s]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨Fin.castLE hr k, k.2, hk⟩, fun ⟨j, hj, htj⟩ ↦ ⟨⟨j.1, hj⟩, htj⟩⟩
    obtain ⟨u, hu, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I w rfl
    obtain ⟨k, q, hqk⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal w) hs_span).ge
        (show u ∈ (⊤ : (Proj (grade (I.stalkIdeal w))).Opens) from trivial))
    have ha_mem : s k ∈ I.stalkIdeal w := hs_span ▸ Ideal.subset_span (Set.mem_range_self k)
    let ψ := affineBlowupι (Localization.Away (s k)) ha_mem ≫ blowupStalkChart I w
    have hψq : ψ q = w' := by
      change blowupStalkChart I w ((affineBlowupι (Localization.Away (s k)) ha_mem) q) = w'
      rw [hqk, hu]
    have hq_max : q.asIdeal.IsMaximal :=
      isMaximal_of_closed_blowupStalkChart I w ha_mem q (hψq.symm ▸ hw'_cl)
    have hq_over : q.asIdeal.comap (algebraMap (W.presheaf.stalk w) _) =
        maximalIdeal (W.presheaf.stalk w) :=
      comap_eq_maximalIdeal_of_blowupStalkChart I ha_mem q hψq
    let e_stalk := blowupStalkChartAffineEquiv I w ha_mem q
    rw [← hψq, ringKrullDim_eq_of_ringEquiv e_stalk]
    exact ringKrullDim_localization_affineBlowup_eq_three hr hx_span hx_rank hJ k q.asIdeal
      hq_max hq_over
  · let Ucompl : W.Opens := I.support.compl
    have hdisj : Disjoint (Ucompl : Set W) (I.support : Set W) := disjoint_compl_left
    have _ : IsIso (I.blowupToBase ∣_ Ucompl) :=
      I.isIso_blowupToBase_restrict_of_disjoint_support hdisj
    have hiso : IsIso (I.blowupToBase.stalkMap w') :=
      isIso_stalkMap_of_isIso_morphismRestrict I.blowupToBase (U := Ucompl) hw_supp
    let e := (@asIso _ _ _ _ _ hiso).commRingCatIsoToRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv e.symm, hdim_w]

/-- `EquidimThree` is preserved along any `IsEmbeddedBlowupTower`. -/
theorem EquidimThree.of_embeddedBlowupTower
    {W_n X_n W_0 X_0 : Scheme.{u}} {ι_n : X_n ⟶ W_n} {ι_0 : X_0 ⟶ W_0}
    {H_n : EmbeddedHypersurface W_n X_n ι_n} {H_0 : EmbeddedHypersurface W_0 X_0 ι_0}
    (htower : IsEmbeddedBlowupTower H_n H_0) (hEq : EquidimThree W_0) :
    EquidimThree W_n := by
  induction htower with
  | refl => exact hEq
  | @step W_k X_k ι_k H_k I _ hI _ ih =>
    have _ := H_k.isRegularW
    exact ih (hEq.blowup I)

/-- Under `EquidimThree W`, any closed set `Z` of closed points satisfies
`(vanishingIdeal Z).comap ι ≠ ⊥` on an embedded hypersurface `H : EmbeddedHypersurface W X ι`. -/
theorem comap_ne_bot_vanishingIdeal_finiteClosedPoints {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (hEq : EquidimThree W)
    (Z : Closeds W) (hZ : ∀ z ∈ (Z : Set W), IsClosed ({z} : Set W)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap ι ≠ ⊥ := by
  refine comap_ne_bot_of_forall_coheight_ge_two H
    (Scheme.IdealSheafData.vanishingIdeal Z) fun w hw ↦ ?_
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hw
  have hdim3 : ringKrullDim (W.presheaf.stalk w) = 3 := hEq w (hZ w hw)
  rw [ringKrullDim_stalk_eq_coheight w] at hdim3
  have hco3 : Order.coheight w = 3 := WithBot.coe_injective hdim3
  rw [hco3]; decide

end EquidimThreeSection

end AlgebraicGeometry
