module

public import PaperLib.AlgebraicGeometry.Compactification.BoundaryBlowup
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Blowup.Product

import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.AwayFromCenter
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.RingTheory.Ideal.AffineBlowup

/-!
# Composition of Blowups and Rational-Function Clearing Ideals

This module provides the blowup-algebra foundations used in our proof of Noetherian Nagata
compactification (`NoetherianNagata.lean`):

1. **Integrality under scheme-theoretic dominance and blowups**:
   - `isIntegral_of_isSchemeTheoreticallyDominant`
   - `isIntegral_blowup`
2. **Effective Cartier cancellation**:
   - `isEffectiveCartier_of_mul_left`
3. **Composition of blowups on quasi-compact locally Noetherian integral schemes**:
   - `exists_iso_blowup_comp`: for a nonzero ideal sheaf `L` on `X` and a nonzero ideal sheaf `K`
     on `L.blowup`, there exist `N : ℕ` and an ideal sheaf `M` on `X` with
     `M.comap L.blowupToBase = K * (L.comap L.blowupToBase) ^ N` and an isomorphism
     `K.blowup ≅ (L * M).blowup` over `X`.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace AlgebraicGeometry

/-! ### Part 1: Integrality under Scheme-Theoretic Dominance and Blowups -/

section Integrality

/-- A scheme admitting a quasi-compact schematically dominant morphism from an integral scheme
is integral. -/
theorem isIntegral_of_isSchemeTheoreticallyDominant {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral X] [IsSchemeTheoreticallyDominant f] [QuasiCompact f] : IsIntegral Y := by
  have hirr : IrreducibleSpace Y := by
    have hne : Nonempty Y := Nonempty.map f inferInstance
    have hdense : DenseRange f := f.denseRange
    have hpre : PreirreducibleSpace Y := by
      refine ⟨?_⟩
      rw [← hdense.closure_eq, ← Set.image_univ]
      exact (PreirreducibleSpace.isPreirreducible_univ.image f f.continuous.continuousOn).closure
    exact { toPreirreducibleSpace := hpre, toNonempty := hne }
  have hred : IsReduced Y := IsSchemeTheoreticallyDominant.isReduced f
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- The inclusion of the open complement of an effective Cartier divisor is quasi-compact. -/
theorem quasiCompact_support_compl_ι_of_isEffectiveCartier {X : Scheme.{u}} {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) : QuasiCompact (Scheme.Opens.ι I.support.compl) := by
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro V hV
  have hVcomp : IsCompact (V : Set X) := hV.isCompact
  have hcov : ∀ x ∈ (V : Set X), ∃ W : X.affineOpens,
      W.1 ≤ V ∧ x ∈ W.1 ∧ ∃ a : Γ(X, W.1), I.ideal W = Ideal.span {a} := by
    intro x hx
    obtain ⟨W, hWV, hxW, a, _, ha⟩ := hI.exists_eq_span_singleton_le V hx
    exact ⟨W, hWV, hxW, a, ha⟩
  choose W hWV hxW a ha using hcov
  have hVsub : (V : Set X) ⊆ ⋃ x : V, (W x.1 x.2).1 := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxW x hx⟩
  obtain ⟨t, ht⟩ := hVcomp.elim_finite_subcover (fun x : V ↦ ((W x.1 x.2).1 : Set X))
    (fun x ↦ (W x.1 x.2).1.isOpen) hVsub
  have heq : (Scheme.Opens.ι I.support.compl) ⁻¹' (V : Set X) =
      ⋃ x ∈ t, (Scheme.Opens.ι I.support.compl) ⁻¹' (X.basicOpen (a x.1 x.2) : Set X) := by
    ext ⟨y, hy⟩
    constructor
    · intro hyV
      obtain ⟨x, hxt, hyW⟩ := Set.mem_iUnion₂.mp (ht hyV)
      refine Set.mem_iUnion₂.mpr ⟨x, hxt, ?_⟩
      have hy' : y ∉ I.support := hy
      have hyW' : y ∈ (W x.1 x.2).1 := hyW
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := W x.1 x.2) hyW', ha x.1 x.2,
        Scheme.mem_zeroLocus_iff] at hy'
      by_contra hnb
      apply hy'
      intro f hf
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hf
      intro hyr
      rw [X.basicOpen_mul] at hyr
      exact hnb hyr.1
    · intro hyu
      obtain ⟨x, _, hyb⟩ := Set.mem_iUnion₂.mp hyu
      exact hWV x.1 x.2 (X.basicOpen_le (a x.1 x.2) hyb)
  change IsCompact ((Scheme.Opens.ι I.support.compl) ⁻¹' (V : Set X))
  rw [heq]
  refine t.isCompact_biUnion fun x _ ↦ ?_
  have hsub : (X.basicOpen (a x.1 x.2) : Set X) ⊆ (I.support.compl : Set X) := by
    intro z hz hzs
    have hzW : z ∈ (W x.1 x.2).1 := X.basicOpen_le (a x.1 x.2) hz
    have hzs' : z ∈ I.support := hzs
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := W x.1 x.2) hzW, ha x.1 x.2,
      Scheme.mem_zeroLocus_iff] at hzs'
    exact hzs' (a x.1 x.2) (Ideal.mem_span_singleton_self _) hz
  have hcomp_b : IsCompact (X.basicOpen (a x.1 x.2) : Set X) :=
    ((W x.1 x.2).2.basicOpen (a x.1 x.2)).isCompact
  have himg : (Scheme.Opens.ι I.support.compl) ''
      ((Scheme.Opens.ι I.support.compl) ⁻¹' (X.basicOpen (a x.1 x.2) : Set X)) =
      (X.basicOpen (a x.1 x.2) : Set X) :=
    Set.image_preimage_eq_iff.mpr (by simpa [Scheme.Opens.range_ι] using hsub)
  have hopen : Topology.IsOpenEmbedding (Scheme.Opens.ι I.support.compl) :=
    (Scheme.Opens.ι I.support.compl).isOpenEmbedding
  exact hopen.isInducing.isCompact_iff.mpr (himg.symm ▸ hcomp_b)

/-- If an ideal sheaf `I` on an integral scheme `X` has a nonempty open disjoint from its support,
then its blowup `I.blowup` is integral. -/
theorem isIntegral_blowup_of_exists_disjoint {X : Scheme.{u}} [IsIntegral X]
    (I : X.IdealSheafData) (U : X.Opens) [Nonempty U]
    (hU : Disjoint (U : Set X) (I.support : Set X)) : IsIntegral I.blowup := by
  have hcart : (I.comap I.blowupToBase).IsEffectiveCartier :=
    I.isEffectiveCartier_comap_blowupToBase
  have hdom :
      IsSchemeTheoreticallyDominant (Scheme.Opens.ι (I.comap I.blowupToBase).support.compl) :=
    hcart.isSchemeTheoreticallyDominant_support_compl_ι
  have hqc : QuasiCompact (Scheme.Opens.ι (I.comap I.blowupToBase).support.compl) :=
    quasiCompact_support_compl_ι_of_isEffectiveCartier hcart
  have hopen : (I.comap I.blowupToBase).support.compl = I.blowupToBase ⁻¹ᵁ I.support.compl :=
    I.compl_support_comap I.blowupToBase
  have hneX : Nonempty I.support.compl := by
    obtain ⟨u⟩ := ‹Nonempty U›
    exact ⟨⟨u.1, Set.disjoint_left.mp hU u.2⟩⟩
  have hne_pre : Nonempty (I.blowupToBase ⁻¹ᵁ I.support.compl) := by
    obtain ⟨u⟩ := hneX
    have hiso : IsIso (I.blowupToBase ∣_ I.support.compl) := inferInstance
    obtain ⟨y, _⟩ := (I.blowupToBase ∣_ I.support.compl).surjective u
    exact ⟨y⟩
  have hne : Nonempty (I.comap I.blowupToBase).support.compl := by
    obtain ⟨y⟩ := hne_pre
    exact ⟨⟨y.1, hopen.symm ▸ y.2⟩⟩
  have hint1 : IsIntegral (I.blowupToBase ⁻¹ᵁ I.support.compl : Scheme) :=
    isIntegral_of_isOpenImmersion (I.blowupToBase ∣_ I.support.compl)
  have hint2 : IsIntegral ((I.comap I.blowupToBase).support.compl : Scheme) := by
    rw [hopen]
    exact hint1
  exact isIntegral_of_isSchemeTheoreticallyDominant
    (Scheme.Opens.ι (I.comap I.blowupToBase).support.compl)

/-- On an integral scheme, an ideal sheaf `I ≠ ⊥` has a nonempty open disjoint from its
support. -/
theorem exists_nonempty_disjoint_support_of_ne_bot {X : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} (hI : I ≠ ⊥) :
    ∃ U : X.Opens, Nonempty U ∧ Disjoint (U : Set X) (I.support : Set X) := by
  by_contra h
  push Not at h
  apply hI
  apply Scheme.IdealSheafData.ext
  funext U
  by_cases hU : Nonempty U.1
  · refine le_antisymm ?_ bot_le
    intro r hr
    by_contra hr0
    have hVne : Nonempty (X.basicOpen r) := by
      have hfrac : IsFractionRing Γ(X, U.1) X.functionField :=
        functionField_isFractionRing_of_isAffineOpen X U.1 U.2
      have hgen : genericPoint X ∈ U.1 :=
        ((genericPoint_spec X).mem_open_set_iff U.1.isOpen).mpr (by simpa using hU)
      have hgerm : X.presheaf.germ U.1 (genericPoint X) hgen r ≠ 0 := by
        have hinj := IsFractionRing.injective Γ(X, U.1) X.functionField
        exact fun h0 ↦ hr0 (hinj (by rw [map_zero]; exact h0))
      have hmem : genericPoint X ∈ X.basicOpen r := by
        rw [Scheme.mem_basicOpen X r (genericPoint X) hgen]
        exact isUnit_iff_ne_zero.mpr hgerm
      exact ⟨⟨genericPoint X, hmem⟩⟩
    have hnd := h (X.basicOpen r) hVne
    rw [Set.not_disjoint_iff] at hnd
    obtain ⟨x, hxV, hxI⟩ := hnd
    have hmem_zero : x ∈ X.zeroLocus (U := U.1) (I.ideal U) := by
      have hsupp : (I.support : Set X) =
          ⋂ V : X.affineOpens, X.zeroLocus (U := V.1) (I.ideal V) :=
        I.supportSet_eq_iInter_zeroLocus
      rw [hsupp, Set.mem_iInter] at hxI
      exact hxI U
    rw [Scheme.mem_zeroLocus_iff] at hmem_zero
    exact hmem_zero r hr hxV
  · have hemp : (U.1 : Set X) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (fun hne ↦ hU hne.to_subtype)
    have hbot : U.1 = ⊥ := SetLike.coe_injective hemp
    have hsub : Subsingleton Γ(X, U.1) := by
      rw [hbot]
      have hterm := X.sheaf.isTerminalOfEmpty
      have e : Γ(X, ⊥) ≅ CommRingCat.of PUnit :=
        hterm.uniqueUpToIso (CommRingCat.punitIsTerminal)
      exact e.commRingCatIsoToRingEquiv.toEquiv.subsingleton
    exact Subsingleton.elim _ _

/-- The blowup of an integral scheme along any nonzero ideal sheaf is integral. -/
theorem isIntegral_blowup {X : Scheme.{u}} [IsIntegral X] {I : X.IdealSheafData} (hI : I ≠ ⊥) :
    IsIntegral I.blowup := by
  obtain ⟨U, hU, hdisj⟩ := exists_nonempty_disjoint_support_of_ne_bot hI
  exact isIntegral_blowup_of_exists_disjoint I U hdisj

end Integrality

/-! ### Part 2: Effective Cartier Cancellation -/

section CartierCancel

/-- If `I` and `I * J` are effective Cartier ideal sheaves, then `J` is effective Cartier. -/
theorem isEffectiveCartier_of_mul_left {X : Scheme.{u}} {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hIJ : (I * J).IsEffectiveCartier) : J.IsEffectiveCartier := by
  rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
  intro x
  obtain ⟨U₁, hx₁, a, ha_reg, ha_eq⟩ :=
    (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI x
  obtain ⟨U, hUle, hxU, b, hb_reg, hb_eq⟩ := hIJ.exists_eq_span_singleton_le U₁.1 hx₁
  let r1 := (X.presheaf.map (homOfLE hUle).op).hom
  have haU : I.ideal U = Ideal.span {r1 a} := by
    rw [← I.map_ideal (U := U) (V := U₁) hUle, ha_eq, Ideal.map_span, Set.image_singleton]
    rfl
  have ha_regU : IsSMulRegular Γ(X, U.1) (r1 a) := U₁.2.isSMulRegular_map hUle ha_reg
  have hb_mem : b ∈ Ideal.span {r1 a} := by
    rw [← haU]
    have hle : (I * J).ideal U ≤ I.ideal U := by
      change I.ideal U * J.ideal U ≤ I.ideal U
      exact Ideal.mul_le_left (I := I.ideal U) (J := J.ideal U)
    exact hle (hb_eq ▸ Ideal.subset_span rfl)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hb_mem
  have hc_reg : IsSMulRegular Γ(X, U.1) c := by
    intro u v huv
    apply hb_reg
    change b * u = b * v
    have huv' : c * u = c * v := huv
    rw [hc, mul_assoc, mul_assoc, huv']
  refine ⟨U, hxU, c, hc_reg, ?_⟩
  have hmul : Ideal.span {r1 a} * J.ideal U = Ideal.span {r1 a} * Ideal.span {c} := by
    rw [← haU]
    change (I * J).ideal U = I.ideal U * Ideal.span {c}
    rw [hb_eq, haU, hc, Ideal.span_singleton_mul_span_singleton]
  refine le_antisymm ?_ ?_
  · intro y hy
    have hmem : r1 a * y ∈ Ideal.span {r1 a * c} := by
      rw [← Ideal.span_singleton_mul_span_singleton, ← hmul]
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hy
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hmem
    have hyd : y = c * d := ha_regU (by simpa [mul_assoc] using hd)
    exact Ideal.mem_span_singleton.mpr ⟨d, hyd⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have hmem : r1 a * c ∈ Ideal.span {r1 a} * J.ideal U := by
      rw [hmul, Ideal.span_singleton_mul_span_singleton]; exact Ideal.subset_span rfl
    have hsub : ∀ z ∈ Ideal.span {r1 a} * J.ideal U, ∃ y ∈ J.ideal U, z = r1 a * y := by
      intro z hz
      induction hz using Submodule.mul_induction_on' with
      | mem_mul_mem p hp q hq =>
        obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hp
        exact ⟨s * q, J.ideal U |>.mul_mem_left s hq, by ring⟩
      | add x y _ _ hx hy =>
        obtain ⟨u, hu, rfl⟩ := hx
        obtain ⟨v, hv, rfl⟩ := hy
        exact ⟨u + v, add_mem hu hv, by ring⟩
    obtain ⟨y, hy, hyeq⟩ := hsub _ hmem
    have hyc : y = c := ha_regU (by simpa using hyeq.symm)
    exact hyc ▸ hy

end CartierCancel

/-! ### Part 3: Composition of Blowups on Quasi-Compact Locally Noetherian Schemes -/

section BlowupComp

open TauCeti TauCeti.AlgebraicGeometry reesAlgebra

/-- Checking an inequality of ideal sheaves on a cover by open immersions. -/
theorem idealSheaf_le_of_iSup_opensRange_eq_top {X : Scheme.{u}} {I J : X.IdealSheafData}
    {ι : Type*} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcov : ⨆ i, (f i).opensRange = ⊤) (h : ∀ i, I.comap (f i) ≤ J.comap (f i)) :
    I ≤ J := by
  have hpoint : ∀ x : X, ∃ (i : ι) (W : (U i).affineOpens), x ∈ (f i) ''ᵁ W.1 := by
    intro x
    obtain ⟨i, hx⟩ := Opens.mem_iSup.mp (hcov.ge (Set.mem_univ x))
    obtain ⟨u, hu⟩ := hx
    obtain ⟨W, huW⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_eq_top (U i)).ge (Set.mem_univ u))
    exact ⟨i, W, ⟨u, huW, hu⟩⟩
  choose idx W hxW using hpoint
  let V : X → X.affineOpens := fun x ↦
    ⟨f (idx x) ''ᵁ (W x).1, (W x).2.image_of_isOpenImmersion (f (idx x))⟩
  refine Scheme.IdealSheafData.le_of_iSup_eq_top V
    (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxW x⟩) fun x ↦ ?_
  have hle : (I.comap (f (idx x))).ideal (W x) ≤ (J.comap (f (idx x))).ideal (W x) :=
    h (idx x) (W x)
  rw [ideal_comap_of_isOpenImmersion, ideal_comap_of_isOpenImmersion] at hle
  intro r hr
  have hmem : ((f (idx x)).appIso (W x).1).hom r ∈
      (J.ideal (V x)).comap ((f (idx x)).appIso (W x).1).inv.hom := by
    apply hle
    change ((f (idx x)).appIso (W x).1).inv (((f (idx x)).appIso (W x).1).hom r) ∈ I.ideal (V x)
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
    exact hr
  change ((f (idx x)).appIso (W x).1).inv (((f (idx x)).appIso (W x).1).hom r) ∈ J.ideal (V x)
    at hmem
  rwa [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply] at hmem

/-- Monotonicity of multiplication for ideal sheaves. -/
private theorem idealSheaf_mul_le_mul {X : Scheme.{u}} {I₁ I₂ J₁ J₂ : X.IdealSheafData}
    (h₁ : I₁ ≤ I₂) (h₂ : J₁ ≤ J₂) : I₁ * J₁ ≤ I₂ * J₂ :=
  fun U ↦ Ideal.mul_mono (h₁ U) (h₂ U)

/-- A regular element of `R` remains regular in any affine blowup algebra `R[I/b]`. -/
private theorem isSMulRegular_algebraMap_affineBlowup_of_isSMulRegular {R : Type u} [CommRing R]
    {I : Ideal R} {b a : R} (ha : IsSMulRegular R a) :
    IsSMulRegular (I.affineBlowup b (Localization.Away b))
      (algebraMap R (I.affineBlowup b (Localization.Away b)) a) := by
  intro x y hxy
  apply Subtype.ext
  have hval : algebraMap R (Localization.Away b) a * x.1 =
      algebraMap R (Localization.Away b) a * y.1 := congrArg Subtype.val hxy
  obtain ⟨⟨r₁, s₁⟩, hr₁⟩ := IsLocalization.surj (Submonoid.powers b) x.1
  obtain ⟨⟨r₂, s₂⟩, hr₂⟩ := IsLocalization.surj (Submonoid.powers b) y.1
  have hmul : algebraMap R (Localization.Away b) (a * (r₁ * s₂.1)) =
      algebraMap R (Localization.Away b) (a * (r₂ * s₁.1)) := by
    simp only [map_mul]
    calc algebraMap R (Localization.Away b) a *
          (algebraMap R (Localization.Away b) r₁ * algebraMap R (Localization.Away b) s₂.1)
        = (algebraMap R (Localization.Away b) a * x.1) *
            algebraMap R (Localization.Away b) s₁.1 *
              algebraMap R (Localization.Away b) s₂.1 := by
          rw [← hr₁]; ring
      _ = (algebraMap R (Localization.Away b) a * y.1) *
            algebraMap R (Localization.Away b) s₂.1 *
              algebraMap R (Localization.Away b) s₁.1 := by
          rw [hval]; ring
      _ = algebraMap R (Localization.Away b) a *
            (algebraMap R (Localization.Away b) r₂ *
              algebraMap R (Localization.Away b) s₁.1) := by
          rw [← hr₂]; ring
  obtain ⟨c, hc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers b) (Localization.Away b)).mp hmul
  have hc' : c.1 * (r₁ * s₂.1) = c.1 * (r₂ * s₁.1) :=
    ha (by simpa [mul_assoc, mul_left_comm, mul_comm] using hc)
  have heq : algebraMap R (Localization.Away b) (r₁ * s₂.1) =
      algebraMap R (Localization.Away b) (r₂ * s₁.1) :=
    (IsLocalization.eq_iff_exists (Submonoid.powers b) (Localization.Away b)).mpr ⟨c, hc'⟩
  have hs₁ : IsUnit (algebraMap R (Localization.Away b) s₁.1) :=
    IsLocalization.map_units (Localization.Away b) s₁
  have hs₂ : IsUnit (algebraMap R (Localization.Away b) s₂.1) :=
    IsLocalization.map_units (Localization.Away b) s₂
  apply (hs₁.mul hs₂).mul_right_cancel
  calc x.1 * (algebraMap R (Localization.Away b) s₁.1 * algebraMap R (Localization.Away b) s₂.1)
      = algebraMap R (Localization.Away b) (r₁ * s₂.1) := by
        rw [map_mul, ← hr₁]; ring
    _ = algebraMap R (Localization.Away b) (r₂ * s₁.1) := heq
    _ = y.1 * (algebraMap R (Localization.Away b) s₁.1 *
          algebraMap R (Localization.Away b) s₂.1) := by
        rw [map_mul, ← hr₂]; ring

/-- Pulling back an effective Cartier divisor along any blowup preserves the effective Cartier
property. -/
theorem isEffectiveCartier_comap_blowupToBase_of_isEffectiveCartier {X : Scheme.{u}}
    {E K : X.IdealSheafData} (hE : E.IsEffectiveCartier) :
    (E.comap K.blowupToBase).IsEffectiveCartier := by
  rw [isEffectiveCartier_iff_exists_isOpenImmersion]
  intro y
  obtain ⟨⟨U, hU_mem⟩, hxU, a, ha_reg, hEa⟩ :=
    (isEffectiveCartier_iff E).mp hE (K.blowupToBase y)
  have hU : IsAffineOpen U := hU_mem
  have hyU : y ∈ (K.blowupChart hU).opensRange := by
    rw [K.opensRange_blowupChart hU]
    exact hxU
  obtain ⟨z, rfl⟩ := hyU
  have hcov := iSup_opensRange_affineBlowupι (I := K.ideal ⟨U, hU⟩)
    (s := ((↑) : K.ideal ⟨U, hU⟩ → Γ(X, U))) (by rw [Subtype.range_coe, Ideal.span_eq])
  obtain ⟨⟨b, hb⟩, hz⟩ := Opens.mem_iSup.mp (hcov.ge (Set.mem_univ z))
  let B := (K.ideal ⟨U, hU⟩).affineBlowup b (Localization.Away b)
  let ψ : Γ(X, U) ⟶ .of B := CommRingCat.ofHom (algebraMap Γ(X, U) B)
  let φ : Spec (.of B) ⟶ K.blowup := affineBlowupι (Localization.Away b) hb ≫ K.blowupChart hU
  have hcomp : φ ≫ K.blowupToBase = Spec.map ψ ≫ hU.fromSpec := by
    dsimp only [φ, ψ]
    rw [Category.assoc, K.blowupChart_blowupToBase hU, toSpecCoeff_reesAlgebra,
      ← Category.assoc, affineBlowupι_toSpecZero]
  have hregB : IsSMulRegular B (algebraMap Γ(X, U) B a) :=
    isSMulRegular_algebraMap_affineBlowup_of_isSMulRegular ha_reg
  have hregTop : IsSMulRegular Γ(Spec (.of B), ⊤)
      ((Scheme.ΓSpecIso (.of B)).inv (algebraMap Γ(X, U) B a)) := by
    intro x y hxy
    have h1 := congrArg (Scheme.ΓSpecIso (.of B)).hom hxy
    simp only [smul_eq_mul, map_mul, Iso.inv_hom_id_apply] at h1
    have h2 : (Scheme.ΓSpecIso (.of B)).hom x = (Scheme.ΓSpecIso (.of B)).hom y := hregB h1
    have h3 := congrArg (Scheme.ΓSpecIso (.of B)).inv h2
    simpa only [Iso.hom_inv_id_apply] using h3
  have hEfrom : E.comap hU.fromSpec =
      ofIdealTop ((Ideal.span {a}).map (Scheme.ΓSpecIso Γ(X, U)).inv.hom) := by
    rw [E.comap_fromSpec_eq_ofIdealTop hU, hEa]
  refine ⟨Spec (.of B), inferInstance, φ, inferInstance, ?_,
    (Scheme.ΓSpecIso (.of B)).inv (algebraMap Γ(X, U) B a), hregTop, ?_⟩
  · obtain ⟨w, hw⟩ := hz
    exact ⟨w, by change (K.blowupChart hU) (affineBlowupι _ hb w) = _; rw [hw]⟩
  · have hspan : ∀ {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
        (f : R →+* S) (g : S →+* T) (x : R),
        ((Ideal.span {x}).map f).map g = Ideal.span {g (f x)} := by
      intro R S T _ _ _ f g x
      rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    have hspan' := hspan ψ.hom (Scheme.ΓSpecIso (.of B)).inv.hom a
    calc (E.comap K.blowupToBase).comap φ
        = E.comap (φ ≫ K.blowupToBase) := (comap_comp E φ K.blowupToBase).symm
      _ = E.comap (Spec.map ψ ≫ hU.fromSpec) := by rw [hcomp]
      _ = (E.comap hU.fromSpec).comap (Spec.map ψ) := comap_comp E (Spec.map ψ) hU.fromSpec
      _ = (ofIdealTop ((Ideal.span {a}).map (Scheme.ΓSpecIso Γ(X, U)).inv.hom)).comap
            (Spec.map ψ) := by rw [hEfrom]
      _ = ofIdealTop (((Ideal.span {a}).map ψ.hom).map (Scheme.ΓSpecIso (.of B)).inv.hom) :=
            comap_ofIdealTop_map_ΓSpecIso_inv ψ (Ideal.span {a})
      _ = ofIdealTop (Ideal.span {(Scheme.ΓSpecIso (.of B)).inv (algebraMap Γ(X, U) B a)}) :=
            congrArg ofIdealTop hspan'

/-- Global sections of `ofIdealTop I` equal `I`. -/
private theorem ofIdealTop_ideal_top {X : Scheme.{u}} [IsAffine X] (I : Ideal Γ(X, ⊤)) :
    (ofIdealTop I).ideal ⟨⊤, isAffineOpen_top _⟩ = I := by
  rw [ofIdealTop_ideal]
  have hid : (homOfLE (le_refl (⊤ : X.Opens))).op = 𝟙 _ := rfl
  rw [hid, X.presheaf.map_id, CommRingCat.hom_id, Ideal.map_id]

/-- Monotonicity of `ofIdealTop`. -/
private theorem ofIdealTop_le_of_le {X : Scheme.{u}} {I J : Ideal Γ(X, ⊤)} (h : I ≤ J) :
    ofIdealTop I ≤ ofIdealTop J := fun U ↦ by
  rw [ofIdealTop_ideal, ofIdealTop_ideal]
  exact Ideal.map_mono h

/-- Monotonicity of powers of ideal sheaves. -/
private theorem idealSheaf_pow_le_pow {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) :
    ∀ n : ℕ, I ^ n ≤ J ^ n
  | 0 => by rw [pow_zero, pow_zero]
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact idealSheaf_mul_le_mul (idealSheaf_pow_le_pow h n) h

/-- Helper: global sections of an ideal on `Spec R` match `ofIdealTop`. -/
private theorem eq_ofIdealTop_map_ΓSpecIso {R : CommRingCat.{u}} (J : (Spec R).IdealSheafData) :
    J = ofIdealTop (((J.ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso R).hom.hom).map
      (Scheme.ΓSpecIso R).inv.hom) := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]
  ext U : 2
  rw [ofIdealTop_ideal, ← J.map_ideal (U := U) (V := ⟨⊤, isAffineOpen_top _⟩)
    (show U.1 ≤ ⊤ from le_top)]
  rfl

/-- Monotonicity of pushed-forward saturated ideals along any morphism. -/
private theorem map_mul_pow_mono {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.IdealSheafData)
    (K : X.IdealSheafData) {n N : ℕ} (hle : n ≤ N) :
    (K * (L.comap f) ^ n).map f * L ^ (N - n) ≤ (K * (L.comap f) ^ N).map f := by
  rw [le_map_iff_comap_le, comap_mul, comap_pow]
  calc ((K * (L.comap f) ^ n).map f).comap f * (L.comap f) ^ (N - n)
      ≤ (K * (L.comap f) ^ n) * (L.comap f) ^ (N - n) :=
        idealSheaf_mul_le_mul (comap_map_le (K * (L.comap f) ^ n) f) le_rfl
    _ = K * ((L.comap f) ^ n * (L.comap f) ^ (N - n)) := mul_assoc _ _ _
    _ = K * (L.comap f) ^ N := by rw [← pow_add, Nat.add_sub_of_le hle]

/-- On an affine scheme `Y`, if a global section `y` restricts into `E` on `Y.basicOpen f`,
then `f ^ m * y ∈ E(⊤)` for some `m`. -/
private theorem exists_pow_mul_mem_of_mem_comap_basicOpen {Y : Scheme.{u}} [IsAffine Y]
    (E : Y.IdealSheafData) (f y : Γ(Y, ⊤))
    (hy : (Y.basicOpen f).ι.appTop y ∈
      (E.comap (Y.basicOpen f).ι).ideal ⟨⊤, isAffineOpen_top _⟩) :
    ∃ m : ℕ, f ^ m * y ∈ E.ideal ⟨⊤, isAffineOpen_top _⟩ := by
  let W : Y.Opens := Y.basicOpen f
  have hWaff : IsAffineOpen W := (isAffineOpen_top Y).basicOpen f
  have hmem_W' : Y.presheaf.map (homOfLE le_top).op y ∈ E.ideal ⟨W, hWaff⟩ := by
    rw [E.comap_ι_eq_ofIdealTop ⟨W, hWaff⟩, ofIdealTop_ideal_top] at hy
    have hmem2 := Ideal.mem_map_of_mem W.topIso.hom.hom hy
    rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
      Ideal.map_id] at hmem2
    have hcomp_app : W.topIso.hom (W.ι.appTop y) = Y.presheaf.map (homOfLE le_top).op y := by
      rw [← ConcreteCategory.comp_apply]
      have heq : W.ι.appTop ≫ W.topIso.hom = Y.presheaf.map (homOfLE le_top).op := by
        change Y.presheaf.map (homOfLE (x := W.ι ''ᵁ ⊤) le_top).op ≫
          Y.presheaf.map (eqToHom W.ι_image_top.symm).op = _
        rw [← Y.presheaf.map_comp]
        rfl
      rw [heq]
    rwa [hcomp_app] at hmem2
  rw [← E.map_ideal (U := ⟨W, hWaff⟩) (V := ⟨⊤, isAffineOpen_top _⟩)
    (show W ≤ ⊤ from le_top)] at hmem_W'
  have _ : IsLocalization.Away f Γ(Y, W) := (isAffineOpen_top Y).isLocalization_basicOpen f
  have hmem_alg : algebraMap Γ(Y, ⊤) Γ(Y, W) y ∈
      (E.ideal ⟨⊤, isAffineOpen_top _⟩).map (algebraMap Γ(Y, ⊤) Γ(Y, W)) := hmem_W'
  obtain ⟨⟨⟨u0, hu0⟩, ⟨_, m1, rfl⟩⟩, heq⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) Γ(Y, W)).mp hmem_alg
  have heq' : algebraMap Γ(Y, ⊤) Γ(Y, W) (y * f ^ m1) = algebraMap Γ(Y, ⊤) Γ(Y, W) u0 := by
    rw [map_mul]
    exact heq
  obtain ⟨⟨_, m2, rfl⟩, hm2⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(Y, W)).mp heq'
  refine ⟨m2 + m1, ?_⟩
  have hmul : f ^ (m2 + m1) * y = f ^ m2 * u0 := by
    rw [pow_add]; linear_combination hm2
  rw [hmul]
  exact Ideal.mul_mem_left _ _ hu0

/-- Single-overlap denominator clearing on two affine blowup charts `D₊(g)` and `D₊(h)`. -/
private theorem exists_pow_divBy_mul_mem_chart {A : Type u} [CommRing A] {I : Ideal A}
    (E : (Proj (grade I)).IdealSheafData) {g h : A} (hg : g ∈ I) (hh : h ∈ I) {y₀ : A}
    (hyg : algebraMap A (I.affineBlowup g (Localization.Away g)) y₀ ∈
      ((E.comap (affineBlowupι (Localization.Away g) hg)).ideal ⟨⊤, isAffineOpen_top _⟩).map
        (Scheme.ΓSpecIso (.of (I.affineBlowup g (Localization.Away g)))).hom.hom) :
    ∃ m : ℕ,
      (⟨TauCeti.Localization.divBy g h, Ideal.divBy_mem_affineBlowup hg⟩ :
          I.affineBlowup h (Localization.Away h)) ^ m *
        algebraMap A (I.affineBlowup h (Localization.Away h)) y₀ ∈
      ((E.comap (affineBlowupι (Localization.Away h) hh)).ideal ⟨⊤, isAffineOpen_top _⟩).map
        (Scheme.ΓSpecIso (.of (I.affineBlowup h (Localization.Away h)))).hom.hom := by
  set Bg := I.affineBlowup g (Localization.Away g)
  set Bh := I.affineBlowup h (Localization.Away h)
  set ιg : Spec (.of Bg) ⟶ Proj (grade I) := affineBlowupι (Localization.Away g) hg
  set ιh : Spec (.of Bh) ⟶ Proj (grade I) := affineBlowupι (Localization.Away h) hh
  let ψg : CommRingCat.of A ⟶ .of Bg := CommRingCat.ofHom (algebraMap A Bg)
  let ψh : CommRingCat.of A ⟶ .of Bh := CommRingCat.ofHom (algebraMap A Bh)
  have hιgp : ιg ≫ Proj.toSpecCoeff (grade I) = Spec.map ψg := by
    dsimp only [ιg, ψg]
    rw [toSpecCoeff_reesAlgebra, affineBlowupι_toSpecZero]
  have hιhp : ιh ≫ Proj.toSpecCoeff (grade I) = Spec.map ψh := by
    dsimp only [ιh, ψh]
    rw [toSpecCoeff_reesAlgebra, affineBlowupι_toSpecZero]
  let yP : Γ(Proj (grade I), ⊤) :=
    (Proj.toSpecCoeff (grade I)).appTop ((Scheme.ΓSpecIso (.of A)).inv y₀)
  have hyPg : ιg.appTop yP = (Scheme.ΓSpecIso (.of Bg)).inv (algebraMap A Bg y₀) := by
    dsimp only [yP]
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hιgp]
    exact congrArg (fun f ↦ f y₀) (Scheme.ΓSpecIso_inv_naturality ψg).symm
  have hyPh : ιh.appTop yP = (Scheme.ΓSpecIso (.of Bh)).inv (algebraMap A Bh y₀) := by
    dsimp only [yP]
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hιhp]
    exact congrArg (fun f ↦ f y₀) (Scheme.ΓSpecIso_inv_naturality ψh).symm
  let f_gh : Bh := ⟨TauCeti.Localization.divBy g h, Ideal.divBy_mem_affineBlowup hg⟩
  let f' : Γ(Spec (.of Bh), ⊤) := (Scheme.ΓSpecIso (.of Bh)).inv f_gh
  let W : (Spec (.of Bh)).Opens := (Spec (.of Bh)).basicOpen f'
  have hW_eq : W = ιh ⁻¹ᵁ ιg.opensRange := by
    rw [opensRange_affineBlowupι, affineBlowupι_preimage_basicOpen _ hh hg]
    exact AlgebraicGeometry.basicOpen_eq_of_affine (R := .of Bh) f_gh
  have hrange : Set.range (W.ι ≫ ιh) ⊆ Set.range ιg := by
    rintro _ ⟨w, rfl⟩
    have hw' : w.1 ∈ ιh ⁻¹ᵁ ιg.opensRange := hW_eq ▸ w.2
    exact hw'
  let u : W.toScheme ⟶ Spec (.of Bg) := IsOpenImmersion.lift ιg (W.ι ≫ ιh) hrange
  have hu : u ≫ ιg = W.ι ≫ ιh := IsOpenImmersion.lift_fac _ _ _
  have hmem_g : ιg.appTop yP ∈ (E.comap ιg).ideal ⟨⊤, isAffineOpen_top _⟩ := by
    rw [hyPg]
    have hmem1 := Ideal.mem_map_of_mem (Scheme.ΓSpecIso (.of Bg)).inv.hom hyg
    rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
      Ideal.map_id] at hmem1
    exact hmem1
  have hmem_W : W.ι.appTop (ιh.appTop yP) ∈
      ((E.comap ιh).comap W.ι).ideal ⟨⊤, isAffineOpen_top _⟩ := by
    have heq_comap : (E.comap ιh).comap W.ι = (E.comap ιg).comap u := by
      rw [← comap_comp, ← hu, comap_comp]
    have heq_app : W.ι.appTop (ιh.appTop yP) = u.appTop (ιg.appTop yP) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ← hu,
        Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    rw [heq_comap, heq_app, ideal_comap_of_le (E.comap ιg) u
      ⟨⊤, isAffineOpen_top _⟩ ⟨⊤, isAffineOpen_top _⟩ le_top]
    exact Ideal.mem_map_of_mem _ hmem_g
  obtain ⟨m, hm⟩ :=
    exists_pow_mul_mem_of_mem_comap_basicOpen (E.comap ιh) f' (ιh.appTop yP) hmem_W
  refine ⟨m, ?_⟩
  have hmem_Bh := Ideal.mem_map_of_mem (Scheme.ΓSpecIso (.of Bh)).hom.hom hm
  have hmap_eq : (Scheme.ΓSpecIso (.of Bh)).hom.hom (f' ^ m * ιh.appTop yP) =
      f_gh ^ m * algebraMap A Bh y₀ := by
    have h1 : (Scheme.ΓSpecIso (.of Bh)).hom.hom f' = f_gh :=
      (Scheme.ΓSpecIso (.of Bh)).inv_hom_id_apply f_gh
    have h2 : (Scheme.ΓSpecIso (.of Bh)).hom.hom (ιh.appTop yP) = algebraMap A Bh y₀ := by
      rw [hyPh]
      exact (Scheme.ΓSpecIso (.of Bh)).inv_hom_id_apply (algebraMap A Bh y₀)
    have hom_mul_pow : ∀ {R S : Type u} [CommRing R] [CommRing S] (e : R →+* S)
        {x y : R} {n : ℕ} {a b : S}, e x = a → e y = b → e (x ^ n * y) = a ^ n * b := by
      intro R S _ _ e x y n a b hx hy
      rw [map_mul, map_pow, hx, hy]
    exact hom_mul_pow (Scheme.ΓSpecIso (.of Bh)).hom.hom h1 h2
  rwa [hmap_eq] at hmem_Bh

/-- Any affine blowup chart `A[I/g]` of a Noetherian ring `A` is Noetherian. -/
private theorem isNoetherianRing_affineBlowup {A : Type u} [CommRing A] [IsNoetherianRing A]
    {I : Ideal A} {g : A} : IsNoetherianRing (I.affineBlowup g (Localization.Away g)) := by
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian I
  have hgI : ∀ x : t, x.1 ∈ I := fun x ↦ ht ▸ Ideal.subset_span x.2
  let B := I.affineBlowup g (Localization.Away g)
  let gen : t → B := fun x ↦
    ⟨TauCeti.Localization.divBy x.1 g, Ideal.divBy_mem_affineBlowup (hgI x)⟩
  obtain ⟨S, hS⟩ := (Set.finite_range gen).exists_finset_coe
  have hft : Algebra.FiniteType A B := by
    refine ⟨⟨S, ?_⟩⟩
    apply Subalgebra.map_injective (f := B.val) Subtype.val_injective
    have hmaptop : Subalgebra.map B.val (⊤ : Subalgebra A B) = B := by
      ext z
      simp
    rw [AlgHom.map_adjoin, hmaptop, hS]
    have heq : (B : Subalgebra A (Localization.Away g)) =
        Algebra.adjoin A ((fun x ↦ (TauCeti.Localization.divBy x g :
          Localization.Away g)) '' (t : Set A)) :=
      Ideal.affineBlowup_eq_adjoin_of_span_eq ht
    refine Eq.trans ?_ heq.symm
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨gen ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  exact Algebra.FiniteType.isNoetherianRing A B

/-- Single-element clearing: given an ideal sheaf `K'` on `Proj A[It]` and a section `x` of `K'`
on the chart `D₊(g)`, multiplying `x` by a power of `g` lifts to an element `a ∈ A` whose
principal ideal lies in `((K' * L'^n).map p)`. -/
private theorem exists_mul_pow_eq_and_le_map {A : Type u} [CommRing A] {I : Ideal A}
    (t : Finset A) (ht : Ideal.span (t : Set A) = I) (K' : (Proj (grade I)).IdealSheafData)
    (g : t) (x : I.affineBlowup g.1 (Localization.Away g.1))
    (hx : x ∈ ((K'.comap (affineBlowupι (Localization.Away g.1)
        (ht ▸ Ideal.subset_span g.2))).ideal ⟨⊤, isAffineOpen_top _⟩).map
      (Scheme.ΓSpecIso (.of (I.affineBlowup g.1 (Localization.Away g.1)))).hom.hom) :
    ∃ (n : ℕ) (a : A),
      algebraMap A (I.affineBlowup g.1 (Localization.Away g.1)) g.1 ^ n * x =
        algebraMap A (I.affineBlowup g.1 (Localization.Away g.1)) a ∧
      ofIdealTop ((Ideal.span {a}).map (Scheme.ΓSpecIso (.of A)).inv.hom) ≤
        (K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap
          (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom)) ^ n).map
          (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom) := by
  set p := Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom
  set IA : (Spec (.of A)).IdealSheafData := ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  set L' := IA.comap p
  have hgI : ∀ h : t, h.1 ∈ I := fun h ↦ ht ▸ Ideal.subset_span h.2
  let B : t → Type u := fun h ↦ I.affineBlowup h.1 (Localization.Away h.1)
  let ψ : ∀ h : t, CommRingCat.of A ⟶ .of (B h) := fun h ↦
    CommRingCat.ofHom (algebraMap A (B h))
  let ι : ∀ h : t, Spec (.of (B h)) ⟶ Proj (grade I) := fun h ↦
    affineBlowupι (Localization.Away h.1) (hgI h)
  have hcov : ⨆ h : t, (ι h).opensRange = ⊤ :=
    iSup_opensRange_affineBlowupι (s := fun h : t ↦ h.1) (by simpa [Subtype.range_coe] using ht)
  have hιp : ∀ h : t, ι h ≫ p = Spec.map (ψ h) := fun h ↦ by
    dsimp only [ι, p, ψ]
    exact affineBlowupι_toSpecZero _ (hgI h)
  let J : ∀ h : t, Ideal (B h) := fun h ↦
    ((K'.comap (ι h)).ideal ⟨⊤, isAffineOpen_top _⟩).map
      (Scheme.ΓSpecIso (.of (B h))).hom.hom
  have hKLchart : ∀ (h : t) (k : ℕ),
      (K' * L' ^ k).comap (ι h) =
        ofIdealTop ((J h * Ideal.span {algebraMap A (B h) h.1} ^ k).map
          (Scheme.ΓSpecIso (.of (B h))).inv.hom) := by
    intro h k
    rw [comap_mul, eq_ofIdealTop_map_ΓSpecIso (K'.comap (ι h)), comap_pow, ← comap_comp, hιp h,
      comap_ofIdealTop_map_ΓSpecIso_inv (ψ h) I, CommRingCat.hom_ofHom,
      Ideal.map_algebraMap_affineBlowup (hgI h), ← ofIdealTop_pow, ← Ideal.map_pow,
      ← ofIdealTop_mul, ← Ideal.map_mul]
  have hKLideal : ∀ (h : t) (k : ℕ),
      (((K' * L' ^ k).comap (ι h)).ideal ⟨⊤, isAffineOpen_top _⟩).map
          (Scheme.ΓSpecIso (.of (B h))).hom.hom =
        J h * Ideal.span {algebraMap A (B h) h.1} ^ k := by
    intro h k
    rw [hKLchart h k, ofIdealTop_ideal_top, Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id,
      CommRingCat.hom_id, Ideal.map_id]
  obtain ⟨k₀, y₀, _, hxy₀⟩ := (Ideal.mem_affineBlowup_iff (hgI g)).mp x.2
  have hxy₀B : algebraMap A (B g) g.1 ^ k₀ * x = algebraMap A (B g) y₀ := by
    apply Subtype.ext
    simpa [B] using hxy₀
  have hy₀_mem_g :
      algebraMap A (B g) y₀ ∈ J g * Ideal.span {algebraMap A (B g) g.1} ^ k₀ := by
    rw [← hxy₀B, mul_comm (algebraMap A (B g) g.1 ^ k₀) x]
    exact Ideal.mul_mem_mul hx (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k₀)
  have hclear : ∀ h : t, ∃ m : ℕ,
      (⟨TauCeti.Localization.divBy g.1 h.1, Ideal.divBy_mem_affineBlowup (hgI g)⟩ : B h) ^ m *
        algebraMap A (B h) y₀ ∈ J h * Ideal.span {algebraMap A (B h) h.1} ^ k₀ := by
    intro h
    rw [← hKLideal h k₀]
    exact exists_pow_divBy_mul_mem_chart (K' * L' ^ k₀) (hgI g) (hgI h)
      (by rw [hKLideal g k₀]; exact hy₀_mem_g)
  choose m hm using hclear
  let Mmax : ℕ := Finset.univ.sup m
  let a : A := g.1 ^ Mmax * y₀
  refine ⟨k₀ + Mmax, a, ?_, ?_⟩
  · change algebraMap A (B g) g.1 ^ (k₀ + Mmax) * x = algebraMap A (B g) a
    simp only [a, map_mul, map_pow, pow_add]
    rw [mul_comm (algebraMap A (B g) g.1 ^ k₀), mul_assoc, hxy₀B]
  · rw [le_map_iff_comap_le]
    refine idealSheaf_le_of_iSup_opensRange_eq_top ι hcov fun h ↦ ?_
    rw [← comap_comp, hιp h, comap_ofIdealTop_map_ΓSpecIso_inv (ψ h), CommRingCat.hom_ofHom,
      hKLchart h (k₀ + Mmax)]
    apply ofIdealTop_le_of_le
    apply Ideal.map_mono
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    have hle : m h ≤ Mmax := Finset.le_sup (Finset.mem_univ h)
    let f_gh : B h := ⟨TauCeti.Localization.divBy g.1 h.1, Ideal.divBy_mem_affineBlowup (hgI g)⟩
    have hfg : algebraMap A (B h) g.1 = algebraMap A (B h) h.1 * f_gh := by
      apply Subtype.ext
      simp [B, f_gh]
    have ha_eq : algebraMap A (B h) a =
        (f_gh ^ (Mmax - m h) * (f_gh ^ m h * algebraMap A (B h) y₀)) *
          algebraMap A (B h) h.1 ^ Mmax := by
      simp only [a, map_mul, map_pow, hfg, mul_pow]
      have hpow : f_gh ^ Mmax = f_gh ^ (Mmax - m h) * f_gh ^ m h := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow]
      ring
    rw [ha_eq, pow_add, ← mul_assoc]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (hm h))
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) Mmax)

/-- Helper: given a generator `x` of an ideal over `ψ : A ⟶ R` with `ψ(g)^n * x = ψ(a)` and
`(a) ≤ (K' * (IA.comap p)^n).map p`, for `N ≥ n`, `x * ψ(g)^N` lies in the pullback of
`(K' * (IA.comap p)^N).map p` to `R`. -/
private theorem mul_pow_mem_map_of_le_map {A : Type u} [CommRing A] {R : CommRingCat.{u}}
    (ψ : CommRingCat.of A ⟶ R) {P : Scheme.{u}} (p : P ⟶ Spec (.of A)) {I : Ideal A}
    (K' : P.IdealSheafData) {g a : A} (hg : g ∈ I) (x : R) {n N : ℕ} (hle : n ≤ N)
    (ha_eq : ψ.hom g ^ n * x = ψ.hom a)
    (ha_mem : ofIdealTop ((Ideal.span {a}).map (Scheme.ΓSpecIso (.of A)).inv.hom) ≤
      (K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap p) ^ n).map p) :
    x * ψ.hom g ^ N ∈
      ((((K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap p) ^ N).map p).ideal
        ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso (.of A)).hom.hom).map ψ.hom := by
  let IA : (Spec (.of A)).IdealSheafData := ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  let L' := IA.comap p
  have hmono : (K' * L' ^ n).map p * IA ^ (N - n) ≤ (K' * L' ^ N).map p :=
    map_mul_pow_mono p IA K' hle
  have hg_le : ofIdealTop ((Ideal.span {g}).map (Scheme.ΓSpecIso (.of A)).inv.hom) ≤ IA :=
    ofIdealTop_le_of_le (Ideal.map_mono ((Ideal.span_singleton_le_iff_mem I).mpr hg))
  have ha_in_MN : ofIdealTop ((Ideal.span {a * g ^ (N - n)}).map
      (Scheme.ΓSpecIso (.of A)).inv.hom) ≤ (K' * L' ^ N).map p := by
    have hprod : ofIdealTop ((Ideal.span {a * g ^ (N - n)}).map
        (Scheme.ΓSpecIso (.of A)).inv.hom) =
        ofIdealTop ((Ideal.span {a}).map (Scheme.ΓSpecIso (.of A)).inv.hom) *
          (ofIdealTop ((Ideal.span {g}).map (Scheme.ΓSpecIso (.of A)).inv.hom)) ^ (N - n) := by
      rw [← Ideal.span_singleton_mul_span_singleton, Ideal.map_mul, ofIdealTop_mul,
        ← Ideal.span_singleton_pow, Ideal.map_pow, ofIdealTop_pow]
    rw [hprod]
    exact le_trans (idealSheaf_mul_le_mul ha_mem (idealSheaf_pow_le_pow hg_le _)) hmono
  have hmemA : a * g ^ (N - n) ∈
      (((K' * L' ^ N).map p).ideal ⟨⊤, isAffineOpen_top _⟩).map
        (Scheme.ΓSpecIso (.of A)).hom.hom := by
    have htop := ha_in_MN ⟨⊤, isAffineOpen_top _⟩
    rw [ofIdealTop_ideal_top] at htop
    have hmem1 := htop (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
    have hmem2 := Ideal.mem_map_of_mem (Scheme.ΓSpecIso (.of A)).hom.hom hmem1
    have hinv : (Scheme.ΓSpecIso (.of A)).hom.hom ((Scheme.ΓSpecIso (.of A)).inv.hom
        (a * g ^ (N - n))) = a * g ^ (N - n) :=
      (Scheme.ΓSpecIso (.of A)).inv_hom_id_apply (a * g ^ (N - n))
    rwa [hinv] at hmem2
  have hmul_eq : x * ψ.hom g ^ N = ψ.hom (a * g ^ (N - n)) := by
    rw [map_mul, map_pow, ← ha_eq]
    have hpow : ψ.hom g ^ N = ψ.hom g ^ n * ψ.hom g ^ (N - n) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow]
    ring
  rw [hmul_eq]
  exact Ideal.mem_map_of_mem _ hmemA

/-- Chart-level saturation comparison on an opaque affine chart `ι : Spec R ⟶ P` over `Spec A`
on which `I` becomes principal generated by `ψ g`. -/
private theorem comap_mul_pow_le_of_chart {A : Type u} [CommRing A] {R : CommRingCat.{u}}
    (ψ : CommRingCat.of A ⟶ R) {P : Scheme.{u}} (p : P ⟶ Spec (.of A)) (ι : Spec R ⟶ P)
    (hιp : ι ≫ p = Spec.map ψ) {I : Ideal A} {g : A} (hg : g ∈ I)
    (hIB : I.map ψ.hom = Ideal.span {ψ.hom g})
    (K' : P.IdealSheafData) (F : Finset R)
    (hF : Ideal.span (F : Set R) =
      ((K'.comap ι).ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso R).hom.hom)
    (N : ℕ)
    (hgen : ∀ x ∈ F, ∃ (n : ℕ) (a : A), n ≤ N ∧
      ψ.hom g ^ n * x = ψ.hom a ∧
      ofIdealTop ((Ideal.span {a}).map (Scheme.ΓSpecIso (.of A)).inv.hom) ≤
        (K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap p) ^ n).map p) :
    (K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap p) ^ N).comap ι ≤
      (((K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap p) ^ N).map p).comap
        p).comap ι := by
  let IA : (Spec (.of A)).IdealSheafData := ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  let L' := IA.comap p
  let J : Ideal R :=
    ((K'.comap ι).ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso R).hom.hom
  have hKL : (K' * L' ^ N).comap ι =
      ofIdealTop ((J * Ideal.span {ψ.hom g} ^ N).map (Scheme.ΓSpecIso R).inv.hom) := by
    rw [comap_mul, eq_ofIdealTop_map_ΓSpecIso (K'.comap ι), comap_pow, ← comap_comp, hιp,
      comap_ofIdealTop_map_ΓSpecIso_inv ψ I, hIB,
      ← ofIdealTop_pow, ← Ideal.map_pow, ← ofIdealTop_mul, ← Ideal.map_mul]
  have hMN : (((K' * L' ^ N).map p).comap p).comap ι =
      ofIdealTop (((((K' * L' ^ N).map p).ideal ⟨⊤, isAffineOpen_top _⟩).map
        (Scheme.ΓSpecIso (.of A)).hom.hom |>.map ψ.hom).map (Scheme.ΓSpecIso R).inv.hom) := by
    conv_lhs =>
      rw [← comap_comp, hιp, eq_ofIdealTop_map_ΓSpecIso ((K' * L' ^ N).map p),
        comap_ofIdealTop_map_ΓSpecIso_inv ψ]
  rw [hKL, hMN]
  apply ofIdealTop_le_of_le
  apply Ideal.map_mono
  dsimp only [J]
  rw [Ideal.span_singleton_pow, ← hF, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨x, hxF, z, hzpow, rfl⟩
  rcases hzpow with rfl
  obtain ⟨n, a, hle, ha_eq, ha_mem⟩ := hgen x hxF
  exact mul_pow_mem_map_of_le_map ψ p K' hg x hle ha_eq ha_mem

/-- Uniform clearing exponent for a finite subset of elements satisfying a clearing property. -/
private theorem exists_uniform_bound_finset {α : Type*} (F : Finset α)
    (P : α → ℕ → Prop) (hmono : ∀ x {m n}, m ≤ n → P x m → P x n)
    (hex : ∀ x ∈ F, ∃ n : ℕ, P x n) :
    ∃ N : ℕ, ∀ x ∈ F, P x N := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
  | @insert a s _ ih =>
    obtain ⟨n₁, hn₁⟩ := hex a (Finset.mem_insert_self a s)
    obtain ⟨n₂, hn₂⟩ := ih fun x hx ↦ hex x (Finset.mem_insert_of_mem hx)
    refine ⟨max n₁ n₂, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hmono x (le_max_left n₁ n₂) hn₁
    · exact hmono x (le_max_right n₁ n₂) (hn₂ x hxs)

/-- Uniform chart-level saturation on an opaque Noetherian affine chart `ι : Spec R ⟶ P` over
`Spec A`, given pointwise clearing for sections of `K'` on `Spec R`. -/
private theorem exists_uniform_of_chart {A : Type u} [CommRing A] {R : CommRingCat.{u}}
    (hR : IsNoetherianRing R) (ψ : CommRingCat.of A ⟶ R) {P : Scheme.{u}}
    (p : P ⟶ Spec (.of A)) (ι : Spec R ⟶ P) (hιp : ι ≫ p = Spec.map ψ)
    {I : Ideal A} {g : A} (hg : g ∈ I) (hIB : I.map ψ.hom = Ideal.span {ψ.hom g})
    (K' : P.IdealSheafData)
    (hpt : ∀ x ∈ ((K'.comap ι).ideal ⟨⊤, isAffineOpen_top _⟩).map
        (Scheme.ΓSpecIso R).hom.hom,
      ∃ (n : ℕ) (a : A), ψ.hom g ^ n * x = ψ.hom a ∧
        ofIdealTop ((Ideal.span {a}).map (Scheme.ΓSpecIso (.of A)).inv.hom) ≤
          (K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap p) ^ n).map p) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap p) ^ N).comap ι ≤
      (((K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap p) ^ N).map p).comap
        p).comap ι := by
  obtain ⟨F, hF⟩ := (isNoetherianRing_iff.mp hR).noetherian
    (((K'.comap ι).ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso R).hom.hom)
  obtain ⟨N₀, hN₀⟩ := exists_uniform_bound_finset F
    (fun x M ↦ ∃ (n : ℕ) (a : A), n ≤ M ∧ ψ.hom g ^ n * x = ψ.hom a ∧
      ofIdealTop ((Ideal.span {a}).map (Scheme.ΓSpecIso (.of A)).inv.hom) ≤
        (K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap p) ^ n).map p)
    (fun _ _ _ hle ⟨n, a, hn, h1, h2⟩ ↦ ⟨n, a, hn.trans hle, h1, h2⟩)
    (fun x hx ↦ by
      obtain ⟨n, a, h1, h2⟩ := hpt x (by rw [← hF]; exact Ideal.subset_span hx)
      exact ⟨n, n, a, le_rfl, h1, h2⟩)
  refine ⟨N₀, fun N hle ↦
    comap_mul_pow_le_of_chart ψ p ι hιp hg hIB K' F hF N fun x hx ↦ ?_⟩
  obtain ⟨n, a, hn, h1, h2⟩ := hN₀ x hx
  exact ⟨n, a, hn.trans hle, h1, h2⟩

/-- Single-chart saturation on `D₊(g) ⊆ Proj A[It]`: there exists `N₀` such that for all
`N ≥ N₀`, `K' * L'^N` agrees with `((K' * L'^N).map p).comap p` on the chart `D₊(g)`. -/
private theorem exists_pow_le_comap_map_single_chart {A : Type u} [CommRing A] [IsNoetherianRing A]
    {I : Ideal A} (t : Finset A) (ht : Ideal.span (t : Set A) = I)
    (K' : (Proj (grade I)).IdealSheafData) (g : t) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap
        (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom)) ^ N).comap
        (affineBlowupι (Localization.Away g.1) (ht ▸ Ideal.subset_span g.2)) ≤
      (((K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap
        (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom)) ^ N).map
        (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom)).comap
        (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom)).comap
        (affineBlowupι (Localization.Away g.1) (ht ▸ Ideal.subset_span g.2)) := by
  have hg : g.1 ∈ I := ht ▸ Ideal.subset_span g.2
  exact exists_uniform_of_chart
    (R := CommRingCat.of (I.affineBlowup g.1 (Localization.Away g.1)))
    (isNoetherianRing_affineBlowup (A := A) (I := I) (g := g.1))
    (CommRingCat.ofHom (algebraMap A (I.affineBlowup g.1 (Localization.Away g.1))))
    (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom)
    (affineBlowupι (Localization.Away g.1) hg)
    (affineBlowupι_toSpecZero _ hg) hg (Ideal.map_algebraMap_affineBlowup hg) K'
    (exists_mul_pow_eq_and_le_map t ht K' g)

/-- Affine-local blowup saturation: for any ideal `I` in a Noetherian ring `A` and any ideal sheaf
`K'` on `Proj A[It]`, there exists `N : ℕ` such that `K' * L'^N ≤ ((K' * L'^N).map p).comap p`,
where `L'` is the exceptional divisor of `p : Proj A[It] ⟶ Spec A`. -/
private theorem exists_pow_le_comap_map_toSpecZero {A : Type u} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) (K' : (Proj (grade I)).IdealSheafData) :
    ∃ N : ℕ,
      K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap
        (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom)) ^ N ≤
      ((K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap
        (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom)) ^ N).map
        (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom)).comap
        (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom) := by
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian I
  have hgI : ∀ g : t, g.1 ∈ I := fun g ↦ ht ▸ Ideal.subset_span g.2
  have hcov : ⨆ g : t, (affineBlowupι (Localization.Away g.1) (hgI g)).opensRange = ⊤ :=
    iSup_opensRange_affineBlowupι (s := fun g : t ↦ g.1)
      (by simpa [Subtype.range_coe] using ht)
  obtain ⟨N, hN⟩ := exists_uniform_bound_finset (Finset.univ : Finset t)
    (fun (g : t) M ↦ ∀ N : ℕ, M ≤ N →
      (K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap
        (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom)) ^ N).comap
        (affineBlowupι (Localization.Away g.1) (hgI g)) ≤
      (((K' * ((ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap
        (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom)) ^ N).map
        (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom)).comap
        (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom)).comap
        (affineBlowupι (Localization.Away g.1) (hgI g)))
    (fun _ _ _ hle h N hN ↦ h N (hle.trans hN))
    (fun g _ ↦ exists_pow_le_comap_map_single_chart t ht K' g)
  exact ⟨N, idealSheaf_le_of_iSup_opensRange_eq_top
    (fun g : t ↦ affineBlowupι (Localization.Away g.1) (hgI g)) hcov
    (fun g ↦ hN g (Finset.mem_univ g) N le_rfl)⟩

/-- Local blowup saturation over a single affine open `U` of a locally Noetherian scheme `X`. -/
private theorem exists_pow_le_comap_blowupChart {X : Scheme.{u}} [IsLocallyNoetherian X]
    (L : X.IdealSheafData) (K : L.blowup.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U) :
    ∃ n : ℕ,
      (K * (L.comap L.blowupToBase) ^ n).comap (L.blowupChart hU) ≤
        ((((K * (L.comap L.blowupToBase) ^ n).map L.blowupToBase).comap L.blowupToBase).comap
          (L.blowupChart hU)) := by
  have _ : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨n, hn⟩ := exists_pow_le_comap_map_toSpecZero (A := ↑Γ(X, U))
    (L.ideal ⟨U, hU⟩) (K.comap (L.blowupChart hU))
  rw [← toSpecCoeff_reesAlgebra] at hn
  refine ⟨n, ?_⟩
  have hLchart : (L.comap L.blowupToBase).comap (L.blowupChart hU) =
      (ofIdealTop ((L.ideal ⟨U, hU⟩).map
        (Scheme.ΓSpecIso (.of ↑Γ(X, U))).inv.hom)).comap
        (Proj.toSpecCoeff (grade (L.ideal ⟨U, hU⟩))) :=
    L.comap_blowupChart_comap_blowupToBase hU
  have hpb := (L.isPullback_blowupChart_fromSpec hU).flip
  have hsub := (K * (L.comap L.blowupToBase) ^ n).isPullback_subschemeMap_comap L.blowupToBase hpb
  have hMn_fromSpec : ((K * (L.comap L.blowupToBase) ^ n).map L.blowupToBase).comap hU.fromSpec =
      ((K * (L.comap L.blowupToBase) ^ n).comap (L.blowupChart hU)).map
        (Proj.toSpecCoeff (grade (L.ideal ⟨U, hU⟩))) := by
    dsimp only [Scheme.IdealSheafData.map]
    exact (ker_eq_comap_of_isPullback_of_isOpenImmersion hU.fromSpec hsub.flip).symm
  have hLHS : (K * (L.comap L.blowupToBase) ^ n).comap (L.blowupChart hU) =
      K.comap (L.blowupChart hU) *
        ((ofIdealTop ((L.ideal ⟨U, hU⟩).map
          (Scheme.ΓSpecIso (.of ↑Γ(X, U))).inv.hom)).comap
          (Proj.toSpecCoeff (grade (L.ideal ⟨U, hU⟩)))) ^ n := by
    rw [comap_mul, comap_pow, hLchart]
  have hRHS :
      (((K * (L.comap L.blowupToBase) ^ n).map L.blowupToBase).comap L.blowupToBase).comap
        (L.blowupChart hU) =
      (((K * (L.comap L.blowupToBase) ^ n).comap (L.blowupChart hU)).map
        (Proj.toSpecCoeff (grade (L.ideal ⟨U, hU⟩)))).comap
          (Proj.toSpecCoeff (grade (L.ideal ⟨U, hU⟩))) := by
    rw [← comap_comp, L.blowupChart_blowupToBase hU, comap_comp, hMn_fromSpec]
  rw [← hLHS, ← hRHS] at hn
  exact hn

/-- Global blowup saturation on a quasi-compact locally Noetherian scheme: for any ideal sheaf `L`
on `X` and `K` on `L.blowup`, there exists `N : ℕ` such that
`((K * (L.comap π) ^ N).map π).comap π = K * (L.comap π) ^ N`. -/
private theorem exists_map_comap_eq_mul_pow {X : Scheme.{u}} [CompactSpace X]
    [IsLocallyNoetherian X] (L : X.IdealSheafData) (K : L.blowup.IdealSheafData) :
    ∃ N : ℕ, ((K * (L.comap L.blowupToBase) ^ N).map L.blowupToBase).comap L.blowupToBase =
      K * (L.comap L.blowupToBase) ^ N := by
  set π := L.blowupToBase
  let M : ℕ → X.IdealSheafData := fun n ↦ (K * (L.comap π) ^ n).map π
  have hmono : ∀ {n N : ℕ}, n ≤ N → M n * L ^ (N - n) ≤ M N := fun hle ↦
    map_mul_pow_mono π L K hle
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens ↦ (U.1 : Set X)) (fun U ↦ U.1.isOpen) (fun x _ ↦ by
      obtain ⟨U, hU⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))
      exact Set.mem_iUnion.mpr ⟨U, hU⟩)
  have haff : ∀ U : t, IsAffineOpen U.1.1 := fun U ↦ U.1.2
  have hloc : ∀ U : t, ∃ n : ℕ,
      (K * (L.comap π) ^ n).comap (L.blowupChart (haff U)) ≤
        ((M n).comap π).comap (L.blowupChart (haff U)) :=
    fun U ↦ exists_pow_le_comap_blowupChart L K (haff U)
  choose nU hnU using hloc
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ U : t, nU U ≤ N :=
    ⟨Finset.univ.sup nU, fun U ↦ Finset.le_sup (Finset.mem_univ U)⟩
  have hcov : ⨆ U : t, (L.blowupChart (haff U)).opensRange = ⊤ := by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    obtain ⟨U, hUt, hyU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (π y)))
    exact Opens.mem_iSup.mpr
      ⟨⟨U, hUt⟩, by rw [L.opensRange_blowupChart (haff ⟨U, hUt⟩)]; exact hyU⟩
  refine ⟨N, le_antisymm (comap_map_le _ _) ?_⟩
  have comap_mul_pow_split : ∀ {Z W : Scheme.{u}} (f : W ⟶ Z) (A B : Z.IdealSheafData)
      {n₁ n₂ : ℕ}, n₁ ≤ n₂ → (A * B ^ n₂).comap f =
        (A * B ^ n₁).comap f * (B ^ (n₂ - n₁)).comap f := by
    intro Z W f A B n₁ n₂ h
    rw [← comap_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le h]
  have comap_comap_mul_pow : ∀ {Z W V : Scheme.{u}} (f : V ⟶ W) (g : W ⟶ Z)
      (A B : Z.IdealSheafData) (k : ℕ),
      (A.comap g).comap f * ((B.comap g) ^ k).comap f = ((A * B ^ k).comap g).comap f := by
    intro Z W V f g A B k
    rw [comap_mul, comap_pow, comap_mul, comap_pow, comap_pow]
  refine idealSheaf_le_of_iSup_opensRange_eq_top (fun U : t ↦ L.blowupChart (haff U)) hcov
    fun U ↦ ?_
  have hle : nU U ≤ N := hN U
  have h1 := comap_mul_pow_split (L.blowupChart (haff U)) K (L.comap π) hle
  have h2 : (K * (L.comap π) ^ nU U).comap (L.blowupChart (haff U)) *
        ((L.comap π) ^ (N - nU U)).comap (L.blowupChart (haff U)) ≤
      ((M (nU U)).comap π).comap (L.blowupChart (haff U)) *
        ((L.comap π) ^ (N - nU U)).comap (L.blowupChart (haff U)) :=
    idealSheaf_mul_le_mul (hnU U) le_rfl
  have h3 := comap_comap_mul_pow (L.blowupChart (haff U)) π (M (nU U)) L (N - nU U)
  have h4 : ((M (nU U) * L ^ (N - nU U)).comap π).comap (L.blowupChart (haff U)) ≤
      ((M N).comap π).comap (L.blowupChart (haff U)) :=
    comap_mono _ (comap_mono _ (hmono hle))
  exact le_trans h1.le (le_trans h2 (le_trans h3.le h4))

/-- **Composition of blowups** on a quasi-compact locally Noetherian scheme:
if `L` is an ideal sheaf on `X` and `K` is an ideal sheaf on `L.blowup`, then there exist `N : ℕ`
and an ideal sheaf `M` on `X` (specifically
`M = (K * (L.comap L.blowupToBase) ^ N).map L.blowupToBase`) such that:
1. `M.comap L.blowupToBase = K * (L.comap L.blowupToBase) ^ N`,
2. there is an isomorphism `e : K.blowup ≅ (L * M).blowup` commuting with the maps to `X`,
3. any open `U ⊆ X` avoiding `L.support` whose preimage avoids `K.support` also avoids
   `(L * M).support`. -/
theorem exists_iso_blowup_comp {X : Scheme.{u}} [CompactSpace X] [IsLocallyNoetherian X]
    (L : X.IdealSheafData) (K : L.blowup.IdealSheafData) :
    ∃ (N : ℕ) (M : X.IdealSheafData) (e : K.blowup ≅ (L * M).blowup),
      M.comap L.blowupToBase = K * (L.comap L.blowupToBase) ^ N ∧
      e.hom ≫ (L * M).blowupToBase = K.blowupToBase ≫ L.blowupToBase ∧
      (∀ U : X.Opens, Disjoint (U : Set X) (L.support : Set X) →
        Disjoint (L.blowupToBase ⁻¹ᵁ U : Set L.blowup) (K.support : Set L.blowup) →
        Disjoint (U : Set X) ((L * M).support : Set X)) := by
  set π := L.blowupToBase
  obtain ⟨N, hMeq⟩ := exists_map_comap_eq_mul_pow L K
  let M : ℕ → X.IdealSheafData := fun n ↦ (K * (L.comap π) ^ n).map π
  -- Build the isomorphism `K.blowup ≅ (L * M N).blowup` over `X`.
  set q := K.blowupToBase
  have hLqπ : (L.comap (q ≫ π)).IsEffectiveCartier := by
    rw [comap_comp]
    exact isEffectiveCartier_comap_blowupToBase_of_isEffectiveCartier
      L.isEffectiveCartier_comap_blowupToBase
  have hLMqπ : ((L * M N).comap (q ≫ π)).IsEffectiveCartier := by
    rw [comap_mul, comap_comp (M N) q π, hMeq, comap_mul, comap_pow, ← comap_comp]
    exact isEffectiveCartier_mul hLqπ
      (isEffectiveCartier_mul K.isEffectiveCartier_comap_blowupToBase
        (isEffectiveCartier_pow hLqπ N))
  let f : K.blowup ⟶ (L * M N).blowup := (L * M N).blowupLift (q ≫ π) hLMqπ
  have hf : f ≫ (L * M N).blowupToBase = q ≫ π := (L * M N).blowupLift_blowupToBase _ _
  let g₀ : (L * M N).blowup ⟶ L.blowup := L.blowupMulFst (M N)
  have hg₀ : g₀ ≫ π = (L * M N).blowupToBase := L.blowupMulFst_blowupToBase (M N)
  have hL_g₀ : (L.comap (L * M N).blowupToBase).IsEffectiveCartier :=
    L.isEffectiveCartier_comap_blowupToBase_mul_left (M N)
  have hM_g₀ : ((M N).comap (L * M N).blowupToBase).IsEffectiveCartier :=
    L.isEffectiveCartier_comap_blowupToBase_mul_right (M N)
  have hK_g₀ : (K.comap g₀).IsEffectiveCartier := by
    have hprod_eq : (L.comap (L * M N).blowupToBase) ^ N * K.comap g₀ =
        (M N).comap (L * M N).blowupToBase := by
      calc (L.comap (L * M N).blowupToBase) ^ N * K.comap g₀
          = K.comap g₀ * (L.comap (L * M N).blowupToBase) ^ N := mul_comm _ _
        _ = K.comap g₀ * (L.comap (g₀ ≫ π)) ^ N :=
            congrArg (fun u ↦ K.comap g₀ * (L.comap u) ^ N) hg₀.symm
        _ = (K * (L.comap π) ^ N).comap g₀ := by rw [comap_mul, comap_pow, comap_comp]
        _ = ((M N).comap π).comap g₀ := by rw [hMeq]
        _ = (M N).comap (g₀ ≫ π) := (comap_comp (M N) g₀ π).symm
        _ = (M N).comap (L * M N).blowupToBase := by rw [hg₀]
    exact isEffectiveCartier_of_mul_left (isEffectiveCartier_pow hL_g₀ N) (hprod_eq ▸ hM_g₀)
  let g : (L * M N).blowup ⟶ K.blowup := K.blowupLift g₀ hK_g₀
  have hg : g ≫ q = g₀ := K.blowupLift_blowupToBase _ _
  have hfgq : (f ≫ g) ≫ q = 𝟙 K.blowup ≫ q := by
    have hcompL : ((f ≫ g) ≫ q) ≫ π = (𝟙 K.blowup ≫ q) ≫ π := by
      calc ((f ≫ g) ≫ q) ≫ π
          = f ≫ ((g ≫ q) ≫ π) := by simp only [Category.assoc]
        _ = f ≫ (L * M N).blowupToBase := by rw [hg, hg₀]
        _ = (𝟙 K.blowup ≫ q) ≫ π := by rw [hf, Category.id_comp]
    refine L.blowup_hom_ext hcompL ?_
    rw [hcompL, Category.id_comp]
    exact hLqπ
  have hfg : f ≫ g = 𝟙 K.blowup := by
    refine K.blowup_hom_ext hfgq ?_
    rw [hfgq, Category.id_comp]
    exact K.isEffectiveCartier_comap_blowupToBase
  have hgf : g ≫ f = 𝟙 (L * M N).blowup := by
    have hcompLM : (g ≫ f) ≫ (L * M N).blowupToBase =
        𝟙 (L * M N).blowup ≫ (L * M N).blowupToBase := by
      rw [Category.assoc, hf, ← Category.assoc, hg, hg₀, Category.id_comp]
    refine (L * M N).blowup_hom_ext hcompLM ?_
    rw [hcompLM, Category.id_comp]
    exact (L * M N).isEffectiveCartier_comap_blowupToBase
  refine ⟨N, M N, ⟨f, g, hfg, hgf⟩, hMeq, hf, ?_⟩
  intro U hUL hUK
  rw [support_mul, Closeds.coe_sup, Set.disjoint_union_right]
  refine ⟨hUL, ?_⟩
  have hsupp : ((M N).support : Set X) =
      closure (π '' ((K * (L.comap π) ^ N).support : Set _)) := by
    simp [M]
  rw [hsupp]
  refine Set.disjoint_left.mpr fun x hxU hxcl ↦ ?_
  have hsub : π '' ((K * (L.comap π) ^ N).support : Set _) ⊆ (U : Set X)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ hyU
    have hy' : y ∈ (K * (L.comap π) ^ N).support := hy
    rw [support_mul] at hy'
    rcases hy' with hyK | hyL
    · exact Set.disjoint_left.mp hUK hyU hyK
    · have hyL' : y ∈ (L.comap π).support := by
        cases N with
        | zero =>
          have h1 : (L.comap π) ^ 0 = ⊤ := pow_zero _
          rw [h1, support_top] at hyL
          exact False.elim hyL
        | succ m =>
          have hle : (L.comap π) ^ (m + 1) ≤ L.comap π := by
            rw [pow_succ]
            exact fun V ↦ Ideal.mul_le_right (I := ((L.comap π) ^ m).ideal V)
              (J := (L.comap π).ideal V)
          exact support_antitone hle hyL
      rw [support_comap] at hyL'
      exact Set.disjoint_left.mp hUL hyU hyL'
  exact closure_minimal hsub U.isOpen.isClosed_compl hxcl hxU

end BlowupComp

end AlgebraicGeometry
