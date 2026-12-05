module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveProjective
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveWeilCurve
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.FiberMultiplicity
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperProjection

import PaperLib.AlgebraicGeometry.Cohomology.ProperFiniteness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.GraphCompactification
import PaperLib.AlgebraicGeometry.Variety.AffineProper
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.Topology.KrullDimension.Irreducible


/-!
# Separated Basepoint-Free Pairs and Projective-Line Helpers on Curve Models

Establishes:
1. Properness special-fiber covering (`opens_eq_top_of_specialFiber_subset`).
2. Special-fiber curve geometry: closed points avoiding a finite set
   (`exists_closedPoint_avoiding_finset`), finiteness of closed subsets avoiding the generic
   point (`finite_of_isClosed_not_mem_genericPoint`), and specialization from maximal
   special-fiber points (`exists_maximal_specialFiber_specializes`).
3. Antichain ample-section separation (`exists_forall_ge_section_nonvanishing_on_antichain`) and
   separated basepoint-free pairs `(s₀, s₁)` on projective curve models
   (`exists_separated_basepointFree_pair`).
4. Curve degree and projective-line base-change helpers: identification of 1-fold Snapper
   intersection numbers with Euler degree (`snapperIntersection_one_eq_eulerDegree`), base change
   of `ℙ¹` (`baseChangeProjMap`, `isPullback_baseChangeProjMap`,
   `pullback_baseChangeProjMap_twistingSheaf`), and the Gauss point specification on `ℙ¹_{K°}`
   (`projectiveLine_gaussPoint_spec`).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open AlgebraicGeometry.CurveWeilCurve AlgebraicGeometry.FiberMultiplicity
open AlgebraicGeometry.GraphCompactification
open scoped TensorProduct

namespace AlgebraicGeometry.CurveDegree

section SpecialFiberGeometry

/-- If `U` is an open subset of a scheme `𝒴` proper over `Spec R` (`R` local) that contains the
entire special fiber over `closedPoint R`, then `U = ⊤`. -/
theorem opens_eq_top_of_specialFiber_subset {R : Type u} [CommRing R] [IsLocalRing R]
    {𝒴 : Scheme.{u}} [𝒴.Over (Spec (.of R))] [IsProper (𝒴 ↘ Spec (.of R))]
    {U : 𝒴.Opens}
    (hsub : ∀ y : 𝒴, (𝒴 ↘ Spec (.of R)) y = IsLocalRing.closedPoint R → y ∈ U) :
    U = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  by_contra hyU
  let p := 𝒴 ↘ Spec (.of R)
  have hcl_map : IsClosedMap p.base := p.isClosedMap
  let Z : Set 𝒴 := (U : Set 𝒴)ᶜ
  have hZ_closed : IsClosed Z := U.isOpen.isClosed_compl
  have himg_closed : IsClosed (p '' Z) := hcl_map Z hZ_closed
  have hpy_mem : p y ∈ p '' Z := ⟨y, hyU, rfl⟩
  have hs_mem : IsLocalRing.closedPoint R ∈ p '' Z := by
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp himg_closed
    have hpy_mem' : p y ∈ PrimeSpectrum.zeroLocus (I : Set R) := hI ▸ hpy_mem
    erw [PrimeSpectrum.mem_zeroLocus] at hpy_mem'
    have hle : (I : Set R) ⊆ (IsLocalRing.closedPoint R).asIdeal :=
      hpy_mem'.trans (IsLocalRing.le_maximalIdeal (p y).isPrime.ne_top)
    rw [hI]
    erw [PrimeSpectrum.mem_zeroLocus]
    exact hle
  obtain ⟨z, hzZ, hzp⟩ := hs_mem
  exact hzZ (hsub z hzp)

lemma closed_singleton_of_ne_genericPoint {κ : Type u} [Field κ] {V : Scheme.{u}}
    [V.Over (Spec (.of κ))] [IsIntegral V] [LocallyOfFiniteType (V ↘ Spec (.of κ))]
    (hdim : V.varietyDim κ = 1) {v : V} (hv : v ≠ genericPoint V) :
    IsClosed ({v} : Set V) := by
  rw [← closure_eq_iff_isClosed]
  apply subset_antisymm _ subset_closure
  intro w hw
  by_contra hwv
  have hvw : v ⤳ w := specializes_iff_mem_closure.mpr hw
  have hgv : genericPoint V ⤳ v := genericPoint_specializes v
  let cw : IrreducibleCloseds V := ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
  let cv : IrreducibleCloseds V := ⟨closure {v}, isIrreducible_singleton.closure, isClosed_closure⟩
  let cg : IrreducibleCloseds V :=
    ⟨closure {genericPoint V}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hchain1 : cw < cv := by
    refine lt_of_le_of_ne
      ((isClosed_closure.closure_subset_iff).mpr (Set.singleton_subset_iff.mpr hw)) ?_
    intro heq
    have hv_cl : v ∈ closure {w} := by
      have : v ∈ (cw : Set V) := by
        have hmem : v ∈ (cv : Set V) := subset_closure rfl
        rwa [← heq] at hmem
      exact this
    exact hwv (hvw.antisymm (specializes_iff_mem_closure.mpr hv_cl)).eq.symm
  have hchain2 : cv < cg := by
    refine lt_of_le_of_ne
      ((isClosed_closure.closure_subset_iff).mpr
        (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hgv))) ?_
    intro heq
    have hg_cl : genericPoint V ∈ closure {v} := by
      have : genericPoint V ∈ (cv : Set V) := by
        have hmem : genericPoint V ∈ (cg : Set V) := subset_closure rfl
        rwa [← heq] at hmem
      exact this
    exact hv (hgv.antisymm (specializes_iff_mem_closure.mpr hg_cl)).eq.symm
  have hkd1 : topologicalKrullDim V = (1 : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hdim]; rfl
  have hle_one : ∀ c : IrreducibleCloseds V, Order.height c ≤ (1 : ℕ∞) := fun c ↦ by
    have hkd_le : (Order.height c : WithBot ℕ∞) ≤ topologicalKrullDim V :=
      Order.height_le_krullDim c
    rw [hkd1] at hkd_le
    exact WithBot.coe_le_coe.mp hkd_le
  have hlt_top : ∀ c : IrreducibleCloseds V, Order.height c < ⊤ := fun c ↦
    lt_of_le_of_lt (hle_one c) (by decide)
  have hlt1 : Order.height cw < Order.height cv := Order.height_strictMono hchain1 (hlt_top cw)
  have hlt2 : Order.height cv < Order.height cg := Order.height_strictMono hchain2 (hlt_top cv)
  obtain ⟨nw, hnw⟩ := WithTop.ne_top_iff_exists.mp (hlt_top cw).ne
  obtain ⟨nv, hnv⟩ := WithTop.ne_top_iff_exists.mp (hlt_top cv).ne
  obtain ⟨ng, hng⟩ := WithTop.ne_top_iff_exists.mp (hlt_top cg).ne
  have hng1 : ng ≤ 1 := by
    have := hle_one cg; rw [← hng] at this; exact WithTop.coe_le_coe.mp this
  have h12 : nw < nv := by rw [← hnw, ← hnv] at hlt1; exact WithTop.coe_lt_coe.mp hlt1
  have h23 : nv < ng := by rw [← hnv, ← hng] at hlt2; exact WithTop.coe_lt_coe.mp hlt2
  omega

/-- On an integral `κ`-variety `V` of dimension `1`, for any finite set `F` of closed points,
there exists a closed point `y ∈ V` with `y ∉ F`. -/
theorem exists_closedPoint_avoiding_finset {κ : Type u} [Field κ] {V : Scheme.{u}}
    [V.Over (Spec (.of κ))] [IsIntegral V] [LocallyOfFiniteType (V ↘ Spec (.of κ))]
    (hdim : V.varietyDim κ = 1) (F : Finset V)
    (hF : ∀ x ∈ F, IsClosed ({x} : Set V)) :
    ∃ y : V, IsClosed ({y} : Set V) ∧ y ∉ F := by
  let Z : Set V := ⋃ x ∈ F, ({x} : Set V)
  have hZ_closed : IsClosed Z := isClosed_biUnion_finset hF
  let U : V.Opens := ⟨Zᶜ, hZ_closed.isOpen_compl⟩
  have hgenU : genericPoint V ∈ U := by
    change genericPoint V ∉ Z
    simp only [Z, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, not_exists, not_and]
    intro x hxF hx_eq
    have hcl : IsClosed ({genericPoint V} : Set V) := hx_eq ▸ hF x hxF
    have huniv : ({genericPoint V} : Set V) = Set.univ := by
      rw [← hcl.closure_eq, genericPoint_spec V]
    have hsub : Subsingleton V := ⟨fun a b ↦ by
      have ha : a ∈ ({genericPoint V} : Set V) := huniv.symm ▸ Set.mem_univ a
      have hb : b ∈ ({genericPoint V} : Set V) := huniv.symm ▸ Set.mem_univ b
      exact ha.trans hb.symm⟩
    have h0 : V.varietyDim κ = 0 := (Scheme.varietyDim_eq_zero_iff_subsingleton κ).mpr hsub
    omega
  obtain ⟨_, ⟨W, _, rfl⟩, hgenW, hWU⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open hgenU U.isOpen
  by_cases hex : ∃ w ∈ (W : V.Opens), w ≠ genericPoint V
  · obtain ⟨w, hwW, hw_ne⟩ := hex
    refine ⟨w, closed_singleton_of_ne_genericPoint hdim hw_ne, fun hwF ↦ ?_⟩
    exact hWU hwW (Set.mem_iUnion₂.mpr ⟨w, hwF, Set.mem_singleton w⟩)
  · push Not at hex
    let W' : V.Opens := W
    have _ : Nonempty W'.toScheme := ⟨⟨genericPoint V, hgenW⟩⟩
    have hW_sub : Subsingleton W'.toScheme := ⟨fun a b ↦ Subtype.ext
      ((hex a.1 a.2).trans (hex b.1 b.2).symm)⟩
    have _ : IsIntegral W'.toScheme := isIntegral_of_isOpenImmersion W'.ι
    have _ : LocallyOfFiniteType (W'.toScheme ↘ Spec (.of κ)) := by
      rw [← (inferInstance : W'.ι.IsOver (Spec (.of κ))).1]; infer_instance
    have hW0 : W'.toScheme.varietyDim κ = 0 :=
      (Scheme.varietyDim_eq_zero_iff_subsingleton κ).mpr hW_sub
    have _ : IsIso W'.ι.functionFieldMap := isIso_functionFieldMap_of_isOpenImmersion W'.ι
    have hbij : Function.Bijective (W'.ι.functionFieldAlgHom κ) :=
      let hb := ConcreteCategory.bijective_of_isIso W'.ι.functionFieldMap
      ⟨fun a b hab ↦ hb.1 (by simpa [Scheme.Hom.functionFieldAlgHom_apply] using hab),
       fun y ↦ ⟨(hb.2 y).choose,
         (Scheme.Hom.functionFieldAlgHom_apply κ W'.ι _).trans (hb.2 y).choose_spec⟩⟩
    let eff : V.functionField ≃ₐ[κ] W'.toScheme.functionField :=
      AlgEquiv.ofBijective (W'.ι.functionFieldAlgHom κ) hbij
    have hW1 : (W'.toScheme.varietyDim κ : Cardinal) = (V.varietyDim κ : Cardinal) := by
      rw [Scheme.cast_varietyDim_eq_trdeg_functionField κ,
        Scheme.cast_varietyDim_eq_trdeg_functionField κ]
      exact eff.symm.trdeg_eq
    rw [hW0, hdim] at hW1
    exact absurd (Nat.cast_injective hW1) zero_ne_one

/-- On an integral proper `κ`-curve `V`, every closed subset avoiding `genericPoint V` is finite
(and consists of closed points). -/
theorem finite_of_isClosed_not_mem_genericPoint {κ : Type u} [Field κ] {V : Scheme.{u}}
    [V.Over (Spec (.of κ))] [IsIntegral V] [IsProper (V ↘ Spec (.of κ))]
    (hdim : V.varietyDim κ = 1) {Z : Set V} (hZc : IsClosed Z) (hgen : genericPoint V ∉ Z) :
    Z.Finite := by
  have _ : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (V ↘ Spec (.of κ))
  have _ : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (V ↘ Spec (.of κ))
  have _ : IsNoetherian V := IsNoetherian.mk
  have _ : NoetherianSpace V := inferInstance
  have _ : NoetherianSpace Z := inferInstance
  have hfin_comp : (irreducibleComponents Z).Finite := NoetherianSpace.finite_irreducibleComponents
  have hunion : Z = ⋃ c ∈ irreducibleComponents Z, ((↑) '' c : Set V) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    have hsu : (⟨x, hx⟩ : Z) ∈ ⋃₀ irreducibleComponents Z := by
      rw [sUnion_irreducibleComponents]; exact Set.mem_univ _
    obtain ⟨c, hc, hx_c⟩ := Set.mem_sUnion.mp hsu
    exact ⟨c, hc, hx, hx_c⟩
  rw [hunion]
  refine hfin_comp.biUnion fun c hc ↦ ?_
  have hc_irr : IsIrreducible c := hc.1
  have hc_clZ : IsClosed c := (hc.eq_of_le hc_irr.closure subset_closure) ▸ isClosed_closure
  let cV : Set V := (↑) '' c
  have hcV_irr : IsIrreducible cV := hc_irr.image _ continuous_subtype_val.continuousOn
  have hcV_cl : IsClosed cV := hZc.isClosedEmbedding_subtypeVal.isClosedMap c hc_clZ
  have hcV_ne : cV ≠ Set.univ := fun heq ↦ hgen <| by
    have : genericPoint V ∈ cV := heq ▸ Set.mem_univ _
    obtain ⟨y, _, hy⟩ := this
    exact hy ▸ y.2
  have hlt : topologicalKrullDim cV < topologicalKrullDim V :=
    hcV_cl.topologicalKrullDim_lt hcV_ne (Scheme.topologicalKrullDim_ne_top κ)
  rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hdim] at hlt
  have _ : IrreducibleSpace cV := Subtype.irreducibleSpace hcV_irr
  obtain ⟨t, ht⟩ := hcV_irr.nonempty
  have hne_irr : Nonempty (IrreducibleCloseds cV) :=
    ⟨⟨closure {⟨t, ht⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have hnonneg : 0 ≤ topologicalKrullDim cV := Order.krullDim_nonneg_iff.mpr hne_irr
  have hle0 : topologicalKrullDim cV ≤ 0 := by
    cases h : topologicalKrullDim cV with
    | bot => exact bot_le
    | coe x =>
      cases hx : x with
      | top => simp [h, hx] at hlt
      | coe m =>
        have hlt_m : (m : ℕ) < 1 := by
          rw [h, hx] at hlt; exact Nat.cast_lt.mp (WithBot.coe_lt_coe.mp hlt)
        have hm0 : m = 0 := by omega
        rw [hm0]; rfl
  have hsub : Subsingleton cV :=
    TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp (le_antisymm hle0 hnonneg)
  exact Set.Subsingleton.finite fun a ha b hb ↦ congrArg Subtype.val (hsub.elim ⟨a, ha⟩ ⟨b, hb⟩)

/-- Every point `z` in the special fiber of a quasi-compact `K°`-scheme locally of finite type
over `Spec K°` is a specialization of a maximal special-fiber point `ξ`. -/
theorem exists_maximal_specialFiber_specializes (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [QuasiCompact (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    [LocallyOfFiniteType (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    {z : 𝒳} (hz : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) :
    ∃ ξ : 𝒳, (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
        IsLocalRing.closedPoint (NormedField.valuationSubring K) ∧
      Maximal (fun w : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) w =
        IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ ∧
      z ∈ closure ({ξ} : Set 𝒳) := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let p𝒳 := 𝒳 ↘ Spec (.of R)
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let 𝒳s := pullback p𝒳 iκ
  let fst : 𝒳s ⟶ 𝒳 := pullback.fst p𝒳 iκ
  let snd : 𝒳s ⟶ Spec (.of κ) := pullback.snd p𝒳 iκ
  have _ : IsLocallyNoetherian 𝒳s := LocallyOfFiniteType.isLocallyNoetherian snd
  have _ : CompactSpace 𝒳s := QuasiCompact.compactSpace_of_compactSpace snd
  have _ : IsNoetherian 𝒳s := {}
  have hrange_iκ : Set.range iκ = {(IsLocalRing.closedPoint R : Spec (.of R))} := by
    ext x
    have hbot : ∀ q : Spec (.of κ), q.asIdeal = ⊥ := fun q ↦
      Ideal.ext fun a ↦ ⟨fun ha ↦ by_contra fun ha0 ↦
        q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
          (by simpa [inv_mul_cancel₀ (show (a : κ) ≠ 0 from ha0)] using
            q.asIdeal.mul_mem_left (a : κ)⁻¹ ha)),
        fun ha ↦ by rw [Ideal.mem_bot.mp ha]; exact q.asIdeal.zero_mem⟩
    constructor
    · rintro ⟨q, rfl⟩
      change iκ q = (IsLocalRing.closedPoint R : Spec (.of R))
      apply PrimeSpectrum.ext
      change Ideal.comap (IsLocalRing.residue R) q.asIdeal = IsLocalRing.maximalIdeal R
      rw [hbot q, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
    · intro hx
      change x = (IsLocalRing.closedPoint R : Spec (.of R)) at hx
      refine ⟨genericPoint (Spec (.of κ)), ?_⟩
      rw [hx]
      apply PrimeSpectrum.ext
      change Ideal.comap (IsLocalRing.residue R) (genericPoint (Spec (.of κ))).asIdeal =
        IsLocalRing.maximalIdeal R
      rw [hbot _, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
  have hrange : Set.range fst = {w : 𝒳 | p𝒳 w = IsLocalRing.closedPoint R} := by
    rw [Scheme.Pullback.range_fst, hrange_iκ]
    rfl
  obtain ⟨z', rfl⟩ : z ∈ Set.range fst := hrange.symm ▸ hz
  have hsu : z' ∈ ⋃₀ irreducibleComponents 𝒳s := by
    rw [sUnion_irreducibleComponents]; exact Set.mem_univ z'
  obtain ⟨c, hc, hz'_c⟩ := Set.mem_sUnion.mp hsu
  have hc_cl : IsClosed c := (hc.eq_of_le hc.1.closure subset_closure) ▸ isClosed_closure
  obtain ⟨ξ', hξ'⟩ := QuasiSober.sober hc.1 hc_cl
  have hfst_ξ' : p𝒳 (fst ξ') = IsLocalRing.closedPoint R :=
    (Set.ext_iff.mp hrange (fst ξ')).mp ⟨ξ', rfl⟩
  refine ⟨fst ξ', hfst_ξ', ⟨hfst_ξ', fun w hw hle ↦ ?_⟩, ?_⟩
  · obtain ⟨w', rfl⟩ : w ∈ Set.range fst := hrange.symm ▸ hw
    have hspec : fst w' ⤳ fst ξ' := Scheme.le_iff_specializes.mp hle
    have hspec' : w' ⤳ ξ' := fst.isClosedEmbedding.isEmbedding.isInducing.specializes_iff.mp hspec
    have hcl_sub : c ⊆ closure ({w'} : Set 𝒳s) := by
      rw [← hξ']
      exact isClosed_closure.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hspec'))
    have hceq : closure ({w'} : Set 𝒳s) = c :=
      (hc.eq_of_le isIrreducible_singleton.closure hcl_sub).symm
    have hw'c : w' ∈ closure ({ξ'} : Set 𝒳s) := by
      rw [hξ', ← hceq]; exact subset_closure rfl
    have heq' : w' = ξ' := (hspec'.antisymm (specializes_iff_mem_closure.mpr hw'c)).eq
    rw [heq']
  · have hmem_cl : z' ∈ closure ({ξ'} : Set 𝒳s) := by rwa [hξ']
    simpa [Set.image_singleton] using
      image_closure_subset_closure_image fst.continuous ⟨z', hmem_cl, rfl⟩

end SpecialFiberGeometry

section BasepointFreeConstruction

/-- Antichain ample-section separation: if `W₀ : Finset 𝒳` satisfies `ξ ∉ closure {ξ'}` for all
distinct `ξ, ξ' ∈ W₀`, and `A` is ample on `𝒳`, then for all sufficiently large `m`, `A^{⊗ m} ⊗ F`
admits a global section nonvanishing at every point of `W₀`. -/
theorem exists_forall_ge_section_nonvanishing_on_antichain {Y : Scheme.{u}}
    (A F : InvertibleSheaf Y) (hA : (LineBundleClass.mk A).IsAmple)
    (W₀ : Finset Y) (hanti : ∀ ξ ∈ W₀, ∀ ξ' ∈ W₀, ξ' ≠ ξ → ξ ∉ closure ({ξ'} : Set Y)) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m ≥ M₀,
      ∃ s : Γ((InvertibleSheaf.tensorPowLeft A F m).obj, ⊤),
        ∀ w ∈ W₀, w ∈ (InvertibleSheaf.tensorPowLeft A F m).obj.nonvanishingLocus s := by
  classical
  obtain ⟨NF, hNF, hgen⟩ := hA.exists_forall_ge_isGloballyGenerated F
  by_cases hW₀ : W₀ = ∅
  · subst hW₀; exact ⟨NF, hNF, fun m _ ↦ ⟨0, fun _ hw ↦ by simp at hw⟩⟩
  have hpt : ∀ w : W₀, ∃ (n : ℕ) (_ : 0 < n) (L : InvertibleSheaf Y)
      (_ : LineBundleClass.mk L = LineBundleClass.mk A ^ n) (h : Γ(L.obj, ⊤)),
      w.1 ∈ L.obj.nonvanishingLocus h ∧
      ∀ v ∈ W₀, v ≠ w.1 → v ∉ L.obj.nonvanishingLocus h := by
    intro w
    let Z : Set Y := ⋃ v ∈ W₀.erase w.1, closure ({v} : Set Y)
    have hZ_closed : IsClosed Z := isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
    let U : Y.Opens := ⟨Zᶜ, hZ_closed.isOpen_compl⟩
    have hwU : w.1 ∈ U := by
      change w.1 ∉ Z
      simp only [Z, Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro v hv
      exact hanti w.1 w.2 v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
    obtain ⟨n, hn, L, hL, h, hwnv, hle, _⟩ := hA.exists_mem_nonvanishingLocus_le hwU
    refine ⟨n, hn, L, hL, h, hwnv, fun v hv hvw hvnv ↦ ?_⟩
    have hvU : v ∈ Zᶜ := hle hvnv
    apply hvU
    exact Set.mem_iUnion₂.mpr ⟨v, Finset.mem_erase.mpr ⟨hvw, hv⟩, subset_closure rfl⟩
  choose nw hnw_pos Lw hLw hw hwnv hw_other using hpt
  let N₂ : ℕ := ∏ w : W₀, nw w
  have hN₂_pos : 0 < N₂ := Finset.prod_pos fun w _ ↦ hnw_pos w
  have hH : ∀ w : W₀, ∃ H : Γ((InvertibleSheaf.npow A N₂).obj, ⊤),
      w.1 ∈ (InvertibleSheaf.npow A N₂).obj.nonvanishingLocus H ∧
      ∀ v ∈ W₀, v ≠ w.1 → v ∉ (InvertibleSheaf.npow A N₂).obj.nonvanishingLocus H := by
    intro w
    let q : ℕ := N₂ / nw w
    have hdvd : nw w ∣ N₂ := Finset.dvd_prod_of_mem nw (Finset.mem_univ w)
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hN₂_pos hdvd) (hnw_pos w)
    have hmul_eq : nw w * q = N₂ := Nat.mul_div_cancel' hdvd
    let PowL := InvertibleSheaf.npow (Lw w) q
    let hPow : Γ(PowL.obj, ⊤) := InvertibleSheaf.npowSection (Lw w) q ⊤ (hw w)
    have hPow_nv : PowL.obj.nonvanishingLocus hPow = (Lw w).obj.nonvanishingLocus (hw w) :=
      InvertibleSheaf.nonvanishingLocus_npowSection_of_pos (Lw w) hq_pos ⊤ (hw w)
    have hmk : LineBundleClass.mk PowL = LineBundleClass.mk (InvertibleSheaf.npow A N₂) := by
      rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, hLw w, ← pow_mul, hmul_eq]
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    refine ⟨e.hom.app ⊤ hPow, ?_, ?_⟩
    · rw [Scheme.Modules.nonvanishingLocus_hom_app, hPow_nv]; exact hwnv w
    · intro v hv hvw hvnv
      rw [Scheme.Modules.nonvanishingLocus_hom_app, hPow_nv] at hvnv
      exact hw_other w v hv hvw hvnv
  choose Hw hHwnv hHw_other using hH
  refine ⟨N₂ + NF, by omega, fun m hm ↦ ?_⟩
  let N₁ : ℕ := m - N₂
  have hN₁ : NF ≤ N₁ := by omega
  have hm_eq : N₂ + N₁ = m := Nat.add_sub_of_le (by omega)
  let F₁ := InvertibleSheaf.tensorPowLeft A F N₁
  have hF₁_gen : F₁.IsGloballyGenerated :=
    (hgen N₁ hN₁ F₁ (InvertibleSheaf.mk_tensorPowLeft A F N₁)).1
  have hs_pt : ∀ w : W₀, ∃ sw : Γ(F₁.obj, ⊤), w.1 ∈ F₁.obj.nonvanishingLocus sw := by
    intro w; rw [InvertibleSheaf.isGloballyGenerated_iff] at hF₁_gen; exact hF₁_gen w.1
  choose sw hsw using hs_pt
  let E := InvertibleSheaf.tensorPowLeft A F m
  have hmk_prod : LineBundleClass.mk
      (InvertibleSheaf.tensorProduct (InvertibleSheaf.npow A N₂) F₁) =
      LineBundleClass.mk E := by
    rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow,
      InvertibleSheaf.mk_tensorPowLeft, InvertibleSheaf.mk_tensorPowLeft,
      ← mul_assoc, ← pow_add, hm_eq]
  obtain ⟨eProd⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_prod
  let tw (w : W₀) : Γ(E.obj, ⊤) :=
    eProd.hom.app ⊤
      (InvertibleSheaf.tmulSection (InvertibleSheaf.npow A N₂) F₁ ⊤ (Hw w) (sw w))
  refine ⟨∑ w : W₀, tw w, fun w hwW₀ ↦ ?_⟩
  refine mem_nonvanishingLocus_sum_of_mem_of_notMem E Finset.univ tw
    (Finset.mem_univ ⟨w, hwW₀⟩) ?_ fun b _ hbw ↦ ?_
  · dsimp only [tw]
    rw [Scheme.Modules.nonvanishingLocus_hom_app, InvertibleSheaf.nonvanishingLocus_tmulSection]
    exact ⟨hHwnv ⟨w, hwW₀⟩, hsw ⟨w, hwW₀⟩⟩
  · dsimp only [tw]
    rw [Scheme.Modules.nonvanishingLocus_hom_app, InvertibleSheaf.nonvanishingLocus_tmulSection]
    intro hmem
    exact hHw_other b w hwW₀ (fun h ↦ hbw (Subtype.ext h.symm)) hmem.1

/-- On a projective integral proper flat model `𝒳` of a `1`-dimensional proper `K`-variety `X`,
given an ample invertible sheaf `A` and any invertible sheaf `ℰ` on `𝒳`, there exist `m ≥ 1`,
`p ≥ 1`, and global sections `(s₀, s₁)` of `M := (A^{⊗ m} ⊗ ℰ)^{⊗ p}` such that `M` is ample,
`s₀` is nonvanishing at all specialization-maximal points of `𝒳_s`, and `D(s₀) ⊔ D(s₁) = ⊤`. -/
theorem exists_separated_basepointFree_pair {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (A ℰ : InvertibleSheaf 𝒳) (hA : (LineBundleClass.mk A).IsAmple) :
    ∃ (m p : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ p),
      let M := InvertibleSheaf.npow (InvertibleSheaf.tensorPowLeft A ℰ m) p
      (LineBundleClass.mk M).IsAmple ∧
      ∃ s₀ s₁ : Γ(M.obj, ⊤),
        (∀ ξ : 𝒳, (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
            IsLocalRing.closedPoint (NormedField.valuationSubring K) →
          Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
            IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ →
          ξ ∈ M.obj.nonvanishingLocus s₀) ∧
        M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤ := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let p𝒳 := 𝒳 ↘ Spec (.of R)
  have _ : IsProper p𝒳 := h𝒳.isProper_model
  obtain ⟨NG, hNG, hgen⟩ := hA.exists_forall_ge_isGloballyGenerated ℰ
  let m : ℕ := NG + 1
  have hm_ge : 1 ≤ m := by omega
  let E₀ := InvertibleSheaf.tensorPowLeft A ℰ NG
  let E₁ := InvertibleSheaf.tensorPowLeft A ℰ m
  have hE₀_gen : E₀.IsGloballyGenerated :=
    (hgen NG le_rfl E₀ (InvertibleSheaf.mk_tensorPowLeft A ℰ NG)).1
  have hE₁_ample : (LineBundleClass.mk E₁).IsAmple := by
    have hmk : LineBundleClass.mk E₁ = LineBundleClass.mk A * LineBundleClass.mk E₀ := by
      rw [InvertibleSheaf.mk_tensorPowLeft, InvertibleSheaf.mk_tensorPowLeft, ← mul_assoc,
        ← pow_succ']
    rw [hmk]
    exact hA.mul_of_isGloballyGenerated hE₀_gen
  let Ms : Set 𝒳 := {ξ : 𝒳 | p𝒳 ξ = IsLocalRing.closedPoint R ∧
    Maximal (fun z : 𝒳 ↦ p𝒳 z = IsLocalRing.closedPoint R) ξ}
  have hMs_fin : Ms.Finite := finite_maximal_specialFiber K 𝒳
  let W₀ : Finset 𝒳 := hMs_fin.toFinset
  have hanti : ∀ ξ ∈ W₀, ∀ ξ' ∈ W₀, ξ' ≠ ξ → ξ ∉ closure ({ξ'} : Set 𝒳) := by
    intro ξ hξ ξ' hξ' hne hcl
    have hξ_mem : ξ ∈ Ms := hMs_fin.mem_toFinset.mp hξ
    have hξ'_mem : ξ' ∈ Ms := hMs_fin.mem_toFinset.mp hξ'
    have hsp : ξ' ⤳ ξ := specializes_iff_mem_closure.mpr hcl
    have hle : ξ ≤ ξ' := Scheme.le_iff_specializes.mpr hsp
    have hle' : ξ' ≤ ξ := hξ_mem.2.2 hξ'_mem.1 hle
    exact hne (hsp.antisymm (Scheme.le_iff_specializes.mp hle')).eq
  obtain ⟨p₁, hp₁, hp₁_sec⟩ := exists_forall_ge_section_nonvanishing_on_antichain
    E₁ (InvertibleSheaf.trivial 𝒳) hE₁_ample W₀ hanti
  obtain ⟨u₀', hu₀'⟩ := hp₁_sec p₁ le_rfl
  let L₁ := InvertibleSheaf.npow E₁ p₁
  have hmk_L₁ :
      LineBundleClass.mk (InvertibleSheaf.tensorPowLeft E₁ (InvertibleSheaf.trivial 𝒳) p₁) =
        LineBundleClass.mk L₁ := by
    rw [InvertibleSheaf.mk_tensorPowLeft, LineBundleClass.mk_trivial, mul_one,
      InvertibleSheaf.mk_npow]
  obtain ⟨eL₁⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_L₁
  let u₀ : Γ(L₁.obj, ⊤) := eL₁.hom.app ⊤ u₀'
  have hu₀ : ∀ ξ : 𝒳, p𝒳 ξ = IsLocalRing.closedPoint R →
      Maximal (fun z : 𝒳 ↦ p𝒳 z = IsLocalRing.closedPoint R) ξ →
      ξ ∈ L₁.obj.nonvanishingLocus u₀ := by
    intro ξ hξs hξm
    dsimp only [u₀]
    rw [Scheme.Modules.nonvanishingLocus_hom_app]
    exact hu₀' ξ (hMs_fin.mem_toFinset.mpr ⟨hξs, hξm⟩)
  let Fset : Set 𝒳 := {z : 𝒳 | p𝒳 z = IsLocalRing.closedPoint R ∧ z ∉ L₁.obj.nonvanishingLocus u₀}
  have hF_comp : ∀ ξ : Ms, ∃ S : Set 𝒳, S.Finite ∧ (∀ z ∈ S, IsClosed ({z} : Set 𝒳)) ∧
      closure ({ξ.1} : Set 𝒳) ∩ (L₁.obj.nonvanishingLocus u₀ : Set 𝒳)ᶜ ⊆ S := by
    intro ξ
    obtain ⟨V, _, _, ιV, _, hVprop, _, hgenV, hdimV⟩ :=
      exists_integral_specialFiber_component K 𝒳 ξ.2.1
    have hVle : V.varietyDim κ ≤ 1 := by
      have h1 : (V.varietyDim κ : Cardinal) ≤ (X.varietyDim K : Cardinal) := by
        rw [hdimV]
        exact trdeg_residueField_le_varietyDim_of_model K h𝒳 ξ.2.1
      rw [hdim] at h1
      exact Nat.cast_le.mp h1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hVle with hV0 | hV1
    · refine ⟨∅, Set.finite_empty, fun _ h ↦ h.elim, fun z ⟨hz_cl, hz_nv⟩ ↦ False.elim ?_⟩
      have hsubV : Subsingleton V := (Scheme.varietyDim_eq_zero_iff_subsingleton κ).mp hV0
      have hrange_eq : Set.range ιV = {ξ.1} := by
        ext w
        constructor
        · rintro ⟨v, rfl⟩; rw [Subsingleton.elim v (genericPoint V), hgenV]; exact rfl
        · rintro rfl; exact ⟨genericPoint V, hgenV⟩
      have hcl_sub : closure ({ξ.1} : Set 𝒳) ⊆ Set.range ιV :=
        ιV.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr ⟨genericPoint V, hgenV⟩)
      have hz_eq : z = ξ.1 := by
        have := hcl_sub hz_cl; rwa [hrange_eq, Set.mem_singleton_iff] at this
      exact hz_nv (hz_eq ▸ hu₀ ξ.1 ξ.2.1 ξ.2.2)
    · let LV := (InvertibleSheaf.pullback ιV).obj L₁
      let uV : Γ(LV.obj, ιV ⁻¹ᵁ ⊤) := ιV.pullbackSections L₁.obj ⊤ u₀
      let ZV : Set V := (LV.obj.nonvanishingLocus uV : Set V)ᶜ
      have hZV_cl : IsClosed ZV := (LV.obj.nonvanishingLocus uV).isOpen.isClosed_compl
      have hnv_eq : LV.obj.nonvanishingLocus uV = ιV ⁻¹ᵁ L₁.obj.nonvanishingLocus u₀ :=
        Scheme.Modules.nonvanishingLocus_pullbackSections ιV L₁.obj ⊤ u₀
      have hZV_gen : genericPoint V ∉ ZV := by
        dsimp only [ZV]
        rw [Set.mem_compl_iff, not_not, hnv_eq]
        change ιV (genericPoint V) ∈ L₁.obj.nonvanishingLocus u₀
        rw [hgenV]
        exact hu₀ ξ.1 ξ.2.1 ξ.2.2
      have hZV_fin : ZV.Finite := finite_of_isClosed_not_mem_genericPoint hV1 hZV_cl hZV_gen
      refine ⟨ιV '' ZV, hZV_fin.image ιV, fun z ⟨v, hvZV, hzv⟩ ↦ ?_, fun z ⟨hz_cl, hz_nv⟩ ↦ ?_⟩
      · have hv_ne : v ≠ genericPoint V := fun h ↦ hZV_gen (h ▸ hvZV)
        have hv_cl : IsClosed ({v} : Set V) := closed_singleton_of_ne_genericPoint hV1 hv_ne
        simpa [hzv, Set.image_singleton] using ιV.isClosedEmbedding.isClosedMap {v} hv_cl
      · have hz_range : z ∈ Set.range ιV :=
          (ιV.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
            (Set.singleton_subset_iff.mpr ⟨genericPoint V, hgenV⟩)) hz_cl
        obtain ⟨v, rfl⟩ := hz_range
        refine ⟨v, fun hv_nv ↦ hz_nv ?_, rfl⟩
        rw [hnv_eq] at hv_nv
        exact hv_nv
  choose Sξ hSξ_fin hSξ_cl hSξ_sub using hF_comp
  let _ : Fintype Ms := hMs_fin.fintype
  let Fcov : Set 𝒳 := ⋃ ξ : Ms, Sξ ξ
  have hFcov_fin : Fcov.Finite := Set.finite_iUnion fun ξ ↦ hSξ_fin ξ
  have hF_sub : Fset ⊆ Fcov := by
    intro z ⟨hzs, hznv⟩
    obtain ⟨ξ, hξs, hξm, hz_cl⟩ := exists_maximal_specialFiber_specializes K 𝒳 hzs
    exact Set.mem_iUnion.mpr ⟨⟨ξ, hξs, hξm⟩, hSξ_sub ⟨ξ, hξs, hξm⟩ ⟨hz_cl, hznv⟩⟩
  have hF_fin : Fset.Finite := hFcov_fin.subset hF_sub
  have hF_cl : ∀ w : 𝒳, w ∈ hF_fin.toFinset ∨ w ∈ (∅ : Finset 𝒳) → IsClosed ({w} : Set 𝒳) := by
    intro w hw
    rcases hw with hw | hw
    · have hw_cov : w ∈ Fcov := hF_sub (hF_fin.mem_toFinset.mp hw)
      obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.mp hw_cov
      exact hSξ_cl ξ w hξ
    · simp at hw
  obtain ⟨p₂, hp₂, hp₂_sec⟩ := exists_forall_ge_section_separated_on_closed_finsets
    E₁ (InvertibleSheaf.trivial 𝒳) hE₁_ample hF_fin.toFinset ∅ (Finset.disjoint_empty_right _) hF_cl
  obtain ⟨u₁', hu₁', _⟩ := hp₂_sec p₂ le_rfl
  let L₂ := InvertibleSheaf.npow E₁ p₂
  have hmk_L₂ :
      LineBundleClass.mk (InvertibleSheaf.tensorPowLeft E₁ (InvertibleSheaf.trivial 𝒳) p₂) =
        LineBundleClass.mk L₂ := by
    rw [InvertibleSheaf.mk_tensorPowLeft, LineBundleClass.mk_trivial, mul_one,
      InvertibleSheaf.mk_npow]
  obtain ⟨eL₂⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_L₂
  let u₁ : Γ(L₂.obj, ⊤) := eL₂.hom.app ⊤ u₁'
  have hu₁ : ∀ z ∈ Fset, z ∈ L₂.obj.nonvanishingLocus u₁ := by
    intro z hz
    dsimp only [u₁]
    rw [Scheme.Modules.nonvanishingLocus_hom_app]
    exact hu₁' z (hF_fin.mem_toFinset.mpr hz)
  let p : ℕ := p₁ * p₂
  have hp_pos : 1 ≤ p := Nat.mul_pos hp₁ hp₂
  let M := InvertibleSheaf.npow E₁ p
  have hM_ample : (LineBundleClass.mk M).IsAmple := by
    rw [InvertibleSheaf.mk_npow]
    exact hE₁_ample.pow (by omega)
  have hmk_M₀ : LineBundleClass.mk (InvertibleSheaf.npow L₁ p₂) = LineBundleClass.mk M := by
    rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, ← pow_mul]
    exact (InvertibleSheaf.mk_npow E₁ p).symm
  have hmk_M₁ : LineBundleClass.mk (InvertibleSheaf.npow L₂ p₁) = LineBundleClass.mk M := by
    rw [InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, ← pow_mul, mul_comm p₂ p₁]
    exact (InvertibleSheaf.mk_npow E₁ p).symm
  obtain ⟨eM₀⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_M₀
  obtain ⟨eM₁⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_M₁
  let s₀ : Γ(M.obj, ⊤) := eM₀.hom.app ⊤ (InvertibleSheaf.npowSection L₁ p₂ ⊤ u₀)
  let s₁ : Γ(M.obj, ⊤) := eM₁.hom.app ⊤ (InvertibleSheaf.npowSection L₂ p₁ ⊤ u₁)
  have hs₀_locus : M.obj.nonvanishingLocus s₀ = L₁.obj.nonvanishingLocus u₀ := by
    dsimp only [s₀]
    rw [Scheme.Modules.nonvanishingLocus_hom_app,
      InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L₁ (by omega) ⊤ u₀]
  have hs₁_locus : M.obj.nonvanishingLocus s₁ = L₂.obj.nonvanishingLocus u₁ := by
    dsimp only [s₁]
    rw [Scheme.Modules.nonvanishingLocus_hom_app,
      InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L₂ (by omega) ⊤ u₁]
  refine ⟨m, p, hm_ge, hp_pos, hM_ample, s₀, s₁, fun ξ hξs hξm ↦ ?_, ?_⟩
  · rw [hs₀_locus]; exact hu₀ ξ hξs hξm
  · refine opens_eq_top_of_specialFiber_subset (R := R) fun z hz ↦ ?_
    by_cases hznv : z ∈ L₁.obj.nonvanishingLocus u₀
    · exact Opens.mem_sup.mpr (Or.inl (hs₀_locus ▸ hznv))
    · exact Opens.mem_sup.mpr (Or.inr (hs₁_locus ▸ hu₁ z ⟨hz, hznv⟩))

end BasepointFreeConstruction

section DegreeFormula

/-- On any integral proper 1-dimensional `k`-curve `C`, the 1-fold Snapper intersection number
`snapperIntersection k 1 (fun _ ↦ L)` coincides with `L.eulerDegree k`. -/
theorem snapperIntersection_one_eq_eulerDegree (k : Type u) [Field k]
    {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C]
    [IsProper (C ↘ Spec (.of k))] (hC : C.varietyDim k = 1) (L : InvertibleSheaf C) :
    snapperIntersection k 1 (fun _ ↦ L) = L.eulerDegree k := by
  have _ : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  have htop : topologicalKrullDim C = 1 := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k, hC]; rfl
  have _ : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (C ↘ Spec (.of k))).mpr
      (by exact_mod_cast htop.le)
  have hcoher_triv : (InvertibleSheaf.trivial C).obj.IsCoherent :=
    Scheme.Modules.IsCoherent.of_iso (InvertibleSheaf.trivialObjIsoUnit C).symm
  have _ : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) :=
    finiteDimensional_cohomology_of_isProper k _ 0
  have _ : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    finiteDimensional_cohomology_of_isProper k _ 1
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {(0 : Fin 1)}} := by decide
  rw [snapperIntersection_def, huniv, Finset.sum_pair (by decide)]
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.prod_empty, Finset.card_singleton,
    pow_one, neg_one_mul, Finset.prod_singleton]
  let M : InvertibleSheaf C := InvertibleSheaf.dual L
  have hM' : LineBundleClass.mk M = (LineBundleClass.mk L)⁻¹ :=
    (LineBundleClass.inv_mk L).symm
  have hMdeg : LineBundleClass.eulerCharThrough k 1 (LineBundleClass.mk M) -
      LineBundleClass.eulerCharThrough k 1 (1 : LineBundleClass C) = M.eulerDegree k := by
    rw [← LineBundleClass.mk_trivial, LineBundleClass.eulerCharThrough_def,
      LineBundleClass.eulerCharThrough_def, InvertibleSheaf.eulerDegree_eq_finrank_sub]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
      pow_one, neg_one_mul, PaperLib.AlgebraicGeometry.LineBundleClass.cohomologyFinrank_def,
      LineBundleClass.lift_mk]
    ring
  rw [hM'] at hMdeg
  have hinv := LineBundleClass.eulerDegree_inv_of_isIntegral k (LineBundleClass.mk L)
  rw [LineBundleClass.eulerDegree_mk] at hinv
  have hM_inv : M.eulerDegree k = LineBundleClass.eulerDegree k (LineBundleClass.mk L)⁻¹ := by
    rw [← LineBundleClass.eulerDegree_mk k M, hM']
  linarith

private noncomputable def baseChangeProjHom (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) →+*ᵍ plGrading S :=
  let 𝒜R := plGrading R
  let 𝒜S := plGrading S
  let ψ₁ : 𝒜R →+*ᵍ (fun m ↦ (𝒜R m).baseChange S) := TauCeti.GradedAlgebra.baseChangeMap S 𝒜R
  let ψ₂ : (fun m ↦ (𝒜R m).baseChange S) →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] (Fin 2 → R)) :=
    TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom.toGradedRingHom
  let ψ₃ : TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] (Fin 2 → R)) →+*ᵍ 𝒜S :=
    SymmetricAlgebra.gradedMap S (TensorProduct.piScalarRight R S S (Fin 2)).toLinearMap
  ψ₃.comp (ψ₂.comp ψ₁)

private lemma baseChangeProjHom_irrelevant (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    HomogeneousIdeal.irrelevant (plGrading S) ≤
      (HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))).map
          (baseChangeProjHom R S) := by
  let 𝒜R := plGrading R
  let 𝒜S := plGrading S
  let ψ₁ : 𝒜R →+*ᵍ (fun m ↦ (𝒜R m).baseChange S) := TauCeti.GradedAlgebra.baseChangeMap S 𝒜R
  let ψ₂ : (fun m ↦ (𝒜R m).baseChange S) →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] (Fin 2 → R)) :=
    TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom.toGradedRingHom
  let ψ₃ : TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] (Fin 2 → R)) →+*ᵍ 𝒜S :=
    SymmetricAlgebra.gradedMap S (TensorProduct.piScalarRight R S S (Fin 2)).toLinearMap
  have h₁ : HomogeneousIdeal.irrelevant (fun m ↦ (𝒜R m).baseChange S) ≤
      (HomogeneousIdeal.irrelevant 𝒜R).map ψ₁ :=
    HomogeneousIdeal.irrelevant_le_map_baseChangeMap S 𝒜R
  have h₂ : HomogeneousIdeal.irrelevant
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] (Fin 2 → R))) ≤
      (HomogeneousIdeal.irrelevant (fun m ↦ (𝒜R m).baseChange S)).map ψ₂ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective _
      TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom_rightInverse.surjective
  have h₃ : HomogeneousIdeal.irrelevant 𝒜S ≤
      (HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] (Fin 2 → R)))).map ψ₃ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective _ (fun b ↦ by
      obtain ⟨a, ha⟩ := SymmetricAlgebra.map_surjective S
        (TensorProduct.piScalarRight R S S (Fin 2)).toLinearMap
        (TensorProduct.piScalarRight R S S (Fin 2)).surjective b
      exact ⟨a, (SymmetricAlgebra.gradedMap_apply S _ a).trans ha⟩)
  have h21 : HomogeneousIdeal.irrelevant
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] (Fin 2 → R))) ≤
      (HomogeneousIdeal.irrelevant 𝒜R).map (ψ₂.comp ψ₁) :=
    h₂.trans ((Ideal.map_mono h₁).trans (by
      change Ideal.map ψ₂.toRingHom
          (Ideal.map ψ₁.toRingHom (HomogeneousIdeal.irrelevant 𝒜R).toIdeal) ≤
        Ideal.map (ψ₂.comp ψ₁).toRingHom (HomogeneousIdeal.irrelevant 𝒜R).toIdeal
      rw [Ideal.map_map]; rfl))
  exact h₃.trans ((Ideal.map_mono h21).trans (by
    change Ideal.map ψ₃.toRingHom
        (Ideal.map (ψ₂.comp ψ₁).toRingHom (HomogeneousIdeal.irrelevant 𝒜R).toIdeal) ≤
      Ideal.map (baseChangeProjHom R S).toRingHom (HomogeneousIdeal.irrelevant 𝒜R).toIdeal
    rw [Ideal.map_map]; rfl))

/-- The base-change morphism `ℙ¹_S ⟶ ℙ¹_R` associated to an `R`-algebra `S`. -/
noncomputable def baseChangeProjMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    projectiveLine S ⟶ projectiveLine R :=
  Proj.map (baseChangeProjHom R S) (baseChangeProjHom_irrelevant R S)

lemma isPullback_baseChangeProjMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    IsPullback (baseChangeProjMap R S) (projectiveLine S ↘ Spec (.of S))
      (projectiveLine R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  have hf_eq : baseChangeProjMap R S =
      (Proj.symmetricAlgebraMapIso S (TensorProduct.piScalarRight R S S (Fin 2))).hom ≫
        (Proj.symmetricAlgebraScalarTensorIso R S (Fin 2 → R)).hom ≫
          Proj.baseChangeProjection (plGrading R) S := by
    dsimp only [baseChangeProjMap, baseChangeProjHom]
    rw [Proj.symmetricAlgebraMapIso_hom, Proj.symmetricAlgebraScalarTensorIso_hom,
      Proj.baseChangeProjection_def, ← Proj.map_comp, ← Proj.map_comp]
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  refine (Proj.isPullback_symmetricAlgebra_baseChange R S (Fin 2 → R)).of_iso
    (Proj.symmetricAlgebraMapIso S (TensorProduct.piScalarRight R S S (Fin 2))).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, hf_eq, Iso.inv_hom_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp,
      Proj.symmetricAlgebraMapIso_hom_projToSpec]

lemma pullback_baseChangeProjMap_twistingSheaf (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℤ) :
    LineBundleClass.mk
        ((InvertibleSheaf.pullback (baseChangeProjMap R S)).obj
          ⟨Proj.twistingSheaf (plGrading R) n, inferInstance⟩) =
      LineBundleClass.mk ⟨Proj.twistingSheaf (plGrading S) n, inferInstance⟩ := by
  let e := @asIso _ _ _ _
    (Proj.pullbackTwistingSheafMap (baseChangeProjHom R S) (baseChangeProjHom_irrelevant R S) n)
    (TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap
      (baseChangeProjHom R S) (baseChangeProjHom_irrelevant R S) n)
  exact LineBundleClass.mk_eq_mk_iff.mpr ⟨e⟩

private lemma isIso_morphismRestrict_of_isOpenImmersion {Z W : Scheme.{u}}
    (f : Z ⟶ W) [IsOpenImmersion f] :
    IsIso (f ∣_ f.opensRange) := by
  have hpre : f ⁻¹ᵁ f.opensRange = ⊤ := Scheme.Hom.preimage_opensRange f
  have _ : IsIso (f ⁻¹ᵁ f.opensRange).ι := by rw [hpre, ← Scheme.topIso_hom]; infer_instance
  have hm : (f ∣_ f.opensRange) = (f ⁻¹ᵁ f.opensRange).ι ≫ f.isoOpensRange.hom := by
    rw [← cancel_mono f.opensRange.ι, morphismRestrict_ι, Category.assoc, f.isoOpensRange_hom_ι]
  rw [hm]
  infer_instance

private lemma trdeg_le_of_isIso_residueFieldMap (K : Type u) [NormedField K] [IsUltrametricDist K]
    {Z W : Scheme.{u}}
    [Scheme.Over Z (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over W (Spec (.of (NormedField.valuationSubring K)))]
    (f : Z ⟶ W)
    (hf_over : f ≫ (W ↘ Spec (.of (NormedField.valuationSubring K))) =
      Z ↘ Spec (.of (NormedField.valuationSubring K)))
    {z : Z} [IsIso (f.residueFieldMap z)]
    (hz : (Z ↘ Spec (.of (NormedField.valuationSubring K))) z =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (hw : (W ↘ Spec (.of (NormedField.valuationSubring K))) (f z) =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) :
    (let _ := (specialFiberResidueFieldHom K Z hz).toAlgebra
     Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
       (Z.residueField z)) ≤
    (let _ := (specialFiberResidueFieldHom K W hw).toAlgebra
     Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
       (W.residueField (f z))) := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let _ : Algebra κ (W.residueField (f z)) := (specialFiberResidueFieldHom K W hw).toAlgebra
  let _ : Algebra κ (Z.residueField z) := (specialFiberResidueFieldHom K Z hz).toAlgebra
  let e : W.residueField (f z) ≃+* Z.residueField z :=
    (asIso (f.residueFieldMap z)).commRingCatIsoToRingEquiv
  have hcomm_fwd : ∀ a : κ,
      e (algebraMap κ (W.residueField (f z)) a) = algebraMap κ (Z.residueField z) a := fun a ↦ by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
    change (f.residueFieldMap z).hom
        (specialFiberResidueFieldHom K W hw (IsLocalRing.residue R c)) =
      specialFiberResidueFieldHom K Z hz (IsLocalRing.residue R c)
    rw [specialFiberResidueFieldHom_residue, specialFiberResidueFieldHom_residue]
    have _ : f.IsOver (Spec (.of R)) :=
      (Scheme.Hom.isOver_iff (f := f) (S := Spec (.of R))).mpr hf_over
    exact Scheme.Hom.residueFieldMap_algebraMap R f z c
  have hcomm_inv : ∀ a : κ,
      e.symm (algebraMap κ (Z.residueField z) a) = algebraMap κ (W.residueField (f z)) a :=
    fun a ↦ by rw [← hcomm_fwd a, e.symm_apply_apply]
  let φ : Z.residueField z →ₐ[κ] W.residueField (f z) :=
    { toRingHom := e.symm.toRingHom
      commutes' := hcomm_inv }
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (Z.residueField z)
  have hind : AlgebraicIndependent κ (φ ∘ ((↑) : s → Z.residueField z)) := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    have hcomp : MvPolynomial.aeval (φ ∘ ((↑) : s → Z.residueField z)) Q =
        φ (MvPolynomial.aeval ((↑) : s → Z.residueField z) Q) :=
      (MvPolynomial.comp_aeval_apply ((↑) : s → Z.residueField z) φ Q).symm
    rw [hcomp] at hQ
    exact (algebraicIndependent_iff.mp hs.1) Q
      ((map_eq_zero_iff φ.toRingHom φ.toRingHom.injective).mp hQ)
  rw [← hs.cardinalMk_eq_trdeg]
  exact hind.cardinalMk_le_trdeg

/-- The canonical `R`-algebra equivalence `MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R`. -/
def mvPolynomialFinOneEquiv (R : Type u) [CommRing R] :
    MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun _ ↦ Polynomial.X)
    (Polynomial.aeval (MvPolynomial.X 0))
    (Polynomial.algHom_ext <| by simp)
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i; simp)

lemma projectiveLine_gaussPoint_spec (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] :
    let R := NormedField.valuationSubring K
    let κ := IsLocalRing.ResidueField R
    let ξ₀ : projectiveLine R :=
      baseChangeProjMap R κ (genericPoint (projectiveLine κ))
    ∃ (hξ₀ : (projectiveLine R ↘ Spec (.of R)) ξ₀ = IsLocalRing.closedPoint R),
      (let _ := (specialFiberResidueFieldHom K (projectiveLine R) hξ₀).toAlgebra
       Algebra.trdeg κ ((projectiveLine R).residueField ξ₀) =
         ((projectiveLine K).varietyDim K : Cardinal)) ∧
      (projectiveLine R ↘ Spec (.of R)).fiberMultiplicity ξ₀ = 1 := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let PR := projectiveLine R
  let Pκ := projectiveLine κ
  let b : Pκ ⟶ PR := baseChangeProjMap R κ
  let ξ₀ : PR := b (genericPoint Pκ)
  let _ : Scheme.Over (Spec (.of (MvPolynomial (Fin 1) R))) (Spec (.of R)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R)))⟩
  let P₀ : Spec (.of (MvPolynomial (Fin 1) R)) :=
    ⟨GaussValuation.gaussPrimeIdeal R 1, GaussValuation.gaussPrimeIdeal_isPrime R 1⟩
  let e₁ : MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R := mvPolynomialFinOneEquiv R
  let φe : Spec (.of (MvPolynomial (Fin 1) R)) ⟶ Spec (.of (Polynomial R)) :=
    Spec.map e₁.symm.toRingEquiv.toCommRingCatIso.hom
  let ι₀ : Spec (.of (MvPolynomial (Fin 1) R)) ⟶ PR := φe ≫ polynomialChartι R 0
  have _ : IsIso φe := inferInstance
  have _ : IsOpenImmersion ι₀ := inferInstance
  have hι₀_over : ι₀ ≫ (PR ↘ Spec (.of R)) =
      Spec (.of (MvPolynomial (Fin 1) R)) ↘ Spec (.of R) := by
    dsimp only [ι₀, φe]
    rw [Category.assoc, polynomialChartι_over, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact e₁.symm.commutes c
  let ξ₁ : PR := ι₀ P₀
  obtain ⟨hP₀_s, htrdeg_P₀⟩ := trdeg_gaussPrimeIdeal_ge K 1
  have hP₀_s' : (Spec (.of (MvPolynomial (Fin 1) R)) ↘ Spec (.of R)) P₀ =
      IsLocalRing.closedPoint R :=
    hP₀_s
  have hξ₁_s : (PR ↘ Spec (.of R)) ξ₁ = IsLocalRing.closedPoint R := by
    change (ι₀ ≫ (PR ↘ Spec (.of R))) P₀ = IsLocalRing.closedPoint R
    rw [hι₀_over]
    exact hP₀_s
  have hPR_dim : (projectiveLine K).varietyDim K = 1 := by
    have hkrull : topologicalKrullDim (projectiveLine K) = 1 :=
      (projectiveLine.isCurveOver K).topologicalKrullDim_eq_one
    have hvd := Scheme.topologicalKrullDim_eq_varietyDim K (X := projectiveLine K)
    rw [hkrull] at hvd
    exact Nat.cast_injective (R := ENat) (WithBot.coe_injective hvd.symm)
  have htrdeg_ξ₁_ge : (1 : Cardinal) ≤
      (let _ := (specialFiberResidueFieldHom K PR hξ₁_s).toAlgebra
       Algebra.trdeg κ (PR.residueField ξ₁)) := by
    have _ : IsIso (ι₀.residueFieldMap P₀) :=
      isIso_residueFieldMap_of_isIso_stalkMap ι₀
    have h1 := trdeg_le_of_isIso_residueFieldMap K ι₀ hι₀_over hP₀_s hξ₁_s
    exact (show (1 : Cardinal) ≤ _ from by simpa only [Nat.cast_one] using htrdeg_P₀).trans h1
  have htrdeg_bound_PR : ∀ w : PR,
      (hw : (PR ↘ Spec (.of R)) w = IsLocalRing.closedPoint R) →
      let _ := (specialFiberResidueFieldHom K PR hw).toAlgebra
      Algebra.trdeg κ (PR.residueField w) ≤ ((projectiveLine K).varietyDim K : Cardinal) :=
    fun w hw ↦
      trdeg_residueField_le_varietyDim_of_model K (isProperFlatModelOver_projectiveLine K) hw
  have hmax_ξ₁ : Maximal (fun z : PR ↦ (PR ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ₁ := by
    refine maximal_specialFiber_of_trdeg_ge K PR 1 (fun w hw ↦ ?_) hξ₁_s htrdeg_ξ₁_ge
    simpa [hPR_dim] using htrdeg_bound_PR w hw
  have hξ_eq : ξ₀ = ξ₁ := by
    let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R κ))
    have hpbκ := isPullback_baseChangeProjMap R κ
    have hrange_b : Set.range b = {y : PR | (PR ↘ Spec (.of R)) y = IsLocalRing.closedPoint R} := by
      let isoPb := hpbκ.isoPullback
      have hfst : isoPb.hom ≫ pullback.fst (projectiveLine R ↘ Spec (.of R)) iκ = b := by
        convert hpbκ.isoPullback_hom_fst
      have h1 : Set.range b = Set.range (pullback.fst (projectiveLine R ↘ Spec (.of R)) iκ) := by
        ext y
        constructor
        · rintro ⟨z, rfl⟩
          exact ⟨isoPb.hom z, by rw [← Scheme.Hom.comp_apply, hfst]⟩
        · rintro ⟨z, rfl⟩
          refine ⟨isoPb.inv z, ?_⟩
          rw [← hfst, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
      rw [h1, Scheme.Pullback.range_fst]
      have hrange_iκ : Set.range iκ = {(IsLocalRing.closedPoint R : Spec (.of R))} := by
        ext x
        have hbot : ∀ q : Spec (.of κ), q.asIdeal = ⊥ := fun q ↦
          Ideal.ext fun a ↦ ⟨fun ha ↦ by_contra fun ha0 ↦
            q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
              (by simpa [inv_mul_cancel₀ (show (a : κ) ≠ 0 from ha0)] using
                q.asIdeal.mul_mem_left (a : κ)⁻¹ ha)),
            fun ha ↦ by rw [Ideal.mem_bot.mp ha]; exact q.asIdeal.zero_mem⟩
        constructor
        · rintro ⟨q, rfl⟩
          apply PrimeSpectrum.ext
          change Ideal.comap (IsLocalRing.residue R) q.asIdeal = IsLocalRing.maximalIdeal R
          rw [hbot q, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
        · intro hx
          change x = (IsLocalRing.closedPoint R : Spec (.of R)) at hx
          refine ⟨genericPoint (Spec (.of κ)), ?_⟩
          rw [hx]; apply PrimeSpectrum.ext
          change Ideal.comap (IsLocalRing.residue R) _ = IsLocalRing.maximalIdeal R
          rw [hbot _, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
      rw [hrange_iκ]
      rfl
    obtain ⟨z, hz⟩ : ξ₁ ∈ Set.range b := hrange_b.symm ▸ hξ₁_s
    have hsp : genericPoint Pκ ⤳ z := genericPoint_specializes z
    have hsp_b : b (genericPoint Pκ) ⤳ b z := hsp.map b.continuous
    rw [hz] at hsp_b
    have hξ₀_s : (PR ↘ Spec (.of R)) ξ₀ = IsLocalRing.closedPoint R :=
      hrange_b.subset ⟨genericPoint Pκ, rfl⟩
    exact (hsp_b.antisymm (Scheme.le_iff_specializes.mp
      (hmax_ξ₁.2 hξ₀_s (Scheme.le_iff_specializes.mpr hsp_b)))).eq
  have hξ₀_s : (projectiveLine R ↘ Spec (.of R))
      (baseChangeProjMap R κ (genericPoint (projectiveLine κ))) =
      IsLocalRing.closedPoint R := by
    change (PR ↘ Spec (.of R)) ξ₀ = IsLocalRing.closedPoint R
    rw [hξ_eq]
    exact hξ₁_s
  refine ⟨hξ₀_s, ?_, ?_⟩
  · have helper : ∀ (x : PR) (hx : (PR ↘ Spec (.of R)) x = IsLocalRing.closedPoint R),
        x = ξ₁ →
        (let _ := (specialFiberResidueFieldHom K PR hx).toAlgebra
         Algebra.trdeg κ (PR.residueField x)) = ((projectiveLine K).varietyDim K : Cardinal) := by
      intro x hx heq
      subst heq
      exact le_antisymm (htrdeg_bound_PR ξ₁ hξ₁_s) (by simpa [hPR_dim] using htrdeg_ξ₁_ge)
    exact helper ξ₀ hξ₀_s hξ_eq
  · change (PR ↘ Spec (.of R)).fiberMultiplicity ξ₀ = 1
    rw [hξ_eq]
    have _ : IsIso (ι₀ ∣_ ι₀.opensRange) := isIso_morphismRestrict_of_isOpenImmersion ι₀
    have hmem : ι₀ P₀ ∈ ι₀.opensRange := ⟨P₀, rfl⟩
    rw [← fiberMultiplicity_eq_of_isIso_restrict ι₀ hι₀_over ι₀.opensRange hmem]
    have hmax_P₀ : Maximal (fun z : Spec (.of (MvPolynomial (Fin 1) R)) ↦
        (Spec (.of (MvPolynomial (Fin 1) R)) ↘ Spec (.of R)) z =
          (Spec (.of (MvPolynomial (Fin 1) R)) ↘ Spec (.of R)) P₀) P₀ := by
      have hiff := maximal_iff_of_isIso_restrict ι₀ hι₀_over ι₀.opensRange hmem
        (IsLocalRing.closedPoint R)
      rw [hP₀_s']
      exact hiff.mpr hmax_ξ₁
    rw [(Spec (.of (MvPolynomial (Fin 1) R)) ↘ Spec (.of R)).fiberMultiplicity_of_maximal hmax_P₀]
    let eS := (Spec.stalkIso (.of (MvPolynomial (Fin 1) R)) P₀).commRingCatIsoToRingEquiv
    have hfib : (Spec (.of (MvPolynomial (Fin 1) R)) ↘ Spec (.of R)).fiberMaximalIdeal P₀ =
        IsLocalRing.maximalIdeal ((Spec (.of (MvPolynomial (Fin 1) R))).presheaf.stalk P₀) := by
      refine le_antisymm
        ((Spec (.of (MvPolynomial (Fin 1) R)) ↘ Spec (.of R)).fiberMaximalIdeal_le_maximalIdeal P₀)
        ?_
      have hloc_le :
          IsLocalRing.maximalIdeal (Localization.AtPrime P₀.asIdeal) ≤
            ((Spec (.of (MvPolynomial (Fin 1) R)) ↘ Spec (.of R)).fiberMaximalIdeal P₀).map
              eS.toRingHom := by
        rw [GaussValuation.maximalIdeal_localization_gaussPrimeIdeal R 1, Ideal.map_le_iff_le_comap]
        intro c hc
        rw [Ideal.mem_comap]
        let pR := Spec (.of (MvPolynomial (Fin 1) R)) ↘ Spec (.of R)
        let y : (Spec (.of R)).presheaf.stalk (pR P₀) :=
          (Spec (.of R)).presheaf.germ ⊤ (pR P₀) trivial ((Scheme.ΓSpecIso (.of R)).inv c)
        have hy_max : y ∈ IsLocalRing.maximalIdeal ((Spec (.of R)).presheaf.stalk (pR P₀)) := by
          let eR := (Spec.stalkIso (.of R) (pR P₀)).commRingCatIsoToRingEquiv
          have _ : (pR P₀).asIdeal.IsPrime := (pR P₀).isPrime
          have heRy : eR y =
              algebraMap R (Localization.AtPrime (pR P₀).asIdeal) c := by
            have h1 := ConcreteCategory.congr_hom
              (Spec.germ_stalkMapIso_hom (R := .of R) (x := pR P₀))
              ((Scheme.ΓSpecIso (.of R)).inv c)
            refine h1.trans ?_
            change algebraMap R (Localization.AtPrime (pR P₀).asIdeal)
              (((Scheme.ΓSpecIso (.of R)).inv ≫ (Scheme.ΓSpecIso (.of R)).hom) c) = _
            rw [Iso.inv_hom_id]
            rfl
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hyu
          have hmem : eR y ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (pR P₀).asIdeal) := by
            rw [heRy, IsLocalization.AtPrime.to_map_mem_maximal_iff _ (pR P₀).asIdeal]
            have hpR_eq : (pR P₀).asIdeal = IsLocalRing.maximalIdeal R :=
              congrArg PrimeSpectrum.asIdeal hP₀_s
            rwa [hpR_eq]
          exact ((IsLocalRing.mem_maximalIdeal _).mp hmem) (hyu.map eR.toRingHom)
        have hmem_fib : pR.stalkMap P₀ y ∈ pR.fiberMaximalIdeal P₀ := by
          rw [Scheme.Hom.fiberMaximalIdeal_def]
          exact Ideal.mem_map_of_mem _ hy_max
        have heS_eq : eS (pR.stalkMap P₀ y) =
            algebraMap R (Localization.AtPrime P₀.asIdeal) c := by
          have hg := ConcreteCategory.congr_hom
            (Scheme.Hom.germ_stalkMap pR ⊤ P₀ trivial) ((Scheme.ΓSpecIso (.of R)).inv c)
          change pR.stalkMap P₀ y =
            (Spec (.of (MvPolynomial (Fin 1) R))).presheaf.germ ⊤ P₀ trivial
              (pR.appTop ((Scheme.ΓSpecIso (.of R)).inv c)) at hg
          have hnat : pR.appTop ((Scheme.ΓSpecIso (.of R)).inv c) =
              (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) R))).inv
                (algebraMap R (MvPolynomial (Fin 1) R) c) := by
            change (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R)))).appTop
                ((Scheme.ΓSpecIso (.of R)).inv c) = _
            exact (ConcreteCategory.congr_hom
              (Scheme.ΓSpecIso_inv_naturality
                (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R)))) c).symm
          rw [hg, hnat]
          have h1 := ConcreteCategory.congr_hom
            (Spec.germ_stalkMapIso_hom (R := .of (MvPolynomial (Fin 1) R)) (x := P₀))
            ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) R))).inv
              (algebraMap R (MvPolynomial (Fin 1) R) c))
          refine h1.trans ?_
          change algebraMap (MvPolynomial (Fin 1) R) (Localization.AtPrime P₀.asIdeal)
              (((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) R))).inv ≫
                (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) R))).hom)
                (algebraMap R (MvPolynomial (Fin 1) R) c)) = _
          rw [Iso.inv_hom_id]
          rfl
        rw [← heS_eq]
        exact Ideal.mem_map_of_mem _ hmem_fib
      intro x hx
      have hx' : eS x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P₀.asIdeal) := by
        rw [IsLocalRing.mem_maximalIdeal] at hx ⊢
        exact fun hu ↦ hx (by simpa [eS.symm_apply_apply] using hu.map eS.symm.toRingHom)
      have hx_map := hloc_le hx'
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective eS.toRingHom eS.surjective).mp hx_map
      exact eS.injective hyx ▸ hy
    have hlen1 : Module.length ((Spec (.of (MvPolynomial (Fin 1) R))).presheaf.stalk P₀)
        ((Spec (.of (MvPolynomial (Fin 1) R))).presheaf.stalk P₀ ⧸
          IsLocalRing.maximalIdeal ((Spec (.of (MvPolynomial (Fin 1) R))).presheaf.stalk P₀)) = 1 :=
      Module.length_eq_one_iff.mpr
        (isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal _).out)
    rw [hfib, hlen1, ENat.toNat_one]

end DegreeFormula


@[simp] lemma mvPolynomialFinOneEquiv_X (R : Type u) [CommRing R] :
    mvPolynomialFinOneEquiv R (MvPolynomial.X 0) = Polynomial.X := by
  simp [mvPolynomialFinOneEquiv]

@[simp] lemma baseChangeProjMap_over (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    baseChangeProjMap R S ≫ (projectiveLine R ↘ Spec (.of R)) =
      (projectiveLine S ↘ Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) :=
  (isPullback_baseChangeProjMap R S).w
end AlgebraicGeometry.CurveDegree
