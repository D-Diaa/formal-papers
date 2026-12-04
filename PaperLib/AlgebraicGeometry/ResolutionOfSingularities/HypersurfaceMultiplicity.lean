module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.HypersurfaceTower
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.HypersurfaceChart
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CurveBlowupChart
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf

import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Hypersurface Multiplicity and Blowup Monotonicity

This module builds the canonical stalk multiplicity and blowup monotonicity infrastructure on top
of `EmbeddedHypersurface` (`HypersurfaceTower`), `HypersurfaceChart`, `CurveBlowupChart`, and
`SurfacePointBlowup`:

1. **Canonical stalk multiplicity `multAt` and `equimultipleLocus`**:
   * `AlgebraicGeometry.multAt`: canonical `ℕ`-valued multiplicity at every ambient point `w : W`,
     independent of the choice of local generator (`multAt_eq_ordMax`).
   * `AlgebraicGeometry.multAt_eq_zero_iff`, `AlgebraicGeometry.isRegular_of_forall_multAt_le_one`,
     `AlgebraicGeometry.equimultipleLocus`, and
     `AlgebraicGeometry.multAt_strictTransform_eq_of_notMem_support`.
2. **Blowup monotonicity of `multAt`**:
   * `AlgebraicGeometry.multAt_strictTransform_le_of_isRegular_subscheme`: unified monotonicity for
     any regular center `I` with `ι.ker.stalkIdeal w ≤ I.stalkIdeal w ^ multAt H w` along
     `I.support`.
   * `AlgebraicGeometry.multAt_pointBlowup_eq_of_ne`, `AlgebraicGeometry.multAt_pointBlowup_le`,
     `AlgebraicGeometry.multAt_curveBlowup_eq_of_notMem_support`, and
     `AlgebraicGeometry.multAt_curveBlowup_le`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing TauCeti.AlgebraicGeometry
open TauCeti TauCeti.Localization reesAlgebra
open scoped Polynomial MvPolynomial

namespace AlgebraicGeometry

/-! ### Section 1: Canonical Stalk Multiplicity `multAt` and `equimultipleLocus` -/

section Multiplicity

/-- Multiplying a nonzero element of a Noetherian local ring by a unit preserves `ordMax`. -/
theorem ordMax_unit_mul {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {u f : R} (hu : IsUnit u) (hf : f ≠ 0) : ordMax (u * f) = ordMax f := by
  have huf : u * f ≠ 0 := fun h0 ↦ hf (hu.mul_right_eq_zero.mp h0)
  have hmem : ∀ n : ℕ, u * f ∈ maximalIdeal R ^ n ↔ f ∈ maximalIdeal R ^ n := fun n ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ Ideal.mul_mem_left _ u h⟩
    have h1 := Ideal.mul_mem_left (maximalIdeal R ^ n) ((hu.unit⁻¹ : Rˣ) : R) h
    rwa [← mul_assoc, hu.val_inv_mul, one_mul] at h1
  rw [ordMax_eq_iff huf]
  exact ⟨(hmem _).mpr (mem_maximalIdeal_pow_ordMax hf),
    fun h ↦ notMem_maximalIdeal_pow_ordMax_succ hf ((hmem _).mp h)⟩

/-- Any two generators of the same nonzero principal ideal in a Noetherian local domain have the
same `ordMax`. -/
theorem ordMax_eq_of_span_eq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsDomain R] {f g : R} (hf : f ≠ 0) (h : Ideal.span {f} = Ideal.span {g}) :
    ordMax f = ordMax g := by
  have h1 : f ∈ Ideal.span {g} := h ▸ Ideal.subset_span (Set.mem_singleton f)
  have h2 : g ∈ Ideal.span {f} := h.symm ▸ Ideal.subset_span (Set.mem_singleton g)
  rw [Ideal.mem_span_singleton] at h1 h2
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hg : g ≠ 0 := fun h0 ↦ hf (by simp [h0])
  have hab : a * b = 1 := by
    apply mul_left_cancel₀ hg
    calc g * (a * b) = g * a * b := by ring
      _ = g := hb.symm
      _ = g * 1 := (mul_one g).symm
  have hu : IsUnit a := IsUnit.of_mul_eq_one b hab
  rw [mul_comm g a]
  exact ordMax_unit_mul hu hg

/-- Ring isomorphisms between Noetherian local rings preserve `ordMax`. -/
theorem ordMax_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    (e : R ≃+* S) {f : R} (hf : f ≠ 0) : ordMax (e f) = ordMax f := by
  have hef : e f ≠ 0 := fun h0 ↦ hf (e.injective (h0.trans (map_zero e).symm))
  have hmax : (maximalIdeal R).map e.toRingHom = maximalIdeal S :=
    IsLocalRing.map_ringEquiv_maximalIdeal e
  have hmem : ∀ n : ℕ, e f ∈ maximalIdeal S ^ n ↔ f ∈ maximalIdeal R ^ n := fun n ↦ by
    rw [← hmax, ← Ideal.map_pow]
    exact ⟨fun h ↦ by
        obtain ⟨x, hx, hxe⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp h
        exact e.injective hxe ▸ hx,
      fun h ↦ Ideal.mem_map_of_mem _ h⟩
  rw [ordMax_eq_iff hef]
  exact ⟨(hmem _).mpr (mem_maximalIdeal_pow_ordMax hf),
    fun h ↦ notMem_maximalIdeal_pow_ordMax_succ hf ((hmem _).mp h)⟩

/-- Canonical multiplicity of an embedded hypersurface `H` at an ambient point `w : W`, defined as
`ordMax f` for any generator `f` of the stalk ideal `ι.ker.stalkIdeal w`. -/
noncomputable def multAt {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (w : W) : ℕ :=
  ordMax (H.locallyPrincipal w).choose

/-- A point `w : W` lies in the support of an ideal sheaf `I` if and only if its stalk ideal
`I.stalkIdeal w` is proper (`≠ ⊤`). -/
theorem mem_support_iff_stalkIdeal_ne_top {W : Scheme.{u}} (I : W.IdealSheafData) (w : W) :
    w ∈ (I.support : Set W) ↔ I.stalkIdeal w ≠ ⊤ := by
  obtain ⟨U, hU, hwU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top w)
  change w ∈ I.support ↔ I.stalkIdeal w ≠ ⊤
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hwU,
    Scheme.mem_zeroLocus_iff, I.stalkIdeal_eq_map_germ ⟨U, hU⟩ w hwU]
  constructor
  · intro h htop
    have hle : (I.ideal ⟨U, hU⟩).map (W.presheaf.germ U w hwU).hom ≤
        maximalIdeal (W.presheaf.stalk w) := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact h r hr ((Scheme.mem_basicOpen W r w hwU).mpr hu)
    exact (maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (htop ▸ hle))
  · intro hne r hr hbasic
    have hu := (Scheme.mem_basicOpen W r w hwU).mp hbasic
    exact hne (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hr) hu)

/-- `multAt H w` equals `ordMax f` for EVERY generator `f` of `ι.ker.stalkIdeal w`. -/
theorem multAt_eq_ordMax {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (w : W) {f : W.presheaf.stalk w}
    (hf : ι.ker.stalkIdeal w = Ideal.span {f}) :
    multAt H w = ordMax f := by
  have _ : IsRegularLocalRing (W.presheaf.stalk w) := H.isRegularW.isRegularLocalRing_stalk w
  let g := (H.locallyPrincipal w).choose
  have hg : ι.ker.stalkIdeal w = Ideal.span {g} := (H.locallyPrincipal w).choose_spec
  have hg0 : g ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot w (by rw [hg, h0, Ideal.span_singleton_zero])
  exact ordMax_eq_of_span_eq hg0 (hg.symm.trans hf)

/-- `multAt H w = 0` if and only if `w ∉ Set.range ι`. -/
theorem multAt_eq_zero_iff {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (w : W) :
    multAt H w = 0 ↔ w ∉ Set.range ι := by
  have _ := H.isClosedImmersion
  have _ : IsRegularLocalRing (W.presheaf.stalk w) := H.isRegularW.isRegularLocalRing_stalk w
  obtain ⟨f, hf⟩ := H.locallyPrincipal w
  have hf0 : f ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
  rw [multAt_eq_ordMax H w hf]
  have hrange : w ∈ Set.range ι ↔ ι.ker.stalkIdeal w ≠ ⊤ := by
    rw [← ι.isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker (f := ι),
      mem_support_iff_stalkIdeal_ne_top]
  rw [hrange, not_not, hf, Ideal.span_singleton_eq_top]
  constructor
  · intro h0
    by_contra hnot
    have hmem : f ∈ maximalIdeal (W.presheaf.stalk w) :=
      (IsLocalRing.mem_maximalIdeal f).mpr hnot
    have h1 : 1 ≤ ordMax f := (le_ordMax_iff hf0 1).mpr (by simpa using hmem)
    omega
  · intro hu
    rw [ordMax_eq_iff hf0 0]
    refine ⟨by simp, ?_⟩
    rw [pow_one]
    exact IsLocalRing.notMem_maximalIdeal.mpr hu

/-- `1 ≤ multAt H w` if and only if `w ∈ Set.range ι`. -/
theorem one_le_multAt_iff {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (w : W) :
    1 ≤ multAt H w ↔ w ∈ Set.range ι := by
  constructor
  · intro h1
    by_contra hnot
    have h0 := (multAt_eq_zero_iff H w).mpr hnot
    omega
  · intro hmem
    by_contra hlt
    exact (multAt_eq_zero_iff H w).mp (by omega) hmem

/-- If `multAt H w ≤ 1` for every `w : W`, then `X` is regular. -/
theorem isRegular_of_forall_multAt_le_one {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (hle : ∀ w : W, multAt H w ≤ 1) : IsRegular X := by
  refine H.isRegular_of_forall_ordMax_le_one fun w f hf _ ↦ ?_
  rw [← multAt_eq_ordMax H w hf]
  exact hle w

/-- The `m`-equimultiple locus `{w ∈ W | m ≤ multAt H w}` of an embedded hypersurface `H`. -/
def equimultipleLocus {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (m : ℕ) : Set W :=
  {w : W | m ≤ multAt H w}

@[simp]
theorem mem_equimultipleLocus_iff {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (m : ℕ) (w : W) :
    w ∈ equimultipleLocus H m ↔ m ≤ multAt H w :=
  Iff.rfl

/-- For `1 ≤ m`, the `m`-equimultiple locus is contained in `Set.range ι`. -/
theorem equimultipleLocus_subset_range {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) {m : ℕ} (hm : 1 ≤ m) :
    equimultipleLocus H m ⊆ Set.range ι := fun w hw ↦
  (one_le_multAt_iff H w).mp (hm.trans hw)

/-- On an affine blowup chart `ψ q = w'` over `w = I.blowupToBase w'`, the prime `q` contracts to
`maximalIdeal (W.presheaf.stalk w)`. -/
private theorem comap_eq_maximalIdeal_of_blowupStalkChart {W : Scheme.{u}} (I : W.IdealSheafData)
    {w' : I.blowup} {a : W.presheaf.stalk (I.blowupToBase w')}
    (ha : a ∈ I.stalkIdeal (I.blowupToBase w'))
    (q : PrimeSpectrum ((I.stalkIdeal (I.blowupToBase w')).affineBlowup a (Localization.Away a)))
    (hq : (affineBlowupι (Localization.Away a) ha ≫ blowupStalkChart I (I.blowupToBase w')) q =
      w') :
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

/-- Pull back a principal ideal generator across a ring equivalence without triggering heavy
definitional unfolding of stalk colimits. -/
private theorem ideal_eq_span_of_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : Ideal R} {g : S} (h : I.map e.toRingHom = Ideal.span {g}) :
    I = Ideal.span {e.symm g} := by
  have h1 := congrArg (Ideal.map e.symm.toRingHom) h
  rwa [Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id,
    Ideal.map_span, Set.image_singleton] at h1

/-- Pure-algebra lemma for the trivial affine blowup chart `B = I.affineBlowup 1` when `I = ⊤`. -/
private theorem ordMax_affineBlowup_one {A : Type u} [CommRing A] [IsRegularLocalRing A]
    {I : Ideal A} (_h1 : (1 : A) ∈ I) {f : A} (hf0 : f ≠ 0)
    (Q : Ideal (I.affineBlowup (1 : A) (Localization.Away (1 : A)))) [Q.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime Q)]
    (hQ_over : Q.comap (algebraMap A _) = maximalIdeal A) :
    let B := I.affineBlowup (1 : A) (Localization.Away (1 : A))
    ∃ g : Localization.AtPrime Q,
      (((Ideal.span {f}).map (algebraMap A (Localization.Away (1 : A)))).comap
        (algebraMap B (Localization.Away (1 : A)))).map
          (algebraMap B (Localization.AtPrime Q)) = Ideal.span {g} ∧
      g ≠ 0 ∧ ordMax g = ordMax f := by
  intro B
  have hA1_bij : Function.Bijective (algebraMap A (Localization.Away (1 : A))) :=
    (IsLocalization.atUnits A (Submonoid.powers (1 : A)) (by
      rintro _ ⟨n, rfl⟩; simp)).bijective
  have hAB_bij : Function.Bijective (algebraMap A B) := by
    refine ⟨fun x y hxy ↦ hA1_bij.1 (congrArg Subtype.val hxy), fun b ↦ ?_⟩
    obtain ⟨x, hx⟩ := hA1_bij.2 b.1
    exact ⟨x, Subtype.ext hx⟩
  let eAB : A ≃+* B := RingEquiv.ofBijective (algebraMap A B) hAB_bij
  have _ : Nontrivial B := eAB.injective.nontrivial
  have _ : IsLocalRing B := IsLocalRing.of_surjective' eAB.toRingHom eAB.surjective
  have _ : IsNoetherianRing (Localization.AtPrime Q) :=
    ‹IsRegularLocalRing (Localization.AtPrime Q)›.toIsNoetherian
  have _ : IsNoetherianRing A := ‹IsRegularLocalRing A›.toIsNoetherian
  have hq_max : Q = maximalIdeal B := by
    have h1' : (maximalIdeal A).map eAB.toRingHom = maximalIdeal B :=
      IsLocalRing.map_ringEquiv_maximalIdeal eAB
    rw [← h1', ← hQ_over]
    exact (Ideal.map_comap_of_surjective eAB.toRingHom eAB.surjective Q).symm
  have hBq_bij : Function.Bijective (algebraMap B (Localization.AtPrime Q)) :=
    (IsLocalization.atUnits B Q.primeCompl (fun x hx ↦ by
      have hx' : x ∉ maximalIdeal B := hq_max ▸ hx
      exact IsLocalRing.notMem_maximalIdeal.mp hx')).bijective
  let eBq : B ≃+* Localization.AtPrime Q :=
    RingEquiv.ofBijective (algebraMap B (Localization.AtPrime Q)) hBq_bij
  have hsat : ((Ideal.span {f}).map (algebraMap A (Localization.Away (1 : A)))).comap
      (algebraMap B (Localization.Away (1 : A))) = Ideal.span {eAB f} := by
    ext b
    obtain ⟨r, rfl⟩ := eAB.surjective b
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    have hmap_span : (Ideal.span {f}).map (algebraMap A (Localization.Away (1 : A))) =
        Ideal.span {algebraMap A (Localization.Away (1 : A)) f} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [hmap_span, Ideal.mem_span_singleton]
    change (∃ c, algebraMap A (Localization.Away (1 : A)) r =
      algebraMap A (Localization.Away (1 : A)) f * c) ↔ ∃ d, eAB r = eAB f * d
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨d, rfl⟩ := hA1_bij.2 c
      refine ⟨eAB d, ?_⟩
      rw [← map_mul]; exact congrArg eAB (hA1_bij.1 (by rw [hc, map_mul]))
    · rintro ⟨d, hd⟩
      obtain ⟨d', rfl⟩ := eAB.surjective d
      refine ⟨algebraMap A (Localization.Away (1 : A)) d', ?_⟩
      rw [← map_mul]; exact congrArg (algebraMap A (Localization.Away (1 : A)))
        (eAB.injective (by rw [hd, map_mul]))
  refine ⟨eBq (eAB f), ?_, fun h0 ↦ hf0 (eAB.injective (eBq.injective (by
    rw [h0, map_zero, map_zero]))), ordMax_ringEquiv (eAB.trans eBq) hf0⟩
  rw [hsat, Ideal.map_span, Set.image_singleton]; rfl

/-- Outside the blowup center `I.support`, the strict transform preserves `multAt`. -/
theorem multAt_strictTransform_eq_of_notMem_support {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥) {w' : I.blowup} (hw : I.blowupToBase w' ∉ (I.support : Set W)) :
    multAt (H.strictTransform I hI) w' = multAt H (I.blowupToBase w') := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let w := I.blowupToBase w'
  let A := W.presheaf.stalk w
  have _ : IsRegularLocalRing A := H.isRegularW.isRegularLocalRing_stalk w
  have _ : IsRegularLocalRing (I.blowup.presheaf.stalk w') :=
    (H.strictTransform I hI).isRegularW.isRegularLocalRing_stalk w'
  have hI_top : I.stalkIdeal w = ⊤ := by
    by_contra hne
    exact hw ((mem_support_iff_stalkIdeal_ne_top I w).mpr hne)
  have h1 : (1 : A) ∈ I.stalkIdeal w := hI_top ▸ trivial
  obtain ⟨u, hu, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I w rfl
  have hcov := iSup_opensRange_affineBlowupι (I := I.stalkIdeal w)
    (s := fun _ : Unit ↦ (1 : A)) (by rw [hI_top, Set.range_const, Ideal.span_singleton_one])
  obtain ⟨⟨⟩, q, hqu⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (hcov.ge (show u ∈ (⊤ : (Proj (grade (I.stalkIdeal w))).Opens) from trivial))
  let B := (I.stalkIdeal w).affineBlowup (1 : A) (Localization.Away (1 : A))
  let ψ := affineBlowupι (Localization.Away (1 : A)) h1 ≫ blowupStalkChart I w
  have hψq : ψ q = w' := by
    change blowupStalkChart I w ((affineBlowupι (Localization.Away (1 : A)) h1) q) = w'
    rw [hqu, hu]
  have hQ_over : q.asIdeal.comap (algebraMap A B) = maximalIdeal A :=
    comap_eq_maximalIdeal_of_blowupStalkChart I h1 q hψq
  have _ : q.asIdeal.IsPrime := q.2
  let e_stalk := blowupStalkChartAffineEquiv I w h1 q
  have hreg_stalk : IsRegularLocalRing (I.blowup.presheaf.stalk (ψ q)) :=
    (H.strictTransform I hI).isRegularW.isRegularLocalRing_stalk (ψ q)
  have hreg_q : IsRegularLocalRing (Localization.AtPrime q.asIdeal) := .of_ringEquiv e_stalk
  have _ : IsNoetherianRing (I.blowup.presheaf.stalk (ψ q)) := hreg_stalk.toIsNoetherian
  have _ : IsNoetherianRing (Localization.AtPrime q.asIdeal) := hreg_q.toIsNoetherian
  obtain ⟨f, hf⟩ := H.locallyPrincipal w
  have hf0 : f ≠ 0 := fun h0 ↦
    H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
  obtain ⟨g, hsat, hg0, hord⟩ := ordMax_affineBlowup_one h1 hf0 q.asIdeal hQ_over
  have hmap := stalkIdeal_strictTransform_affineBlowup_eq ι I w h1 q
  dsimp only at hmap
  rw [hf, hsat] at hmap
  have hgen : (I.blowupMap ι).ker.stalkIdeal (ψ q) = Ideal.span {e_stalk.symm g} :=
    ideal_eq_span_of_map_ringEquiv e_stalk hmap
  calc multAt (H.strictTransform I hI) w'
      = multAt (H.strictTransform I hI) (ψ q) := by rw [hψq]
    _ = ordMax (e_stalk.symm g) := multAt_eq_ordMax (H.strictTransform I hI) (ψ q) hgen
    _ = ordMax g := ordMax_ringEquiv e_stalk.symm hg0
    _ = ordMax f := hord
    _ = multAt H w := (multAt_eq_ordMax H w hf).symm

end Multiplicity

/-! ### Section 2: Blowup Monotonicity of `multAt` -/

section BlowupMonotonicity

/-- Pure algebra saturation lemma: if `a_B := algebraMap S B a` is a prime element of `B`,
`algebraMap S B f = a_B ^ m * f_B`, and `f_B ∉ Ideal.span {a_B}`, then the saturation
`((Ideal.span {f}) · S_a) ∩ B` equals `Ideal.span {f_B}`. -/
private theorem saturated_affineBlowup_eq_span {S : Type u} [CommRing S]
    (I : Ideal S) {a : S} (_ha : a ∈ I) {f : S} {m : ℕ}
    (f_B : I.affineBlowup a (Localization.Away a))
    (hf_eq : algebraMap S _ f = algebraMap S _ a ^ m * f_B)
    (ha_prime : Prime (algebraMap S (I.affineBlowup a (Localization.Away a)) a))
    (hf_not : f_B ∉ Ideal.span {algebraMap S (I.affineBlowup a (Localization.Away a)) a}) :
    let B := I.affineBlowup a (Localization.Away a)
    ((Ideal.span {f}).map (algebraMap S (Localization.Away a))).comap
      (algebraMap B (Localization.Away a)) = Ideal.span {f_B} := by
  intro B
  let aB : B := algebraMap S B a
  have ha_reg : IsRegular aB := Ideal.isRegular_algebraMap_affineBlowup (I := I) (a := a)
  have _ : IsLocalization.Away aB (Localization.Away a) :=
    isLocalization_powers_algebraMap_affineBlowup I a
  apply le_antisymm
  · intro h hh
    rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hh
    obtain ⟨c, hc⟩ := hh
    obtain ⟨⟨d, ⟨_, k, rfl⟩⟩, hcd⟩ := IsLocalization.surj (Submonoid.powers aB) c
    have hmul : algebraMap B (Localization.Away a) (aB ^ k * h) =
        algebraMap B (Localization.Away a) (algebraMap S B f * d) := by
      rw [map_mul, map_pow, mul_comm (algebraMap B (Localization.Away a) aB ^ k), hc, mul_assoc]
      have hcd' : c * algebraMap B (Localization.Away a) aB ^ k =
          algebraMap B (Localization.Away a) d := by simpa only [map_pow] using hcd
      rw [hcd', map_mul, ← IsScalarTower.algebraMap_apply S B (Localization.Away a)]
    have hmulB : aB ^ k * h = aB ^ m * (f_B * d) := by
      have hinj : Function.Injective (algebraMap B (Localization.Away a)) := Subtype.val_injective
      have h1 := hinj hmul
      rw [hf_eq, mul_assoc] at h1
      exact h1
    rw [Ideal.mem_span_singleton]
    by_cases hkm : k ≤ m
    · have h1 : aB ^ k * h = aB ^ k * (aB ^ (m - k) * (f_B * d)) := by
        calc aB ^ k * h = aB ^ m * (f_B * d) := hmulB
          _ = aB ^ (k + (m - k)) * (f_B * d) := by rw [Nat.add_sub_cancel' hkm]
          _ = aB ^ k * (aB ^ (m - k) * (f_B * d)) := by rw [pow_add, mul_assoc]
      have h2 := (ha_reg.pow k).left h1
      exact ⟨aB ^ (m - k) * d, by rw [h2]; ring⟩
    · have h1 : aB ^ m * (aB ^ (k - m) * h) = aB ^ m * (f_B * d) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega : m ≤ k), hmulB]
      have h2 : aB ^ (k - m) * h = f_B * d := (ha_reg.pow m).left h1
      have hdvd : aB ^ (k - m) ∣ d := by
        have hstep : ∀ n : ℕ, ∀ x : B, aB ^ n ∣ f_B * x → aB ^ n ∣ x := by
          intro n
          induction n with
          | zero => intro x _; exact one_dvd x
          | succ n ih =>
            intro x hx
            have h1' : aB ∣ f_B * x := (dvd_pow_self aB (Nat.succ_ne_zero n)).trans hx
            rcases ha_prime.dvd_or_dvd h1' with hf_dvd | hx_dvd
            · exact absurd (Ideal.mem_span_singleton.mpr hf_dvd) hf_not
            · obtain ⟨x', rfl⟩ := hx_dvd
              have hpow : aB * (aB ^ n) ∣ aB * (f_B * x') := by
                have htmp : aB ^ (n + 1) = aB * aB ^ n := pow_succ' aB n
                rw [← htmp]; simpa [mul_left_comm] using hx
              obtain ⟨q, hq⟩ := hpow
              have hq' : aB ^ n ∣ f_B * x' :=
                ⟨q, ha_reg.left (show aB * (f_B * x') = aB * (aB ^ n * q) by rw [hq, mul_assoc])⟩
              obtain ⟨r, rfl⟩ := ih x' hq'
              exact ⟨r, by rw [pow_succ', mul_assoc]⟩
        exact hstep (k - m) d ⟨h, by rw [h2]⟩
      obtain ⟨d', rfl⟩ := hdvd
      have h3 : aB ^ (k - m) * h = aB ^ (k - m) * (f_B * d') := by rw [h2]; ring
      exact ⟨d', (ha_reg.pow (k - m)).left h3⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton]
    have hu : IsUnit (algebraMap S (Localization.Away a) a ^ m) :=
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).pow m
    refine ⟨(hu.unit⁻¹ : (Localization.Away a)ˣ), ?_⟩
    have h1 := congrArg (algebraMap B (Localization.Away a)) hf_eq
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply S B (Localization.Away a),
      ← IsScalarTower.algebraMap_apply S B (Localization.Away a)] at h1
    calc algebraMap B (Localization.Away a) f_B
        = ((hu.unit⁻¹ : (Localization.Away a)ˣ) : Localization.Away a) *
            (algebraMap S (Localization.Away a) a ^ m *
              algebraMap B (Localization.Away a) f_B) := by
          rw [← mul_assoc, hu.val_inv_mul, one_mul]
      _ = algebraMap S (Localization.Away a) f *
            ((hu.unit⁻¹ : (Localization.Away a)ˣ) : Localization.Away a) := by
          rw [← h1, mul_comm]

/-- Pattern-matching regular parameter pair for 2D point blowups so that
`dim2Tuple u v (Fin.castLE _ 0) = u` and `dim2Tuple u v (Fin.castLE _ 1) = v` definitionally. -/
private def dim2Tuple {S : Type u} (u v : S) : Fin 2 → S
  | 0 => u
  | 1 => v

/-- 2-dimensional point-blowup multiplicity non-increase: in a 2D regular local ring `S` with
`Ideal.span {u, v} = maximalIdeal S`, if `ordMax f = m` and `algebraMap S B f = u_B ^ m * f_B`,
then `f_B ∉ Ideal.span {u_B}` and for every prime `Q` of `B` lying over `maximalIdeal S`,
`ordMax (algebraMap B (Localization.AtPrime Q) f_B) ≤ m`. -/
private theorem ordMax_pointBlowup_dim_two_le {S : Type u} [CommRing S] [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 2) {u v : S} (hspan : Ideal.span {u, v} = maximalIdeal S)
    {f : S} (hf0 : f ≠ 0) :
    let B := (maximalIdeal S).affineBlowup u (Localization.Away u)
    ∃ f_B : B, algebraMap S B f = algebraMap S B u ^ ordMax f * f_B ∧
      f_B ∉ Ideal.span {algebraMap S B u} ∧
      ∀ (Q : Ideal B) [Q.IsPrime], Q.comap (algebraMap S B) = maximalIdeal S →
        ordMax (algebraMap B (Localization.AtPrime Q) f_B) ≤ ordMax f := by
  classical
  intro B
  let m := ordMax f
  have hv_mem : v ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
  have hf_mem : f ∈ Ideal.span {u, v} ^ m := hspan.symm ▸ mem_maximalIdeal_pow_ordMax hf0
  have hf_not : f ∉ maximalIdeal S ^ (m + 1) := notMem_maximalIdeal_pow_ordMax_succ hf0
  obtain ⟨c, hc_eq⟩ := exists_homog_expansion_pair m hf_mem
  let v_B : B := ⟨divBy v u, Ideal.divBy_mem_affineBlowup hv_mem⟩
  have hvB_mul : algebraMap S B u * v_B = algebraMap S B v :=
    Subtype.ext (algebraMap_mul_divBy v u)
  let f_B : B := ∑ k : Fin (m + 1), algebraMap S B (c k) * v_B ^ k.1
  have hf_eq : algebraMap S B f = algebraMap S B u ^ m * f_B := by
    dsimp only [f_B]
    rw [hc_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← hvB_mul, mul_pow,
      show algebraMap S B u ^ m = algebraMap S B u ^ (m - k.1) * algebraMap S B u ^ k.1 by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]]
    ring
  have hrange : Ideal.span (Set.range (dim2Tuple u v)) = maximalIdeal S := by
    rw [← hspan]; congr 1; ext t
    simp only [Set.mem_range, Fin.exists_fin_two, dim2Tuple, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  have hrank : (maximalIdeal S).spanFinrank = 2 := by
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)
    rw [hdim] at h; exact_mod_cast h
  have hset : maximalIdeal S = Ideal.span (dim2Tuple u v '' {j : Fin 2 | (j : ℕ) < 2}) := by
    rw [← hrange]; congr 1; ext t
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Fin.exists_fin_two, dim2Tuple]
    tauto
  have hu_mem : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
  let a : S := dim2Tuple u v (Fin.castLE (le_refl 2) (0 : Fin 2))
  have ha_mem : a ∈ maximalIdeal S := hu_mem
  let B' := (maximalIdeal S).affineBlowup a (Localization.Away a)
  let _ : Algebra (S ⧸ maximalIdeal S) (B' ⧸ Ideal.span {algebraMap S B' a}) :=
    IsRegularLocalRing.affineBlowupQuotientAlgebra ha_mem
  let e1 : (B' ⧸ Ideal.span {algebraMap S B' a}) ≃ₐ[S ⧸ maximalIdeal S]
      MvPolynomial {j : Fin 2 // j ≠ 0} (S ⧸ maximalIdeal S) :=
    (IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient (le_refl 2)
      hrange hrank hset (0 : Fin 2)).symm
  let fTo : MvPolynomial {j : Fin 2 // j ≠ 0} (ResidueField S) →+* Polynomial (ResidueField S) :=
    MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
  let fInv : Polynomial (ResidueField S) →+* MvPolynomial {j : Fin 2 // j ≠ 0} (ResidueField S) :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X ⟨1, by decide⟩)
  let toPoly : MvPolynomial {j : Fin 2 // j ≠ 0} (ResidueField S) ≃+*
      Polynomial (ResidueField S) :=
    { toFun := fTo
      invFun := fInv
      left_inv := fun p ↦ by
        have hcomp : fInv.comp fTo = RingHom.id _ := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [fTo, fInv]
          · rintro ⟨j, hj⟩
            have hj1 : j = 1 := by fin_cases j <;> simp_all
            subst hj1; simp [fTo, fInv]
        exact congrArg (fun φ : _ →+* _ ↦ φ p) hcomp
      right_inv := fun p ↦ by
        have hcomp : fTo.comp fInv = RingHom.id _ := by
          apply Polynomial.ringHom_ext
          · intro c; simp [fTo, fInv]
          · simp [fTo, fInv]
        exact congrArg (fun φ : _ →+* _ ↦ φ p) hcomp
      map_mul' := fTo.map_mul
      map_add' := fTo.map_add }
  let ePoly : (B ⧸ Ideal.span {algebraMap S B u}) ≃+* Polynomial (ResidueField S) :=
    e1.toRingEquiv.trans toPoly
  let ψ : B →+* Polynomial (ResidueField S) :=
    ePoly.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {algebraMap S B u}))
  have hψ_surj : Function.Surjective ψ := ePoly.surjective.comp Ideal.Quotient.mk_surjective
  have hψ_vB : ψ v_B = Polynomial.X := by
    have hv1 : e1 (Ideal.Quotient.mk (Ideal.span {algebraMap S B' a}) v_B) =
        MvPolynomial.X ⟨1, by decide⟩ :=
      IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient_symm_mk (le_refl 2)
        hrange hrank hset (0 : Fin 2) ⟨1, by decide⟩
    change toPoly (e1 (Ideal.Quotient.mk (Ideal.span {algebraMap S B' a}) v_B)) = Polynomial.X
    rw [hv1]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have hψ_alg : ∀ r : S, ψ (algebraMap S B r) = Polynomial.C (residue S r) := fun r ↦ by
    have hmk : Ideal.Quotient.mk (Ideal.span {algebraMap S B' a}) (algebraMap S B' r) =
        algebraMap (S ⧸ maximalIdeal S) (B' ⧸ Ideal.span {algebraMap S B' a})
          (Ideal.Quotient.mk (maximalIdeal S) r) := rfl
    change toPoly (e1 (Ideal.Quotient.mk (Ideal.span {algebraMap S B' a}) (algebraMap S B' r))) =
      Polynomial.C (residue S r)
    rw [hmk, e1.commutes]
    exact MvPolynomial.eval₂Hom_C _ _ _
  have hψ_fB : ψ f_B = ∑ k : Fin (m + 1), Polynomial.C (residue S (c k)) * Polynomial.X ^ k.1 := by
    dsimp only [f_B]; rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_pow, hψ_alg, hψ_vB]
  have hψ_fB_ne : ψ f_B ≠ 0 := by
    intro h0
    apply hf_not
    rw [hc_eq]
    refine Ideal.sum_mem _ fun k _ ↦ ?_
    have hcoeff : residue S (c k) = 0 := by
      have h1 := congrArg (fun p : Polynomial (ResidueField S) ↦ p.coeff k.1) (hψ_fB.symm.trans h0)
      have hsum : (∑ j : Fin (m + 1), Polynomial.C (residue S (c j)) *
          Polynomial.X ^ j.1).coeff k.1 =
          ∑ j : Fin (m + 1), (Polynomial.C (residue S (c j)) * Polynomial.X ^ j.1).coeff k.1 :=
        map_sum (Polynomial.lcoeff (ResidueField S) k.1) _ _
      rw [Polynomial.coeff_zero, hsum] at h1
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at h1
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right_iff.mpr fun heq ↦
          absurd heq (Fin.val_ne_of_ne hjk.symm))
        (fun h ↦ absurd (Finset.mem_univ k) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
      exact h1
    have hck : c k ∈ maximalIdeal S :=
      (Ideal.Quotient.eq_zero_iff_mem).mp hcoeff
    have hprod : u ^ (m - k.1) * v ^ k.1 ∈ maximalIdeal S ^ m := by
      have h1 : u ^ (m - k.1) ∈ maximalIdeal S ^ (m - k.1) := Ideal.pow_mem_pow hu_mem _
      have h2 : v ^ k.1 ∈ maximalIdeal S ^ k.1 := Ideal.pow_mem_pow hv_mem _
      have h3 := Ideal.mul_mem_mul h1 h2
      rwa [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)] at h3
    rw [mul_assoc, pow_succ']
    exact Ideal.mul_mem_mul hck hprod
  have hf_not_u : f_B ∉ Ideal.span {algebraMap S B u} := fun hmem ↦
    hψ_fB_ne (by
      dsimp only [ψ, RingHom.comp_apply]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero])
  refine ⟨f_B, hf_eq, hf_not_u, fun Q _ hQ_over ↦ ?_⟩
  by_cases h0 : algebraMap B (Localization.AtPrime Q) f_B = 0
  · rw [h0, ordMax_zero]; exact Nat.zero_le m
  have huQ : algebraMap S B u ∈ Q := by
    rw [← Ideal.mem_comap, hQ_over]; exact hu_mem
  have hker_le : RingHom.ker ψ ≤ Q := by
    intro b hb
    rw [RingHom.mem_ker] at hb
    have hmk0 : Ideal.Quotient.mk (Ideal.span {algebraMap S B u}) b = 0 :=
      ePoly.injective (hb.trans (map_zero _).symm)
    exact (Ideal.span_singleton_le_iff_mem Q).mpr huQ (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
  have _ : IsRegularRing B :=
    IsRegularLocalRing.isRegularRing_affineBlowup_of_regularSystem (le_refl 2)
      hrange hrank hset (0 : Fin 2)
  have _ : IsRegularLocalRing (Localization.AtPrime Q) := isRegularRing_iff.mp inferInstance Q
  by_contra hgt
  change ¬ ordMax (algebraMap B (Localization.AtPrime Q) f_B) ≤ m at hgt
  obtain ⟨r, hrQ, hrf⟩ := exists_notMem_mul_mem_pow_of_mem_loc_pow Q
    ((le_ordMax_iff h0 (m + 1)).mp (by omega))
  let P : Ideal (Polynomial (ResidueField S)) := Q.map ψ
  have hP_prime : P.IsPrime := isPrime_map_of_surjective_ker_le hψ_surj hker_le
  have hrP : ψ r ∉ P := fun hrp ↦ hrQ ((comap_map_of_surjective_ker_le hψ_surj hker_le) ▸ hrp)
  have hrf_mem : ψ r * ψ f_B ∈ P ^ (m + 1) := by
    rw [← map_mul, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem ψ hrf
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.bot_pow (Nat.succ_ne_zero m), Ideal.mem_bot] at hrf_mem
    rcases mul_eq_zero.mp hrf_mem with hr0 | hf0'
    · exact hrP (by rw [hr0]; exact P.zero_mem)
    · exact hψ_fB_ne hf0'
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal P
  have hg' : P = Ideal.span {g} := hg
  have hg0 : g ≠ 0 := fun h0' ↦ hP_ne_bot (by rw [hg', h0', Ideal.span_singleton_zero])
  have hg_prime : Prime g := (Ideal.span_singleton_prime hg0).mp (hg' ▸ hP_prime)
  have hg_deg : 1 ≤ g.natDegree := by
    by_contra hlt
    have hdeg0 : g.natDegree = 0 := by omega
    have hu_g : IsUnit g := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      exact (Polynomial.isUnit_C).mpr (Ne.isUnit (fun h0' ↦ hg0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0', map_zero])))
    exact hP_prime.ne_top (by rw [hg', Ideal.span_singleton_eq_top]; exact hu_g)
  rw [hg', Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hrf_mem
  have hdvd : g ^ (m + 1) ∣ ψ f_B := by
    have hstep : ∀ n : ℕ, ∀ x : Polynomial (ResidueField S),
        g ^ n ∣ ψ r * x → g ^ n ∣ x := by
      intro n
      induction n with
      | zero => intro x _; exact one_dvd x
      | succ n ih =>
        intro x hx
        have h1' : g ∣ ψ r * x := (dvd_pow_self g (Nat.succ_ne_zero n)).trans hx
        rcases hg_prime.dvd_or_dvd h1' with hr_dvd | hx_dvd
        · exact absurd (by rw [hg']; exact Ideal.mem_span_singleton.mpr hr_dvd) hrP
        · obtain ⟨x', rfl⟩ := hx_dvd
          have hq : g ^ n ∣ ψ r * x' := by
            obtain ⟨q, hq⟩ := hx
            refine ⟨q, mul_left_cancel₀ hg0 ?_⟩
            calc g * (ψ r * x') = ψ r * (g * x') := by ring
              _ = g ^ (n + 1) * q := hq
              _ = g * (g ^ n * q) := by rw [pow_succ']; ring
          obtain ⟨q', rfl⟩ := ih x' hq
          exact ⟨q', by rw [pow_succ', mul_assoc]⟩
    exact hstep (m + 1) (ψ f_B) hrf_mem
  have hdeg_fB : (ψ f_B).natDegree ≤ m := by
    rw [hψ_fB]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_)
    exact (Polynomial.natDegree_C_mul_X_pow_le (residue S (c k)) k.1).trans (Nat.le_of_lt_succ k.2)
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hψ_fB_ne
  rw [Polynomial.natDegree_pow] at hdeg_le
  have : m + 1 ≤ (m + 1) * g.natDegree := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- A nonzero homogeneous polynomial in 3 variables over a field has nonzero dehomogenization
on every standard affine chart. -/
private theorem dehomogChart_ne_zero_of_isHomogeneous {k : Type*} [Field k]
    {F : MvPolynomial (Fin 3) k} {m : ℕ} (hF : F.IsHomogeneous m) (hF0 : F ≠ 0) (j : Fin 3) :
    dehomogChart k j F ≠ 0 := by
  classical
  let σ : Equiv.Perm (Fin 3) := Equiv.swap j 2
  let F' : MvPolynomial (Fin 3) k := MvPolynomial.rename σ F
  have hF' : F'.IsHomogeneous m := by
    dsimp only [F']; rw [F.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
    rw [MvPolynomial.rename_monomial]
    intro t ht
    rw [MvPolynomial.coeff_monomial] at ht
    split_ifs at ht with hts
    · subst hts
      have hdeg := hF (MvPolynomial.mem_support_iff.mp hs)
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp),
        ← Finsupp.weight_apply]
      exact hdeg
    · exact absurd rfl ht
  have hF'0 : F' ≠ 0 := fun h0 ↦ hF0 <| by
    have := congrArg (MvPolynomial.rename σ.symm) h0
    simpa [F', MvPolynomial.rename_rename] using this
  obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hF'0)
  have hs_deg : s 0 + s 1 + s 2 = m := by
    have := hF' (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  let s2 : Fin 2 →₀ ℕ := Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)
  have hcoeff : (dehomogChart k j F).coeff s2 = F'.coeff s := by
    change (dehomog2 k F').coeff s2 = F'.coeff s
    conv_lhs => rw [F'.as_sum, map_sum]
    rw [show (∑ x ∈ F'.support, dehomog2 k (MvPolynomial.monomial x (F'.coeff x))).coeff s2 =
        ∑ x ∈ F'.support, (dehomog2 k (MvPolynomial.monomial x (F'.coeff x))).coeff s2 from
      map_sum (MvPolynomial.lcoeff (σ := Fin 2) k s2) _ _]
    refine (Finset.sum_eq_single s (fun u hu hus ↦ ?_) (fun hnot ↦ absurd hs hnot)).trans ?_
    · have hu_deg : u 0 + u 1 + u 2 = m := by
        have := hF' (MvPolynomial.mem_support_iff.mp hu)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
      rw [show dehomog2 k (MvPolynomial.monomial u (F'.coeff u)) =
          MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1,
            (1 : MvPolynomial (Fin 2) k)] (MvPolynomial.monomial u (F'.coeff u)) from rfl,
        MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one]
      have hmon : MvPolynomial.C (F'.coeff u) *
          ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ u 0 *
           (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ u 1) =
          MvPolynomial.monomial (Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1)) (F'.coeff u) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two]
        simp [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [hmon, MvPolynomial.coeff_monomial]
      refine ite_eq_right_iff.mpr fun heq ↦ False.elim <| hus ?_
      have h0 : u 0 = s 0 := by
        simpa [s2, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] using
          congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
      have h1 : u 1 = s 1 := by
        simpa [s2, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] using
          congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
      ext i; fin_cases i
      · exact h0
      · exact h1
      · change u 2 = s 2; omega
    · rw [show dehomog2 k (MvPolynomial.monomial s (F'.coeff s)) =
          MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1,
            (1 : MvPolynomial (Fin 2) k)] (MvPolynomial.monomial s (F'.coeff s)) from rfl,
        MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one]
      have hmon : MvPolynomial.C (F'.coeff s) *
          ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ s 0 *
           (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ s 1) =
          MvPolynomial.monomial s2 (F'.coeff s) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two]
        simp [s2, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [hmon, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  intro h0
  rw [h0] at hcoeff
  have hzero : (0 : MvPolynomial (Fin 2) k).coeff s2 = 0 := by simp
  exact MvPolynomial.mem_support_iff.mp hs (hzero.symm.trans hcoeff).symm

/-- Strict transform on a 3D point-blowup chart is not divisible by the exceptional parameter. -/
private theorem strictTransform_pointBlowup_notMem_span {S : Type u} [CommRing S]
    [IsRegularLocalRing S] (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) (j : Fin 3) {f : S} (hf0 : f ≠ 0) :
    let a := paramTuple u v z j
    let B := (maximalIdeal S).affineBlowup a (Localization.Away a)
    ∃ f_B : B, algebraMap S B f = algebraMap S B a ^ ordMax f * f_B ∧
      f_B ∉ Ideal.span {algebraMap S B a} := by
  intro a B
  have hf_mem : f ∈ maximalIdeal S ^ ordMax f := mem_maximalIdeal_pow_ordMax hf0
  have hF0 : initialForm hdim hspan (ordMax f) hf_mem ≠ 0 := by
    rw [Ne, initialForm_eq_zero_iff]; exact notMem_maximalIdeal_pow_ordMax_succ hf0
  have hF_hom := initialForm_isHomogeneous hdim hspan (ordMax f) hf_mem
  obtain ⟨f_B, ⟨hf_eq, hf_img⟩, _⟩ :=
    existsUnique_strictTransform_pointBlowup hdim hspan j hf_mem
  refine ⟨f_B, hf_eq, fun hmem ↦ ?_⟩
  have h0 : dehomogChart (ResidueField S) j (initialForm hdim hspan (ordMax f) hf_mem) = 0 := by
    rw [← hf_img, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  exact dehomogChart_ne_zero_of_isHomogeneous hF_hom hF0 j h0

/-- Strict transform on a 3D curve-blowup chart `B = (u, z).affineBlowup u` is not divisible by
the exceptional parameter `u_B`. -/
private theorem strictTransform_curveBlowup_notMem_span {S : Type u} [CommRing S]
    [IsRegularLocalRing S] (hdim : ringKrullDim S = 3) {u v z : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S) {f : S} (hf0 : f ≠ 0)
    (hf_curve : f ∈ Ideal.span {u, z} ^ ordMax f) :
    let B := (Ideal.span {u, z}).affineBlowup u (Localization.Away u)
    ∃ f_B : B, algebraMap S B f = algebraMap S B u ^ ordMax f * f_B ∧
      f_B ∉ Ideal.span {algebraMap S B u} := by
  intro B
  let m := ordMax f
  obtain ⟨f_B, hf_eq, _⟩ := existsUnique_strictTransform_curveBlowup_u hf_curve
  refine ⟨f_B, hf_eq, fun hmem ↦ ?_⟩
  obtain ⟨c, hc_eq⟩ := exists_homog_expansion_pair m hf_curve
  have hzI : z ∈ Ideal.span {u, z} := Ideal.subset_span (by simp)
  let z_B : B := ⟨divBy z u, Ideal.divBy_mem_affineBlowup hzI⟩
  have hzB_mul : algebraMap S B u * z_B = algebraMap S B z :=
    Subtype.ext (algebraMap_mul_divBy z u)
  have hfB_sum : f_B = ∑ k : Fin (m + 1), algebraMap S B (c k) * z_B ^ k.1 := by
    apply ((Ideal.isRegular_algebraMap_affineBlowup (I := Ideal.span {u, z}) (a := u)).pow m).left
    dsimp only
    rw [← hf_eq, hc_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← hzB_mul, mul_pow,
      show algebraMap S B u ^ m = algebraMap S B u ^ (m - k.1) * algebraMap S B u ^ k.1 by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)]]
    ring
  have hu_m : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
  have hz_m : z ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
  let ψ : B →+* Polynomial (ResidueField S) := curveBlowupFiberHom hdim hspan
  have hψ0 : ψ f_B = 0 := by
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
    have hres_u : residue S u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu_m
    rw [hg, map_mul, curveBlowupFiberHom_algebraMap, hres_u, map_zero, zero_mul]
  have hψ_sum : ψ f_B = ∑ k : Fin (m + 1), Polynomial.C (residue S (c k)) * Polynomial.X ^ k.1 := by
    rw [hfB_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, curveBlowupFiberHom_algebraMap, curveBlowupFiberHom_divBy_z]
  have hnot : f ∉ maximalIdeal S ^ (m + 1) := notMem_maximalIdeal_pow_ordMax_succ hf0
  apply hnot
  rw [hc_eq]
  refine Ideal.sum_mem _ fun k _ ↦ ?_
  have hcoeff : residue S (c k) = 0 := by
    have h1 := congrArg (fun p : Polynomial (ResidueField S) ↦ p.coeff k.1) (hψ_sum.symm.trans hψ0)
    have hsum : (∑ j : Fin (m + 1), Polynomial.C (residue S (c j)) *
        Polynomial.X ^ j.1).coeff k.1 =
        ∑ j : Fin (m + 1), (Polynomial.C (residue S (c j)) * Polynomial.X ^ j.1).coeff k.1 :=
      map_sum (Polynomial.lcoeff (ResidueField S) k.1) _ _
    rw [Polynomial.coeff_zero, hsum] at h1
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at h1
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd heq (Fin.val_ne_of_ne hjk.symm))
      (fun h ↦ absurd (Finset.mem_univ k) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
    exact h1
  have hck : c k ∈ maximalIdeal S := (Ideal.Quotient.eq_zero_iff_mem).mp hcoeff
  have hprod : u ^ (m - k.1) * z ^ k.1 ∈ maximalIdeal S ^ m := by
    have h1 : u ^ (m - k.1) ∈ maximalIdeal S ^ (m - k.1) := Ideal.pow_mem_pow hu_m _
    have h2 : z ^ k.1 ∈ maximalIdeal S ^ k.1 := Ideal.pow_mem_pow hz_m _
    have h3 := Ideal.mul_mem_mul h1 h2
    rwa [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)] at h3
  rw [mul_assoc, pow_succ']
  exact Ideal.mul_mem_mul hck hprod

/-- On an integral closed subscheme `ι : X ⟶ W`, if `I.comap ι ≠ ⊥` then `I.stalkIdeal w` cannot
lie inside `ι.ker.stalkIdeal w` at any point `w ∈ Set.range ι`. -/
private theorem stalkIdeal_not_le_ker_of_comap_ne_bot {W X : Scheme.{u}} {ι : X ⟶ W}
    [IsClosedImmersion ι] [IsIntegral X] (I : W.IdealSheafData) (hI : I.comap ι ≠ ⊥)
    {w : W} (hw : w ∈ Set.range ι) : ¬ I.stalkIdeal w ≤ ι.ker.stalkIdeal w := by
  intro hle
  obtain ⟨z, rfl⟩ := hw
  have hcomap_bot : (I.comap ι).stalkIdeal z = ⊥ := by
    rw [Scheme.IdealSheafData.stalkIdeal_comap, eq_bot_iff, Ideal.map_le_iff_le_comap,
      ← RingHom.ker_eq_comap_bot]
    exact hle.trans (ker_stalkMap_eq_stalkIdeal ι z).ge
  apply hI
  apply Scheme.IdealSheafData.ext
  funext ⟨U, hU⟩
  change (I.comap ι).ideal ⟨U, hU⟩ = ⊥
  by_cases hUne : (U : Set X).Nonempty
  · have _ : Nonempty U := hUne.to_subtype
    have _ : IsDomain Γ(X, U) := inferInstance
    by_contra hsupp
    obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top z)
    have _ : Nonempty V := ⟨⟨z, hzV⟩⟩
    have _ : IsDomain Γ(X, V) := inferInstance
    have hV_bot : (I.comap ι).ideal ⟨V, hV⟩ = ⊥ := by
      ext t
      simp only [Ideal.mem_bot]
      refine ⟨fun ht ↦ ?_, fun h0 ↦ h0 ▸ Ideal.zero_mem _⟩
      have hgerm : X.presheaf.germ V z hzV t = 0 := by
        have hmem : X.presheaf.germ V z hzV t ∈ (I.comap ι).stalkIdeal z := by
          rw [(I.comap ι).stalkIdeal_eq_map_germ ⟨V, hV⟩ z hzV]
          exact Ideal.mem_map_of_mem _ ht
        rwa [hcomap_bot, Ideal.mem_bot] at hmem
      let _ := X.presheaf.algebra_section_stalk ⟨z, hzV⟩
      have _ : IsLocalization.AtPrime (X.presheaf.stalk z)
          (hV.primeIdealOf ⟨z, hzV⟩).asIdeal := hV.isLocalization_stalk ⟨z, hzV⟩
      exact IsLocalization.injective (X.presheaf.stalk z)
        (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl_le_nonZeroDivisors
        (hgerm.trans (map_zero _).symm)
    obtain ⟨y, -, hyU, hyV⟩ :=
      PreirreducibleSpace.isPreirreducible_univ (U : Set X) (V : Set X) U.2 V.2
        (by simpa using hUne) ⟨z, trivial, hzV⟩
    have hy_bot : (I.comap ι).stalkIdeal y = ⊥ := by
      rw [(I.comap ι).stalkIdeal_eq_map_germ ⟨V, hV⟩ y hyV, hV_bot, Ideal.map_bot]
    apply hsupp
    ext t
    simp only [Ideal.mem_bot]
    refine ⟨fun ht ↦ ?_, fun h0 ↦ h0 ▸ Ideal.zero_mem _⟩
    have hgerm : X.presheaf.germ U y hyU t = 0 := by
      have hmem : X.presheaf.germ U y hyU t ∈ (I.comap ι).stalkIdeal y := by
        rw [(I.comap ι).stalkIdeal_eq_map_germ ⟨U, hU⟩ y hyU]
        exact Ideal.mem_map_of_mem _ ht
      rwa [hy_bot, Ideal.mem_bot] at hmem
    let _ := X.presheaf.algebra_section_stalk ⟨y, hyU⟩
    have _ : IsLocalization.AtPrime (X.presheaf.stalk y)
        (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := hU.isLocalization_stalk ⟨y, hyU⟩
    exact IsLocalization.injective (X.presheaf.stalk y)
      (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl_le_nonZeroDivisors
      (hgerm.trans (map_zero _).symm)
  · ext t
    simp only [Ideal.mem_bot]
    refine ⟨fun _ ↦ eq_zero_of_basicOpen_eq_bot t ?_, fun h0 ↦ h0 ▸ Ideal.zero_mem _⟩
    rw [eq_bot_iff]; intro y hy; exact hUne ⟨y, X.basicOpen_le t hy⟩

/-- Transport saturation and `ordMax` across an equality `I₁ = I₂` and `a₁ = a₂` of affine blowup
charts of the same regular local ring `A`. -/
private theorem transport_affineBlowup_ordMax {A : Type u} [CommRing A] [IsRegularLocalRing A]
    {I₁ I₂ : Ideal A} {a₁ a₂ : A} (hI : I₁ = I₂) (ha : a₁ = a₂) (ha₂ : a₂ ∈ I₂)
    (ha_prime : Prime (algebraMap A (I₂.affineBlowup a₂ (Localization.Away a₂)) a₂))
    {f : A} {f_B : I₁.affineBlowup a₁ (Localization.Away a₁)}
    (hf_eq : algebraMap A _ f = algebraMap A _ a₁ ^ ordMax f * f_B)
    (hf_not : f_B ∉ Ideal.span {algebraMap A _ a₁})
    (Q : Ideal (I₂.affineBlowup a₂ (Localization.Away a₂))) [Q.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime Q)]
    (hQ_over : Q.comap (algebraMap A _) = maximalIdeal A)
    (hle : ∀ (Q₀ : Ideal (I₁.affineBlowup a₁ (Localization.Away a₁))) [Q₀.IsPrime],
      Q₀.comap (algebraMap A _) = maximalIdeal A →
      ordMax (algebraMap _ (Localization.AtPrime Q₀) f_B) ≤ ordMax f) :
    let B₂ := I₂.affineBlowup a₂ (Localization.Away a₂)
    ∃ f_B₂ : B₂,
      ((Ideal.span {f}).map (algebraMap A (Localization.Away a₂))).comap
        (algebraMap B₂ (Localization.Away a₂)) = Ideal.span {f_B₂} ∧
      ordMax (algebraMap B₂ (Localization.AtPrime Q) f_B₂) ≤ ordMax f := by
  subst hI; subst ha
  refine ⟨f_B, saturated_affineBlowup_eq_span I₁ ha₂ f_B hf_eq ha_prime hf_not,
    hle Q hQ_over⟩

/-- Pure-algebra local multiplicity non-increase on any chart `B = I.affineBlowup (x k)` of a
regular local ring `A` of Krull dimension `m ≤ 3` along a regular ideal `I = (x₀, ..., x_{r-1})`. -/
private theorem exists_strictTransform_ordMax_le_of_regularSystem {A : Type u} [CommRing A]
    [IsRegularLocalRing A] {m r : ℕ} (hm_le : m ≤ 3) (hr : r ≤ m) (x : Fin m → A)
    (hx_span : Ideal.span (Set.range x) = maximalIdeal A)
    (hx_rank : (maximalIdeal A).spanFinrank = m)
    {I : Ideal A} [IsRegularLocalRing (A ⧸ I)]
    (hJ : I = Ideal.span (x '' {j : Fin m | (j : ℕ) < r}))
    (k : Fin r) {f : A} (hf0 : f ≠ 0) (hf_prime : (Ideal.span {f}).IsPrime)
    (hI_not_le : ¬ I ≤ Ideal.span {f})
    (hf_I : f ∈ I ^ ordMax f)
    (Q : Ideal (I.affineBlowup (x (Fin.castLE hr k))
      (Localization.Away (x (Fin.castLE hr k))))) [Q.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime Q)]
    (hQ_over : Q.comap (algebraMap A _) = maximalIdeal A) :
    let a := x (Fin.castLE hr k)
    let B := I.affineBlowup a (Localization.Away a)
    ∃ f_B : B,
      ((Ideal.span {f}).map (algebraMap A (Localization.Away a))).comap
        (algebraMap B (Localization.Away a)) = Ideal.span {f_B} ∧
      ordMax (algebraMap B (Localization.AtPrime Q) f_B) ≤ ordMax f := by
  intro a B
  have _ : IsNoetherianRing (Localization.AtPrime Q) :=
    ‹IsRegularLocalRing (Localization.AtPrime Q)›.toIsNoetherian
  have _ : IsNoetherianRing A := ‹IsRegularLocalRing A›.toIsNoetherian
  let s : Fin r → A := fun i ↦ x (Fin.castLE hr i)
  have hs_span : Ideal.span (Set.range s) = I := by
    rw [hJ]; congr 1; ext t
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, s]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.castLE hr j, j.2, hj⟩, fun ⟨j, hj, htj⟩ ↦ ⟨⟨j.1, hj⟩, htj⟩⟩
  have ha_mem : a ∈ I := hs_span ▸ Ideal.subset_span (Set.mem_range_self k)
  have hm_eq : ringKrullDim A = (m : WithBot ℕ∞) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hx_rank]
  have hr_pos : 1 ≤ r := by have := k.2; omega
  have hsp_prime : (Ideal.span {algebraMap A B a}).IsPrime := by
    let _ : Algebra (A ⧸ I) (B ⧸ Ideal.span {algebraMap A B a}) :=
      IsRegularLocalRing.affineBlowupQuotientAlgebra ha_mem
    let eQuot := IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient hr hx_span
      hx_rank hJ k
    have _ : IsDomain (B ⧸ Ideal.span {algebraMap A B a}) := eQuot.symm.injective.isDomain
    exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have ha_prime : Prime (algebraMap A B a) := by
    have hne : algebraMap A B a ≠ 0 := by
      intro h0
      have h1 : algebraMap A (Localization.Away a) a = 0 := congrArg Subtype.val h0
      have hunit := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
      rw [h1, isUnit_zero_iff] at hunit
      have _ : Subsingleton (Localization.Away a) := subsingleton_of_zero_eq_one hunit
      have _ : Subsingleton B := Function.Injective.subsingleton Subtype.val_injective
      exact hsp_prime.ne_top (Subsingleton.elim _ _)
    exact (Ideal.span_singleton_prime hne).mp hsp_prime
  by_cases hr1 : r = 1
  · have hI_eq : I = Ideal.span {a} := by
      rw [← hs_span]; congr 1; ext t
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨j, hj⟩ ↦ by rw [← hj]; congr 1; exact Fin.ext (by omega),
        fun ht ↦ ⟨k, ht.symm⟩⟩
    have hAB_bij : Function.Bijective (algebraMap A B) := by
      refine ⟨fun a₁ a₂ h ↦ ?_, fun b ↦ ?_⟩
      · have h1 := congrArg Subtype.val h
        have ha0 : a ≠ 0 := fun h0 ↦
          ha_prime.ne_zero ((congrArg (algebraMap A B) h0).trans (map_zero _))
        exact IsLocalization.injective (Localization.Away a)
          (powers_le_nonZeroDivisors_of_noZeroDivisors ha0) h1
      · obtain ⟨n, y, hy, hby⟩ :=
          (Ideal.mem_affineBlowup_iff (S := Localization.Away a) ha_mem).mp b.2
        rw [hI_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy
        obtain ⟨c, rfl⟩ := hy
        refine ⟨c, Subtype.ext ?_⟩
        have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).pow n
        apply hu.mul_left_cancel
        rw [hby, map_mul, map_pow]; rfl
    let eAB : A ≃+* B := RingEquiv.ofBijective (algebraMap A B) hAB_bij
    have _ : Nontrivial B := eAB.injective.nontrivial
    have _ : IsLocalRing B := IsLocalRing.of_surjective' eAB.toRingHom eAB.surjective
    have hq_max : Q = maximalIdeal B := by
      have h1' : (maximalIdeal A).map eAB.toRingHom = maximalIdeal B :=
        IsLocalRing.map_ringEquiv_maximalIdeal eAB
      rw [← h1', ← hQ_over]
      exact (Ideal.map_comap_of_surjective eAB.toRingHom eAB.surjective Q).symm
    have hBq_bij : Function.Bijective (algebraMap B (Localization.AtPrime Q)) :=
      (IsLocalization.atUnits B Q.primeCompl (fun t ht ↦ by
        have ht' : t ∉ maximalIdeal B := hq_max ▸ ht
        exact IsLocalRing.notMem_maximalIdeal.mp ht')).bijective
    let eBq : B ≃+* Localization.AtPrime Q :=
      RingEquiv.ofBijective (algebraMap B (Localization.AtPrime Q)) hBq_bij
    have ha_not_f : f ∉ Ideal.span {a} := by
      intro hfdvd
      have ha_isPrime : (Ideal.span {a}).IsPrime := by
        rw [← hI_eq]; exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
      rw [Ideal.mem_span_singleton] at hfdvd
      obtain ⟨c, rfl⟩ := hfdvd
      have hf_pr : Prime (a * c) := (Ideal.span_singleton_prime hf0).mp hf_prime
      have hcu : IsUnit c := by
        rcases hf_pr.irreducible.isUnit_or_isUnit rfl with hau | hcu
        · exact absurd (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self _) hau)
            ha_isPrime.ne_top
        · exact hcu
      apply hI_not_le
      rw [hI_eq, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨((hcu.unit⁻¹ : Aˣ) : A), by rw [mul_assoc, hcu.mul_val_inv, mul_one]⟩
    have hfB_not : eAB f ∉ Ideal.span {algebraMap A B a} := fun hmem ↦ by
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨d, hd⟩ := hmem
      obtain ⟨d', rfl⟩ := eAB.surjective d
      exact ha_not_f (Ideal.mem_span_singleton.mpr ⟨d', eAB.injective (by rw [map_mul]; exact hd)⟩)
    refine ⟨eAB f, saturated_affineBlowup_eq_span I ha_mem (m := 0) (eAB f)
      (by rw [pow_zero, one_mul]; rfl) ha_prime hfB_not, ?_⟩
    exact (ordMax_ringEquiv (eAB.trans eBq) hf0).le
  · have hr2 : 2 ≤ r := by omega
    by_cases hm2 : m = 2
    · have hr_eq : r = 2 := by omega
      subst hm2; subst hr_eq
      have hdim2 : ringKrullDim A = 2 := hm_eq
      have hspan2 : Ideal.span {x 0, x 1} = maximalIdeal A := by
        rw [← hx_span]; congr 1; ext t
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
          Fin.isValue]
        tauto
      have hI_eq : maximalIdeal A = I := by
        rw [← hspan2, ← hs_span]; congr 1; ext t
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
          Fin.isValue, s]
        tauto
      fin_cases k
      · obtain ⟨f_B, hf_eq, hf_not, hle⟩ := ordMax_pointBlowup_dim_two_le hdim2 hspan2 hf0
        exact transport_affineBlowup_ordMax hI_eq rfl ha_mem ha_prime hf_eq hf_not Q hQ_over hle
      · have hspan2' : Ideal.span {x 1, x 0} = maximalIdeal A := by rw [Set.pair_comm]; exact hspan2
        obtain ⟨f_B, hf_eq, hf_not, hle⟩ := ordMax_pointBlowup_dim_two_le hdim2 hspan2' hf0
        exact transport_affineBlowup_ordMax hI_eq rfl ha_mem ha_prime hf_eq hf_not Q hQ_over hle
    · have hm3 : m = 3 := by omega
      subst hm3
      have hdim3 : ringKrullDim A = 3 := hm_eq
      have hspan3 : Ideal.span {x 0, x 1, x 2} = maximalIdeal A := by
        rw [← hx_span]; congr 1; ext t
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
          Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false]
        tauto
      by_cases hr2_eq : r = 2
      · subst hr2_eq
        have hI_eq : Ideal.span {x 0, x 1} = I := by
          rw [← hs_span]; congr 1; ext t
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
            Fin.isValue, s]
          tauto
        have hspan_perm : Ideal.span {x 0, x 2, x 1} = maximalIdeal A := by
          rw [← hspan3]; congr 1; ext t
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        fin_cases k
        · have hf_c : f ∈ Ideal.span {x 0, x 1} ^ ordMax f := hI_eq.symm ▸ hf_I
          obtain ⟨f_B, hf_eq, hf_not⟩ :=
            strictTransform_curveBlowup_notMem_span hdim3 hspan_perm hf0 hf_c
          exact transport_affineBlowup_ordMax hI_eq rfl ha_mem ha_prime hf_eq hf_not Q hQ_over
            (fun Q₀ _ hQ₀ ↦ ordMax_curveBlowup_le hdim3 hspan_perm hf0 hf_c hf_eq Q₀ hQ₀)
        · have hI_eq' : Ideal.span {x 1, x 0} = I := by rw [Set.pair_comm]; exact hI_eq
          have hspan_perm' : Ideal.span {x 1, x 2, x 0} = maximalIdeal A := by
            rw [← hspan3]; congr 1; ext t
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto
          have hf_c : f ∈ Ideal.span {x 1, x 0} ^ ordMax f := hI_eq'.symm ▸ hf_I
          obtain ⟨f_B, hf_eq, hf_not⟩ :=
            strictTransform_curveBlowup_notMem_span hdim3 hspan_perm' hf0 hf_c
          exact transport_affineBlowup_ordMax hI_eq' rfl ha_mem ha_prime hf_eq hf_not Q hQ_over
            (fun Q₀ _ hQ₀ ↦ ordMax_curveBlowup_le hdim3 hspan_perm' hf0 hf_c hf_eq Q₀ hQ₀)
      · have hr3 : r = 3 := by omega
        subst hr3
        have hI_eq : maximalIdeal A = I := by
          rw [← hspan3, ← hs_span]; congr 1; ext t
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
            Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, s]
          tauto
        have hsk_param : paramTuple (x 0) (x 1) (x 2) k = a := by fin_cases k <;> rfl
        obtain ⟨f_B, hf_eq, hf_not⟩ :=
          strictTransform_pointBlowup_notMem_span hdim3 hspan3 k hf0
        exact transport_affineBlowup_ordMax hI_eq hsk_param ha_mem ha_prime hf_eq hf_not Q hQ_over
          (fun Q₀ _ hQ₀ ↦ ordMax_pointBlowup_le hdim3 hspan3 k hf0 hf_eq Q₀ hQ₀)

/-- **Unified blowup monotonicity of `multAt`**: if `I` is a regular center (`[IsRegular
I.subscheme]`) not containing `X` (`hI : I.comap ι ≠ ⊥`) and permissible along its support
(`∀ w ∈ I.support, ι.ker.stalkIdeal w ≤ I.stalkIdeal w ^ multAt H w`), then
`multAt (H.strictTransform I hI) w' ≤ multAt H (I.blowupToBase w')` for every `w' : I.blowup`. -/
theorem multAt_strictTransform_le_of_isRegular_subscheme {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥)
    (hperm : ∀ w ∈ (I.support : Set W), ι.ker.stalkIdeal w ≤ I.stalkIdeal w ^ multAt H w)
    (w' : I.blowup) :
    multAt (H.strictTransform I hI) w' ≤ multAt H (I.blowupToBase w') := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let w := I.blowupToBase w'
  by_cases hw_supp : w ∈ (I.support : Set W)
  · by_cases hw'_range : w' ∈ Set.range (I.blowupMap ι)
    · have hw_range : w ∈ Set.range ι := by
        obtain ⟨z', hz'⟩ := hw'_range
        refine ⟨(I.comap ι).blowupToBase z', ?_⟩
        change ((I.comap ι).blowupToBase ≫ ι) z' = w
        rw [← I.blowupMap_blowupToBase]
        change I.blowupToBase (I.blowupMap ι z') = w
        rw [hz']
      let A := W.presheaf.stalk w
      have _ : IsRegularLocalRing A := H.isRegularW.isRegularLocalRing_stalk w
      have _ : IsRegularLocalRing (I.blowup.presheaf.stalk w') :=
        (H.strictTransform I hI).isRegularW.isRegularLocalRing_stalk w'
      obtain ⟨f, hf⟩ := H.locallyPrincipal w
      have hf0 : f ≠ 0 := fun h0 ↦
        H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
      have hf_prime : (Ideal.span {f}).IsPrime := hf ▸ isPrime_stalkIdeal_of_mem_range ι hw_range
      have hI_not_le : ¬ I.stalkIdeal w ≤ Ideal.span {f} :=
        hf ▸ stalkIdeal_not_le_ker_of_comap_ne_bot I hI hw_range
      have hf_I : f ∈ I.stalkIdeal w ^ ordMax f := by
        rw [← multAt_eq_ordMax H w hf]
        exact hperm w hw_supp (hf ▸ Ideal.subset_span (Set.mem_singleton f))
      have _ : IsRegularLocalRing (A ⧸ I.stalkIdeal w) :=
        (isRegular_subscheme_iff_forall_stalk_quotient I).mp ‹IsRegular I.subscheme› w hw_supp
      obtain ⟨m, r, x, hr, hx_span, hx_rank, hJ⟩ :=
        Ideal.exists_regularSystem_of_quotient (I.stalkIdeal w)
      have hm_le : m ≤ 3 := by
        have hdimw : ringKrullDim A ≤ 3 := by
          rw [ringKrullDim_stalk_eq_coheight]
          calc (Order.coheight w : WithBot ℕ∞)
              ≤ ⨆ y : W, (Order.coheight y : WithBot ℕ∞) :=
                le_iSup (fun y : W ↦ (Order.coheight y : WithBot ℕ∞)) w
            _ = topologicalKrullDim W := (TauCeti.topologicalKrullDim_eq_iSup_coheight W).symm
            _ ≤ 3 := H.dimW
        have hm_eq : ringKrullDim A = (m : WithBot ℕ∞) := by
          rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hx_rank]
        rw [hm_eq] at hdimw
        exact_mod_cast hdimw
      let s : Fin r → A := fun k ↦ x (Fin.castLE hr k)
      have hs_span : Ideal.span (Set.range s) = I.stalkIdeal w := by
        rw [hJ]; congr 1; ext t
        simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, s]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨Fin.castLE hr k, k.2, hk⟩, fun ⟨j, hj, htj⟩ ↦ ⟨⟨j.1, hj⟩, htj⟩⟩
      obtain ⟨u, hu, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I w rfl
      obtain ⟨k, q, hqk⟩ := TopologicalSpace.Opens.mem_iSup.mp
        ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal w) hs_span).ge
          (show u ∈ (⊤ : (Proj (grade (I.stalkIdeal w))).Opens) from trivial))
      have ha_mem : s k ∈ I.stalkIdeal w := hs_span ▸ Ideal.subset_span (Set.mem_range_self k)
      let B := (I.stalkIdeal w).affineBlowup (s k) (Localization.Away (s k))
      let ψ := affineBlowupι (Localization.Away (s k)) ha_mem ≫ blowupStalkChart I w
      have hψq : ψ q = w' := by
        change blowupStalkChart I w ((affineBlowupι (Localization.Away (s k)) ha_mem) q) = w'
        rw [hqk, hu]
      have hQ_over : q.asIdeal.comap (algebraMap A B) = maximalIdeal A :=
        comap_eq_maximalIdeal_of_blowupStalkChart I ha_mem q hψq
      have _ : q.asIdeal.IsPrime := q.2
      let e_stalk := blowupStalkChartAffineEquiv I w ha_mem q
      have hreg_q : IsRegularLocalRing (Localization.AtPrime q.asIdeal) :=
        .of_ringEquiv (hψq.symm ▸ e_stalk)
      have _ : IsNoetherianRing (Localization.AtPrime q.asIdeal) := hreg_q.toIsNoetherian
      obtain ⟨f_B, hsat, hle⟩ := exists_strictTransform_ordMax_le_of_regularSystem hm_le hr x
        hx_span hx_rank hJ k hf0 hf_prime hI_not_le hf_I q.asIdeal hQ_over
      have hmap := stalkIdeal_strictTransform_affineBlowup_eq ι I w ha_mem q
      dsimp only at hmap
      rw [hf, hsat, Ideal.map_span, Set.image_singleton] at hmap
      have hgen : (I.blowupMap ι).ker.stalkIdeal (ψ q) =
          Ideal.span {e_stalk.symm (algebraMap B (Localization.AtPrime q.asIdeal) f_B)} :=
        ideal_eq_span_of_map_ringEquiv e_stalk hmap
      have hg0 : algebraMap B (Localization.AtPrime q.asIdeal) f_B ≠ 0 := fun h0 ↦ by
        have hbot : (I.blowupMap ι).ker.stalkIdeal (ψ q) = ⊥ := by
          rw [hgen, h0, map_zero, Ideal.span_singleton_zero]
        exact (H.strictTransform I hI).ker_stalkIdeal_ne_bot (ψ q) hbot
      have hreg_stalk : IsRegularLocalRing (I.blowup.presheaf.stalk (ψ q)) :=
        (H.strictTransform I hI).isRegularW.isRegularLocalRing_stalk (ψ q)
      have _ : IsNoetherianRing (I.blowup.presheaf.stalk (ψ q)) := hreg_stalk.toIsNoetherian
      calc multAt (H.strictTransform I hI) w'
          = multAt (H.strictTransform I hI) (ψ q) := by rw [hψq]
        _ = ordMax (e_stalk.symm (algebraMap B (Localization.AtPrime q.asIdeal) f_B)) :=
            multAt_eq_ordMax (H.strictTransform I hI) (ψ q) hgen
        _ = ordMax (algebraMap B (Localization.AtPrime q.asIdeal) f_B) :=
            ordMax_ringEquiv e_stalk.symm hg0
        _ ≤ ordMax f := hle
        _ = multAt H w := (multAt_eq_ordMax H w hf).symm
    · rw [(multAt_eq_zero_iff (H.strictTransform I hI) w').mpr hw'_range]
      exact Nat.zero_le _
  · exact (multAt_strictTransform_eq_of_notMem_support H I hI hw_supp).le

/-- Outside the blown-up closed point `w₀`, a point blowup preserves `multAt`. -/
theorem multAt_pointBlowup_eq_of_ne {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (w₀ : W) (hw₀ : IsClosed ({w₀} : Set W))
    (hI : (pointIdeal W w₀ hw₀).comap ι ≠ ⊥)
    {w' : (pointIdeal W w₀ hw₀).blowup} (hne : (pointIdeal W w₀ hw₀).blowupToBase w' ≠ w₀) :
    have _ := H.isNoetherianW
    have _ := H.isRegularW
    have _ : IsRegular (pointIdeal W w₀ hw₀).subscheme := isRegular_subscheme_pointIdeal hw₀
    multAt (H.strictTransform (pointIdeal W w₀ hw₀) hI) w' =
      multAt H ((pointIdeal W w₀ hw₀).blowupToBase w') := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ : IsRegular (pointIdeal W w₀ hw₀).subscheme := isRegular_subscheme_pointIdeal hw₀
  refine multAt_strictTransform_eq_of_notMem_support H (pointIdeal W w₀ hw₀) hI ?_
  rw [support_pointIdeal W w₀ hw₀, Set.mem_singleton_iff]
  exact hne

/-- **Multiplicity non-increase under any closed-point blowup**: `multAt H' w' ≤ multAt H (π w')`
at every point `w'` of the blowup of a closed point `w₀`. -/
theorem multAt_pointBlowup_le {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (w₀ : W) (hw₀ : IsClosed ({w₀} : Set W))
    (hI : (pointIdeal W w₀ hw₀).comap ι ≠ ⊥)
    (w' : (pointIdeal W w₀ hw₀).blowup) :
    have _ := H.isNoetherianW
    have _ := H.isRegularW
    have _ : IsRegular (pointIdeal W w₀ hw₀).subscheme := isRegular_subscheme_pointIdeal hw₀
    multAt (H.strictTransform (pointIdeal W w₀ hw₀) hI) w' ≤
      multAt H ((pointIdeal W w₀ hw₀).blowupToBase w') := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ : IsRegular (pointIdeal W w₀ hw₀).subscheme := isRegular_subscheme_pointIdeal hw₀
  refine multAt_strictTransform_le_of_isRegular_subscheme H (pointIdeal W w₀ hw₀) hI ?_ w'
  intro w hw
  rw [support_pointIdeal W w₀ hw₀, Set.mem_singleton_iff] at hw
  subst hw
  rw [stalkIdeal_pointIdeal_self W w hw₀]
  have _ : IsRegularLocalRing (W.presheaf.stalk w) := H.isRegularW.isRegularLocalRing_stalk w
  obtain ⟨f, hf⟩ := H.locallyPrincipal w
  have hf0 : f ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot w (by rw [hf, h0, Ideal.span_singleton_zero])
  rw [hf, Ideal.span_singleton_le_iff_mem, multAt_eq_ordMax H w hf]
  exact mem_maximalIdeal_pow_ordMax hf0

/-- Outside a regular curve center `I.support`, a curve blowup preserves `multAt`. -/
theorem multAt_curveBlowup_eq_of_notMem_support {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData)
    (hcurve : ∀ w ∈ (I.support : Set W),
      IsRegularLocalRing (W.presheaf.stalk w ⧸ I.stalkIdeal w))
    (hI : I.comap ι ≠ ⊥) {w' : I.blowup} (hw : I.blowupToBase w' ∉ (I.support : Set W)) :
    have _ := H.isNoetherianW
    have _ := H.isRegularW
    have _ : IsRegular I.subscheme := (isRegular_subscheme_iff_forall_stalk_quotient I).mpr hcurve
    multAt (H.strictTransform I hI) w' = multAt H (I.blowupToBase w') := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ : IsRegular I.subscheme := (isRegular_subscheme_iff_forall_stalk_quotient I).mpr hcurve
  exact multAt_strictTransform_eq_of_notMem_support H I hI hw

/-- **Multiplicity non-increase under any permissible regular-curve blowup**. -/
theorem multAt_curveBlowup_le {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData)
    (hcurve : ∀ w ∈ (I.support : Set W),
      IsRegularLocalRing (W.presheaf.stalk w ⧸ I.stalkIdeal w))
    (hI : I.comap ι ≠ ⊥)
    (hperm : ∀ w ∈ (I.support : Set W), ι.ker.stalkIdeal w ≤ I.stalkIdeal w ^ multAt H w)
    (w' : I.blowup) :
    have _ := H.isNoetherianW
    have _ := H.isRegularW
    have _ : IsRegular I.subscheme := (isRegular_subscheme_iff_forall_stalk_quotient I).mpr hcurve
    multAt (H.strictTransform I hI) w' ≤ multAt H (I.blowupToBase w') := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ : IsRegular I.subscheme := (isRegular_subscheme_iff_forall_stalk_quotient I).mpr hcurve
  exact multAt_strictTransform_le_of_isRegular_subscheme H I hI hperm w'

end BlowupMonotonicity

end AlgebraicGeometry
