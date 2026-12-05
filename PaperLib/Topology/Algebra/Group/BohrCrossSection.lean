module

public import PaperLib.Topology.Algebra.Group.BohrTopology

import Mathlib.Algebra.Module.Injective
import Mathlib.Combinatorics.HalesJewett
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Bohr-Continuous Cross Sections and CCS Groups

This module develops the theory of Bohr-continuous cross sections of abelian group homomorphisms
and Comfort–Hernández–Trigos-Arrieta $\mathrm{ccs}$-groups:

1. **Cross sections & $\mathrm{ccs}$-groups**: `Bohr.IsCrossSection`,
   `Bohr.IsPointedCrossSection`, `Bohr.HasCrossSection`, `Bohr.HasPointedCrossSection`,
   `Bohr.IsCcsGroup`, pointed/unpointed equivalence, composition and subgroup restriction, the
   divisible-hull pullback criterion (`Bohr.IsCcsGroup.of_divisible_hasCrossSection`), and closure
   under additive isomorphisms, extensions (`Bohr.IsCcsGroup.of_shortExact`), finite products
   (`Bohr.IsCcsGroup.prod`, `Bohr.IsCcsGroup.pi`), finite groups (`Bohr.isCcsGroup_of_finite`),
   and finitely generated abelian groups (`Bohr.IsCcsGroup.of_fg`).
2. **Irrational-cut sections on $\mathbb{Q}/\mathbb{Z}$, $\mathbb{R}/\mathbb{Z}$, and
   subgroups**: `AddCircle.ratToReal`, `AddCircle.isEmbedding_ratToReal`, the irrational-cut
   ($\alpha = \sqrt{2} - 1$) Euclidean section `AddCircle.euclideanPointedSectionRat`, its Bohr
   counterpart `Bohr.bohrPointedSectionRat`, the $\mathbb{Q}$-linear complement
   `Bohr.realRatComplement` and projection `Bohr.realToRatProj`, and Bohr-continuous pointed cross
   sections `Bohr.bohrPointedSectionReal`, `Bohr.hasPointedCrossSection_realToUnitAddCircle`,
   `Bohr.hasPointedCrossSection_ratSubgroup`, `Bohr.hasPointedCrossSection_realSubgroup`, plus
   `Bohr.isCcsGroup_int` and `Bohr.isCcsGroup_zmod`.
3. **Non-splitting of $\bigoplus_{\mathbb{N}} \mathbb{Z}/4\mathbb{Z} \to
   \bigoplus_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}$**: `Bohr.zmodTwoToFour`, `Bohr.zmodFourToTwo`,
   `Bohr.directSumZModTwoToFour`, `Bohr.directSumZModFourToTwo`,
   `Bohr.not_hasCrossSection_directSumZModFourToTwo` (via Baire category, finite-rank
   $\mathbb{F}_2$-duality, and Hales–Jewett on $(\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$), and
   `Bohr.not_isCcsGroup_directSum_zmod_two`.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped DirectSum

/-! ### Bohr-Continuous Cross Sections -/

namespace Bohr

section CrossSections

variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]

/-- A function `s : Bohr H → Bohr G` is a **Bohr-continuous cross section** of a homomorphism
`f : G →+ H` if `s` is continuous and `Bohr.map f (s h) = h` for all `h : Bohr H`. -/
def IsCrossSection (f : G →+ H) (s : Bohr H → Bohr G) : Prop :=
  Continuous s ∧ ∀ h : Bohr H, map f (s h) = h

/-- A function `s : Bohr H → Bohr G` is a **pointed Bohr-continuous cross section** of `f : G →+ H`
if it is a Bohr-continuous cross section satisfying `s 0 = 0`. -/
def IsPointedCrossSection (f : G →+ H) (s : Bohr H → Bohr G) : Prop :=
  IsCrossSection f s ∧ s 0 = 0

/-- An additive homomorphism `f : G →+ H` admits a **Bohr-continuous cross section** if there exists
a continuous map `s : C(Bohr H, Bohr G)` with `Bohr.map f (s h) = h` for every `h : Bohr H`. -/
def HasCrossSection (f : G →+ H) : Prop :=
  ∃ s : C(Bohr H, Bohr G), ∀ h : Bohr H, map f (s h) = h

/-- An additive homomorphism `f : G →+ H` admits a **pointed Bohr-continuous cross section** if
there exists a continuous map `s : C(Bohr H, Bohr G)` with `s 0 = 0` and `Bohr.map f (s h) = h`
for every `h : Bohr H`. -/
def HasPointedCrossSection (f : G →+ H) : Prop :=
  ∃ s : C(Bohr H, Bohr G), s 0 = 0 ∧ ∀ h : Bohr H, map f (s h) = h

lemma isCrossSection_def (f : G →+ H) (s : Bohr H → Bohr G) :
    IsCrossSection f s ↔ Continuous s ∧ ∀ h : Bohr H, map f (s h) = h := Iff.rfl

lemma isCrossSection_iff (f : G →+ H) (s : Bohr H → Bohr G) :
    IsCrossSection f s ↔ Continuous s ∧ ∀ h : Bohr H, map f (s h) = h := Iff.rfl

lemma isPointedCrossSection_def (f : G →+ H) (s : Bohr H → Bohr G) :
    IsPointedCrossSection f s ↔ IsCrossSection f s ∧ s 0 = 0 := Iff.rfl

lemma isPointedCrossSection_iff (f : G →+ H) (s : Bohr H → Bohr G) :
    IsPointedCrossSection f s ↔ Continuous s ∧ (∀ h : Bohr H, map f (s h) = h) ∧ s 0 = 0 :=
  and_assoc

lemma hasCrossSection_def (f : G →+ H) :
    HasCrossSection f ↔ ∃ s : C(Bohr H, Bohr G), ∀ h : Bohr H, map f (s h) = h := Iff.rfl

lemma hasCrossSection_iff (f : G →+ H) :
    HasCrossSection f ↔ ∃ s : Bohr H → Bohr G, IsCrossSection f s :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨s, s.continuous, hs⟩, fun ⟨s, hcont, hs⟩ ↦ ⟨⟨s, hcont⟩, hs⟩⟩

lemma hasPointedCrossSection_def (f : G →+ H) :
    HasPointedCrossSection f ↔
      ∃ s : C(Bohr H, Bohr G), s 0 = 0 ∧ ∀ h : Bohr H, map f (s h) = h := Iff.rfl

lemma hasPointedCrossSection_iff (f : G →+ H) :
    HasPointedCrossSection f ↔ ∃ s : Bohr H → Bohr G, IsPointedCrossSection f s :=
  ⟨fun ⟨s, h0, hs⟩ ↦ ⟨s, ⟨s.continuous, hs⟩, h0⟩, fun ⟨s, ⟨hcont, hs⟩, h0⟩ ↦ ⟨⟨s, hcont⟩, h0, hs⟩⟩

/-- Translating any Bohr-continuous cross section `s` by `-s 0` yields a pointed Bohr-continuous
cross section; hence existence of pointed and unpointed Bohr-continuous cross sections coincide. -/
theorem hasPointedCrossSection_iff_hasCrossSection (f : G →+ H) :
    HasPointedCrossSection f ↔ HasCrossSection f :=
  ⟨fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩, fun ⟨s, hs⟩ ↦
    ⟨⟨fun h ↦ s h - s 0, s.continuous.sub continuous_const⟩, sub_self (s 0), fun h ↦ by
      change map f (s h - s 0) = h; rw [map_sub, hs h, hs 0, sub_zero]⟩⟩

/-- Any homomorphism admitting a Bohr-continuous cross section is surjective. -/
theorem HasCrossSection.surjective {f : G →+ H} (hf : HasCrossSection f) : Surjective f :=
  let ⟨s, hs⟩ := hf
  fun h ↦ ⟨ofBohr (s (toBohr h)), by simpa using congrArg ofBohr (hs (toBohr h))⟩

/-- Every homomorphism admitting an algebraic right inverse admits a pointed Bohr-continuous cross
section. -/
theorem hasPointedCrossSection_of_rightInverse {f : G →+ H} {r : H →+ G}
    (hr : ∀ h : H, f (r h) = h) : HasPointedCrossSection f :=
  ⟨⟨map r, (map r).continuous⟩, map_zero (map r), fun h ↦ ofBohr.injective (hr (ofBohr h))⟩

/-- Composition of homomorphisms admitting Bohr-continuous cross sections admits a Bohr-continuous
cross section. -/
theorem HasCrossSection.comp {g : H →+ K} {f : G →+ H}
    (hg : HasCrossSection g) (hf : HasCrossSection f) : HasCrossSection (g.comp f) :=
  let ⟨sg, hsg⟩ := hg
  let ⟨sf, hsf⟩ := hf
  ⟨sf.comp sg, fun k ↦ by change map g (map f (sf (sg k))) = k; rw [hsf, hsg]⟩

/-- Composition of homomorphisms admitting pointed Bohr-continuous cross sections admits a pointed
Bohr-continuous cross section. -/
theorem HasPointedCrossSection.comp {g : H →+ K} {f : G →+ H}
    (hg : HasPointedCrossSection g) (hf : HasPointedCrossSection f) :
    HasPointedCrossSection (g.comp f) :=
  let ⟨sg, hsg0, hsg⟩ := hg
  let ⟨sf, hsf0, hsf⟩ := hf
  ⟨sf.comp sg, by change sf (sg 0) = 0; rw [hsg0, hsf0],
    fun k ↦ by change map g (map f (sf (sg k))) = k; rw [hsf, hsg]⟩

/-- If `f` and `f'` agree up to additive isomorphisms on domain and codomain, then `HasCrossSection`
transfers between them. -/
theorem HasCrossSection.of_equiv {G' H' : Type*} [AddCommGroup G'] [AddCommGroup H']
    {f : G →+ H} {f' : G' →+ H'} (eG : G ≃+ G') (eH : H ≃+ H')
    (hcomm : ∀ g : G, eH (f g) = f' (eG g)) (hf : HasCrossSection f) :
    HasCrossSection f' := by
  rcases hf with ⟨s, hs⟩
  refine ⟨⟨fun h' ↦ congr eG (s ((congr eH).symm h')),
    (congr eG).continuous.comp (s.continuous.comp (congr eH).symm.continuous)⟩,
    fun h' ↦ ofBohr.injective ?_⟩
  have h1 : f (ofBohr (s ((congr eH).symm h'))) = eH.symm (ofBohr h') := by
    simpa using congrArg ofBohr (hs ((congr eH).symm h'))
  change f' (eG (ofBohr (s ((congr eH).symm h')))) = ofBohr h'
  rw [← hcomm, h1, eH.apply_symm_apply]

private lemma hasCrossSection_mk_of_eq {K₁ K₂ : AddSubgroup G} (hEq : K₁ = K₂)
    (h : HasCrossSection (QuotientAddGroup.mk' K₁)) :
    HasCrossSection (QuotientAddGroup.mk' K₂) :=
  h.of_equiv (AddEquiv.refl G) (QuotientAddGroup.quotientAddEquivOfEq hEq) fun _ ↦ rfl

private lemma hasCrossSection_mk_of_surj {f : G →+ H} (hf : Surjective f) {K : AddSubgroup G}
    (hker : f.ker = K) (hcs : HasCrossSection f) : HasCrossSection (QuotientAddGroup.mk' K) := by
  let e : H ≃+ G ⧸ K :=
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq hker)
  refine hcs.of_equiv (AddEquiv.refl G) e fun x ↦ ?_
  have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm (f x) =
      QuotientAddGroup.mk x :=
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf).injective
      (by rw [AddEquiv.apply_symm_apply]; rfl)
  simp only [e, AddEquiv.trans_apply, h1, AddEquiv.refl_apply]; rfl

/-- Restriction of a Bohr-continuous cross section to a subgroup `S ≤ G` containing `f.ker`:
if `f : G →+ H` has a Bohr-continuous cross section `s`, then the induced map `S →+ f(S)` also
admits a Bohr-continuous cross section. -/
theorem HasCrossSection.restrict_of_ker_le {f : G →+ H} (hf : HasCrossSection f)
    (S : AddSubgroup G) (hker : f.ker ≤ S) :
    HasCrossSection (f.comp S.subtype).rangeRestrict := by
  rcases hf with ⟨s, hs⟩
  have hmem : ∀ y : (f.comp S.subtype).range, ofBohr (s (toBohr (y : H))) ∈ S := by
    rintro ⟨h, ⟨x, hx⟩⟩
    have hdiff : ofBohr (s (toBohr h)) - (x : G) ∈ f.ker := by
      rw [AddMonoidHom.mem_ker, map_sub,
        show f (ofBohr (s (toBohr h))) = h by simpa using congrArg ofBohr (hs (toBohr h)),
        show f (x : G) = h from hx, sub_self]
    simpa using S.add_mem (hker hdiff) x.2
  let sRes : Bohr (f.comp S.subtype).range → Bohr S :=
    fun y ↦ toBohr ⟨ofBohr (s (toBohr ((ofBohr y : (f.comp S.subtype).range) : H))),
      hmem (ofBohr y)⟩
  have hcont : Continuous sRes :=
    (isInducing_map_of_injective S.subtype_injective).continuous_iff.mpr <| by
      rw [show (map S.subtype : Bohr S → Bohr G) ∘ sRes =
          s ∘ map (f.comp S.subtype).range.subtype from funext fun _ ↦ ofBohr.injective rfl]
      exact s.continuous.comp (map (f.comp S.subtype).range.subtype).continuous
  refine ⟨⟨sRes, hcont⟩, fun y ↦ ofBohr.injective (Subtype.ext ?_)⟩
  change f (ofBohr (s (toBohr ((ofBohr y : (f.comp S.subtype).range) : H)))) =
    ((ofBohr y : (f.comp S.subtype).range) : H)
  simpa using congrArg ofBohr (hs (toBohr ((ofBohr y : (f.comp S.subtype).range) : H)))

end CrossSections

/-! ### CCS Groups (Comfort–Hernández–Trigos-Arrieta) -/

section CcsGroups

universe u v

/-- **Comfort–Hernández–Trigos-Arrieta $\mathrm{ccs}$-group**: an abelian group `H` is a
`ccs`-group if for every abelian group `G` (in the same universe) and every injective homomorphism
`j : H →+ G`, the canonical quotient projection `G →+ G ⧸ j.range` admits a Bohr-continuous cross
section `(G ⧸ j.range)♯ → G♯`. -/
def IsCcsGroup (H : Type u) [AddCommGroup H] : Prop :=
  ∀ ⦃G : Type u⦄ [AddCommGroup G] (j : H →+ G),
    Injective j → HasCrossSection (QuotientAddGroup.mk' j.range)

lemma isCcsGroup_def (H : Type u) [AddCommGroup H] :
    IsCcsGroup H ↔
      ∀ ⦃G : Type u⦄ [AddCommGroup G] (j : H →+ G),
        Injective j → HasCrossSection (QuotientAddGroup.mk' j.range) := Iff.rfl

/-- Characterization of `Bohr.IsCcsGroup`: `H` is a $\mathrm{ccs}$-group if and only if for every
abelian group `G` and every subgroup `K ≤ G` isomorphic to `H`, the quotient map `G →+ G ⧸ K`
admits a pointed Bohr-continuous cross section. -/
theorem isCcsGroup_iff_forall_subgroup (H : Type u) [AddCommGroup H] :
    IsCcsGroup H ↔
      ∀ ⦃G : Type u⦄ [AddCommGroup G] (K : AddSubgroup G),
        Nonempty (H ≃+ K) → HasPointedCrossSection (QuotientAddGroup.mk' K) := by
  constructor
  · intro hH G _ K ⟨e⟩
    have hrange : (K.subtype.comp e.toAddMonoidHom).range = K := by
      ext g; simp only [AddMonoidHom.mem_range, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
        AddEquiv.coe_toAddMonoidHom]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (e x).2, fun hg ↦ ⟨e.symm ⟨g, hg⟩, by simp⟩⟩
    exact (hasPointedCrossSection_iff_hasCrossSection _).mpr
      (hasCrossSection_mk_of_eq hrange (hH _ (K.subtype_injective.comp e.injective)))
  · intro hH G _ j hj
    exact (hasPointedCrossSection_iff_hasCrossSection _).mp (hH j.range
      ⟨AddEquiv.ofBijective j.rangeRestrict
        ⟨fun _ _ h ↦ hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩⟩)

/-- **Universe-polymorphic exact-sequence form of `Bohr.IsCcsGroup`**: if `H` is a
$\mathrm{ccs}$-group and $0 \to H \xrightarrow{j} G \xrightarrow{p} Q \to 0$ is any short exact
sequence of abelian groups in the same universe as `H`, then `p` admits a pointed Bohr-continuous
cross section. -/
theorem IsCcsGroup.hasPointedCrossSection {H G Q : Type u}
    [AddCommGroup H] [AddCommGroup G] [AddCommGroup Q] (hH : IsCcsGroup H)
    {j : H →+ G} (hj : Injective j) {p : G →+ Q} (hp : Surjective p) (hex : Exact j p) :
    HasPointedCrossSection p := by
  have hker : p.ker = j.range := SetLike.ext hex
  exact (hasPointedCrossSection_iff_hasCrossSection p).mpr
    ((hH j hj).of_equiv (AddEquiv.refl G)
      ((QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective p hp)) fun _ ↦ rfl)

/-- `Bohr.IsCcsGroup` is invariant under additive isomorphisms (across the same universe). -/
theorem IsCcsGroup.of_addEquiv {H₁ H₂ : Type u} [AddCommGroup H₁] [AddCommGroup H₂]
    (hH₁ : IsCcsGroup H₁) (e : H₁ ≃+ H₂) : IsCcsGroup H₂ := by
  intro G _ j hj
  have hrange : (j.comp e.toAddMonoidHom).range = j.range := by
    ext g; simp only [AddMonoidHom.mem_range, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, hx⟩, fun ⟨y, hy⟩ ↦ ⟨e.symm y, by simpa using hy⟩⟩
  exact hasCrossSection_mk_of_eq hrange (hH₁ _ (hj.comp e.injective))

private theorem baer_of_divisibleBy (D : Type v) [AddCommGroup D] [DivisibleBy D ℤ] :
    Module.Baer ℤ D := fun I g ↦ by
  rcases IsPrincipalIdealRing.principal I with ⟨m, rfl⟩
  obtain rfl | h0 := eq_or_ne m 0
  · refine ⟨0, fun n hn ↦ ?_⟩
    rw [Submodule.span_zero_singleton] at hn; subst hn; exact (map_zero g).symm
  let gₘ := g ⟨m, Submodule.subset_span (Set.mem_singleton _)⟩
  refine ⟨LinearMap.toSpanSingleton ℤ D (DivisibleBy.div gₘ m), fun n hn ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hn with ⟨n, rfl⟩
  rw [map_zsmul, LinearMap.toSpanSingleton_apply, DivisibleBy.div_cancel gₘ h0, ← map_zsmul g,
    SetLike.mk_smul_mk]

/-- **Divisible-hull pullback criterion for $\mathrm{ccs}$-groups**: if an abelian group `H` embeds
via an injective homomorphism `ι : H →+ D` into a divisible abelian group `D` such that the
quotient projection `D →+ D ⧸ ι.range` admits a Bohr-continuous cross section, then `H` is a
$\mathrm{ccs}$-group. -/
theorem IsCcsGroup.of_divisible_hasCrossSection {H : Type u} {D : Type v}
    [AddCommGroup H] [AddCommGroup D] [DivisibleBy D ℤ]
    {ι : H →+ D} (hι : Injective ι) (hsD : HasCrossSection (QuotientAddGroup.mk' ι.range)) :
    IsCcsGroup H := by
  classical
  rcases hsD with ⟨sD, hsD⟩
  intro G _ j hj
  obtain ⟨φ, hφ⟩ := (baer_of_divisibleBy D).extension_property_addMonoidHom j hj ι
  have hφ_ker : j.range ≤ ((QuotientAddGroup.mk' ι.range).comp φ).ker := by
    rintro _ ⟨h, rfl⟩
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    exact ⟨h, (DFunLike.congr_fun hφ h).symm⟩
  let φBar : G ⧸ j.range →+ D ⧸ ι.range :=
    QuotientAddGroup.lift j.range ((QuotientAddGroup.mk' ι.range).comp φ) hφ_ker
  have hex : ∀ y : G ⧸ j.range,
      ∃ g : G, QuotientAddGroup.mk g = y ∧ φ g = ofBohr (sD (toBohr (φBar y))) := by
    intro y; obtain ⟨g₀, rfl⟩ := QuotientAddGroup.mk_surjective y
    set d : D := ofBohr (sD (toBohr (φBar (QuotientAddGroup.mk g₀))))
    have hd_mk : (QuotientAddGroup.mk d : D ⧸ ι.range) = QuotientAddGroup.mk (φ g₀) := by
      simpa [d, φBar] using congrArg ofBohr (hsD (toBohr (φBar (QuotientAddGroup.mk g₀))))
    have hdiff : φ g₀ - d ∈ ι.range := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hd_mk, sub_self]
    rcases hdiff with ⟨h, hh⟩
    refine ⟨g₀ - j h, ?_, by
      rw [map_sub, show φ (j h) = ι h from DFunLike.congr_fun hφ h, hh, sub_sub_cancel]⟩
    rw [QuotientAddGroup.mk_sub,
      (QuotientAddGroup.eq_zero_iff (j h)).mpr (AddMonoidHom.mem_range.mpr ⟨h, rfl⟩), sub_zero]
  choose sFun hs_mk hs_φ using hex
  let s : Bohr (G ⧸ j.range) → Bohr G := fun y ↦ toBohr (sFun (ofBohr y))
  have hcont : Continuous s := continuous_iff_forall_addChar.mpr fun ψ ↦ by
    obtain ⟨μ, hμ⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_comp_eq hι (ψ.comp j)
    have hvanish : j.range ≤ (ψ - μ.comp φ).ker := by
      rintro _ ⟨h, rfl⟩
      rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
        show φ (j h) = ι h from DFunLike.congr_fun hφ h,
        show μ (ι h) = ψ (j h) from DFunLike.congr_fun hμ h, sub_self]
    let η : G ⧸ j.range →+ UnitAddCircle := QuotientAddGroup.lift j.range (ψ - μ.comp φ) hvanish
    have hsplit : (fun y : Bohr (G ⧸ j.range) ↦ ψ (ofBohr (s y))) =
        fun y ↦ η (ofBohr y) + μ (ofBohr (sD (map φBar y))) := funext fun y ↦ by
      have h1 : η (ofBohr y) = ψ (sFun (ofBohr y)) - μ (φ (sFun (ofBohr y))) := by
        conv_lhs => rw [← hs_mk (ofBohr y)]
        rfl
      have h2 : φ (sFun (ofBohr y)) = ofBohr (sD (map φBar y)) := hs_φ (ofBohr y)
      change ψ (sFun (ofBohr y)) = η (ofBohr y) + μ (ofBohr (sD (map φBar y)))
      rw [h1, h2, sub_add_cancel]
    rw [hsplit]
    exact (continuous_character η).add
      ((continuous_character μ).comp (sD.continuous.comp (map φBar).continuous))
  exact ⟨⟨s, hcont⟩, fun y ↦ ofBohr.injective (hs_mk (ofBohr y))⟩

/-- Every subsingleton (trivial) abelian group is a $\mathrm{ccs}$-group. -/
theorem isCcsGroup_subsingleton (H : Type u) [AddCommGroup H] [Subsingleton H] :
    IsCcsGroup H := by
  intro G _ j _
  have hrange : j.range = ⊥ := by
    ext g; simp only [AddMonoidHom.mem_range, AddSubgroup.mem_bot]
    exact ⟨fun ⟨h, hh⟩ ↦ by rw [Subsingleton.elim h 0, map_zero] at hh; exact hh.symm,
      fun hg ↦ ⟨0, by rw [map_zero, hg]⟩⟩
  refine hasCrossSection_mk_of_eq hrange.symm ((hasPointedCrossSection_iff_hasCrossSection _).mp
    (hasPointedCrossSection_of_rightInverse
      (r := (QuotientAddGroup.quotientBot (G := G)).toAddMonoidHom) fun y ↦ ?_))
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective y; rfl

/-- **Extension closure of $\mathrm{ccs}$-groups**: if $0 \to H_1 \xrightarrow{f} H \xrightarrow{g}
H_2 \to 0$ is a short exact sequence of abelian groups in the same universe and both $H_1$ and
$H_2$ are $\mathrm{ccs}$-groups, then $H$ is also a $\mathrm{ccs}$-group. -/
theorem IsCcsGroup.of_shortExact {H₁ H H₂ : Type u}
    [AddCommGroup H₁] [AddCommGroup H] [AddCommGroup H₂]
    (h₁ : IsCcsGroup H₁) (h₂ : IsCcsGroup H₂)
    {f : H₁ →+ H} (hf : Injective f) {g : H →+ H₂} (hg : Surjective g) (hex : Exact f g) :
    IsCcsGroup H := by
  intro G _ j hj
  let j₁ : H₁ →+ G := j.comp f
  let p₁ : G →+ G ⧸ j₁.range := QuotientAddGroup.mk' j₁.range
  let q : H →+ G ⧸ j₁.range := p₁.comp j
  have hq_ker : q.ker = g.ker := by
    ext h; simp only [q, p₁, j₁, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
    exact ⟨fun ⟨h₁, hh₁⟩ ↦ by rw [← hj hh₁]; exact hex.apply_apply_eq_zero h₁,
      fun hgh ↦ by rcases (hex h).mp hgh with ⟨h₁, rfl⟩; exact ⟨h₁, rfl⟩⟩
  have hcs₂ : HasCrossSection (QuotientAddGroup.mk' q.range) :=
    (hasPointedCrossSection_iff_hasCrossSection _).mp
      ((isCcsGroup_iff_forall_subgroup H₂).mp h₂ q.range
        ⟨(QuotientAddGroup.quotientKerEquivOfSurjective g hg).symm.trans
          ((QuotientAddGroup.quotientAddEquivOfEq hq_ker.symm).trans
            (QuotientAddGroup.quotientKerEquivRange q))⟩)
  have hcomp_ker : ((QuotientAddGroup.mk' q.range).comp p₁).ker = j.range := by
    ext x; simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range, p₁, q]
    refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun ⟨h, hh⟩ ↦ ⟨h, hh ▸ rfl⟩⟩
    have hdiff : x - j h ∈ j₁.range := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hh, sub_self]
    rcases hdiff with ⟨h₁, hh₁⟩
    exact ⟨h + f h₁, by rw [map_add, show j (f h₁) = x - j h from hh₁, add_sub_cancel]⟩
  have hcomp_surj : Surjective ((QuotientAddGroup.mk' q.range).comp p₁) :=
    (QuotientAddGroup.mk'_surjective q.range).comp (QuotientAddGroup.mk'_surjective j₁.range)
  exact hasCrossSection_mk_of_surj hcomp_surj hcomp_ker (hcs₂.comp (h₁ j₁ (hj.comp hf)))

/-- The binary product of two $\mathrm{ccs}$-groups is a $\mathrm{ccs}$-group. -/
theorem IsCcsGroup.prod {H₁ H₂ : Type u} [AddCommGroup H₁] [AddCommGroup H₂]
    (h₁ : IsCcsGroup H₁) (h₂ : IsCcsGroup H₂) : IsCcsGroup (H₁ × H₂) :=
  IsCcsGroup.of_shortExact h₁ h₂ (f := AddMonoidHom.inl H₁ H₂)
    (fun _ _ hab ↦ congrArg Prod.fst hab) (g := AddMonoidHom.snd H₁ H₂)
    (fun b ↦ ⟨(0, b), rfl⟩) fun ⟨a, _⟩ ↦
      ⟨fun hb ↦ ⟨a, Prod.ext rfl hb.symm⟩, fun ⟨_, ha⟩ ↦ congrArg Prod.snd ha.symm⟩

/-- Every finite indexed product of $\mathrm{ccs}$-groups (in the same universe) is a
$\mathrm{ccs}$-group. -/
theorem IsCcsGroup.pi {ι : Type} [Finite ι] {H : ι → Type u} [∀ i, AddCommGroup (H i)]
    (hH : ∀ i, IsCcsGroup (H i)) : IsCcsGroup (∀ i, H i) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have hsub : ∀ s : Finset ι, IsCcsGroup (∀ i : s, H i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact isCcsGroup_subsingleton _
    | insert a s ha ih =>
      let e : (H a × ∀ i : s, H i) ≃+ (∀ i : ↥(insert a s), H i) :=
        { toFun := fun p i ↦ if h : i.1 = a then cast (congrArg H h.symm) p.1
            else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          invFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
            fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by
            have hne : i ≠ a := fun h ↦ ha (h ▸ hi); simp [hne])
          right_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
            by_cases h : i = a
            · subst h; simp
            · simp [h]
          map_add' := fun p q ↦ funext fun ⟨i, hi⟩ ↦ by
            by_cases h : i = a
            · subst h; simp
            · simp [h] }
      exact ((hH a).prod ih).of_addEquiv e
  exact (hsub Finset.univ).of_addEquiv
    { toFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩, invFun := fun f i ↦ f i.1,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

end CcsGroups

end Bohr

/-! ### Irrational-Cut Euclidean and Bohr Sections on $\mathbb{Q}/\mathbb{Z}$ -/

namespace AddCircle

section RationalCircleSection

private lemma irrational_sqrt_two_sub_two : Irrational (Real.sqrt 2 - 2) := by
  simpa using irrational_sqrt_two.sub_intCast 2

/-- Canonical continuous additive homomorphism `AddCircle (1 : ℚ) →ₜ+ UnitAddCircle` induced by
the inclusion $\mathbb{Q} \hookrightarrow \mathbb{R}$. -/
def ratToReal : AddCircle (1 : ℚ) →ₜ+ UnitAddCircle where
  toAddMonoidHom :=
    QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
      ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp (Rat.castHom ℝ).toAddMonoidHom)
      (by
        rintro _ ⟨k, rfl⟩
        change (((k • (1 : ℚ) : ℚ) : ℝ) : UnitAddCircle) = 0
        rw [zsmul_one, Rat.cast_intCast]
        exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩)
  continuous_toFun :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℚ))).continuous_iff.mpr
      ((AddCircle.continuous_mk' (1 : ℝ)).comp Rat.continuous_coe_real)

@[simp, grind =]
lemma ratToReal_coe (q : ℚ) :
    ratToReal (q : AddCircle (1 : ℚ)) = ((q : ℝ) : UnitAddCircle) := rfl

/-- `AddCircle.ratToReal` is injective. -/
theorem injective_ratToReal : Injective ratToReal := by
  intro x y hxy
  induction x using QuotientAddGroup.induction_on with | H q₁ =>
  induction y using QuotientAddGroup.induction_on with | H q₂ =>
  have h0 : (((q₁ - q₂ : ℚ) : ℝ) : UnitAddCircle) = 0 := by
    rw [Rat.cast_sub, AddCircle.coe_sub]; exact sub_eq_zero.mpr hxy
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
  rw [zsmul_one] at hk
  have hq : q₁ - q₂ = (k : ℚ) := Rat.cast_injective (α := ℝ) (by simpa using hk.symm)
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, hq]
  exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨k, by simp⟩

/-- `AddCircle.ratToReal : AddCircle (1 : ℚ) →ₜ+ UnitAddCircle` is a topological embedding for the
Euclidean topologies on $\mathbb{Q}/\mathbb{Z}$ and $\mathbb{R}/\mathbb{Z}$. -/
theorem isEmbedding_ratToReal : IsEmbedding ratToReal := by
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun U ↦ ?_⟩, injective_ratToReal⟩
  rw [isOpen_induced_iff]
  refine ⟨fun hU ↦ ?_, fun ⟨V, hV, hVeq⟩ ↦ hVeq ▸ hV.preimage ratToReal.continuous_toFun⟩
  have hpre : IsOpen (((↑) : ℚ → AddCircle (1 : ℚ)) ⁻¹' U) :=
    hU.preimage (AddCircle.continuous_mk' (1 : ℚ))
  obtain ⟨W, hW_open, hW_pre⟩ := Rat.isEmbedding_coe_real.isInducing.isOpen_iff.mp hpre
  refine ⟨((↑) : ℝ → UnitAddCircle) '' W, QuotientAddGroup.isOpenMap_coe _ hW_open, ?_⟩
  ext x; induction x using QuotientAddGroup.induction_on with | H q =>
  simp only [Set.mem_preimage, ratToReal_coe, Set.mem_image]
  refine ⟨fun ⟨r, hrW, hrq⟩ ↦ ?_, fun hqU ↦
    ⟨(q : ℝ), (show q ∈ ((↑) : ℚ → ℝ) ⁻¹' W by rwa [hW_pre]), rfl⟩⟩
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
    (show ((r - (q : ℝ) : ℝ) : UnitAddCircle) = 0 by rw [AddCircle.coe_sub, hrq, sub_self])
  rw [zsmul_one] at hk
  have hqk_mem : q + (k : ℚ) ∈ ((↑) : ℚ → AddCircle (1 : ℚ)) ⁻¹' U := by
    rw [← hW_pre, Set.mem_preimage, show ((q + k : ℚ) : ℝ) = r by push_cast; linarith]; exact hrW
  have hk0 : ((k : ℚ) : AddCircle (1 : ℚ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨k, by simp⟩
  simpa only [Set.mem_preimage, AddCircle.coe_add, hk0, add_zero] using hqk_mem

/-- **Euclidean-continuous pointed cross section on $\mathbb{Q}/\mathbb{Z}$**: sends each coset
$q + \mathbb{Z} \in \mathbb{Q}/\mathbb{Z}$ to its unique rational representative in the open
irrational-cut interval $(\sqrt{2} - 2, \sqrt{2} - 1) \ni 0$. -/
def euclideanPointedSectionRat : C(AddCircle (1 : ℚ), ℚ) where
  toFun x := Quotient.liftOn' x (fun q : ℚ ↦ q - (⌊(q : ℝ) - (Real.sqrt 2 - 2)⌋ : ℚ))
    fun q₁ q₂ hrel ↦ by
      rw [QuotientAddGroup.leftRel_apply] at hrel; rcases hrel with ⟨k, hk⟩
      have hq₂ : q₂ = q₁ + k := by
        have hk' : (k : ℚ) = -q₁ + q₂ := by simpa [zsmul_one] using hk
        linarith
      rw [hq₂, Rat.cast_add, Rat.cast_intCast,
        show (q₁ : ℝ) + (k : ℝ) - (Real.sqrt 2 - 2) = ((q₁ : ℝ) - (Real.sqrt 2 - 2)) + (k : ℝ)
          by ring, Int.floor_add_intCast, Int.cast_add]; ring
  continuous_toFun := by
    refine (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℚ))).continuous_iff.mpr
      (continuous_iff_continuousAt.mpr fun q₀ ↦ ?_)
    set m₀ : ℤ := ⌊(q₀ : ℝ) - (Real.sqrt 2 - 2)⌋
    have hne : (m₀ : ℝ) ≠ (q₀ : ℝ) - (Real.sqrt 2 - 2) := fun heq ↦
      irrational_sqrt_two_sub_two ⟨q₀ - m₀, by push_cast; linarith⟩
    have hU_open : IsOpen ((fun q : ℚ ↦ (q : ℝ) - (Real.sqrt 2 - 2)) ⁻¹'
        Set.Ioo (m₀ : ℝ) ((m₀ : ℝ) + 1)) :=
      isOpen_Ioo.preimage (Rat.continuous_coe_real.sub continuous_const)
    have hq₀U : q₀ ∈ (fun q : ℚ ↦ (q : ℝ) - (Real.sqrt 2 - 2)) ⁻¹'
        Set.Ioo (m₀ : ℝ) ((m₀ : ℝ) + 1) :=
      ⟨lt_of_le_of_ne (Int.floor_le _) hne, Int.lt_floor_add_one _⟩
    exact (continuous_id.sub continuous_const).continuousAt.congr
      (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hq₀U) fun q hq ↦ by
        change q - (m₀ : ℚ) = q - (⌊(q : ℝ) - (Real.sqrt 2 - 2)⌋ : ℚ)
        rw [Int.floor_eq_iff.mpr ⟨le_of_lt hq.1, hq.2⟩])

lemma euclideanPointedSectionRat_def (q : ℚ) :
    euclideanPointedSectionRat (q : AddCircle (1 : ℚ)) =
      q - (⌊(q : ℝ) - (Real.sqrt 2 - 2)⌋ : ℚ) := rfl

@[simp, grind =]
lemma euclideanPointedSectionRat_zero : euclideanPointedSectionRat 0 = 0 := by
  change (0 : ℚ) - (⌊((0 : ℚ) : ℝ) - (Real.sqrt 2 - 2)⌋ : ℚ) = 0
  have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < (2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [Int.floor_eq_zero_iff.mpr
    ⟨by simp only [Rat.cast_zero]; linarith, by simp only [Rat.cast_zero]; linarith⟩]; simp

@[simp, grind =]
lemma coe_euclideanPointedSectionRat (x : AddCircle (1 : ℚ)) :
    ((euclideanPointedSectionRat x : ℚ) : AddCircle (1 : ℚ)) = x := by
  induction x using QuotientAddGroup.induction_on with | H q =>
  rw [euclideanPointedSectionRat_def, AddCircle.coe_sub,
    show (((⌊(q : ℝ) - (Real.sqrt 2 - 2)⌋ : ℤ) : ℚ) : AddCircle (1 : ℚ)) = 0 from
      (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨⌊(q : ℝ) - (Real.sqrt 2 - 2)⌋, by simp⟩, sub_zero]

/-- The irrational-cut representative `euclideanPointedSectionRat x` always lies in
$(\sqrt{2} - 2, \sqrt{2} - 1)$. -/
theorem euclideanPointedSectionRat_mem_Ioo (x : AddCircle (1 : ℚ)) :
    (euclideanPointedSectionRat x : ℝ) ∈ Set.Ioo (Real.sqrt 2 - 2) (Real.sqrt 2 - 1) := by
  induction x using QuotientAddGroup.induction_on with | H q =>
  rw [euclideanPointedSectionRat_def, Rat.cast_sub, Rat.cast_intCast, Set.mem_Ioo]
  set m : ℤ := ⌊(q : ℝ) - (Real.sqrt 2 - 2)⌋
  have hle : (m : ℝ) ≤ (q : ℝ) - (Real.sqrt 2 - 2) := Int.floor_le _
  have hlt : (q : ℝ) - (Real.sqrt 2 - 2) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hne : (q : ℝ) - (m : ℝ) ≠ Real.sqrt 2 - 2 := fun heq ↦
    irrational_sqrt_two_sub_two ⟨q - m, by push_cast; linarith⟩
  exact ⟨lt_of_le_of_ne (by linarith) hne.symm, by linarith⟩

end RationalCircleSection

end AddCircle

namespace Bohr

section RatBohrSection

/-- **Bohr-continuous pointed cross section on $(\mathbb{Q}/\mathbb{Z})^\sharp$**: the
irrational-cut section `AddCircle.euclideanPointedSectionRat` is also continuous from
`Bohr (AddCircle (1 : ℚ))` to `Bohr ℚ`. -/
def bohrPointedSectionRat : C(Bohr (AddCircle (1 : ℚ)), Bohr ℚ) where
  toFun x := toBohr (AddCircle.euclideanPointedSectionRat (ofBohr x))
  continuous_toFun := by
    have hcont_s : Continuous (fun x : Bohr (AddCircle (1 : ℚ)) ↦
        (AddCircle.euclideanPointedSectionRat (ofBohr x) : ℝ)) :=
      Rat.continuous_coe_real.comp (AddCircle.euclideanPointedSectionRat.continuous.comp
        (AddCircle.isEmbedding_ratToReal.isInducing.continuous_iff.mpr
          (continuous_character AddCircle.ratToReal.toAddMonoidHom)))
    refine continuous_iff_forall_addChar.mpr fun χ ↦ ?_
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (χ 1)
    let ψ : ℚ →+ UnitAddCircle :=
      { toFun := fun q ↦ (((q : ℝ) * r : ℝ) : UnitAddCircle), map_zero' := by simp,
        map_add' := fun _ _ ↦ by simp only [Rat.cast_add, add_mul, AddCircle.coe_add] }
    have hker : AddSubgroup.zmultiples (1 : ℚ) ≤ (χ - ψ).ker := by
      rintro _ ⟨k, rfl⟩
      change χ (k • (1 : ℚ)) - ψ (k • (1 : ℚ)) = 0
      rw [map_zsmul, map_zsmul, ← hr, show ψ 1 = (r : UnitAddCircle) by simp [ψ], sub_self]
    let φ : AddCircle (1 : ℚ) →+ UnitAddCircle :=
      QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) (χ - ψ) hker
    have hsplit : (fun x : Bohr (AddCircle (1 : ℚ)) ↦
          χ (AddCircle.euclideanPointedSectionRat (ofBohr x))) =
        fun x ↦ φ (ofBohr x) +
          ((((AddCircle.euclideanPointedSectionRat (ofBohr x) : ℚ) : ℝ) * r : ℝ) :
            UnitAddCircle) := funext fun x ↦ by
      set q : ℚ := AddCircle.euclideanPointedSectionRat (ofBohr x)
      have hφx : φ (ofBohr x) = χ q - ψ q := by
        conv_lhs => rw [← AddCircle.coe_euclideanPointedSectionRat (ofBohr x)]
        rfl
      rw [hφx]; exact (sub_add_cancel (χ q) (ψ q)).symm
    change Continuous (fun x : Bohr (AddCircle (1 : ℚ)) ↦
      χ (AddCircle.euclideanPointedSectionRat (ofBohr x)))
    rw [hsplit]
    exact (continuous_character φ).add
      ((AddCircle.continuous_mk' (1 : ℝ)).comp (hcont_s.mul continuous_const))

lemma bohrPointedSectionRat_def (x : Bohr (AddCircle (1 : ℚ))) :
    bohrPointedSectionRat x = toBohr (AddCircle.euclideanPointedSectionRat (ofBohr x)) := rfl

@[simp, grind =]
lemma bohrPointedSectionRat_apply (x : Bohr (AddCircle (1 : ℚ))) :
    ofBohr (bohrPointedSectionRat x) = AddCircle.euclideanPointedSectionRat (ofBohr x) := rfl

@[simp, grind =]
lemma bohrPointedSectionRat_zero : bohrPointedSectionRat 0 = 0 :=
  ofBohr.injective AddCircle.euclideanPointedSectionRat_zero

@[grind =]
lemma map_bohrPointedSectionRat (x : Bohr (AddCircle (1 : ℚ))) :
    map (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) (bohrPointedSectionRat x) = x :=
  ofBohr.injective (AddCircle.coe_euclideanPointedSectionRat (ofBohr x))

/-- The canonical quotient $\mathbb{Q} \to \mathbb{Q}/\mathbb{Z}$ admits a pointed Bohr-continuous
cross section. -/
theorem hasPointedCrossSection_ratToRatCircle :
    HasPointedCrossSection (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) :=
  ⟨bohrPointedSectionRat, bohrPointedSectionRat_zero, map_bohrPointedSectionRat⟩

end RatBohrSection

/-! ### $\mathbb{Q}$-Linear Complement of $\mathbb{Q}$ in $\mathbb{R}$ and Subgroup Sections -/

section RealAndSubgroupSections

/-- A chosen $\mathbb{Q}$-linear complement of $\mathbb{Q}$ inside $\mathbb{R}$, so that
$\mathbb{R} = \mathbb{Q} \oplus H$ as $\mathbb{Q}$-vector spaces. -/
def realRatComplement : Submodule ℚ ℝ :=
  (Submodule.exists_isCompl (LinearMap.range (Algebra.linearMap ℚ ℝ))).choose

/-- `Bohr.realRatComplement` is complementary to the image of $\mathbb{Q}$ in $\mathbb{R}$. -/
theorem isCompl_realRatComplement :
    IsCompl (LinearMap.range (Algebra.linearMap ℚ ℝ)) realRatComplement :=
  (Submodule.exists_isCompl (LinearMap.range (Algebra.linearMap ℚ ℝ))).choose_spec

/-- The $\mathbb{Q}$-linear projection $\mathbb{R} \to \mathbb{Q}$ along `Bohr.realRatComplement`.
-/
def realToRatProj : ℝ →ₗ[ℚ] ℚ :=
  (LinearEquiv.ofInjective (Algebra.linearMap ℚ ℝ)
      (fun _ _ hab ↦ Rat.cast_injective (α := ℝ) hab)).symm.toLinearMap.comp
    (Submodule.projectionOnto _ _ isCompl_realRatComplement)

lemma realToRatProj_def :
    realToRatProj =
      (LinearEquiv.ofInjective (Algebra.linearMap ℚ ℝ)
          (fun _ _ hab ↦ Rat.cast_injective (α := ℝ) hab)).symm.toLinearMap.comp
        (Submodule.projectionOnto _ _ isCompl_realRatComplement) := rfl

@[simp, grind =]
lemma realToRatProj_ratCast (q : ℚ) : realToRatProj (q : ℝ) = q := by
  let e := LinearEquiv.ofInjective (Algebra.linearMap ℚ ℝ)
    (fun _ _ hab ↦ Rat.cast_injective (α := ℝ) hab)
  change e.symm (Submodule.projectionOnto _ _ isCompl_realRatComplement (q : ℝ)) = q
  have hproj : Submodule.projectionOnto _ _ isCompl_realRatComplement (q : ℝ) = e q :=
    Submodule.projectionOnto_apply_left isCompl_realRatComplement (e q)
  rw [hproj, e.symm_apply_apply]

/-- For every $x \in \mathbb{R}$, the remainder $x - \mathrm{realToRatProj}(x)$ lies in
`Bohr.realRatComplement`. -/
theorem sub_realToRatProj_mem_complement (x : ℝ) :
    x - (realToRatProj x : ℝ) ∈ realRatComplement := by
  have hmem : x ∈ LinearMap.range (Algebra.linearMap ℚ ℝ) ⊔ realRatComplement := by
    rw [isCompl_realRatComplement.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨q, rfl⟩, z, hz, rfl⟩
  have hz0 : realToRatProj z = 0 := by
    change (LinearEquiv.ofInjective (Algebra.linearMap ℚ ℝ)
        (fun _ _ hab ↦ Rat.cast_injective (α := ℝ) hab)).symm
      (Submodule.projectionOnto _ _ isCompl_realRatComplement (⟨z, hz⟩ : realRatComplement)) = 0
    rw [Submodule.projectionOnto_apply_right isCompl_realRatComplement ⟨z, hz⟩, map_zero]
  simpa [Algebra.linearMap_apply, map_add, realToRatProj_ratCast, hz0] using hz

/-- **Bohr-continuous pointed cross section on $(\mathbb{R}/\mathbb{Z})^\sharp$**: combining the
$\mathbb{Q}$-linear splitting $\mathbb{R} = \mathbb{Q} \oplus H$ with `Bohr.bohrPointedSectionRat`
yields an explicit continuous pointed cross section `Bohr UnitAddCircle → Bohr ℝ`. -/
def bohrPointedSectionReal : C(Bohr UnitAddCircle, Bohr ℝ) :=
  let toRatCircle : UnitAddCircle →+ AddCircle (1 : ℚ) :=
    QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ))
      ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp realToRatProj.toAddMonoidHom)
      (by
        rintro _ ⟨k, rfl⟩
        change (realToRatProj (k • (1 : ℝ)) : AddCircle (1 : ℚ)) = 0
        rw [zsmul_one, show (k : ℝ) = ((k : ℚ) : ℝ) from (Rat.cast_intCast k).symm,
          realToRatProj_ratCast]
        exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨k, by simp⟩)
  let toCompl : UnitAddCircle →+ ℝ :=
    QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ))
      (AddMonoidHom.id ℝ - (Rat.castHom ℝ).toAddMonoidHom.comp realToRatProj.toAddMonoidHom)
      (by
        rintro _ ⟨k, rfl⟩
        change k • (1 : ℝ) - (realToRatProj (k • (1 : ℝ)) : ℝ) = 0
        rw [zsmul_one, show (k : ℝ) = ((k : ℚ) : ℝ) from (Rat.cast_intCast k).symm,
          realToRatProj_ratCast, Rat.cast_intCast, sub_self])
  { toFun := fun u ↦
      map (Rat.castHom ℝ).toAddMonoidHom (bohrPointedSectionRat (map toRatCircle u)) + map toCompl u
    continuous_toFun :=
      ((map (Rat.castHom ℝ).toAddMonoidHom).continuous.comp
        (bohrPointedSectionRat.continuous.comp (map toRatCircle).continuous)).add
        (map toCompl).continuous }

lemma bohrPointedSectionReal_def (x : ℝ) :
    ofBohr (bohrPointedSectionReal (toBohr (x : UnitAddCircle))) =
      (AddCircle.euclideanPointedSectionRat (realToRatProj x : AddCircle (1 : ℚ)) : ℝ) +
        (x - (realToRatProj x : ℝ)) := rfl

@[simp, grind =]
lemma bohrPointedSectionReal_zero : bohrPointedSectionReal 0 = 0 := by
  apply ofBohr.injective
  change ofBohr (bohrPointedSectionReal (toBohr ((0 : ℝ) : UnitAddCircle))) = 0
  rw [bohrPointedSectionReal_def, map_zero, AddCircle.coe_zero,
    AddCircle.euclideanPointedSectionRat_zero]; simp

@[grind =]
lemma map_bohrPointedSectionReal (u : Bohr UnitAddCircle) :
    map (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (bohrPointedSectionReal u) = u := by
  apply ofBohr.injective
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (ofBohr u)
  obtain rfl : u = toBohr (x : UnitAddCircle) := ofBohr.injective hx.symm
  change ((ofBohr (bohrPointedSectionReal (toBohr (x : UnitAddCircle))) : ℝ) : UnitAddCircle) =
    (x : UnitAddCircle)
  rw [bohrPointedSectionReal_def]
  set q : ℚ := AddCircle.euclideanPointedSectionRat (realToRatProj x : AddCircle (1 : ℚ))
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).mp
    (show ((q - realToRatProj x : ℚ) : AddCircle (1 : ℚ)) = 0 by
      rw [AddCircle.coe_sub, AddCircle.coe_euclideanPointedSectionRat, sub_self])
  rw [zsmul_one] at hk
  have hreal : (q : ℝ) + (x - (realToRatProj x : ℝ)) = x + (k : ℝ) := by
    have hkR : (k : ℝ) = (q : ℝ) - (realToRatProj x : ℝ) := by exact_mod_cast hk
    linarith
  rw [hreal, AddCircle.coe_add,
    show ((k : ℝ) : UnitAddCircle) = 0 from (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩,
    add_zero]

/-- The canonical quotient $\mathbb{R} \to \mathbb{R}/\mathbb{Z}$ admits a pointed Bohr-continuous
cross section. -/
theorem hasPointedCrossSection_realToUnitAddCircle :
    HasPointedCrossSection (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) :=
  ⟨bohrPointedSectionReal, bohrPointedSectionReal_zero, map_bohrPointedSectionReal⟩

private lemma hasPointedCrossSection_subgroup_quotient {G : Type*} [AddCommGroup G]
    {K S : AddSubgroup G} (hKS : K ≤ S)
    (hcs : HasPointedCrossSection (QuotientAddGroup.mk' K)) :
    HasPointedCrossSection (QuotientAddGroup.mk' (K.addSubgroupOf S)) := by
  let p : G →+ G ⧸ K := QuotientAddGroup.mk' K
  have hres := ((hasPointedCrossSection_iff_hasCrossSection p).mp hcs).restrict_of_ker_le S
    (by simpa [p, QuotientAddGroup.ker_mk'] using hKS)
  have hf_ker : (p.comp S.subtype).rangeRestrict.ker = K.addSubgroupOf S := by
    ext ⟨x, _⟩; change (⟨p x, _⟩ : (p.comp S.subtype).range) = 0 ↔ x ∈ K
    rw [Subtype.ext_iff]; exact QuotientAddGroup.eq_zero_iff x
  exact (hasPointedCrossSection_iff_hasCrossSection _).mpr
    (hasCrossSection_mk_of_surj (p.comp S.subtype).rangeRestrict_surjective hf_ker hres)

/-- For every intermediate additive subgroup $\mathbb{Z} \le G \le \mathbb{Q}$, the quotient
projection $G \to G / \mathbb{Z}$ admits a pointed Bohr-continuous cross section. -/
theorem hasPointedCrossSection_ratSubgroup (G : AddSubgroup ℚ)
    (hG : AddSubgroup.zmultiples (1 : ℚ) ≤ G) :
    HasPointedCrossSection
      (QuotientAddGroup.mk' ((AddSubgroup.zmultiples (1 : ℚ)).addSubgroupOf G)) :=
  hasPointedCrossSection_subgroup_quotient hG hasPointedCrossSection_ratToRatCircle

/-- For every intermediate additive subgroup $\mathbb{Z} \le G \le \mathbb{R}$, the quotient
projection $G \to G / \mathbb{Z}$ admits a pointed Bohr-continuous cross section. -/
theorem hasPointedCrossSection_realSubgroup (G : AddSubgroup ℝ)
    (hG : AddSubgroup.zmultiples (1 : ℝ) ≤ G) :
    HasPointedCrossSection
      (QuotientAddGroup.mk' ((AddSubgroup.zmultiples (1 : ℝ)).addSubgroupOf G)) :=
  hasPointedCrossSection_subgroup_quotient hG hasPointedCrossSection_realToUnitAddCircle

end RealAndSubgroupSections

/-! ### $\mathbb{Z}$, $\mathbb{Z}/n\mathbb{Z}$, Finite, and Finitely Generated CCS Groups -/

section ConcreteCcsGroups

universe u

private theorem isCcsGroup_ulift_int : IsCcsGroup (ULift.{u} ℤ) := by
  let ι : ULift.{u} ℤ →+ ℚ := (Int.castAddHom ℚ).comp AddEquiv.ulift.toAddMonoidHom
  have hrange : ι.range = AddSubgroup.zmultiples (1 : ℚ) := by
    ext q; simp only [ι, AddMonoidHom.mem_range, AddMonoidHom.comp_apply, Int.coe_castAddHom,
      AddSubgroup.mem_zmultiples_iff, zsmul_one]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.down, hk⟩, fun ⟨k, hk⟩ ↦ ⟨ULift.up k, hk⟩⟩
  exact IsCcsGroup.of_divisible_hasCrossSection (Int.cast_injective.comp AddEquiv.ulift.injective)
    (hasCrossSection_mk_of_eq hrange.symm
      ((hasPointedCrossSection_iff_hasCrossSection _).mp hasPointedCrossSection_ratToRatCircle))

/-- The infinite cyclic group $\mathbb{Z}$ is a $\mathrm{ccs}$-group. -/
theorem isCcsGroup_int : IsCcsGroup ℤ := isCcsGroup_ulift_int.of_addEquiv AddEquiv.ulift

private theorem isCcsGroup_ulift_zmod (n : ℕ) (hn : 0 < n) : IsCcsGroup (ULift.{u} (ZMod n)) := by
  have _ : NeZero n := ⟨hn.ne'⟩
  have _ : DivisibleBy (AddCircle (1 : ℚ)) ℤ :=
    { div := fun x k ↦ ((AddCircle.euclideanPointedSectionRat x / (k : ℚ) : ℚ) : AddCircle (1 : ℚ)),
      div_zero := fun _ ↦ by simp,
      div_cancel := fun {k} x hk ↦ by
        rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hk),
          AddCircle.coe_euclideanPointedSectionRat] }
  let u : AddCircle (1 : ℚ) := ((1 / (n : ℚ) : ℚ) : AddCircle (1 : ℚ))
  have hnu : (n : ℤ) • u = 0 := by
    rw [natCast_zsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne')]
    exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨1, by simp⟩
  let ι₀ : ZMod n →+ AddCircle (1 : ℚ) := ZMod.lift n ⟨zmultiplesHom _ u, hnu⟩
  have hι₀_val : ∀ a : ZMod n, ι₀ a = (((a.val : ℚ) / (n : ℚ) : ℚ) : AddCircle (1 : ℚ)) :=
    fun a ↦ by
    have h1 := ZMod.lift_coe n ⟨zmultiplesHom _ u, hnu⟩ (a.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h1
    rw [h1, zmultiplesHom_apply, natCast_zsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div]
  have hι₀_inj : Injective ι₀ := (injective_iff_map_eq_zero ι₀).mpr fun a ha ↦ by
    rw [hι₀_val, AddCircle.coe_eq_zero_iff] at ha; rcases ha with ⟨k, hk⟩; rw [zsmul_one] at hk
    have h2 : (a.val : ℤ) = k * (n : ℤ) := by
      exact_mod_cast (show (a.val : ℚ) = (k : ℚ) * (n : ℚ) by
        rw [hk, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')])
    have hk0 : k = 0 := by have : (a.val : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr a.val_lt; nlinarith
    exact (ZMod.val_eq_zero a).mp (by exact_mod_cast (by simpa [hk0] using h2 : (a.val : ℤ) = 0))
  let ι : ULift.{u} (ZMod n) →+ AddCircle (1 : ℚ) := ι₀.comp AddEquiv.ulift.toAddMonoidHom
  let mulN : AddCircle (1 : ℚ) →+ AddCircle (1 : ℚ) := nsmulAddMonoidHom n
  have hmulN_ker : mulN.ker = ι.range := by
    ext x; induction x using QuotientAddGroup.induction_on with | H q =>
    simp only [mulN, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, AddMonoidHom.mem_range, ι,
      AddMonoidHom.comp_apply]
    constructor
    · intro hnx
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hnx
      rcases hnx with ⟨k, hk⟩; rw [zsmul_one] at hk
      refine ⟨ULift.up (k : ZMod n), ?_⟩
      change ι₀ (k : ZMod n) = (q : AddCircle (1 : ℚ))
      rw [ZMod.lift_coe n ⟨zmultiplesHom _ u, hnu⟩ k, zmultiplesHom_apply, ← AddCircle.coe_zsmul,
        zsmul_eq_mul, mul_one_div, ← (show q = (k : ℚ) / (n : ℚ) by
          rw [hk, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')])]
    · rintro ⟨a, ha⟩
      change n • (q : AddCircle (1 : ℚ)) = 0; rw [← ha]; change n • ι₀ a.down = 0
      rw [hι₀_val, ← AddCircle.coe_nsmul, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
      exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨a.down.val, by simp⟩
  let divNHom : ℚ →+ AddCircle (1 : ℚ) :=
    { toFun := fun q ↦ ((q / (n : ℚ) : ℚ) : AddCircle (1 : ℚ)), map_zero' := by simp,
      map_add' := fun _ _ ↦ by rw [add_div, AddCircle.coe_add] }
  have hcs_mulN : HasCrossSection mulN :=
    ⟨⟨fun x ↦ map divNHom (bohrPointedSectionRat x),
      (map divNHom).continuous.comp bohrPointedSectionRat.continuous⟩,
      fun x ↦ ofBohr.injective <| by
      change n • (((AddCircle.euclideanPointedSectionRat (ofBohr x) / (n : ℚ) : ℚ) :
        AddCircle (1 : ℚ))) = ofBohr x
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
        AddCircle.coe_euclideanPointedSectionRat]⟩
  exact IsCcsGroup.of_divisible_hasCrossSection (hι₀_inj.comp AddEquiv.ulift.injective)
    (hasCrossSection_mk_of_surj hcs_mulN.surjective hmulN_ker hcs_mulN)

/-- Every finite cyclic group $\mathbb{Z}/n\mathbb{Z}$ ($n > 0$) is a $\mathrm{ccs}$-group. -/
theorem isCcsGroup_zmod (n : ℕ) (hn : 0 < n) : IsCcsGroup (ZMod n) :=
  (isCcsGroup_ulift_zmod n hn).of_addEquiv AddEquiv.ulift

/-- Every finite abelian group is a $\mathrm{ccs}$-group. -/
theorem isCcsGroup_of_finite (H : Type u) [AddCommGroup H] [Finite H] : IsCcsGroup H := by
  classical
  obtain ⟨ι, fι, p, hp, e, ⟨iso⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite H
  let eDS : (⨁ i : ι, ZMod (p i ^ e i)) ≃+ (∀ i : ι, ULift.{u} (ZMod (p i ^ e i))) :=
    { toFun := fun x i ↦ ULift.up (x i),
      invFun := fun f ↦ DFinsupp.equivFunOnFintype.symm (fun i ↦ (f i).down),
      left_inv := fun _ ↦ by ext i; rfl, right_inv := fun _ ↦ by funext i; rfl,
      map_add' := fun _ _ ↦ by funext i; rfl }
  exact (IsCcsGroup.pi fun i ↦ isCcsGroup_ulift_zmod (p i ^ e i)
    (pow_pos (hp i).pos (e i))).of_addEquiv (iso.trans eDS).symm

/-- **Every finitely generated abelian group is a $\mathrm{ccs}$-group**
(Comfort–Hernández–Trigos-Arrieta): by the structure theorem for finitely generated abelian groups,
every such group is isomorphic to $\mathbb{Z}^n \times T$ with $T$ finite, and `Bohr.IsCcsGroup`
holds for $\mathbb{Z}$, finite groups, binary products, and finite products. -/
theorem IsCcsGroup.of_fg (H : Type u) [AddCommGroup H] [AddGroup.FG H] : IsCcsGroup H := by
  classical
  obtain ⟨n, ι, fι, p, hp, e, ⟨iso⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod H
  have _ : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have _ : Finite (⨁ i : ι, ZMod (p i ^ e i)) := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let eFinsupp : (Fin n →₀ ℤ) ≃+ (Fin n → ULift.{u} ℤ) :=
    { toFun := fun f i ↦ ULift.up (f i),
      invFun := fun g ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (g i).down),
      left_inv := fun _ ↦ by ext i; rfl, right_inv := fun _ ↦ by funext i; rfl,
      map_add' := fun _ _ ↦ by funext i; rfl }
  exact ((IsCcsGroup.pi fun _ : Fin n ↦ isCcsGroup_ulift_int).prod
    (isCcsGroup_of_finite _)).of_addEquiv
    (iso.trans (eFinsupp.prodCongr AddEquiv.ulift.symm)).symm

end ConcreteCcsGroups

/-! ### Non-Existence of a Bohr-Continuous Cross Section on
$\bigoplus_{\mathbb{N}} \mathbb{Z}/4\mathbb{Z} \to \bigoplus_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}$
-/

section DirectSumZModFourNonSplitting

/-- The canonical injective doubling homomorphism $\alpha : \mathbb{Z}/2\mathbb{Z} \to_+
\mathbb{Z}/4\mathbb{Z}$ sending $1 \mapsto 2$. -/
def zmodTwoToFour : ZMod 2 →+ ZMod 4 := ZMod.lift 2 ⟨zmultiplesHom (ZMod 4) 2, by decide⟩

lemma zmodTwoToFour_def : zmodTwoToFour = ZMod.lift 2 ⟨zmultiplesHom (ZMod 4) 2, by decide⟩ := rfl

@[simp, grind =] lemma zmodTwoToFour_zero : zmodTwoToFour 0 = 0 := map_zero _

@[simp, grind =] lemma zmodTwoToFour_one : zmodTwoToFour 1 = 2 := by decide

/-- The canonical surjective reduction homomorphism $\beta : \mathbb{Z}/4\mathbb{Z} \to_+
\mathbb{Z}/2\mathbb{Z}$ sending $1 \mapsto 1$. -/
def zmodFourToTwo : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom

lemma zmodFourToTwo_def :
    zmodFourToTwo = (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom := rfl

@[simp, grind =] lemma zmodFourToTwo_zero : zmodFourToTwo 0 = 0 := map_zero _

@[simp, grind =] lemma zmodFourToTwo_one : zmodFourToTwo 1 = 1 := by decide

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert

private lemma zmod4_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide +revert

/-- `Bohr.zmodTwoToFour` is injective. -/
theorem injective_zmodTwoToFour : Injective zmodTwoToFour :=
  fun a b ↦ (by decide : ∀ a b : ZMod 2, zmodTwoToFour a = zmodTwoToFour b → a = b) a b

/-- `Bohr.zmodFourToTwo` is surjective. -/
theorem surjective_zmodFourToTwo : Surjective zmodFourToTwo := fun y ↦ by
  rcases zmod2_cases y with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, zmodFourToTwo_one⟩

/-- The sequence $0 \to \mathbb{Z}/2\mathbb{Z} \xrightarrow{\alpha} \mathbb{Z}/4\mathbb{Z}
\xrightarrow{\beta} \mathbb{Z}/2\mathbb{Z} \to 0$ is exact. -/
theorem exact_zmodTwoFour : Exact zmodTwoToFour zmodFourToTwo := fun x ↦ by
  rcases zmod4_cases x with rfl | rfl | rfl | rfl
  · exact ⟨fun _ ↦ ⟨0, by decide⟩, fun _ ↦ by decide⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨b, hb⟩ ↦ by
      rcases zmod2_cases b with rfl | rfl <;> exact absurd hb (by decide)⟩
  · exact ⟨fun _ ↦ ⟨1, by decide⟩, fun _ ↦ by decide⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun ⟨b, hb⟩ ↦ by
      rcases zmod2_cases b with rfl | rfl <;> exact absurd hb (by decide)⟩

private lemma directSum_map_apply {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (f : A →+ B) (x : ⨁ _ : ℕ, A) (n : ℕ) : DirectSum.map (fun _ : ℕ ↦ f) x n = f (x n) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k c =>
    rw [DirectSum.map_of]
    by_cases h : n = k
    · subst h; simp
    · simp [DirectSum.of_eq_of_ne k n _ h]
  | add x y hx hy => simp [hx, hy]

/-- Coordinatewise inclusion
$\bigoplus_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z} \to_+ \bigoplus_{\mathbb{N}} \mathbb{Z}/4\mathbb{Z}$
induced by `Bohr.zmodTwoToFour`. -/
def directSumZModTwoToFour : (⨁ _ : ℕ, ZMod 2) →+ (⨁ _ : ℕ, ZMod 4) :=
  DirectSum.map fun _ ↦ zmodTwoToFour

lemma directSumZModTwoToFour_def :
    directSumZModTwoToFour = DirectSum.map fun _ ↦ zmodTwoToFour := rfl

@[simp, grind =]
lemma directSumZModTwoToFour_apply (x : ⨁ _ : ℕ, ZMod 2) (n : ℕ) :
    directSumZModTwoToFour x n = zmodTwoToFour (x n) := directSum_map_apply zmodTwoToFour x n

/-- Coordinatewise projection
$\bigoplus_{\mathbb{N}} \mathbb{Z}/4\mathbb{Z} \to_+ \bigoplus_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}$
induced by `Bohr.zmodFourToTwo`. -/
def directSumZModFourToTwo : (⨁ _ : ℕ, ZMod 4) →+ (⨁ _ : ℕ, ZMod 2) :=
  DirectSum.map fun _ ↦ zmodFourToTwo

lemma directSumZModFourToTwo_def :
    directSumZModFourToTwo = DirectSum.map fun _ ↦ zmodFourToTwo := rfl

@[simp, grind =]
lemma directSumZModFourToTwo_apply (x : ⨁ _ : ℕ, ZMod 4) (n : ℕ) :
    directSumZModFourToTwo x n = zmodFourToTwo (x n) := directSum_map_apply zmodFourToTwo x n

/-- `Bohr.directSumZModTwoToFour` is injective. -/
theorem injective_directSumZModTwoToFour : Injective directSumZModTwoToFour := fun _ _ h ↦ by
  ext n; exact injective_zmodTwoToFour (DFunLike.congr_fun h n)

/-- `Bohr.directSumZModFourToTwo` is surjective. -/
theorem surjective_directSumZModFourToTwo : Surjective directSumZModFourToTwo := fun y ↦ by
  refine ⟨∑ n ∈ y.support, DirectSum.of (fun _ : ℕ ↦ ZMod 4) n (if y n = 0 then 0 else 1), ?_⟩
  ext n; rw [directSumZModFourToTwo_apply, DFinsupp.finsetSum_apply]
  by_cases hn : n ∈ y.support
  · rw [Finset.sum_eq_single n (fun k _ hkn ↦ DirectSum.of_eq_of_ne k n _ hkn.symm)
      (fun h ↦ (h hn).elim), DirectSum.of_eq_same]
    have hyn : y n = 1 :=
      (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (y n) (DFinsupp.mem_support_iff.mp hn)
    simp [hyn]
  · rw [Finset.sum_eq_zero fun k hk ↦ DirectSum.of_eq_of_ne k n _ (fun h ↦ hn (h ▸ hk)), map_zero]
    exact (DFinsupp.notMem_support_iff.mp hn).symm

/-- The direct-sum sequence
$\bigoplus_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z} \to \bigoplus_{\mathbb{N}} \mathbb{Z}/4\mathbb{Z}
\to \bigoplus_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ is exact. -/
theorem exact_directSumZModTwoFour : Exact directSumZModTwoToFour directSumZModFourToTwo := by
  intro x
  refine ⟨fun hx ↦ ?_, fun ⟨b, hb⟩ ↦ by
    subst hb; ext n; rw [directSumZModFourToTwo_apply, directSumZModTwoToFour_apply]
    exact exact_zmodTwoFour.apply_apply_eq_zero (b n)⟩
  have hcoord : ∀ n : ℕ, ∃ b : ZMod 2, zmodTwoToFour b = x n := fun n ↦ by
    have hx' := DFunLike.congr_fun hx n; rw [directSumZModFourToTwo_apply] at hx'
    exact (exact_zmodTwoFour (x n)).mp hx'
  choose b hb using hcoord
  refine ⟨∑ n ∈ x.support, DirectSum.of (fun _ : ℕ ↦ ZMod 2) n (b n), ?_⟩
  ext n; rw [directSumZModTwoToFour_apply, DFinsupp.finsetSum_apply]
  by_cases hn : n ∈ x.support
  · rw [Finset.sum_eq_single n (fun k _ hkn ↦ DirectSum.of_eq_of_ne k n _ hkn.symm)
      (fun h ↦ (h hn).elim), DirectSum.of_eq_same, hb n]
  · rw [Finset.sum_eq_zero fun k hk ↦ DirectSum.of_eq_of_ne k n _ (fun h ↦ hn (h ▸ hk)), map_zero]
    exact (DFinsupp.notMem_support_iff.mp hn).symm

/-- $\bigoplus_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ has bounded exponent $2$. -/
theorem exponentExists_directSum_zmod_two :
    ∃ n : ℕ, 0 < n ∧ ∀ x : ⨁ _ : ℕ, ZMod 2, n • x = 0 :=
  ⟨2, by norm_num, fun x ↦ by ext k; exact (by decide : ∀ a : ZMod 2, (2 : ℕ) • a = 0) (x k)⟩

/-- $\bigoplus_{\mathbb{N}} \mathbb{Z}/4\mathbb{Z}$ has bounded exponent $4$. -/
theorem exponentExists_directSum_zmod_four :
    ∃ n : ℕ, 0 < n ∧ ∀ x : ⨁ _ : ℕ, ZMod 4, n • x = 0 :=
  ⟨4, by norm_num, fun x ↦ by ext k; exact (by decide : ∀ a : ZMod 4, (4 : ℕ) • a = 0) (x k)⟩

private def zmodFourChar : ZMod 4 →+ UnitAddCircle :=
  ZMod.lift 4 ⟨zmultiplesHom UnitAddCircle ((1 / 4 : ℝ) : UnitAddCircle), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul]; norm_num⟩

private def zmodTwoChar : ZMod 2 →+ UnitAddCircle :=
  ZMod.lift 2 ⟨zmultiplesHom UnitAddCircle ((1 / 2 : ℝ) : UnitAddCircle), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul]; norm_num⟩

private lemma zmodTwoChar_one : zmodTwoChar 1 = ((1 / 2 : ℝ) : UnitAddCircle) := by
  simpa [zmodTwoChar] using ZMod.lift_coe 2
    ⟨zmultiplesHom UnitAddCircle ((1 / 2 : ℝ) : UnitAddCircle), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul]; norm_num⟩ 1

private lemma zmodFourChar_one : zmodFourChar 1 = ((1 / 4 : ℝ) : UnitAddCircle) := by
  simpa [zmodFourChar] using ZMod.lift_coe 4
    ⟨zmultiplesHom UnitAddCircle ((1 / 4 : ℝ) : UnitAddCircle), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul]; norm_num⟩ 1

private lemma zmodTwoChar_injective : Injective zmodTwoChar :=
  (injective_iff_map_eq_zero zmodTwoChar).mpr fun a ha ↦ by
    rcases zmod2_cases a with rfl | rfl
    · rfl
    · rw [zmodTwoChar_one, AddCircle.coe_eq_zero_iff] at ha; rcases ha with ⟨k, hk⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
      have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith)
      omega

private lemma two_zmodFourChar_eq (w : ZMod 4) :
    zmodFourChar w + zmodFourChar w = zmodTwoChar (zmodFourToTwo w) := by
  have h1 : zmodFourChar 1 + zmodFourChar 1 = zmodTwoChar 1 := by
    rw [zmodFourChar_one, zmodTwoChar_one, ← AddCircle.coe_add]; norm_num
  rcases zmod4_cases w with rfl | rfl | rfl | rfl
  · simp
  · rw [zmodFourToTwo_one, h1]
  · rw [show zmodFourToTwo 2 = 0 by decide, map_zero, ← map_add,
      show (2 : ZMod 4) + 2 = 0 by decide, map_zero]
  · rw [show zmodFourToTwo 3 = 1 by decide, show (3 : ZMod 4) = -1 by decide, map_neg, ← neg_add,
      h1, ← map_neg, show -(1 : ZMod 2) = 1 by decide]

private lemma toAddMonoid_eq_sum {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [DecidableEq A] (f : ℕ → A →+ B) (x : ⨁ _ : ℕ, A) :
    DirectSum.toAddMonoid f x = ∑ n ∈ x.support, f n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n c =>
    by_cases hc : c = 0
    · subst hc; simp
    · simp [DirectSum.toAddMonoid_of, hc]
  | add x y hx hy =>
    have h1 : ∑ n ∈ x.support, f n (x n) = ∑ n ∈ x.support ∪ y.support, f n (x n) :=
      Finset.sum_subset Finset.subset_union_left fun _ _ h ↦ by
        simp [DFinsupp.notMem_support_iff.mp h]
    have h2 : ∑ n ∈ y.support, f n (y n) = ∑ n ∈ x.support ∪ y.support, f n (y n) :=
      Finset.sum_subset Finset.subset_union_right fun _ _ h ↦ by
        simp [DFinsupp.notMem_support_iff.mp h]
    have h3 : ∑ n ∈ (x + y).support, f n ((x + y) n) =
        ∑ n ∈ x.support ∪ y.support, f n ((x + y) n) :=
      Finset.sum_subset DFinsupp.support_add fun _ _ h ↦ by
        simp [DFinsupp.notMem_support_iff.mp h]
    rw [map_add, hx, hy, h1, h2, h3, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp

private def evalTwo (a : ℕ → ZMod 2) : (⨁ _ : ℕ, ZMod 2) →+ ZMod 2 :=
  DirectSum.toAddMonoid fun n ↦ AddMonoidHom.mulLeft (a n)

private lemma evalTwo_of (a : ℕ → ZMod 2) (n : ℕ) (c : ZMod 2) :
    evalTwo a (DirectSum.of (fun _ : ℕ ↦ ZMod 2) n c) = a n * c := by
  rw [evalTwo, DirectSum.toAddMonoid_of]; rfl

private def charFour (a : ℕ → ZMod 2) : (⨁ _ : ℕ, ZMod 4) →+ UnitAddCircle :=
  DirectSum.toAddMonoid fun n ↦ if a n = 0 then 0 else zmodFourChar

private lemma charFour_add_sub_eq (a b : ℕ → ZMod 2) (w : ⨁ _ : ℕ, ZMod 4) :
    charFour a w + charFour b w - charFour (a + b) w =
      zmodTwoChar (evalTwo (a * b) (directSumZModFourToTwo w)) := by
  induction w using DirectSum.induction_on with
  | zero => simp
  | of n c =>
    have hmap : directSumZModFourToTwo (DirectSum.of (fun _ : ℕ ↦ ZMod 4) n c) =
        DirectSum.of (fun _ : ℕ ↦ ZMod 2) n (zmodFourToTwo c) := by
      ext k; rw [directSumZModFourToTwo_apply]
      by_cases hk : k = n
      · subst hk; simp
      · simp [DirectSum.of_eq_of_ne n k _ hk]
    rw [hmap, charFour, charFour, charFour, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of,
      DirectSum.toAddMonoid_of, evalTwo_of]
    simp only [Pi.add_apply, Pi.mul_apply]
    rcases zmod2_cases (a n) with ha | ha <;> rcases zmod2_cases (b n) with hb | hb
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb, show (1 : ZMod 2) + 1 = 0 by decide, two_zmodFourChar_eq]
  | add _ _ h₁ h₂ => simp only [map_add]; rw [← h₁, ← h₂]; abel

private lemma charFour_disjoint_add {a b : ℕ → ZMod 2} (hab : ∀ n, a n * b n = 0)
    (w : ⨁ _ : ℕ, ZMod 4) : charFour (a + b) w = charFour a w + charFour b w := by
  have h := charFour_add_sub_eq a b w
  have hev : evalTwo (a * b) (directSumZModFourToTwo w) = 0 := by
    rw [show a * b = 0 from funext hab, evalTwo, toAddMonoid_eq_sum]
    exact Finset.sum_eq_zero fun _ _ ↦ zero_mul _
  rw [hev, map_zero, sub_eq_zero] at h; exact h.symm

private lemma char_directSum_zmod_two_eq (χ : (⨁ _ : ℕ, ZMod 2) →+ UnitAddCircle) :
    ∃ a : ℕ → ZMod 2, ∀ x, χ x = zmodTwoChar (evalTwo a x) := by
  let a : ℕ → ZMod 2 := fun n ↦ if χ (DirectSum.of (fun _ : ℕ ↦ ZMod 2) n 1) = 0 then 0 else 1
  refine ⟨a, fun x ↦ ?_⟩
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n c =>
    rw [evalTwo_of]
    rcases zmod2_cases c with rfl | rfl
    · simp
    · rw [mul_one]
      by_cases h0 : χ (DirectSum.of (fun _ : ℕ ↦ ZMod 2) n 1) = 0
      · simp [a, h0]
      · simp only [a, h0, ↓reduceIte, zmodTwoChar_one]
        have h2 : (2 : ℕ) • χ (DirectSum.of (fun _ : ℕ ↦ ZMod 2) n 1) = 0 := by
          rw [← map_nsmul, ← map_nsmul, show (2 : ℕ) • (1 : ZMod 2) = 0 by decide, map_zero,
            map_zero]
        obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (χ (DirectSum.of (fun _ : ℕ ↦ ZMod 2) n 1))
        rw [← hr] at h0 h2 ⊢
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at h2
        rcases h2 with ⟨k, hk⟩; rw [zsmul_one] at hk
        have hodd : ¬ (2 ∣ k) := by
          rintro ⟨m, rfl⟩; apply h0
          rw [show r = (m : ℝ) by push_cast at hk; linarith]
          exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
        have hr_eq : r = (1 / 2 : ℝ) + ((k / 2 : ℤ) : ℝ) := by
          have hk' : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) + 1 := by
            exact_mod_cast (show k = 2 * (k / 2) + 1 by omega)
          push_cast at hk; linarith
        rw [hr_eq, AddCircle.coe_add,
          show (((k / 2 : ℤ) : ℝ) : UnitAddCircle) = 0 from
            (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k / 2, by simp⟩, add_zero]
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]

private lemma linear_duality_zmod_two : ∀ {k : ℕ} (φ : Fin k → (ℕ → ZMod 2)) (w : ℕ → ZMod 2),
    (∀ x : ⨁ _ : ℕ, ZMod 2, (∀ i : Fin k, evalTwo (φ i) x = 0) → evalTwo w x = 0) →
    ∃ c : Fin k → ZMod 2, w = ∑ i : Fin k, c i • φ i
  | 0, _, w, hker =>
    ⟨Fin.elim0, funext fun n ↦ by
      have h := hker (DirectSum.of (fun _ : ℕ ↦ ZMod 2) n 1) (fun i ↦ i.elim0)
      rw [evalTwo_of, mul_one] at h; simpa using h⟩
  | k + 1, φ, w, hker => by
    classical
    by_cases hred : ∀ x : ⨁ _ : ℕ, ZMod 2,
        (∀ i : Fin k, evalTwo (φ i.succ) x = 0) → evalTwo w x = 0
    · obtain ⟨c, hc⟩ := linear_duality_zmod_two (fun i : Fin k ↦ φ i.succ) w hred
      exact ⟨Fin.cons 0 c, by rw [Fin.sum_univ_succ]; simpa using hc⟩
    · push Not at hred; obtain ⟨x₀, hx₀_tail, hx₀_w⟩ := hred
      have hw1 : evalTwo w x₀ = 1 := (zmod2_cases _).resolve_left hx₀_w
      have hφ0 : evalTwo (φ 0) x₀ = 1 := by
        rcases zmod2_cases (evalTwo (φ 0) x₀) with h0 | h1
        · exact absurd (hker x₀ (Fin.cases h0 hx₀_tail)) hx₀_w
        · exact h1
      have hker' : ∀ x : ⨁ _ : ℕ, ZMod 2,
          (∀ i : Fin k, evalTwo (φ i.succ) x = 0) → evalTwo (w + φ 0) x = 0 := fun x hx ↦ by
        have hev_add : evalTwo (w + φ 0) x = evalTwo w x + evalTwo (φ 0) x := by
          rw [evalTwo, evalTwo, evalTwo, toAddMonoid_eq_sum, toAddMonoid_eq_sum,
            toAddMonoid_eq_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
        rw [hev_add]
        rcases zmod2_cases (evalTwo (φ 0) x) with h0 | h1
        · rw [hker x (Fin.cases h0 hx), h0, add_zero]
        · have hy := hker (x + x₀) (Fin.cases (by rw [map_add, h1, hφ0]; decide)
            (fun i ↦ by rw [map_add, hx i, hx₀_tail i, add_zero]))
          rw [map_add, hw1] at hy; rwa [h1]
      obtain ⟨c, hc⟩ := linear_duality_zmod_two (fun i : Fin k ↦ φ i.succ) (w + φ 0) hker'
      refine ⟨Fin.cons 1 c, funext fun n ↦ ?_⟩
      have hcn := congrFun hc n; rw [Fin.sum_univ_succ]
      change w n = (1 : ZMod 2) * φ 0 n + (∑ i : Fin k, c i • φ i.succ) n
      rw [one_mul, ← hcn]; change w n = φ 0 n + (w n + φ 0 n)
      calc w n = w n + (φ 0 n + φ 0 n) := by
            rw [(by decide : ∀ z : ZMod 2, z + z = 0) (φ 0 n), add_zero]
        _ = φ 0 n + (w n + φ 0 n) := by ring

private lemma continuous_sum' {X Y ι : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] (s : Finset ι) (f : ι → X → Y)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma baire_finite_rank_of_crossSection
    (s : C(Bohr (⨁ _ : ℕ, ZMod 2), Bohr (⨁ _ : ℕ, ZMod 4))) (hs0 : s 0 = 0) :
    ∃ (N₀ M : ℕ) (Φ : (ℕ → ZMod 2) → Fin M → (ℕ → ZMod 2)),
      ∀ u : ℕ → ZMod 2, (∀ n < N₀, u n = 0) →
        ∀ x : ⨁ _ : ℕ, ZMod 2, (∀ i : Fin M, evalTwo (Φ u i) x = 0) →
          charFour u (ofBohr (s (toBohr x))) = 0 := by
  classical
  let s₀ : (⨁ _ : ℕ, ZMod 2) → (⨁ _ : ℕ, ZMod 4) := fun x ↦ ofBohr (s (toBohr x))
  let P : ∀ m : ℕ, Set ((ℕ → ZMod 2) × (Fin m → (ℕ → ZMod 2))) := fun m ↦
    { p | ∀ x : ⨁ _ : ℕ, ZMod 2, (∀ i : Fin m, evalTwo (p.2 i) x = 0) → charFour p.1 (s₀ x) = 0 }
  let E : ℕ → Set (ℕ → ZMod 2) := fun m ↦ Prod.fst '' P m
  have hE_closed : ∀ m : ℕ, IsClosed (E m) := fun m ↦ by
    have hP_closed : IsClosed (P m) := by
      rw [show P m = ⋂ x : ⨁ _ : ℕ, ZMod 2,
          ((⋃ i : Fin m, (fun p : (ℕ → ZMod 2) × (Fin m → (ℕ → ZMod 2)) ↦
              evalTwo (p.2 i) x) ⁻¹' ({0}ᶜ : Set (ZMod 2))) ∪
            (fun p : (ℕ → ZMod 2) × (Fin m → (ℕ → ZMod 2)) ↦ charFour p.1 (s₀ x)) ⁻¹' {0}) by
        ext p; simp only [P, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_iUnion,
          Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, Classical.not_forall.symm,
          imp_iff_not_or]]
      refine isClosed_iInter fun x ↦ IsClosed.union (isClosed_iUnion_of_finite fun i ↦ ?_) ?_
      · exact (isClosed_discrete _).preimage <| by
          simp_rw [evalTwo, toAddMonoid_eq_sum]
          exact continuous_sum' x.support _ fun n _ ↦
            (continuous_of_discreteTopology (f := fun c : ZMod 2 ↦ c * x n)).comp
              ((continuous_apply n).comp ((continuous_apply i).comp continuous_snd))
      · exact isClosed_singleton.preimage <| by
          simp_rw [charFour, toAddMonoid_eq_sum]
          refine continuous_sum' (s₀ x).support _ fun n _ ↦
            (continuous_of_discreteTopology (f := fun c : ZMod 2 ↦
              (if c = 0 then (0 : ZMod 4 →+ UnitAddCircle) else zmodFourChar) (s₀ x n))).comp
              ((continuous_apply n).comp continuous_fst)
    exact (hP_closed.isCompact.image continuous_fst).isClosed
  have hE_cover : ⋃ m : ℕ, E m = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun A ↦ Set.mem_iUnion.mpr <| by
    have h0open : IsOpen ({ u : UnitAddCircle | (4 : ℕ) • u = 0 } \ {0})ᶜ := by
      have hfin : ({ u : UnitAddCircle | (4 : ℕ) • u = 0 }).Finite := by
        refine (Set.finite_range fun k : Fin 4 ↦ ((((k : ℕ) : ℝ) / 4 : ℝ) : UnitAddCircle)).subset
          fun u hu ↦ ?_
        obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective u
        change (4 : ℕ) • (r : UnitAddCircle) = 0 at hu
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hu
        rcases hu with ⟨k, hk⟩; rw [zsmul_one] at hk
        refine ⟨⟨(k % 4).toNat, by omega⟩, ?_⟩
        have hrem : ((k % 4).toNat : ℤ) = k % 4 := Int.toNat_of_nonneg (by omega)
        have hdiv : (k : ℝ) = 4 * ((k / 4 : ℤ) : ℝ) + ((k % 4).toNat : ℝ) := by
          exact_mod_cast (show k = 4 * (k / 4) + (k % 4).toNat by omega)
        have hr : r = ((k % 4).toNat : ℝ) / 4 + ((k / 4 : ℤ) : ℝ) := by push_cast at hk; linarith
        change ((((k % 4).toNat : ℕ) : ℝ) / 4 : ℝ) = (r : UnitAddCircle)
        rw [hr, AddCircle.coe_add, show (((k / 4 : ℤ) : ℝ) : UnitAddCircle) = 0 from
          (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k / 4, by simp⟩, add_zero]
      exact (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl
    have hnhds : (fun y : Bohr (⨁ _ : ℕ, ZMod 2) ↦ charFour A (ofBohr (s y))) ⁻¹'
        ({ u : UnitAddCircle | (4 : ℕ) • u = 0 } \ {0})ᶜ ∈ 𝓝 (0 : Bohr (⨁ _ : ℕ, ZMod 2)) :=
      (h0open.preimage ((continuous_character (charFour A)).comp s.continuous)).mem_nhds
        (by simp [hs0])
    rw [isInducing_evalChar.nhds_eq_comap, nhds_pi] at hnhds
    rcases mem_comap.mp hnhds with ⟨W, hW_nhds, hW_sub⟩
    rcases Filter.mem_pi.mp hW_nhds with ⟨I, hI_fin, t, ht_nhds, ht_sub⟩
    let F : Finset ((⨁ _ : ℕ, ZMod 2) →+ UnitAddCircle) := hI_fin.toFinset
    let eF : Fin F.card ≃ F := F.equivFin.symm
    choose φ hφ using fun i : Fin F.card ↦ char_directSum_zmod_two_eq (eF i).1
    refine ⟨F.card, ⟨A, φ⟩, fun x hx ↦ ?_, rfl⟩
    have hx_mem : toBohr x ∈ (fun y : Bohr (⨁ _ : ℕ, ZMod 2) ↦ charFour A (ofBohr (s y))) ⁻¹'
        ({ u : UnitAddCircle | (4 : ℕ) • u = 0 } \ {0})ᶜ :=
      hW_sub (ht_sub fun χ hχI ↦ by
        let i : Fin F.card := eF.symm ⟨χ, hI_fin.mem_toFinset.mpr hχI⟩
        have hχ0 : χ x = 0 := by
          have h1 := hφ i x
          rw [congrArg Subtype.val (eF.apply_symm_apply ⟨χ, hI_fin.mem_toFinset.mpr hχI⟩)] at h1
          rw [h1, hx i, map_zero]
        change χ x ∈ t χ; rw [hχ0]; simpa using mem_of_mem_nhds (ht_nhds χ))
    have h4 : (4 : ℕ) • charFour A (s₀ x) = 0 := by
      rw [← map_nsmul, show (4 : ℕ) • s₀ x = 0 by
        ext n; exact (by decide : ∀ z : ZMod 4, (4 : ℕ) • z = 0) (s₀ x n), map_zero]
    by_contra hne; exact hx_mem ⟨h4, hne⟩
  obtain ⟨A₀, hA₀⟩ := (dense_iUnion_interior_of_closed hE_closed hE_cover).nonempty
  rcases Set.mem_iUnion.mp hA₀ with ⟨m, hA₀_int⟩
  obtain ⟨J, uJ, huJ, hJ_sub⟩ := isOpen_pi_iff.mp isOpen_interior A₀ hA₀_int
  let N₀ : ℕ := J.sup id + 1
  have hJN₀ : ∀ j ∈ J, j < N₀ := fun j hj ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
  let B₀ : ℕ → ZMod 2 := fun n ↦ if n ∈ J then A₀ n else 0
  have hB₀_mem : B₀ ∈ E m := interior_subset (hJ_sub fun j hj ↦ by
    have hjJ := Finset.mem_coe.mp hj; rw [show B₀ j = A₀ j by simp [B₀, hjJ]]; exact (huJ j hjJ).2)
  rcases hB₀_mem with ⟨⟨_, φ₀⟩, hφ₀_spec, rfl⟩
  have hSupp_E : ∀ u : ℕ → ZMod 2, (∀ n < N₀, u n = 0) →
      ∃ Φ : Fin (m + m) → (ℕ → ZMod 2), (u, Φ) ∈ P (m + m) := fun u hu ↦ by
    have hBu_mem : B₀ + u ∈ E m := interior_subset (hJ_sub fun j hj ↦ by
      have hjJ := Finset.mem_coe.mp hj
      rw [show (B₀ + u) j = A₀ j by simp [B₀, hjJ, hu j (hJN₀ j hjJ)]]; exact (huJ j hjJ).2)
    rcases hBu_mem with ⟨⟨_, φu⟩, hφu_spec, hBu_eq⟩
    dsimp only at hBu_eq; subst hBu_eq
    refine ⟨Fin.addCases φ₀ φu, fun x hx ↦ ?_⟩
    have h0 : charFour B₀ (s₀ x) = 0 := hφ₀_spec x fun i ↦ by
      have hi := hx (Fin.castAdd m i); simp only [Fin.addCases_left] at hi; exact hi
    have h1 : charFour (B₀ + u) (s₀ x) = 0 := hφu_spec x fun i ↦ by
      have hi := hx (Fin.natAdd m i); simp only [Fin.addCases_right] at hi; exact hi
    have hdisj : ∀ n, B₀ n * u n = 0 := fun n ↦ by
      by_cases hn : n ∈ J
      · rw [hu n (hJN₀ n hn), mul_zero]
      · simp [B₀, hn]
    rw [charFour_disjoint_add hdisj, h0, zero_add] at h1; exact h1
  let Φ : (ℕ → ZMod 2) → Fin (m + m) → (ℕ → ZMod 2) :=
    fun u ↦ if h : ∀ n < N₀, u n = 0 then (hSupp_E u h).choose else 0
  refine ⟨N₀, m + m, Φ, fun u hu x hx ↦ ?_⟩
  have hΦu : Φ u = (hSupp_E u hu).choose := by
    dsimp only [Φ]; rw [dite_eq_left_of_eq_true (eq_true hu)]
  exact (hSupp_E u hu).choose_spec x fun i ↦ by rw [← hΦu]; exact hx i

private lemma hales_jewett_contradiction {N₀ M : ℕ}
    (s₀ : (⨁ _ : ℕ, ZMod 2) → (⨁ _ : ℕ, ZMod 4))
    (hs₀_sec : ∀ x, directSumZModFourToTwo (s₀ x) = x)
    (Φ : (ℕ → ZMod 2) → Fin M → (ℕ → ZMod 2))
    (hΦ : ∀ u : ℕ → ZMod 2, (∀ n < N₀, u n = 0) →
      ∀ x : ⨁ _ : ℕ, ZMod 2, (∀ i : Fin M, evalTwo (Φ u i) x = 0) →
        charFour u (s₀ x) = 0) : False := by
  classical
  let Supp : Set (ℕ → ZMod 2) := { u | ∀ n < N₀, u n = 0 }
  let Coeff := (Fin M → ZMod 2) × (Fin M → ZMod 2) × (Fin M → ZMod 2)
  have hcoeff : ∀ u v : ℕ → ZMod 2, u ∈ Supp → v ∈ Supp →
      ∃ c : Coeff, u * v = (∑ i : Fin M, c.1 i • Φ u i) + (∑ i : Fin M, c.2.1 i • Φ v i) +
        (∑ i : Fin M, c.2.2 i • Φ (u + v) i) := fun u v hu hv ↦ by
    have huv : u + v ∈ Supp := fun n hn ↦ by
      change u n + v n = 0; rw [hu n hn, hv n hn, add_zero]
    let ψ : Fin (M + M + M) → (ℕ → ZMod 2) := Fin.addCases (Fin.addCases (Φ u) (Φ v)) (Φ (u + v))
    have hker : ∀ x : ⨁ _ : ℕ, ZMod 2, (∀ i, evalTwo (ψ i) x = 0) →
        evalTwo (u * v) x = 0 := fun x hx ↦ by
      have h1 : charFour u (s₀ x) = 0 := hΦ u hu x fun i ↦ by
        have hi := hx (Fin.castAdd M (Fin.castAdd M i)); simp only [ψ, Fin.addCases_left] at hi
        exact hi
      have h2 : charFour v (s₀ x) = 0 := hΦ v hv x fun i ↦ by
        have hi := hx (Fin.castAdd M (Fin.natAdd M i))
        simp only [ψ, Fin.addCases_left, Fin.addCases_right] at hi; exact hi
      have h3 : charFour (u + v) (s₀ x) = 0 := hΦ (u + v) huv x fun i ↦ by
        have hi := hx (Fin.natAdd (M + M) i); simp only [ψ, Fin.addCases_right] at hi; exact hi
      have hmag := charFour_add_sub_eq u v (s₀ x)
      rw [h1, h2, h3, add_zero, sub_zero, hs₀_sec x] at hmag
      exact zmodTwoChar_injective (hmag.symm.trans (map_zero zmodTwoChar).symm)
    obtain ⟨c, hc⟩ := linear_duality_zmod_two ψ (u * v) hker
    refine ⟨(fun i ↦ c (Fin.castAdd M (Fin.castAdd M i)),
      fun i ↦ c (Fin.castAdd M (Fin.natAdd M i)), fun i ↦ c (Fin.natAdd (M + M) i)), ?_⟩
    rw [hc, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [ψ, Fin.addCases_left, Fin.addCases_right]
  obtain ⟨ι, hfinι, hHJ⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (ZMod 2 × ZMod 2) Coeff
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let mkVec : (ι → ZMod 2) → (ℕ → ZMod 2) := fun f n ↦
    if h : N₀ ≤ n ∧ n - N₀ < Fintype.card ι then f (eι.symm ⟨n - N₀, h.2⟩) else 0
  have hmkVec_supp : ∀ f : ι → ZMod 2, mkVec f ∈ Supp := fun f n hn ↦ by
    simp [mkVec, show ¬ (N₀ ≤ n ∧ n - N₀ < Fintype.card ι) from fun h ↦ by omega]
  have hmkVec_at : ∀ (f : ι → ZMod 2) (i : ι), mkVec f (N₀ + (eι i).val) = f i := fun f i ↦ by
    have hcond : N₀ ≤ N₀ + (eι i).val ∧ N₀ + (eι i).val - N₀ < Fintype.card ι :=
      ⟨Nat.le_add_right _ _, by simp [(eι i).isLt]⟩
    simp only [mkVec, hcond, and_self, ↓reduceDIte]
    rw [show (⟨N₀ + (eι i).val - N₀, hcond.2⟩ : Fin (Fintype.card ι)) = eι i by ext; simp,
      eι.symm_apply_apply]
  let col : (ι → ZMod 2 × ZMod 2) → Coeff := fun p ↦
    (hcoeff (mkVec (Prod.fst ∘ p)) (mkVec (Prod.snd ∘ p)) (hmkVec_supp _) (hmkVec_supp _)).choose
  have hcol : ∀ p : ι → ZMod 2 × ZMod 2,
      mkVec (Prod.fst ∘ p) * mkVec (Prod.snd ∘ p) =
        (∑ i : Fin M, (col p).1 i • Φ (mkVec (Prod.fst ∘ p)) i) +
        (∑ i : Fin M, (col p).2.1 i • Φ (mkVec (Prod.snd ∘ p)) i) +
        (∑ i : Fin M, (col p).2.2 i • Φ (mkVec (Prod.fst ∘ p) + mkVec (Prod.snd ∘ p)) i) :=
    fun p ↦ (hcoeff (mkVec (Prod.fst ∘ p)) (mkVec (Prod.snd ∘ p))
      (hmkVec_supp _) (hmkVec_supp _)).choose_spec
  obtain ⟨l, c, hl⟩ := hHJ col
  let u := mkVec (Prod.fst ∘ l (0, 0))
  let v := mkVec (Prod.snd ∘ l (0, 0))
  let h := mkVec (fun i ↦ if l.idxFun i = none then 1 else 0)
  have hline_fst : ∀ a b : ZMod 2, mkVec (Prod.fst ∘ l (a, b)) = u + a • h := fun a b ↦ by
    funext n; change mkVec (Prod.fst ∘ l (a, b)) n = u n + a * h n
    by_cases hcond : N₀ ≤ n ∧ n - N₀ < Fintype.card ι
    · simp only [u, h, mkVec, hcond, and_self, ↓reduceDIte]
      change ((l.idxFun _).getD (a, b)).1 =
        ((l.idxFun _).getD (0, 0)).1 + a * if l.idxFun _ = none then 1 else 0
      cases l.idxFun (eι.symm ⟨n - N₀, hcond.2⟩) <;> simp
    · simp [u, h, mkVec, hcond]
  have hline_snd : ∀ a b : ZMod 2, mkVec (Prod.snd ∘ l (a, b)) = v + b • h := fun a b ↦ by
    funext n; change mkVec (Prod.snd ∘ l (a, b)) n = v n + b * h n
    by_cases hcond : N₀ ≤ n ∧ n - N₀ < Fintype.card ι
    · simp only [v, h, mkVec, hcond, and_self, ↓reduceDIte]
      change ((l.idxFun _).getD (a, b)).2 =
        ((l.idxFun _).getD (0, 0)).2 + b * if l.idxFun _ = none then 1 else 0
      cases l.idxFun (eι.symm ⟨n - N₀, hcond.2⟩) <;> simp
    · simp [v, h, mkVec, hcond]
  let g₁ := fun x ↦ ∑ i : Fin M, c.1 i • Φ x i
  let g₂ := fun x ↦ ∑ i : Fin M, c.2.1 i • Φ x i
  let g₃ := fun x ↦ ∑ i : Fin M, c.2.2 i • Φ x i
  have heq : ∀ a b : ZMod 2, (u + a • h) * (v + b • h) =
      g₁ (u + a • h) + g₂ (v + b • h) + g₃ ((u + a • h) + (v + b • h)) := fun a b ↦ by
    have h1 := hcol (l (a, b)); rw [hl (a, b), hline_fst, hline_snd] at h1; exact h1
  have htwice : ∀ z : ZMod 2, z + z = 0 := by decide
  have hsum_uv : (u + h) + (v + h) = u + v := funext fun n ↦ by
    change (u n + h n) + (v n + h n) = u n + v n
    calc (u n + h n) + (v n + h n) = (u n + v n) + (h n + h n) := by ring
      _ = u n + v n := by rw [htwice, add_zero]
  have hsum_uhv : u + h + v = u + (v + h) := funext fun n ↦ by
    change u n + h n + v n = u n + (v n + h n); ring
  obtain ⟨i₀, hi₀⟩ := l.proper
  let n₀ : ℕ := N₀ + (eι i₀).val
  have hn₀ : h n₀ = 1 := by simp [h, n₀, hmkVec_at, hi₀]
  have e0 : u n₀ * v n₀ = g₁ u n₀ + g₂ v n₀ + g₃ (u + v) n₀ := congrFun (by simpa using heq 0 0) n₀
  have e1 : (u n₀ + h n₀) * v n₀ = g₁ (u + h) n₀ + g₂ v n₀ + g₃ (u + (v + h)) n₀ :=
    congrFun (by simpa [hsum_uhv] using heq 1 0) n₀
  have e2 : u n₀ * (v n₀ + h n₀) = g₁ u n₀ + g₂ (v + h) n₀ + g₃ (u + (v + h)) n₀ :=
    congrFun (by simpa using heq 0 1) n₀
  have e3 : (u n₀ + h n₀) * (v n₀ + h n₀) = g₁ (u + h) n₀ + g₂ (v + h) n₀ + g₃ (u + v) n₀ :=
    congrFun (by simpa [hsum_uv] using heq 1 1) n₀
  have hsum : u n₀ * v n₀ + (u n₀ + h n₀) * v n₀ + u n₀ * (v n₀ + h n₀) +
      (u n₀ + h n₀) * (v n₀ + h n₀) = 0 := by
    rw [e0, e1, e2, e3]
    have hlin : (g₁ u n₀ + g₂ v n₀ + g₃ (u + v) n₀) +
        (g₁ (u + h) n₀ + g₂ v n₀ + g₃ (u + (v + h)) n₀) +
        (g₁ u n₀ + g₂ (v + h) n₀ + g₃ (u + (v + h)) n₀) +
        (g₁ (u + h) n₀ + g₂ (v + h) n₀ + g₃ (u + v) n₀) =
      (g₁ u n₀ + g₁ u n₀) + (g₁ (u + h) n₀ + g₁ (u + h) n₀) + (g₂ v n₀ + g₂ v n₀) +
        (g₂ (v + h) n₀ + g₂ (v + h) n₀) + (g₃ (u + v) n₀ + g₃ (u + v) n₀) +
        (g₃ (u + (v + h)) n₀ + g₃ (u + (v + h)) n₀) := by ring
    rw [hlin]; simp only [htwice]
  have hlhs : u n₀ * v n₀ + (u n₀ + h n₀) * v n₀ + u n₀ * (v n₀ + h n₀) +
      (u n₀ + h n₀) * (v n₀ + h n₀) = h n₀ * h n₀ := by
    have hring : u n₀ * v n₀ + (u n₀ + h n₀) * v n₀ + u n₀ * (v n₀ + h n₀) +
        (u n₀ + h n₀) * (v n₀ + h n₀) =
      ((u n₀ * v n₀ + u n₀ * v n₀) + (u n₀ * v n₀ + u n₀ * v n₀)) +
        (h n₀ * v n₀ + h n₀ * v n₀) + (u n₀ * h n₀ + u n₀ * h n₀) + h n₀ * h n₀ := by ring
    rw [hring]; simp only [htwice, zero_add]
  rw [hlhs, hn₀, mul_one] at hsum
  exact (by decide : (1 : ZMod 2) ≠ 0) hsum

/-- **Comfort–Hernández–Trigos-Arrieta non-splitting theorem**: the canonical surjection
$\bigoplus_{\mathbb{N}} \mathbb{Z}/4\mathbb{Z} \to_+ \bigoplus_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}$
admits *no* Bohr-continuous cross section. -/
theorem not_hasCrossSection_directSumZModFourToTwo :
    ¬ HasCrossSection directSumZModFourToTwo := fun hcs ↦ by
  obtain ⟨s, hs0, hs⟩ := (hasPointedCrossSection_iff_hasCrossSection _).mpr hcs
  obtain ⟨N₀, M, Φ, hΦ⟩ := baire_finite_rank_of_crossSection s hs0
  exact hales_jewett_contradiction (fun x ↦ ofBohr (s (toBohr x)))
    (fun x ↦ by simpa using congrArg ofBohr (hs (toBohr x))) Φ hΦ

/-- Negative witness for `Bohr.IsCcsGroup`: the countable direct sum
$\bigoplus_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ is *not* a $\mathrm{ccs}$-group. -/
theorem not_isCcsGroup_directSum_zmod_two : ¬ IsCcsGroup (⨁ _ : ℕ, ZMod 2) := fun hccs ↦
  not_hasCrossSection_directSumZModFourToTwo
    ((hasPointedCrossSection_iff_hasCrossSection _).mp
      (hccs.hasPointedCrossSection injective_directSumZModTwoToFour
        surjective_directSumZModFourToTwo exact_directSumZModTwoFour))

end DirectSumZModFourNonSplitting

end Bohr

end
