module

public import PaperLib.Topology.SurfaceMappingClass.AnnulusIsotopy
public import PaperLib.Topology.SurfaceMappingClass.DehnTwist

import PaperLib.Topology.SurfaceMappingClass.AnnulusStripCover
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Topology.Covering.Convex

/-!
# Annular Collar Shrinking and Core-Preserving Dehn Twist Classification on `CompactAnnulus`

Under standard Lean axioms, classification of implanted Dehn twists on `CompactAnnulus`:
- `TopologicalSpace.shrinkCollar` and `TopologicalSpace.dehnTwistClass_shrinkCollar_eq`: radially
  shrinking a collar on `CompactAnnulus` preserves its relative mapping class.
- `TopologicalSpace.mk_eq_mk_of_relIsotopic_collar`: pushing a boundary-fixing relative isotopy on
  `CompactAnnulus` forward along an `IsAnnularCollar ∅` preserves the ambient mapping class.
- `TopologicalSpace.dehnTwistClass_eq_pm_one_of_core_eq_half`: any admissible collar inside
  `annulusInterior` preserving the core circle `Set.univ ×ˢ {1/2}` has relative twist class `±1`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set TauCeti Topology
open scoped Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Collar Shrinking and Relative-Isotopy Pushforward -/

section CollarUniqueness

/-- Radial shrinking collar `CompactAnnulus → CompactAnnulus` sending `(θ, s)` to
`(θ, a + (b - a) * s)` for `0 < a < b < 1`. -/
def shrinkCollar {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    C(CompactAnnulus, CompactAnnulus) :=
  ⟨fun p ↦ (p.1, ⟨a + (b - a) * p.2.1, by nlinarith [p.2.2.1, p.2.2.2],
      by nlinarith [p.2.2.1, p.2.2.2]⟩),
    continuous_fst.prodMk (Continuous.subtype_mk
      (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_snd))) _)⟩

/-- `shrinkCollar` is an admissible annular collar in `(CompactAnnulus, annulusBoundary)`. -/
lemma isAnnularCollar_shrinkCollar {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    IsAnnularCollar annulusBoundary (shrinkCollar ha0 hab hb1) := by
  refine IsAnnularCollar.of_injective ?_ ?_ ?_
  · rintro ⟨θ₁, s₁⟩ ⟨θ₂, s₂⟩ h
    have h1 : θ₁ = θ₂ := congrArg Prod.fst h
    have h2 : a + (b - a) * s₁.1 = a + (b - a) * s₂.1 :=
      congrArg (fun p : CompactAnnulus ↦ p.2.1) h
    have hs : s₁.1 = s₂.1 := mul_left_cancel₀ (sub_pos.mpr hab).ne' (by linarith)
    exact Prod.ext h1 (Subtype.ext hs)
  · have himg : shrinkCollar ha0 hab hb1 '' annulusInterior =
        Set.univ ×ˢ {s : Set.Icc (0 : ℝ) 1 | a < s.1 ∧ s.1 < b} := by
      ext ⟨θ, s⟩
      simp only [Set.mem_image, mem_annulusInterior_iff, Set.mem_prod, Set.mem_univ,
        Set.mem_ofPred_eq, true_and]
      constructor
      · rintro ⟨⟨θ', s'⟩, ⟨h0, h1⟩, hq⟩
        have hs : s.1 = a + (b - a) * s'.1 :=
          (congrArg (fun p : CompactAnnulus ↦ p.2.1) hq).symm
        rw [hs]; exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨hsa, hsb⟩
        let u : ℝ := (s.1 - a) / (b - a)
        have hu0 : 0 < u := div_pos (by linarith) (by linarith)
        have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        refine ⟨(θ, ⟨u, hu0.le, hu1.le⟩), ⟨hu0, hu1⟩, Prod.ext rfl (Subtype.ext ?_)⟩
        change a + (b - a) * ((s.1 - a) / (b - a)) = s.1
        field_simp [(sub_pos.mpr hab).ne']; ring
    rw [himg]
    exact isOpen_univ.prod ((isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const))
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨θ, s⟩, hs, rfl⟩ hbd
    rw [mem_annulusBoundary_iff] at hbd
    rw [mem_annulusInterior_iff] at hs
    rcases hbd with h0 | h1 <;> change a + (b - a) * s.1 = _ at * <;> nlinarith [hs.1, hs.2]

/-- A boundary-fixing self-homeomorphism `g` of `CompactAnnulus` whose strip lift `F` fixes `0` and
shifts `I` to `I + k` represents `annulusTwistHom (ofAdd k)` in `RelMappingClassGroup`. -/
private lemma relMappingClass_eq_annulusTwist_of_strip_lift
    (g : fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) annulusBoundary) (k : ℤ)
    (F : TauCeti.annulusStrip ≃ₜ TauCeti.annulusStrip)
    (hFcov : ∀ z : TauCeti.annulusStrip,
      TauCeti.stripToAnnulus (F z) = g.1 (TauCeti.stripToAnnulus z))
    (hF0 : (F ⟨0, by simp [TauCeti.annulusStrip_def]⟩ : ℂ) = 0)
    (hFI : (F ⟨Complex.I, by simp [TauCeti.annulusStrip_def]⟩ : ℂ) = Complex.I + (k : ℂ)) :
    Homeomorph.RelMappingClassGroup.mk g = annulusTwistHom (Multiplicative.ofAdd k) := by
  rw [annulusTwistHom_ofAdd, Homeomorph.RelMappingClassGroup.mk_eq_mk_iff]
  have hmem : annulusTwist (-k) * g ∈
      Homeomorph.relIsotopyIdentitySubgroup CompactAnnulus annulusBoundary := by
    refine mem_relIsotopyIdentitySubgroup_annulus_of_zero_twist (annulusTwist (-k) * g) ?_
    intro G hGcov hG0
    let G₀ : TauCeti.annulusStrip ≃ₜ TauCeti.annulusStrip :=
      { toFun := fun z ↦ ⟨(F z : ℂ) + ((-k : ℤ) : ℂ) * ((F z : ℂ).im : ℂ), by
          have hz := (F z).2
          simp only [TauCeti.annulusStrip_def, mem_ofPred_eq, Complex.add_im, Complex.mul_im,
            Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_mul, add_zero] at hz ⊢; exact hz⟩
        invFun := fun z ↦ F.symm ⟨z.1 - ((-k : ℤ) : ℂ) * (z.1.im : ℂ), by
          have hz := z.2
          simp only [TauCeti.annulusStrip_def, mem_ofPred_eq, Complex.sub_im, Complex.mul_im,
            Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_mul, add_zero, sub_zero] at hz ⊢; exact hz⟩
        left_inv := fun z ↦
          (congrArg F.symm (Subtype.ext (by simp))).trans (F.symm_apply_apply z)
        right_inv := fun z ↦ Subtype.ext (by
          dsimp only
          rw [F.apply_symm_apply]; simp)
        continuous_toFun := continuous_induced_rng.mpr
          ((continuous_subtype_val.comp F.continuous).add
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (Complex.continuous_im.comp (continuous_subtype_val.comp F.continuous)))))
        continuous_invFun := F.symm.continuous.comp (continuous_induced_rng.mpr
          (continuous_subtype_val.sub
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (Complex.continuous_im.comp continuous_subtype_val))))) }
    have hG₀cov : ∀ z, TauCeti.stripToAnnulus (G₀ z) =
        (annulusTwist (-k) * g).1 (TauCeti.stripToAnnulus z) := by
      intro z
      have hmul_val : (annulusTwist (-k) * g).1 (TauCeti.stripToAnnulus z) =
          annulusTwistHomeo (-k) (g.1 (TauCeti.stripToAnnulus z)) := rfl
      rw [hmul_val, ← hFcov z, TauCeti.stripToAnnulus_apply, TauCeti.stripToAnnulus_apply,
        annulusTwistHomeo_apply]
      refine Prod.ext ?_ (Subtype.ext (by simp [G₀]))
      change (((F z : ℂ) + ((-k : ℤ) : ℂ) * ((F z : ℂ).im : ℂ)).re : AddCircle (1 : ℝ)) =
        ((F z : ℂ).re : AddCircle (1 : ℝ)) + (((-k : ℤ) : ℝ) * (F z : ℂ).im : ℝ)
      simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, QuotientAddGroup.mk_add]
    have hG₀0 : G₀ ⟨0, by simp [TauCeti.annulusStrip_def]⟩ =
        ⟨0, by simp [TauCeti.annulusStrip_def]⟩ :=
      Subtype.ext (by
        change (F ⟨0, _⟩ : ℂ) + ((-k : ℤ) : ℂ) * ((F ⟨0, _⟩ : ℂ).im : ℂ) = 0
        simp [hF0])
    have hG_eq : G = G₀ := Homeomorph.ext fun z ↦ congrFun
      (TauCeti.isCoveringMap_stripToAnnulus.eq_of_comp_eq G.continuous G₀.continuous
        (funext fun w ↦ by rw [Function.comp_apply, Function.comp_apply, hGcov, hG₀cov])
        ⟨0, by simp [TauCeti.annulusStrip_def]⟩ (by rw [hG₀0]; exact Subtype.ext hG0)) z
    rw [hG_eq]
    change (F ⟨Complex.I, _⟩ : ℂ) + ((-k : ℤ) : ℂ) * ((F ⟨Complex.I, _⟩ : ℂ).im : ℂ) = Complex.I
    rw [hFI]; simp only [Complex.add_im, Complex.I_im, Complex.intCast_im, add_zero,
      Complex.ofReal_one, mul_one, Int.cast_neg]; ring
  have hrel := Homeomorph.mem_relIsotopyIdentitySubgroup_iff.mp hmem
  have hmul : g = annulusTwist k * (annulusTwist (-k) * g) := by
    rw [← mul_assoc, ← annulusTwist_add, add_neg_cancel, annulusTwist_zero, one_mul]
  rw [hmul]
  have h1 := Homeomorph.IsRelIsotopic.refl_of_mem (annulusTwist k).2
  have hprod := h1.mul hrel
  rw [mul_one] at hprod
  exact hprod.symm

/-- Radially shrinking a collar on `CompactAnnulus` preserves the relative mapping class of its
unit Dehn twist (in `RelMappingClassGroup CompactAnnulus annulusBoundary`). -/
lemma dehnTwistClass_shrinkCollar_eq {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    (isAnnularCollar_shrinkCollar ha0 hab hb1).dehnTwistClass 1 =
      annulusTwistHom (Multiplicative.ofAdd 1) := by
  let hsh := isAnnularCollar_shrinkCollar ha0 hab hb1
  let f : CompactAnnulus ≃ₜ CompactAnnulus := hsh.twistHomeomorph 1
  let φ : ℝ → ℝ := fun y ↦ max 0 (min 1 ((y - a) / (b - a)))
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.min
      ((continuous_id.sub continuous_const).div_const (b - a)))
  let F : TauCeti.annulusStrip ≃ₜ TauCeti.annulusStrip :=
    { toFun := fun z ↦ ⟨z.1 + (φ z.1.im : ℂ), by
        have hz := z.2
        simp only [TauCeti.annulusStrip_def, mem_ofPred_eq, Complex.add_im, Complex.ofReal_im,
          add_zero] at hz ⊢; exact hz⟩
      invFun := fun z ↦ ⟨z.1 - (φ z.1.im : ℂ), by
        have hz := z.2
        simp only [TauCeti.annulusStrip_def, mem_ofPred_eq, Complex.sub_im, Complex.ofReal_im,
          sub_zero] at hz ⊢; exact hz⟩
      left_inv := fun z ↦ Subtype.ext (by simp)
      right_inv := fun z ↦ Subtype.ext (by simp)
      continuous_toFun := continuous_induced_rng.mpr
        (continuous_subtype_val.add (Complex.continuous_ofReal.comp
          (hφ_cont.comp (Complex.continuous_im.comp continuous_subtype_val))))
      continuous_invFun := continuous_induced_rng.mpr
        (continuous_subtype_val.sub (Complex.continuous_ofReal.comp
          (hφ_cont.comp (Complex.continuous_im.comp continuous_subtype_val)))) }
  have hFcov : ∀ z : TauCeti.annulusStrip,
      TauCeti.stripToAnnulus (F z) = (hsh.relTwist 1).1 (TauCeti.stripToAnnulus z) := by
    intro z
    rw [IsAnnularCollar.coe_relTwist]
    by_cases h1 : z.1.im < a
    · have hφ0 : φ z.1.im = 0 := by
        dsimp only [φ]
        have hlt : (z.1.im - a) / (b - a) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        rw [min_eq_right (hlt.trans zero_le_one), max_eq_left hlt]
      have hnot : TauCeti.stripToAnnulus z ∉ shrinkCollar ha0 hab hb1 '' annulusInterior := by
        rintro ⟨p, hp, hpeq⟩
        have him : a + (b - a) * p.2.1 = z.1.im := by
          simpa [shrinkCollar, TauCeti.stripToAnnulus_apply] using
            congrArg (fun q : CompactAnnulus ↦ q.2.1) hpeq
        rw [mem_annulusInterior_iff] at hp; nlinarith [hp.1]
      rw [hsh.twistHomeomorph_apply_of_notMem_interior 1 hnot]
      congr 1; exact Subtype.ext (by change z.1 + (φ z.1.im : ℂ) = z.1; rw [hφ0]; simp)
    · by_cases h2 : b < z.1.im
      · have hφ1 : φ z.1.im = 1 := by
          dsimp only [φ]
          have hgt : 1 ≤ (z.1.im - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
          rw [min_eq_left hgt, max_eq_right zero_le_one]
        have hnot : TauCeti.stripToAnnulus z ∉ shrinkCollar ha0 hab hb1 '' annulusInterior := by
          rintro ⟨p, hp, hpeq⟩
          have him : a + (b - a) * p.2.1 = z.1.im := by
            simpa [shrinkCollar, TauCeti.stripToAnnulus_apply] using
              congrArg (fun q : CompactAnnulus ↦ q.2.1) hpeq
          rw [mem_annulusInterior_iff] at hp; nlinarith [hp.2]
        rw [hsh.twistHomeomorph_apply_of_notMem_interior 1 hnot]
        rw [TauCeti.stripToAnnulus_eq_iff]
        exact ⟨1, by change z.1 + (φ z.1.im : ℂ) = z.1 + (1 : ℤ); rw [hφ1]; simp⟩
      · push Not at h1 h2
        let u : ℝ := (z.1.im - a) / (b - a)
        have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
        have hu1 : u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hφu : φ z.1.im = u := by
          dsimp only [φ, u]; rw [min_eq_right hu1, max_eq_right hu0]
        let p : CompactAnnulus := ((z.1.re : AddCircle (1 : ℝ)), ⟨u, hu0, hu1⟩)
        have hp : shrinkCollar ha0 hab hb1 p = TauCeti.stripToAnnulus z := by
          rw [TauCeti.stripToAnnulus_apply]
          refine Prod.ext rfl (Subtype.ext ?_)
          change a + (b - a) * ((z.1.im - a) / (b - a)) = z.1.im
          field_simp [(sub_pos.mpr hab).ne']; ring
        rw [← hp, hsh.twistHomeomorph_apply_collar 1 p, annulusTwistHomeo_apply,
          TauCeti.stripToAnnulus_apply]
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change ((z.1.re + φ z.1.im : ℝ) : AddCircle (1 : ℝ)) =
            (z.1.re : AddCircle (1 : ℝ)) + (((1 : ℤ) : ℝ) * u : ℝ)
          rw [hφu, Int.cast_one, one_mul, QuotientAddGroup.mk_add]
        · change (z.1 + (φ z.1.im : ℂ)).im = a + (b - a) * u
          simp only [Complex.add_im, Complex.ofReal_im, add_zero]
          dsimp only [u]; field_simp [(sub_pos.mpr hab).ne']; ring
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    have hle : (0 - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  have hφ1 : φ 1 = 1 := by
    dsimp only [φ]
    have hge : 1 ≤ (1 - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
    rw [min_eq_left hge, max_eq_right zero_le_one]
  rw [IsAnnularCollar.dehnTwistClass_def]
  exact relMappingClass_eq_annulusTwist_of_strip_lift (hsh.relTwist 1) 1 F hFcov
    (by change (0 : ℂ) + (φ 0 : ℂ) = 0; rw [hφ0]; simp)
    (by change Complex.I + (φ 1 : ℂ) = Complex.I + ((1 : ℤ) : ℂ); rw [hφ1]; simp)

lemma continuous_extendFixingCollar_fun {X : Type*} [TopologicalSpace X]
    {ι : C(CompactAnnulus, X)} (hι : IsAnnularCollar (∅ : Set X) ι)
    (h : CompactAnnulus ≃ₜ CompactAnnulus) (hbd : ∀ p ∈ annulusBoundary, h p = p) :
    Continuous (Function.extend ι (fun p ↦ ι (h p)) id) := by
  have hF_not : ∀ x ∉ ι '' annulusInterior,
      Function.extend ι (fun p ↦ ι (h p)) id x = x := fun x hx ↦ by
    by_cases hxr : x ∈ Set.range ι
    · obtain ⟨p, rfl⟩ := hxr
      have hp : p ∈ annulusBoundary := by
        rw [annulusBoundary_eq_compl_annulusInterior]; exact fun h' ↦ hx ⟨p, h', rfl⟩
      rw [hι.injective.extend_apply, hbd p hp]
    · exact Function.extend_apply' _ _ _ hxr
  have hcov : Set.range ι ∪ (ι '' annulusInterior)ᶜ = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_compl_iff, Set.mem_image,
      Set.mem_univ, iff_true]
    by_cases hx : ∃ p ∈ annulusInterior, ι p = x
    · obtain ⟨p, _, hp⟩ := hx; exact Or.inl ⟨p, hp⟩
    · exact Or.inr hx
  have hcr : ContinuousOn (Function.extend ι (fun p ↦ ι (h p)) id) (Set.range ι) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e := hι.isEmbedding.toHomeomorph
    have hcomp : (Set.range ι).domRestrict (Function.extend ι (fun p ↦ ι (h p)) id) =
        fun y ↦ ι (h (e.symm y)) := by
      ext ⟨_, p, rfl⟩
      change Function.extend ι (fun p ↦ ι (h p)) id (ι p) = ι (h (e.symm ⟨ι p, ⟨p, rfl⟩⟩))
      rw [hι.injective.extend_apply, IsEmbedding.toHomeomorph_symm_apply]
    rw [hcomp]; exact ι.continuous.comp (h.continuous.comp e.symm.continuous)
  exact continuousOn_univ.mp (hcov ▸ hcr.union_of_isClosed
    (continuousOn_id.congr fun x hx ↦ hF_not x hx) hι.isClosed_range
    hι.isOpen_image_annulusInterior.isClosed_compl)

/-- Extend a boundary-fixing self-homeomorphism `g` of `CompactAnnulus` by the identity outside an
admissible annular collar `ι : C(CompactAnnulus, X)`. -/
def extendFixingCollar {X : Type*} [TopologicalSpace X]
    {ι : C(CompactAnnulus, X)} (hι : IsAnnularCollar (∅ : Set X) ι)
    (g : fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) annulusBoundary) : X ≃ₜ X where
  toFun := Function.extend ι (fun p ↦ ι (g.1 p)) id
  invFun := Function.extend ι (fun p ↦ ι (g.1.symm p)) id
  left_inv x := by
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨p, rfl⟩ := hx; simp [hι.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hx]
  right_inv x := by
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨p, rfl⟩ := hx; simp [hι.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ hx]
  continuous_toFun := continuous_extendFixingCollar_fun hι g.1 fun p hp ↦
    (mem_fixingSubgroup_iff _).mp g.2 p hp
  continuous_invFun := continuous_extendFixingCollar_fun hι g.1.symm fun p hp ↦ by
    apply g.1.injective; rw [g.1.apply_symm_apply]
    exact ((mem_fixingSubgroup_iff _).mp g.2 p hp).symm

/-- Pushing a boundary-fixing relative isotopy on `CompactAnnulus` forward along any
`IsAnnularCollar ∅ ι` into a Hausdorff space preserves the mapping class in
`MappingClassGroup X`. -/
lemma mk_eq_mk_of_relIsotopic_collar {X : Type*} [TopologicalSpace X] [T2Space X]
    {ι : C(CompactAnnulus, X)} (hι : IsAnnularCollar (∅ : Set X) ι)
    {g₁ g₂ : fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) annulusBoundary}
    (hrel : Homeomorph.RelMappingClassGroup.mk g₁ = Homeomorph.RelMappingClassGroup.mk g₂) :
    Homeomorph.MappingClassGroup.mk (extendFixingCollar hι g₁) =
      Homeomorph.MappingClassGroup.mk (extendFixingCollar hι g₂) := by
  rw [Homeomorph.RelMappingClassGroup.mk_eq_mk_iff] at hrel
  have hmul : g₁ * g₂⁻¹ ∈ Homeomorph.relIsotopyIdentitySubgroup CompactAnnulus annulusBoundary := by
    rw [Homeomorph.mem_relIsotopyIdentitySubgroup_iff]
    have hinv := hrel.mul (Homeomorph.IsRelIsotopic.refl_of_mem g₂⁻¹.2)
    simpa [mul_inv_cancel] using hinv.symm
  rw [Homeomorph.mem_relIsotopyIdentitySubgroup_iff,
    Homeomorph.isRelIsotopic_one_left_iff_exists_ambientIsotopy] at hmul
  obtain ⟨Φ, hΦ_fin, hΦ_bd⟩ := hmul
  have hopen_compl : IsOpen (ι '' annulusBoundaryᶜ) := by
    rw [← annulusInterior_eq_compl_annulusBoundary]
    exact hι.isOpen_image_annulusInterior
  obtain ⟨Ψ, hΨ_in, hΨ_out⟩ := TauCeti.exists_extendAmbientIsotopy_of_open_interior
    ι ι.continuous hι.injective hopen_compl Φ hΦ_bd
  have hΨ_fin : Ψ.finalHomeomorph = extendFixingCollar hι g₁ * (extendFixingCollar hι g₂)⁻¹ := by
    ext x
    by_cases hxr : x ∈ Set.range ι
    · obtain ⟨p, rfl⟩ := hxr
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
        Homeomorph.mul_apply, Homeomorph.inv_apply]
      rw [hΨ_in 1 p, ← AmbientIsotopy.final_apply, ← AmbientIsotopy.finalHomeomorph_apply, hΦ_fin]
      change ι (g₁.1 (g₂.1.symm p)) =
        Function.extend ι (fun q ↦ ι (g₁.1 q)) id
          (Function.extend ι (fun q ↦ ι (g₂.1.symm q)) id (ι p))
      rw [hι.injective.extend_apply, hι.injective.extend_apply]
    · rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
        Homeomorph.mul_apply, Homeomorph.inv_apply]
      rw [hΨ_out 1 hxr]
      change x = Function.extend ι (fun q ↦ ι (g₁.1 q)) id
        (Function.extend ι (fun q ↦ ι (g₂.1.symm q)) id x)
      rw [Function.extend_apply' _ _ _ hxr]
      dsimp only [id_eq]
      rw [Function.extend_apply' _ _ _ hxr]; rfl
  have hmem : extendFixingCollar hι g₁ * (extendFixingCollar hι g₂)⁻¹ ∈
      Homeomorph.isotopyIdentitySubgroup X :=
    Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Ψ, hΨ_fin⟩
  exact eq_of_mul_inv_eq_one (by
    rw [← map_inv, ← map_mul, Homeomorph.MappingClassGroup.mk_eq_one_iff]
    exact Homeomorph.mem_isotopyIdentitySubgroup_iff.mp hmem)

/-- **Core-preserving collar twist classification on `CompactAnnulus`**: if
`j : C(CompactAnnulus, CompactAnnulus)` is an admissible collar in `(CompactAnnulus,
annulusBoundary)` with `Set.range j ⊆ annulusInterior` whose core circle equals
`Set.univ ×ˢ {1/2}`, then its unit implanted Dehn twist has relative mapping class `±1`. -/
lemma dehnTwistClass_eq_pm_one_of_core_eq_half
    {j : C(CompactAnnulus, CompactAnnulus)}
    (hj : IsAnnularCollar annulusBoundary j)
    (hrng : Set.range j ⊆ annulusInterior)
    (hcore : j '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) =
      Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) :
    hj.dehnTwistClass 1 = annulusTwistHom (Multiplicative.ofAdd 1) ∨
      hj.dehnTwistClass 1 = annulusTwistHom (Multiplicative.ofAdd (-1)) := by
  let f : CompactAnnulus ≃ₜ CompactAnnulus := hj.twistHomeomorph 1
  have hfbd : ∀ p ∈ annulusBoundary, f p = p := fun p hp ↦ by
    have h := (mem_fixingSubgroup_iff _).mp (hj.relTwist 1).2 p hp
    simpa [f, IsAnnularCollar.coe_relTwist] using h
  obtain ⟨F, k, hFcov, hFshift, hF_bot, hF_top⟩ := TauCeti.exists_strip_lift_homeo f hfbd
  have hclass_k : hj.dehnTwistClass 1 = annulusTwistHom (Multiplicative.ofAdd k) := by
    rw [IsAnnularCollar.dehnTwistClass_def]
    exact relMappingClass_eq_annulusTwist_of_strip_lift (hj.relTwist 1) k F
      (fun z ↦ by simpa [f, IsAnnularCollar.coe_relTwist] using hFcov z)
      (congrArg Subtype.val (hF_bot ⟨0, by simp [TauCeti.annulusStrip_def]⟩ rfl))
      (by
        have := congrArg Subtype.val (hF_top ⟨Complex.I, by simp [TauCeti.annulusStrip_def]⟩ rfl)
        simpa [TauCeti.stripShift_coe] using this)
  suffices hk_pm : k = 1 ∨ k = -1 by
    rcases hk_pm with rfl | rfl
    · exact Or.inl hclass_k
    · exact Or.inr hclass_k
  -- Step 1: Identify the two sides of `j` relative to `s = 1/2`.
  let halfPt : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hj_half_lt : (∀ p : CompactAnnulus, p.2.1 < 1 / 2 → (j p).2.1 < 1 / 2) ∧
      (∀ p : CompactAnnulus, 1 / 2 < p.2.1 → 1 / 2 < (j p).2.1) ∨
      (∀ p : CompactAnnulus, p.2.1 < 1 / 2 → 1 / 2 < (j p).2.1) ∧
      (∀ p : CompactAnnulus, 1 / 2 < p.2.1 → (j p).2.1 < 1 / 2) := by
    let B_lo : Set CompactAnnulus := Set.univ ×ˢ {s : Set.Icc (0 : ℝ) 1 | s.1 < 1 / 2}
    let B_hi : Set CompactAnnulus := Set.univ ×ˢ {s : Set.Icc (0 : ℝ) 1 | 1 / 2 < s.1}
    have hB_lo_conn : IsConnected B_lo := by
      let i : Set.Ico (0 : ℝ) (1 / 2) → Set.Icc (0 : ℝ) 1 :=
        fun s ↦ ⟨s.1, s.2.1, by linarith [s.2.2]⟩
      have hi_rng : Set.range i = {s : Set.Icc (0 : ℝ) 1 | s.1 < 1 / 2} := by
        ext s; constructor
        · rintro ⟨t, rfl⟩; exact t.2.2
        · intro hs; exact ⟨⟨s.1, s.2.1, hs⟩, rfl⟩
      have : ConnectedSpace (Set.Ico (0 : ℝ) (1 / 2)) :=
        Subtype.connectedSpace (isConnected_Ico (by norm_num))
      exact isConnected_univ.prod
        (hi_rng ▸ isConnected_range (Continuous.subtype_mk continuous_subtype_val _))
    have hB_hi_conn : IsConnected B_hi := by
      let i : Set.Ioc (1 / 2 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
        fun s ↦ ⟨s.1, by linarith [s.2.1], s.2.2⟩
      have hi_rng : Set.range i = {s : Set.Icc (0 : ℝ) 1 | 1 / 2 < s.1} := by
        ext s; constructor
        · rintro ⟨t, rfl⟩; exact t.2.1
        · intro hs; exact ⟨⟨s.1, hs, s.2.2⟩, rfl⟩
      have : ConnectedSpace (Set.Ioc (1 / 2 : ℝ) 1) :=
        Subtype.connectedSpace (isConnected_Ioc (by norm_num))
      exact isConnected_univ.prod
        (hi_rng ▸ isConnected_range (Continuous.subtype_mk continuous_subtype_val _))
    have hj_ne_half : ∀ p : CompactAnnulus, p.2.1 ≠ 1 / 2 → (j p).2.1 ≠ 1 / 2 := by
      intro p hp heq
      have hmem : j p ∈ Set.univ ×ˢ {halfPt} := ⟨trivial, Subtype.ext heq⟩
      rw [← hcore] at hmem
      obtain ⟨q, hq, hqj⟩ := hmem
      have hpq := hj.injective hqj.symm
      exact hp (by rw [hpq]; exact congrArg Subtype.val hq.2)
    have hside_conn : ∀ S : Set CompactAnnulus, IsConnected S →
        (∀ p ∈ S, p.2.1 ≠ 1 / 2) →
        (∀ p ∈ S, (j p).2.1 < 1 / 2) ∨ (∀ p ∈ S, 1 / 2 < (j p).2.1) := by
      intro S hSc hSne
      have himg := hSc.image (fun p : CompactAnnulus ↦ (j p).2.1)
        (continuous_subtype_val.comp (continuous_snd.comp j.continuous)).continuousOn
      obtain ⟨p₀, hp₀⟩ := hSc.nonempty
      rcases lt_or_gt_of_ne (hj_ne_half p₀ (hSne p₀ hp₀)) with hlt | hgt
      · left; intro p hp
        rcases lt_or_gt_of_ne (hj_ne_half p (hSne p hp)) with h | h
        · exact h
        · exfalso
          have hmem : (1 / 2 : ℝ) ∈ (fun q : CompactAnnulus ↦ (j q).2.1) '' S :=
            himg.Icc_subset ⟨p₀, hp₀, rfl⟩ ⟨p, hp, rfl⟩ ⟨hlt.le, h.le⟩
          obtain ⟨q, hq, hqeq⟩ := hmem
          exact hj_ne_half q (hSne q hq) hqeq
      · right; intro p hp
        rcases lt_or_gt_of_ne (hj_ne_half p (hSne p hp)) with h | h
        · exfalso
          have hmem : (1 / 2 : ℝ) ∈ (fun q : CompactAnnulus ↦ (j q).2.1) '' S :=
            himg.Icc_subset ⟨p, hp, rfl⟩ ⟨p₀, hp₀, rfl⟩ ⟨h.le, hgt.le⟩
          obtain ⟨q, hq, hqeq⟩ := hmem
          exact hj_ne_half q (hSne q hq) hqeq
        · exact h
    have hlo := hside_conn B_lo hB_lo_conn (fun p hp ↦ ne_of_lt hp.2)
    have hhi := hside_conn B_hi hB_hi_conn (fun p hp ↦ ne_of_gt hp.2)
    have hmid_mem : j (0, halfPt) ∈ j '' annulusInterior :=
      ⟨(0, halfPt), by simp [halfPt]; norm_num, rfl⟩
    have hmid_val : (j (0, halfPt)).2.1 = 1 / 2 := by
      have hm : j (0, halfPt) ∈ Set.univ ×ˢ {halfPt} := hcore ▸ ⟨(0, halfPt), ⟨trivial, rfl⟩, rfl⟩
      exact congrArg Subtype.val hm.2
    have hnhd := (hj.isOpen_image_annulusInterior.mem_nhds hmid_mem)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhd
    obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := hnhd
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU₂
    let s_neg : Set.Icc (0 : ℝ) 1 := ⟨1 / 2 - min (r / 2) (1 / 4), by
      have := min_le_right (r / 2) (1 / 4); linarith, by
      have : 0 < min (r / 2) (1 / 4) := lt_min (half_pos hr) (by norm_num); linarith⟩
    let s_pos : Set.Icc (0 : ℝ) 1 := ⟨1 / 2 + min (r / 2) (1 / 4), by
      have : 0 < min (r / 2) (1 / 4) := lt_min (half_pos hr) (by norm_num); linarith, by
      have := min_le_right (r / 2) (1 / 4); linarith⟩
    have hneg_in : ((j (0, halfPt)).1, s_neg) ∈ j '' annulusInterior := by
      refine hUsub ⟨mem_of_mem_nhds hU₁, hball ?_⟩
      change dist s_neg.1 (j (0, halfPt)).2.1 < r
      rw [hmid_val, Real.dist_eq]
      have hpos_m : 0 < min (r / 2) (1 / 4) := lt_min (half_pos hr) (by norm_num)
      have hle_m : min (r / 2) (1 / 4) ≤ r / 2 := min_le_left _ _
      change |1 / 2 - min (r / 2) (1 / 4) - 1 / 2| < r
      rw [show (1 / 2 : ℝ) - min (r / 2) (1 / 4) - 1 / 2 = -min (r / 2) (1 / 4) by ring,
        abs_neg, abs_of_pos hpos_m]
      linarith
    have hpos_in : ((j (0, halfPt)).1, s_pos) ∈ j '' annulusInterior := by
      refine hUsub ⟨mem_of_mem_nhds hU₁, hball ?_⟩
      change dist s_pos.1 (j (0, halfPt)).2.1 < r
      rw [hmid_val, Real.dist_eq]
      have hpos_m : 0 < min (r / 2) (1 / 4) := lt_min (half_pos hr) (by norm_num)
      have hle_m : min (r / 2) (1 / 4) ≤ r / 2 := min_le_left _ _
      change |1 / 2 + min (r / 2) (1 / 4) - 1 / 2| < r
      rw [show (1 / 2 : ℝ) + min (r / 2) (1 / 4) - 1 / 2 = min (r / 2) (1 / 4) by ring,
        abs_of_pos hpos_m]
      linarith
    rcases hlo with hlo_lt | hlo_gt <;> rcases hhi with hhi_lt | hhi_gt
    · exfalso
      obtain ⟨p, -, hp⟩ := hpos_in
      have hp_val : (j p).2.1 = s_pos.1 := congrArg (fun q : CompactAnnulus ↦ q.2.1) hp
      have hsp : (1 / 2 : ℝ) < s_pos.1 := by
        have : 0 < min (r / 2) (1 / 4) := lt_min (half_pos hr) (by norm_num)
        dsimp [s_pos]; linarith
      rcases lt_trichotomy p.2.1 (1 / 2) with h | h | h
      · linarith [hlo_lt p ⟨trivial, h⟩]
      · exact hsp.ne' (hp_val ▸ by
          have hm : j p ∈ Set.univ ×ˢ {halfPt} := hcore ▸ ⟨p, ⟨trivial, Subtype.ext h⟩, rfl⟩
          exact congrArg Subtype.val hm.2)
      · linarith [hhi_lt p ⟨trivial, h⟩]
    · exact Or.inl ⟨fun p hp ↦ hlo_lt p ⟨trivial, hp⟩, fun p hp ↦ hhi_gt p ⟨trivial, hp⟩⟩
    · exact Or.inr ⟨fun p hp ↦ hlo_gt p ⟨trivial, hp⟩, fun p hp ↦ hhi_lt p ⟨trivial, hp⟩⟩
    · exfalso
      obtain ⟨p, -, hp⟩ := hneg_in
      have hp_val : (j p).2.1 = s_neg.1 := congrArg (fun q : CompactAnnulus ↦ q.2.1) hp
      have hsn : s_neg.1 < 1 / 2 := by
        have : 0 < min (r / 2) (1 / 4) := lt_min (half_pos hr) (by norm_num)
        dsimp [s_neg]; linarith
      rcases lt_trichotomy p.2.1 (1 / 2) with h | h | h
      · linarith [hlo_gt p ⟨trivial, h⟩]
      · exact hsn.ne (hp_val ▸ by
          have hm : j p ∈ Set.univ ×ˢ {halfPt} := hcore ▸ ⟨p, ⟨trivial, Subtype.ext h⟩, rfl⟩
          exact congrArg Subtype.val hm.2)
      · linarith [hhi_gt p ⟨trivial, h⟩]
  -- Step 2: Lift `j ∘ stripToAnnulus` to `J : C(annulusStrip, annulusStrip)` and compute its
  -- horizontal shift `ε_θ ∈ {1, -1}` on the core circle.
  let z_half : TauCeti.annulusStrip := ⟨(1 / 2 : ℝ) * Complex.I, by
    simp only [TauCeti.annulusStrip_def, mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    norm_num⟩
  have hj_half_surj : ∃ w₀ : TauCeti.annulusStrip,
      TauCeti.stripToAnnulus w₀ = j (TauCeti.stripToAnnulus z_half) := by
    set p₀ := j (TauCeti.stripToAnnulus z_half)
    obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective p₀.1
    refine ⟨⟨(x₀ : ℂ) + (p₀.2.1 : ℂ) * Complex.I, by
      simp only [TauCeti.annulusStrip_def, mem_ofPred_eq, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero,
        add_zero, zero_add]; exact p₀.2.2⟩, ?_⟩
    rw [TauCeti.stripToAnnulus_apply]
    refine Prod.ext ?_ (Subtype.ext (by simp))
    simp [hx₀]
  obtain ⟨w₀, hw₀⟩ := hj_half_surj
  obtain ⟨J, ⟨hJ₀, hJcov⟩, -⟩ :=
    TauCeti.isCoveringMap_stripToAnnulus.existsUnique_continuousMap_lifts_of_convex
      TauCeti.convex_annulusStrip (j.comp TauCeti.stripToAnnulus) z_half w₀ hw₀
  have hJcov' : ∀ z : TauCeti.annulusStrip,
      TauCeti.stripToAnnulus (J z) = j (TauCeti.stripToAnnulus z) := congrFun hJcov
  -- Horizontal periodicity: `J (stripShift 1 z) = stripShift ε_θ (J z)` for some `ε_θ : ℤ`.
  obtain ⟨ε_θ, hε_θ0⟩ := TauCeti.stripToAnnulus_eq_iff.mp (by
    rw [hJcov', hJcov', TauCeti.stripToAnnulus_stripShift] :
    TauCeti.stripToAnnulus (J (TauCeti.stripShift 1 z_half)) = TauCeti.stripToAnnulus (J z_half))
  have hstripShift_cont : ∀ n : ℤ, Continuous (TauCeti.stripShift n) := fun n ↦
    continuous_induced_rng.mpr (by
      have h : (Subtype.val ∘ TauCeti.stripShift n : TauCeti.annulusStrip → ℂ) =
          fun (z : TauCeti.annulusStrip) ↦ (z : ℂ) + (n : ℂ) :=
        funext fun z ↦ TauCeti.stripShift_coe n z
      rw [h]; exact continuous_subtype_val.add continuous_const)
  have hJ_shift1 : ∀ z : TauCeti.annulusStrip,
      J (TauCeti.stripShift 1 z) = TauCeti.stripShift ε_θ (J z) :=
    congrFun (TauCeti.isCoveringMap_stripToAnnulus.eq_of_comp_eq
      (J.continuous.comp (hstripShift_cont 1)) ((hstripShift_cont ε_θ).comp J.continuous)
      (funext fun w ↦ by
        change TauCeti.stripToAnnulus (J (TauCeti.stripShift 1 w)) =
          TauCeti.stripToAnnulus (TauCeti.stripShift ε_θ (J w))
        rw [hJcov', TauCeti.stripToAnnulus_stripShift, TauCeti.stripToAnnulus_stripShift, hJcov'])
      z_half (Subtype.ext (by rw [TauCeti.stripShift_coe]; exact hε_θ0)))
  have hJ_shift : ∀ (n : ℤ) (z : TauCeti.annulusStrip),
      J (TauCeti.stripShift n z) = TauCeti.stripShift (n * ε_θ) (J z) := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      intro z
      have h0 : TauCeti.stripShift 0 z = z := Subtype.ext (by simp [TauCeti.stripShift_coe])
      rw [h0]; apply Subtype.ext; simp [TauCeti.stripShift_coe]
    | succ m ih =>
      intro z
      have h1 : TauCeti.stripShift (↑m + 1) z = TauCeti.stripShift 1 (TauCeti.stripShift m z) :=
        Subtype.ext (by simp only [TauCeti.stripShift_coe]; push_cast; ring)
      rw [h1, hJ_shift1, ih]
      apply Subtype.ext; simp only [TauCeti.stripShift_coe]; push_cast; ring
    | pred m ih =>
      intro z
      have h1 : TauCeti.stripShift 1 (TauCeti.stripShift (-↑m - 1) z) =
          TauCeti.stripShift (-↑m) z :=
        Subtype.ext (by simp only [TauCeti.stripShift_coe]; push_cast; ring)
      have h2 := congrArg J h1
      rw [hJ_shift1, ih] at h2
      have h3 := congrArg Subtype.val h2
      simp only [TauCeti.stripShift_coe] at h3
      apply Subtype.ext; simp only [TauCeti.stripShift_coe]; push_cast at h3 ⊢
      linear_combination h3
  -- Prove `ε_θ = 1 ∨ ε_θ = -1` using surjectivity of `j` on the core circle `univ × {1/2}`.
  have hε_pm : ε_θ = 1 ∨ ε_θ = -1 := by
    let stripCore : ℝ → TauCeti.annulusStrip := fun x ↦
      ⟨(x : ℂ) + (1 / 2 : ℝ) * Complex.I, by
        simp only [TauCeti.annulusStrip_def, mem_ofPred_eq, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero,
          add_zero, zero_add]
        norm_num⟩
    have hcore_im : ∀ x : ℝ, (J (stripCore x) : ℂ).im = 1 / 2 := by
      intro x
      have hm : j (TauCeti.stripToAnnulus (stripCore x)) ∈ Set.univ ×ˢ {halfPt} :=
        hcore ▸ ⟨_, ⟨trivial, Subtype.ext (by simp [stripCore])⟩, rfl⟩
      rw [← hJcov'] at hm
      simpa [TauCeti.stripToAnnulus_apply, halfPt] using congrArg Subtype.val hm.2
    let φR : ℝ → ℝ := fun x ↦ (J (stripCore x) : ℂ).re
    have hφR_cont : Continuous φR :=
      Complex.continuous_re.comp (continuous_subtype_val.comp (J.continuous.comp
        (Continuous.subtype_mk (Complex.continuous_ofReal.add continuous_const) _)))
    have hφR_add : ∀ x : ℝ, φR (x + 1) = φR x + ε_θ := fun x ↦ by
      have h1 : stripCore (x + 1) = TauCeti.stripShift 1 (stripCore x) :=
        Subtype.ext (by simp only [stripCore, TauCeti.stripShift_coe]; push_cast; ring)
      dsimp only [φR]; rw [h1, hJ_shift1, TauCeti.stripShift_coe]; simp
    have hε_ne : ε_θ ≠ 0 := by
      intro h0
      have hper : ∀ x, φR (x + 1) = φR x := fun x ↦ by rw [hφR_add, h0, Int.cast_zero, add_zero]
      obtain ⟨x_min, hx_min, hmin⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr zero_le_one) hφR_cont.continuousOn
      obtain ⟨x_max, hx_max, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr zero_le_one) hφR_cont.continuousOn
      by_cases hspan : φR x_max - φR x_min < 1
      · let r : ℝ := (φR x_max + φR x_min + 1) / 2
        have hmem : ((r : AddCircle (1 : ℝ)), halfPt) ∈ Set.univ ×ˢ {halfPt} := ⟨trivial, rfl⟩
        rw [← hcore] at hmem
        obtain ⟨⟨θ, s⟩, hs, hjeq⟩ := hmem
        have hs' : s = halfPt := hs.2
        obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective θ
        let x' : ℝ := x - (⌊x⌋ : ℝ)
        have hx'0 : 0 ≤ x' := sub_nonneg.mpr (Int.floor_le x)
        have hx'1 : x' < 1 := by linarith [Int.lt_floor_add_one x]
        have hx'_mk : (x' : AddCircle (1 : ℝ)) = θ := by
          rw [← hx]; dsimp only [x']
          have hfl0 : ((⌊x⌋ : ℝ) : AddCircle (1 : ℝ)) = 0 :=
            (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨⌊x⌋, by rw [zsmul_eq_mul, mul_one]⟩
          rw [QuotientAddGroup.mk_sub, hfl0, sub_zero]
        have hst : TauCeti.stripToAnnulus (stripCore x') = (θ, s) := by
          rw [TauCeti.stripToAnnulus_apply, hs']
          exact Prod.ext (by simpa [stripCore] using hx'_mk)
            (Subtype.ext (by simp [stripCore, halfPt]))
        have heq_st : TauCeti.stripToAnnulus (J (stripCore x')) =
            TauCeti.stripToAnnulus (stripCore r) := by
          rw [hJcov', hst, hjeq, TauCeti.stripToAnnulus_apply]
          exact Prod.ext (by simp [stripCore]) (Subtype.ext (by simp [stripCore, halfPt]))
        obtain ⟨n, hn⟩ := TauCeti.stripToAnnulus_eq_iff.mp heq_st
        have hre : φR x' = r + n := by simpa [φR, stripCore] using congrArg Complex.re hn
        have hlo : φR x_min ≤ φR x' := hmin ⟨hx'0, hx'1.le⟩
        have hhi : φR x' ≤ φR x_max := hmax ⟨hx'0, hx'1.le⟩
        dsimp only [r] at hre
        have hn_lt : n < 0 := by exact_mod_cast (by linarith : (n : ℝ) < 0)
        have hn_gt : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
        omega
      · push Not at hspan
        have hmem_uIcc : φR x_min + 1 ∈ Set.uIcc (φR x_min) (φR x_max) :=
          Set.Icc_subset_uIcc (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)
        obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_uIcc
          (a := x_min) (b := x_max) hφR_cont.continuousOn hmem_uIcc
        have hx₂_Icc : x₂ ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc hx_min hx_max hx₂_mem
        have hst_eq : TauCeti.stripToAnnulus (J (stripCore x₂)) =
            TauCeti.stripToAnnulus (J (stripCore x_min)) := by
          rw [TauCeti.stripToAnnulus_eq_iff]
          refine ⟨1, Complex.ext (by simpa [φR] using hx₂_eq) ?_⟩
          simp only [Complex.add_im, Complex.intCast_im, add_zero, hcore_im]
        rw [hJcov', hJcov'] at hst_eq
        obtain ⟨m, hm⟩ := TauCeti.stripToAnnulus_eq_iff.mp (hj.injective hst_eq)
        have hm_re : x₂ = x_min + m := by simpa [stripCore] using congrArg Complex.re hm
        have h1' : -1 ≤ m := by exact_mod_cast (by linarith [hx₂_Icc.1, hx_min.2] : (-1 : ℝ) ≤ m)
        have h2' : m ≤ 1 := by exact_mod_cast (by linarith [hx₂_Icc.2, hx_min.1] : (m : ℝ) ≤ 1)
        have hm_cases : m = 0 ∨ m = 1 ∨ m = -1 := by omega
        rcases hm_cases with rfl | rfl | rfl
        · rw [Int.cast_zero, add_zero] at hm_re; rw [hm_re] at hx₂_eq; linarith
        · rw [Int.cast_one] at hm_re; rw [hm_re, hper] at hx₂_eq; linarith
        · rw [Int.cast_neg, Int.cast_one] at hm_re
          have h := hper x₂; rw [show x₂ + 1 = x_min by linarith] at h; linarith
    by_contra hnot
    push Not at hnot
    have hge2 : (2 : ℤ) ≤ ε_θ ∨ ε_θ ≤ -2 := by omega
    have hcontra : ∀ (s : ℤ), (s = 1 ∨ s = -1) →
        (∃ x ∈ Set.Icc (0 : ℝ) 1, φR x = φR 0 + s) → False := by
      rintro s hs ⟨x, hxIcc, hx_eq⟩
      have hst_eq : TauCeti.stripToAnnulus (J (stripCore x)) =
          TauCeti.stripToAnnulus (J (stripCore 0)) := by
        rw [TauCeti.stripToAnnulus_eq_iff]
        refine ⟨s, Complex.ext (by simpa [φR] using hx_eq) ?_⟩
        simp only [Complex.add_im, Complex.intCast_im, add_zero, hcore_im]
      rw [hJcov', hJcov'] at hst_eq
      obtain ⟨m, hm⟩ := TauCeti.stripToAnnulus_eq_iff.mp (hj.injective hst_eq)
      have hm_re : x = m := by simpa [stripCore] using congrArg Complex.re hm
      have h1' : 0 ≤ m := by exact_mod_cast (hm_re ▸ hxIcc.1 : (0 : ℝ) ≤ m)
      have h2' : m ≤ 1 := by exact_mod_cast (hm_re ▸ hxIcc.2 : (m : ℝ) ≤ 1)
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl
      · rw [Int.cast_zero] at hm_re; rw [hm_re] at hx_eq
        rcases hs with rfl | rfl <;> push_cast at hx_eq <;> linarith
      · rw [Int.cast_one] at hm_re
        have h1 := hφR_add 0; rw [zero_add] at h1
        rw [hm_re] at hx_eq
        have heq_s : (ε_θ : ℝ) = (s : ℝ) := by linarith
        have : ε_θ = s := by exact_mod_cast heq_s
        rcases hs with rfl | rfl <;> omega
    rcases hge2 with hpos2 | hneg2
    · refine hcontra 1 (Or.inl rfl) (intermediate_value_Icc zero_le_one hφR_cont.continuousOn ?_)
      have h1 := hφR_add 0; rw [zero_add] at h1
      have h2 : (2 : ℝ) ≤ ε_θ := by exact_mod_cast hpos2
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    · refine hcontra (-1) (Or.inr rfl)
        (intermediate_value_Icc' zero_le_one hφR_cont.continuousOn ?_)
      have h1 := hφR_add 0; rw [zero_add] at h1
      have h2 : (ε_θ : ℝ) ≤ -2 := by exact_mod_cast hneg2
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  -- Step 3: 3-segment vertical tracking of `F` along `{0} × [0, 1]` to prove `k = ±ε_θ`.
  let S_bot : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
    ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, ((0 : AddCircle (1 : ℝ)), ⟨t, ht⟩) ∈ Set.range j}
  let S_top : Set ℝ := {t : ℝ | t ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, ((0 : AddCircle (1 : ℝ)), ⟨t, ht⟩) ∈ Set.range j}
  have hS_bot_ne : S_bot.Nonempty := ⟨1 / 2, ⟨by norm_num, le_rfl⟩, ⟨by norm_num, by norm_num⟩, by
    have hm : ((0 : AddCircle (1 : ℝ)), halfPt) ∈ Set.univ ×ˢ {halfPt} := ⟨trivial, rfl⟩
    rw [← hcore] at hm; obtain ⟨p, _, hp⟩ := hm; exact ⟨p, hp⟩⟩
  have hS_top_ne : S_top.Nonempty := ⟨1 / 2, ⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by
    have hm : ((0 : AddCircle (1 : ℝ)), halfPt) ∈ Set.univ ×ˢ {halfPt} := ⟨trivial, rfl⟩
    rw [← hcore] at hm; obtain ⟨p, _, hp⟩ := hm; exact ⟨p, hp⟩⟩
  have hS_bot_bdd : BddBelow S_bot := ⟨0, fun t ht ↦ ht.1.1⟩
  have hS_top_bdd : BddAbove S_top := ⟨1, fun t ht ↦ ht.1.2⟩
  let t₁ : ℝ := sInf S_bot
  let t₂ : ℝ := sSup S_top
  let clampVert : ℝ → CompactAnnulus := fun t ↦
    ((0 : AddCircle (1 : ℝ)), (⟨max 0 (min 1 t), by simp, by simp⟩ : Set.Icc (0 : ℝ) 1))
  have hclamp_cont : Continuous clampVert :=
    continuous_const.prodMk
      (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
  have hS_bot_closed : IsClosed S_bot := by
    have h1 : S_bot = Set.Icc (0 : ℝ) (1 / 2) ∩ clampVert ⁻¹' Set.range j := by
      ext t; constructor
      · rintro ⟨⟨ht0, ht1⟩, ⟨_, hp⟩⟩
        refine ⟨⟨ht0, ht1⟩, ?_⟩
        have hclamp : max 0 (min 1 t) = t := by
          rw [min_eq_right (by linarith), max_eq_right ht0]
        simpa [clampVert, hclamp] using hp
      · rintro ⟨⟨ht0, ht1⟩, hp⟩
        refine ⟨⟨ht0, ht1⟩, ⟨ht0, by linarith⟩, ?_⟩
        have hclamp : max 0 (min 1 t) = t := by
          rw [min_eq_right (by linarith), max_eq_right ht0]
        simpa [clampVert, hclamp] using hp
    rw [h1]
    exact isClosed_Icc.inter (hj.isClosed_range.preimage hclamp_cont)
  have hS_top_closed : IsClosed S_top := by
    have h1 : S_top = Set.Icc (1 / 2 : ℝ) 1 ∩ clampVert ⁻¹' Set.range j := by
      ext t; constructor
      · rintro ⟨⟨ht0, ht1⟩, ⟨_, hp⟩⟩
        refine ⟨⟨ht0, ht1⟩, ?_⟩
        have hclamp : max 0 (min 1 t) = t := by
          rw [min_eq_right ht1, max_eq_right (by linarith)]
        simpa [clampVert, hclamp] using hp
      · rintro ⟨⟨ht0, ht1⟩, hp⟩
        refine ⟨⟨ht0, ht1⟩, ⟨by linarith, ht1⟩, ?_⟩
        have hclamp : max 0 (min 1 t) = t := by
          rw [min_eq_right ht1, max_eq_right (by linarith)]
        simpa [clampVert, hclamp] using hp
    rw [h1]
    exact isClosed_Icc.inter (hj.isClosed_range.preimage hclamp_cont)
  have ht₁_mem : t₁ ∈ S_bot := hS_bot_closed.csInf_mem hS_bot_ne hS_bot_bdd
  have ht₂_mem : t₂ ∈ S_top := hS_top_closed.csSup_mem hS_top_ne hS_top_bdd
  obtain ⟨ht₁_Icc, ht₁_I, p₁, hp₁⟩ := ht₁_mem
  obtain ⟨ht₂_Icc, ht₂_I, p₂, hp₂⟩ := ht₂_mem
  have ht₁_pos : 0 < t₁ := by
    refine lt_of_le_of_ne ht₁_Icc.1 fun h0 ↦ ?_
    have hmem : j p₁ ∈ annulusInterior := hrng ⟨p₁, rfl⟩
    rw [hp₁, mem_annulusInterior_iff] at hmem
    linarith [hmem.1]
  have ht₂_lt1 : t₂ < 1 := by
    refine lt_of_le_of_ne ht₂_Icc.2 fun h1 ↦ ?_
    have hmem : j p₂ ∈ annulusInterior := hrng ⟨p₂, rfl⟩
    rw [hp₂, mem_annulusInterior_iff] at hmem
    linarith [hmem.2]
  have hp₁_bd : p₁ ∈ annulusBoundary := by
    rw [annulusBoundary_eq_compl_annulusInterior]
    intro hint
    have hmem : ((0 : AddCircle (1 : ℝ)), ⟨t₁, ht₁_I⟩) ∈ j '' annulusInterior := ⟨p₁, hint, hp₁⟩
    have hnhd := hj.isOpen_image_annulusInterior.mem_nhds hmem
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhd
    obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hnhd
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU₂
    let t' : ℝ := t₁ - min (r / 2) (t₁ / 2)
    have ht'_pos : 0 < t' := by dsimp [t']; linarith [min_le_right (r / 2) (t₁ / 2)]
    have ht'_lt : t' < t₁ := by
      dsimp [t']; linarith [lt_min (half_pos hr) (half_pos ht₁_pos)]
    have ht'_in : ((0 : AddCircle (1 : ℝ)), ⟨t', ht'_pos.le, by linarith [ht₁_Icc.2]⟩) ∈
        j '' annulusInterior := by
      refine hsub ⟨mem_of_mem_nhds hU₁, hball ?_⟩
      change dist t' t₁ < r
      rw [Real.dist_eq, show t' - t₁ = -min (r / 2) (t₁ / 2) by dsimp [t']; ring, abs_neg,
        abs_of_pos (lt_min (half_pos hr) (half_pos ht₁_pos))]
      linarith [min_le_left (r / 2) (t₁ / 2)]
    obtain ⟨q, -, hq⟩ := ht'_in
    have ht'_S : t' ∈ S_bot := ⟨⟨ht'_pos.le, by linarith [ht₁_Icc.2]⟩,
      ⟨ht'_pos.le, by linarith [ht₁_Icc.2]⟩, q, hq⟩
    linarith [csInf_le hS_bot_bdd ht'_S]
  have hp₂_bd : p₂ ∈ annulusBoundary := by
    rw [annulusBoundary_eq_compl_annulusInterior]
    intro hint
    have hmem : ((0 : AddCircle (1 : ℝ)), ⟨t₂, ht₂_I⟩) ∈ j '' annulusInterior := ⟨p₂, hint, hp₂⟩
    have hnhd := hj.isOpen_image_annulusInterior.mem_nhds hmem
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhd
    obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hnhd
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU₂
    let t' : ℝ := t₂ + min (r / 2) ((1 - t₂) / 2)
    have ht'_lt1 : t' < 1 := by dsimp [t']; linarith [min_le_right (r / 2) ((1 - t₂) / 2)]
    have ht'_gt : t₂ < t' := by
      dsimp [t']; linarith [lt_min (half_pos hr) (half_pos (sub_pos.mpr ht₂_lt1))]
    have ht'_in : ((0 : AddCircle (1 : ℝ)), ⟨t', by linarith [ht₂_Icc.1], ht'_lt1.le⟩) ∈
        j '' annulusInterior := by
      refine hsub ⟨mem_of_mem_nhds hU₁, hball ?_⟩
      change dist t' t₂ < r
      rw [Real.dist_eq, show t' - t₂ = min (r / 2) ((1 - t₂) / 2) by dsimp [t']; ring,
        abs_of_pos (lt_min (half_pos hr) (half_pos (sub_pos.mpr ht₂_lt1)))]
      linarith [min_le_left (r / 2) ((1 - t₂) / 2)]
    obtain ⟨q, -, hq⟩ := ht'_in
    have ht'_S : t' ∈ S_top := ⟨⟨by linarith [ht₂_Icc.1], ht'_lt1.le⟩,
      ⟨by linarith [ht₂_Icc.1], ht'_lt1.le⟩, q, hq⟩
    linarith [le_csSup hS_top_bdd ht'_S]
  have ht₁_lt_half : t₁ < 1 / 2 := by
    refine lt_of_le_of_ne ht₁_Icc.2 fun h12 ↦ ?_
    have hm : j p₁ ∈ Set.univ ×ˢ {halfPt} := by rw [hp₁]; exact ⟨trivial, Subtype.ext h12⟩
    rw [← hcore] at hm; obtain ⟨q, hq, hqj⟩ := hm
    have hpq := hj.injective hqj.symm
    rw [mem_annulusBoundary_iff] at hp₁_bd
    have hq' : p₁.2.1 = 1 / 2 := by rw [hpq]; exact congrArg Subtype.val hq.2
    rcases hp₁_bd with h0 | h1 <;> linarith
  have ht₂_gt_half : 1 / 2 < t₂ := by
    refine lt_of_le_of_ne ht₂_Icc.1 fun h12 ↦ ?_
    have hm : j p₂ ∈ Set.univ ×ˢ {halfPt} := by rw [hp₂]; exact ⟨trivial, Subtype.ext h12.symm⟩
    rw [← hcore] at hm; obtain ⟨q, hq, hqj⟩ := hm
    have hpq := hj.injective hqj.symm
    rw [mem_annulusBoundary_iff] at hp₂_bd
    have hq' : p₂.2.1 = 1 / 2 := by rw [hpq]; exact congrArg Subtype.val hq.2
    rcases hp₂_bd with h0 | h1 <;> linarith
  -- Track `F` along `[0, t₁]` and `[t₂, 1]`.
  let zBot : TauCeti.annulusStrip :=
    ⟨(t₁ : ℂ) * Complex.I, by simp [TauCeti.annulusStrip_def, ht₁_I.1, ht₁_I.2]⟩
  let zTop : TauCeti.annulusStrip :=
    ⟨(t₂ : ℂ) * Complex.I, by simp [TauCeti.annulusStrip_def, ht₂_I.1, ht₂_I.2]⟩
  have hF_zBot : F zBot = zBot := by
    let g : Set.Icc (0 : ℝ) t₁ → TauCeti.annulusStrip := fun t ↦
      ⟨(t.1 : ℂ) * Complex.I, by simp [TauCeti.annulusStrip_def, t.2.1, t.2.2.trans ht₁_I.2]⟩
    have hg_cont : Continuous g := Continuous.subtype_mk
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const) _
    have hfg : ∀ t : Set.Icc (0 : ℝ) t₁,
        TauCeti.stripToAnnulus (F (g t)) = TauCeti.stripToAnnulus (g t) := by
      intro t
      rw [hFcov]
      refine hj.twistHomeomorph_apply_of_notMem_interior 1 ?_
      rintro ⟨q, hq, hqeq⟩
      rcases lt_or_eq_of_le t.2.2 with hlt | heq
      · have ht_S : t.1 ∈ S_bot := ⟨⟨t.2.1, hlt.le.trans ht₁_Icc.2⟩,
          ⟨t.2.1, t.2.2.trans ht₁_I.2⟩, q, by simpa [g, TauCeti.stripToAnnulus_apply] using hqeq⟩
        linarith [csInf_le hS_bot_bdd ht_S]
      · have hqeq' : j q = j p₁ := by
          rw [hp₁]
          simpa [g, TauCeti.stripToAnnulus_apply, heq] using hqeq
        have := hj.injective hqeq'
        rw [this] at hq
        exact Set.disjoint_left.mp disjoint_annulusInterior_annulusBoundary hq hp₁_bd
    have : PreconnectedSpace (Set.Icc (0 : ℝ) t₁) :=
      isPreconnected_iff_preconnectedSpace.mp (isConnected_Icc ht₁_pos.le).isPreconnected
    exact congrFun (TauCeti.isCoveringMap_stripToAnnulus.eq_of_comp_eq
      (F.continuous.comp hg_cont) hg_cont (funext hfg)
      ⟨0, le_rfl, ht₁_pos.le⟩ (by
        change F ⟨0 * Complex.I, _⟩ = ⟨0 * Complex.I, _⟩
        exact hF_bot _ (by simp))) ⟨t₁, ht₁_pos.le, le_rfl⟩
  have hF_zTop : F zTop = TauCeti.stripShift k zTop := by
    let g : Set.Icc t₂ 1 → TauCeti.annulusStrip := fun t ↦
      ⟨(t.1 : ℂ) * Complex.I, by simp [TauCeti.annulusStrip_def, ht₂_I.1.trans t.2.1, t.2.2]⟩
    have hg_cont : Continuous g := Continuous.subtype_mk
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const) _
    have hfg : ∀ t : Set.Icc t₂ 1,
        TauCeti.stripToAnnulus (F (g t)) = TauCeti.stripToAnnulus (TauCeti.stripShift k (g t)) := by
      intro t
      rw [TauCeti.stripToAnnulus_stripShift, hFcov]
      refine hj.twistHomeomorph_apply_of_notMem_interior 1 ?_
      rintro ⟨q, hq, hqeq⟩
      rcases lt_or_eq_of_le t.2.1 with hgt | heq
      · have ht_S : t.1 ∈ S_top := ⟨⟨ht₂_Icc.1.trans hgt.le, t.2.2⟩,
          ⟨ht₂_I.1.trans hgt.le, t.2.2⟩, q, by simpa [g, TauCeti.stripToAnnulus_apply] using hqeq⟩
        linarith [le_csSup hS_top_bdd ht_S]
      · have hqeq' : j q = j p₂ := by
          rw [hp₂]
          simpa [g, TauCeti.stripToAnnulus_apply, ← heq] using hqeq
        have := hj.injective hqeq'
        rw [this] at hq
        exact Set.disjoint_left.mp disjoint_annulusInterior_annulusBoundary hq hp₂_bd
    have : PreconnectedSpace (Set.Icc t₂ 1) :=
      isPreconnected_iff_preconnectedSpace.mp (isConnected_Icc ht₂_lt1.le).isPreconnected
    exact congrFun (TauCeti.isCoveringMap_stripToAnnulus.eq_of_comp_eq
      (F.continuous.comp hg_cont) ((hstripShift_cont k).comp hg_cont) (funext hfg)
      ⟨1, ht₂_lt1.le, le_rfl⟩ (by
        change F ⟨(1 : ℂ) * Complex.I, _⟩ = TauCeti.stripShift k ⟨(1 : ℂ) * Complex.I, _⟩
        exact hF_top _ (by simp))) ⟨t₂, le_rfl, ht₂_lt1.le⟩
  -- Pick strip preimages `w₁, w₂` of `p₁, p₂` with `J w₁ = zBot` and `J w₂ = zTop`.
  have hex_pre : ∀ (p : CompactAnnulus) (z : TauCeti.annulusStrip),
      j p = TauCeti.stripToAnnulus z →
      ∃ w : TauCeti.annulusStrip, w.1.im = p.2.1 ∧ J w = z := by
    intro p z hjp
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective p.1
    let w' : TauCeti.annulusStrip := ⟨(x : ℂ) + (p.2.1 : ℂ) * Complex.I, by
      simp only [TauCeti.annulusStrip_def, mem_ofPred_eq, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero,
        add_zero, zero_add]; exact p.2.2⟩
    have hw'_st : TauCeti.stripToAnnulus w' = p := by
      rw [TauCeti.stripToAnnulus_apply]
      exact Prod.ext (by simpa [w'] using hx) (Subtype.ext (by simp [w']))
    obtain ⟨n, hn⟩ := TauCeti.stripToAnnulus_eq_iff.mp
      (by rw [hJcov', hw'_st, hjp] : TauCeti.stripToAnnulus (J w') = TauCeti.stripToAnnulus z)
    refine ⟨TauCeti.stripShift (-n * ε_θ) w', by simp [w', TauCeti.stripShift_coe], ?_⟩
    rw [hJ_shift]
    apply Subtype.ext
    simp only [TauCeti.stripShift_coe, hn]
    have hε2 : ε_θ * ε_θ = 1 := by rcases hε_pm with rfl | rfl <;> decide
    have hcalc : (-n * ε_θ) * ε_θ = -n := by rw [mul_assoc, hε2, mul_one]
    rw [hcalc]; push_cast; ring
  obtain ⟨w₁, hw₁_im, hw₁_J⟩ := hex_pre p₁ zBot (by
    rw [hp₁, TauCeti.stripToAnnulus_apply]
    exact Prod.ext (by simp [zBot]) (Subtype.ext (by simp [zBot])))
  obtain ⟨w₂, hw₂_im, hw₂_J⟩ := hex_pre p₂ zTop (by
    rw [hp₂, TauCeti.stripToAnnulus_apply]
    exact Prod.ext (by simp [zTop]) (Subtype.ext (by simp [zTop])))
  -- Compare `F ∘ J` and `w ↦ J(w + w.im)` on the connected space `annulusStrip`.
  let tw : TauCeti.annulusStrip → TauCeti.annulusStrip := fun w ↦
    ⟨w.1 + (w.1.im : ℂ), by
      have hw := w.2
      simp only [TauCeti.annulusStrip_def, mem_ofPred_eq, Complex.add_im, Complex.ofReal_im,
        add_zero] at hw ⊢; exact hw⟩
  have htw_cont : Continuous tw := Continuous.subtype_mk
    (continuous_subtype_val.add (Complex.continuous_ofReal.comp
      (Complex.continuous_im.comp continuous_subtype_val))) _
  have hFJ_cov : ∀ w : TauCeti.annulusStrip,
      TauCeti.stripToAnnulus (F (J w)) = TauCeti.stripToAnnulus (J (tw w)) := by
    intro w
    rw [hFcov, hJcov', hJcov', hj.twistHomeomorph_apply_collar 1]
    congr 1
    rw [TauCeti.stripToAnnulus_apply, TauCeti.stripToAnnulus_apply, annulusTwistHomeo_apply]
    refine Prod.ext ?_ (Subtype.ext (by simp [tw]))
    dsimp only [tw]
    simp only [Complex.add_re, Complex.ofReal_re, Int.cast_one, one_mul, QuotientAddGroup.mk_add]
  rcases hj_half_lt with ⟨hlo_lt, hhi_gt⟩ | ⟨hlo_gt, hhi_lt⟩
  · have hp₁_0 : p₁.2.1 = 0 := by
      rcases (mem_annulusBoundary_iff p₁).mp hp₁_bd with h0 | h1
      · exact h0
      · exfalso; have := hhi_gt p₁ (by linarith); rw [hp₁] at this; linarith
    have hp₂_1 : p₂.2.1 = 1 := by
      rcases (mem_annulusBoundary_iff p₂).mp hp₂_bd with h0 | h1
      · exfalso; have := hlo_lt p₂ (by linarith); rw [hp₂] at this; linarith
      · exact h1
    have htw_w₁ : tw w₁ = w₁ := Subtype.ext (by simp [tw, hw₁_im, hp₁_0])
    have htw_w₂ : tw w₂ = TauCeti.stripShift 1 w₂ :=
      Subtype.ext (by simp [tw, hw₂_im, hp₂_1, TauCeti.stripShift_coe])
    have hFJ_eq : ∀ w, F (J w) = J (tw w) := congrFun
      (TauCeti.isCoveringMap_stripToAnnulus.eq_of_comp_eq
        (F.continuous.comp J.continuous) (J.continuous.comp htw_cont)
        (funext hFJ_cov) w₁ (by rw [hw₁_J, hF_zBot, htw_w₁, hw₁_J]))
    have h2 := hFJ_eq w₂
    rw [hw₂_J, hF_zTop, htw_w₂, hJ_shift1, hw₂_J] at h2
    have hre := congrArg (fun z : TauCeti.annulusStrip ↦ (z : ℂ).re) h2
    simp only [TauCeti.stripShift_coe, Complex.add_re, Complex.intCast_re] at hre
    have hk_eq : k = ε_θ := by exact_mod_cast (by linarith : (k : ℝ) = (ε_θ : ℝ))
    rwa [hk_eq]
  · have hp₁_1 : p₁.2.1 = 1 := by
      rcases (mem_annulusBoundary_iff p₁).mp hp₁_bd with h0 | h1
      · exfalso; have := hlo_gt p₁ (by linarith); rw [hp₁] at this; linarith
      · exact h1
    have hp₂_0 : p₂.2.1 = 0 := by
      rcases (mem_annulusBoundary_iff p₂).mp hp₂_bd with h0 | h1
      · exact h0
      · exfalso; have := hhi_lt p₂ (by linarith); rw [hp₂] at this; linarith
    let tw' : TauCeti.annulusStrip → TauCeti.annulusStrip := fun w ↦
      ⟨w.1 + ((w.1.im - 1 : ℝ) : ℂ), by
        have hw := w.2
        simp only [TauCeti.annulusStrip_def, mem_ofPred_eq, Complex.add_im, Complex.ofReal_im,
          add_zero] at hw ⊢; exact hw⟩
    have htw'_cont : Continuous tw' := Continuous.subtype_mk
      (continuous_subtype_val.add (Complex.continuous_ofReal.comp
        ((Complex.continuous_im.comp continuous_subtype_val).sub continuous_const))) _
    have hFJ'_cov : ∀ w, TauCeti.stripToAnnulus (F (J w)) = TauCeti.stripToAnnulus (J (tw' w)) := by
      intro w
      rw [hFJ_cov w, hJcov', hJcov']
      congr 1; rw [TauCeti.stripToAnnulus_eq_iff]
      exact ⟨1, by simp [tw, tw']; ring⟩
    have htw'_w₁ : tw' w₁ = w₁ := Subtype.ext (by simp [tw', hw₁_im, hp₁_1])
    have htw'_w₂ : tw' w₂ = TauCeti.stripShift (-1) w₂ :=
      Subtype.ext (by simp [tw', hw₂_im, hp₂_0, TauCeti.stripShift_coe])
    have hFJ'_eq : ∀ w, F (J w) = J (tw' w) := congrFun
      (TauCeti.isCoveringMap_stripToAnnulus.eq_of_comp_eq
        (F.continuous.comp J.continuous) (J.continuous.comp htw'_cont)
        (funext hFJ'_cov) w₁ (by rw [hw₁_J, hF_zBot, htw'_w₁, hw₁_J]))
    have h2 := hFJ'_eq w₂
    rw [hw₂_J, hF_zTop, htw'_w₂, hJ_shift, hw₂_J] at h2
    have hre := congrArg (fun z : TauCeti.annulusStrip ↦ (z : ℂ).re) h2
    simp only [TauCeti.stripShift_coe, Complex.add_re, Complex.intCast_re] at hre
    have hk_eq : k = -ε_θ := by
      have : (k : ℝ) = ((-1 * ε_θ : ℤ) : ℝ) := by linarith
      have : k = -1 * ε_θ := by exact_mod_cast this
      omega
    rcases hε_pm with rfl | rfl <;> omega

end CollarUniqueness

end TopologicalSpace
