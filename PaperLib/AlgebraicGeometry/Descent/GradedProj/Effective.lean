module

public import PaperLib.AlgebraicGeometry.Descent.GradedProj.Basic
public import TauCeti.AlgebraicGeometry.Descent.Open
public import TauCeti.AlgebraicGeometry.Descent.Proj
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-!
# Stable-Open Frame Descent and Effective Descent of Projective Spectra

We endow the descent-stable open subsets of a scheme descent datum with a complete Heyting algebra
(`Order.Frame`) structure, prove the fpqc order isomorphism between opens of a base scheme and
stable opens of its base change, establish base-change compatibility and flat effectivity of the
intrinsic descent datum `D.proj ℬ` on $\mathrm{Proj}(\mathcal{B})$, and deduce faithfully flat
descent of quasi-projective open subschemes together with concrete witnesses on
$\mathbb{P}^1_{\mathbb{Q}}$.

## Main declarations

* `TauCeti.DescentDatum.StableOpens`, `TauCeti.DescentDatum.instSupSetStableOpens`,
  `TauCeti.DescentDatum.instCompleteLatticeStableOpens`,
  `TauCeti.DescentDatum.instFrameStableOpens`: complete Heyting lattice of $D$-stable opens.
* `TauCeti.DescentDatum.stableOpensOrderIsoOfIso`: order isomorphism of stable opens along an
  isomorphism of scheme descent data.
* `TauCeti.DescentDatum.baseChangeStableOpensOrderIso`: fpqc order isomorphism
  `X₀.left.Opens ≃o (baseChange p X₀).StableOpens`.
* `TauCeti.Algebra.DescentDatum.projBaseChangeHom`: canonical descent-datum isomorphism exhibiting
  base-change compatibility of `D.proj`.
* `TauCeti.Algebra.DescentDatum.toBaseChangeDescendedProjHom`,
  `TauCeti.Algebra.DescentDatum.projDescendedHom`,
  `TauCeti.Algebra.DescentDatum.exists_baseChange_hom_isIso_proj`: canonical descent-datum
  isomorphism exhibiting flat effectivity of `D.proj ℬ` under `[Module.Flat R S]`.
* `TauCeti.Algebra.DescentDatum.projStableOpensOrderIso`,
  `TauCeti.Algebra.DescentDatum.descendProjOpen`,
  `TauCeti.Algebra.DescentDatum.projRestrictDescendedHom`: faithfully flat quasi-projective open
  descent on $\mathrm{Proj}(\mathcal{B})$.
* `TauCeti.DescentDatum.exists_not_isStable_baseChange_spec_prod`,
  `TauCeti.Algebra.DescentDatum.exists_proper_isStable_projectiveLine_baseChange`: concrete
  non-stability and nontrivial proper stable-open witnesses.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

namespace TauCeti.DescentDatum

universe u

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} (D : DescentDatum p X)

/-- The subtype of open subsets of `X.left` that are stable under the scheme descent datum `D`. -/
abbrev StableOpens : Type u := {U : X.left.Opens // D.IsStable U}

/-- The empty open subset of `X.left` is stable under every scheme descent datum `D`. -/
@[simp] theorem isStable_bot : D.IsStable ⊥ := isStable_iff.mpr fun _ ↦ by simp

variable {D} in
/-- Stability of open subsets under a scheme descent datum `D` is closed under binary joins. -/
theorem IsStable.sup {U V : X.left.Opens} (hU : D.IsStable U) (hV : D.IsStable V) :
    D.IsStable (U ⊔ V) :=
  isStable_iff.mpr fun z ↦ by simp only [Opens.mem_sup, isStable_iff.mp hU z, isStable_iff.mp hV z]

variable {D} in
/-- Stability of open subsets under a scheme descent datum `D` is closed under set suprema. -/
theorem IsStable.sSup {s : Set X.left.Opens} (hs : ∀ U ∈ s, D.IsStable U) :
    D.IsStable (sSup s) := by
  rw [sSup_eq_iSup]; exact IsStable.iSup fun U ↦ IsStable.iSup fun hU ↦ hs U hU

/-- Supremum of a set of `D`-stable open subsets, computed in `X.left.Opens`. -/
instance instSupSetStableOpens : SupSet D.StableOpens where
  sSup s := ⟨sSup ((↑) '' s), IsStable.sSup (by rintro _ ⟨U, -, rfl⟩; exact U.2)⟩

/-- Complete lattice structure on `D.StableOpens`, with joins and finite meets in `X.left.Opens`. -/
instance instCompleteLatticeStableOpens : CompleteLattice D.StableOpens where
  sup U V := ⟨U.1 ⊔ V.1, U.2.sup V.2⟩
  le_sup_left _ _ := Subtype.coe_le_coe.mp le_sup_left
  le_sup_right _ _ := Subtype.coe_le_coe.mp le_sup_right
  sup_le _ _ _ ha hb := Subtype.coe_le_coe.mp (sup_le ha hb)
  inf U V := ⟨U.1 ⊓ V.1, U.2.inf V.2⟩
  inf_le_left _ _ := Subtype.coe_le_coe.mp inf_le_left
  inf_le_right _ _ := Subtype.coe_le_coe.mp inf_le_right
  le_inf _ _ _ ha hb := Subtype.coe_le_coe.mp (le_inf ha hb)
  top := ⟨⊤, D.isStable_top⟩
  le_top _ := Subtype.coe_le_coe.mp le_top
  bot := ⟨⊥, D.isStable_bot⟩
  bot_le _ := Subtype.coe_le_coe.mp bot_le
  __ := completeLatticeOfSup D.StableOpens fun s ↦ by
    refine ⟨fun U hU ↦ Subtype.coe_le_coe.mp (le_sSup (Set.mem_image_of_mem _ hU)),
      fun V hV ↦ Subtype.coe_le_coe.mp (sSup_le (a := (V : X.left.Opens)) ?_)⟩
    rintro _ ⟨U, hU, rfl⟩; exact hV hU

/-- Coercion of `⊥ : D.StableOpens` to `X.left.Opens` is `⊥`. -/
@[simp] theorem coe_bot_stableOpens : ((⊥ : D.StableOpens) : X.left.Opens) = ⊥ := (rfl)

/-- Coercion of `⊤ : D.StableOpens` to `X.left.Opens` is `⊤`. -/
@[simp] theorem coe_top_stableOpens : ((⊤ : D.StableOpens) : X.left.Opens) = ⊤ := (rfl)

/-- Coercion of a binary meet in `D.StableOpens` to `X.left.Opens` is the binary meet in
`X.left.Opens`. -/
@[simp, grind =] theorem coe_inf_stableOpens (U V : D.StableOpens) :
    ((U ⊓ V : D.StableOpens) : X.left.Opens) = (U : X.left.Opens) ⊓ V := (rfl)

/-- Coercion of a binary join in `D.StableOpens` to `X.left.Opens` is the binary join in
`X.left.Opens`. -/
@[simp, grind =] theorem coe_sup_stableOpens (U V : D.StableOpens) :
    ((U ⊔ V : D.StableOpens) : X.left.Opens) = (U : X.left.Opens) ⊔ V := (rfl)

/-- Coercion of a set supremum in `D.StableOpens` to `X.left.Opens` is the supremum of the
coerced image in `X.left.Opens`. -/
@[simp, grind =] theorem coe_sSup_stableOpens (s : Set D.StableOpens) :
    ((sSup s : D.StableOpens) : X.left.Opens) = sSup ((↑) '' s) := (rfl)

/-- Coercion of an indexed supremum in `D.StableOpens` to `X.left.Opens` is the indexed supremum
in `X.left.Opens`. -/
@[simp, grind =] theorem coe_iSup_stableOpens {ι : Sort*} (f : ι → D.StableOpens) :
    ((⨆ i, f i : D.StableOpens) : X.left.Opens) = ⨆ i, (f i : X.left.Opens) := by
  rw [iSup, coe_sSup_stableOpens, sSup_image, iSup_range]

/-- Complete Heyting algebra (`Order.Frame`) structure on `D.StableOpens`. -/
instance instFrameStableOpens : Order.Frame D.StableOpens :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf U s := by
        change ((U ⊓ sSup s : D.StableOpens) : X.left.Opens) ≤
          ((⨆ b ∈ s, U ⊓ b : D.StableOpens) : X.left.Opens)
        rw [coe_inf_stableOpens, coe_sSup_stableOpens, inf_sSup_eq, coe_iSup_stableOpens]
        refine iSup_le fun V ↦ iSup_le ?_; rintro ⟨W, hW, rfl⟩
        exact le_iSup_of_le W (by rw [coe_iSup_stableOpens]; exact le_iSup_of_le hW le_rfl) }

section IsoTransport

variable {D} {Y : Over S'} {E : DescentDatum p Y} (f : Hom D E) [IsIso f.hom]

/-- An isomorphism of scheme descent data preserves and reflects stability of open subsets. -/
theorem isStable_preimage_iff {U : Y.left.Opens} :
    D.IsStable (f.hom.left ⁻¹ᵁ U) ↔ E.IsStable U := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage f⟩
  have heq : f.inv.hom.left ⁻¹ᵁ (f.hom.left ⁻¹ᵁ U) = U := by
    rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, ← Hom.comp_hom, Hom.comp_inv_self,
      Hom.id_hom, Over.id_left, Scheme.Hom.id_preimage]
  exact heq ▸ h.preimage f.inv

/-- Order isomorphism between lattices of stable opens induced by an isomorphism of descent data. -/
noncomputable def stableOpensOrderIsoOfIso : E.StableOpens ≃o D.StableOpens where
  toFun U := ⟨f.hom.left ⁻¹ᵁ U.1, U.2.preimage f⟩
  invFun V := ⟨f.inv.hom.left ⁻¹ᵁ V.1, V.2.preimage f.inv⟩
  left_inv U := Subtype.ext <| by
    dsimp only; rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, ← Hom.comp_hom,
      Hom.comp_inv_self, Hom.id_hom, Over.id_left, Scheme.Hom.id_preimage]
  right_inv V := Subtype.ext <| by
    dsimp only; rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, ← Hom.comp_hom,
      Hom.inv_comp_self, Hom.id_hom, Over.id_left, Scheme.Hom.id_preimage]
  map_rel_iff' {U₁ U₂} := by
    refine ⟨fun h ↦ Subtype.coe_le_coe.mp ?_, fun h x hx ↦ h hx⟩
    have h' : f.inv.hom.left ⁻¹ᵁ (f.hom.left ⁻¹ᵁ U₁.1) ≤
        f.inv.hom.left ⁻¹ᵁ (f.hom.left ⁻¹ᵁ U₂.1) := fun x hx ↦ h hx
    simpa only [← Scheme.Hom.comp_preimage, ← Over.comp_left, ← Hom.comp_hom, Hom.comp_inv_self,
      Hom.id_hom, Over.id_left, Scheme.Hom.id_preimage] using h'

/-- Definitional formula for the forward map of `stableOpensOrderIsoOfIso f` via preimage along
`f.hom.left`. -/
theorem stableOpensOrderIsoOfIso_def :
    (stableOpensOrderIsoOfIso f : E.StableOpens → D.StableOpens) =
      fun U ↦ ⟨f.hom.left ⁻¹ᵁ U.1, U.2.preimage f⟩ := (rfl)

/-- The underlying open subset of `stableOpensOrderIsoOfIso f U` is `f.hom.left ⁻¹ᵁ U.1`. -/
@[simp, grind =] theorem coe_stableOpensOrderIsoOfIso_apply (U : E.StableOpens) :
    ((stableOpensOrderIsoOfIso f U : D.StableOpens) : X.left.Opens) = f.hom.left ⁻¹ᵁ U.1 := (rfl)

/-- The underlying open subset of `(stableOpensOrderIsoOfIso f).symm V` is
`f.inv.hom.left ⁻¹ᵁ V.1`. -/
@[simp, grind =] theorem coe_stableOpensOrderIsoOfIso_symm_apply (V : D.StableOpens) :
    (((stableOpensOrderIsoOfIso f).symm V : E.StableOpens) : Y.left.Opens) =
      f.inv.hom.left ⁻¹ᵁ V.1 := (rfl)

end IsoTransport

section FpqcOrderIso

variable (p) [Surjective p] [Flat p] [QuasiCompact p]

/-- For a surjective, flat, quasi-compact morphism `p : S' ⟶ S` and any `S`-scheme `X₀`, preimage
along `X₀ ×_S S' ⟶ X₀` is an order isomorphism onto `(baseChange p X₀).StableOpens`. -/
noncomputable def baseChangeStableOpensOrderIso (X₀ : Over S) :
    X₀.left.Opens ≃o (baseChange p X₀).StableOpens :=
  let g : ((Over.pullback p).obj X₀).left ⟶ X₀.left := pullback.fst X₀.hom p
  { toFun U₀ := ⟨g ⁻¹ᵁ U₀, isStable_baseChange_preimage p X₀ U₀⟩
    invFun V := ⟨g '' (V.1 : Set ((Over.pullback p).obj X₀).left), by
      have hsat : g ⁻¹' (g '' (V.1 : Set ((Over.pullback p).obj X₀).left)) = V.1 := by
        refine subset_antisymm ?_ (Set.subset_preimage_image _ _)
        rintro w ⟨v, hv, h⟩; exact IsStable.mem_of_fst_eq V.2 h hv
      rw [← (Flat.isQuotientMap_of_surjective (pullback.fst X₀.hom p)).isOpen_preimage, hsat]
      exact V.1.isOpen⟩
    left_inv U₀ := Opens.ext (Set.image_preimage_eq _ (pullback.fst X₀.hom p).surjective)
    right_inv V := Subtype.ext <| Opens.ext <| by
      dsimp only; refine subset_antisymm ?_ (Set.subset_preimage_image _ _)
      rintro w ⟨v, hv, h⟩; exact IsStable.mem_of_fst_eq V.2 h hv
    map_rel_iff' {U₁ U₂} := by
      refine ⟨fun h ↦ ?_, fun h x hx ↦ h hx⟩
      have hsurj : Function.Surjective g := (pullback.fst X₀.hom p).surjective
      rw [← SetLike.coe_subset_coe, ← Set.image_preimage_eq U₁ hsurj,
        ← Set.image_preimage_eq U₂ hsurj]; exact Set.image_mono h }

/-- Definitional formula for the forward map of `baseChangeStableOpensOrderIso p X₀` via preimage
along the pullback projection `pullback.fst X₀.hom p`. -/
theorem baseChangeStableOpensOrderIso_def (X₀ : Over S) :
    (baseChangeStableOpensOrderIso p X₀ : X₀.left.Opens → (baseChange p X₀).StableOpens) =
      fun U₀ ↦ ⟨(pullback.fst X₀.hom p : ((Over.pullback p).obj X₀).left ⟶ X₀.left) ⁻¹ᵁ U₀,
        isStable_baseChange_preimage p X₀ U₀⟩ := (rfl)

/-- The underlying open subset of `baseChangeStableOpensOrderIso p X₀ U₀` is the preimage of `U₀`
along `pullback.fst X₀.hom p`. -/
@[simp, grind =] theorem coe_baseChangeStableOpensOrderIso_apply (X₀ : Over S)
    (U₀ : X₀.left.Opens) :
    ((baseChangeStableOpensOrderIso p X₀ U₀ : (baseChange p X₀).StableOpens) :
      ((Over.pullback p).obj X₀).left.Opens) =
      (pullback.fst X₀.hom p : ((Over.pullback p).obj X₀).left ⟶ X₀.left) ⁻¹ᵁ U₀ := (rfl)

/-- The underlying set of `(baseChangeStableOpensOrderIso p X₀).symm V` is the image of `V` under
`pullback.fst X₀.hom p`. -/
@[simp, grind =] theorem coe_baseChangeStableOpensOrderIso_symm_apply (X₀ : Over S)
    (V : (baseChange p X₀).StableOpens) :
    (((baseChangeStableOpensOrderIso p X₀).symm V : X₀.left.Opens) : Set X₀.left) =
      (pullback.fst X₀.hom p : ((Over.pullback p).obj X₀).left ⟶ X₀.left) ''
        ((V : ((Over.pullback p).obj X₀).left.Opens) : Set ((Over.pullback p).obj X₀).left) :=
  (rfl)

/-- Pulling back `(baseChangeStableOpensOrderIso p X₀).symm V` along `pullback.fst X₀.hom p`
recovers the underlying open subset `V.1`. -/
@[simp, grind =] theorem preimage_baseChangeStableOpensOrderIso_symm (X₀ : Over S)
    (V : (baseChange p X₀).StableOpens) :
    (pullback.fst X₀.hom p : ((Over.pullback p).obj X₀).left ⟶ X₀.left) ⁻¹ᵁ
        (baseChangeStableOpensOrderIso p X₀).symm V = V.1 :=
  (coe_baseChangeStableOpensOrderIso_apply p X₀ _).symm.trans
    (congrArg Subtype.val ((baseChangeStableOpensOrderIso p X₀).apply_symm_apply V))

end FpqcOrderIso

/-- Along the faithfully flat cover `Spec (ℚ × ℚ) ⟶ Spec ℚ`, the basic open of `(1, 0)` on one
component of the pullback is not descent-stable since it separates the two points over `Spec ℚ`. -/
theorem exists_not_isStable_baseChange_spec_prod :
    ∃ U : ((Over.pullback (Spec.algebraMap ℚ (ℚ × ℚ))).obj (Over.mk (𝟙 (Spec (.of ℚ))))).left.Opens,
      ¬ (baseChange (Spec.algebraMap ℚ (ℚ × ℚ)) (Over.mk (𝟙 (Spec (.of ℚ))))).IsStable U := by
  let p : Spec (.of (ℚ × ℚ)) ⟶ Spec (.of ℚ) := Spec.algebraMap ℚ (ℚ × ℚ)
  let X₀ : Over (Spec (.of ℚ)) := Over.mk (𝟙 (Spec (.of ℚ)))
  let B₀ : (Spec (.of (ℚ × ℚ))).Opens := PrimeSpectrum.basicOpen ((1, 0) : ℚ × ℚ)
  let q₁ : Spec (.of (ℚ × ℚ)) := (PrimeSpectrum.comap (RingHom.fst ℚ ℚ) ⊥ : PrimeSpectrum (ℚ × ℚ))
  let q₂ : Spec (.of (ℚ × ℚ)) := (PrimeSpectrum.comap (RingHom.snd ℚ ℚ) ⊥ : PrimeSpectrum (ℚ × ℚ))
  let s₁ : Spec (.of (ℚ × ℚ)) ⟶ ((Over.pullback p).obj X₀).left :=
    pullback.lift p (𝟙 (Spec (.of (ℚ × ℚ)))) (Category.comp_id p)
  have hs₁_snd : s₁ ≫ pullback.snd X₀.hom p = 𝟙 (Spec (.of (ℚ × ℚ))) :=
    pullback.lift_snd p (𝟙 (Spec (.of (ℚ × ℚ)))) (Category.comp_id p)
  refine ⟨pullback.snd X₀.hom p ⁻¹ᵁ B₀, fun hU ↦ ?_⟩
  have hfst_eq : pullback.fst X₀.hom p (s₁ q₁) = pullback.fst X₀.hom p (s₁ q₂) :=
    @Subsingleton.elim (PrimeSpectrum ℚ) inferInstance _ _
  have hq₁ : s₁ q₁ ∈ pullback.snd X₀.hom p ⁻¹ᵁ B₀ := by
    rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hs₁_snd]
    change (PrimeSpectrum.comap (RingHom.fst ℚ ℚ) ⊥ : PrimeSpectrum (ℚ × ℚ)) ∈
      PrimeSpectrum.basicOpen ((1, 0) : ℚ × ℚ)
    rw [PrimeSpectrum.mem_basicOpen]; exact one_ne_zero
  have hq₂ : s₁ q₂ ∈ pullback.snd X₀.hom p ⁻¹ᵁ B₀ := IsStable.mem_of_fst_eq hU hfst_eq hq₁
  rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hs₁_snd] at hq₂
  have hq₂' : (PrimeSpectrum.comap (RingHom.snd ℚ ℚ) ⊥ : PrimeSpectrum (ℚ × ℚ)) ∈
      PrimeSpectrum.basicOpen ((1, 0) : ℚ × ℚ) := hq₂
  rw [PrimeSpectrum.mem_basicOpen] at hq₂'; exact hq₂' (Submodule.zero_mem (⊥ : Ideal ℚ))

end TauCeti.DescentDatum

namespace TauCeti.Algebra.DescentDatum

universe u

section BaseChangeCompat

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (S : Type u) [CommRing S] [Algebra R S]

/-- **Base-change compatibility for `D.proj`.** For an `ℕ`-graded `R`-algebra `(A, 𝒜)` and any
`R`-algebra `S`, `(Proj.baseChangeIso 𝒜 S).symm` is an isomorphism of scheme descent data between
`TauCeti.DescentDatum.baseChange` on `Proj 𝒜` and `(baseChange R S A).proj`. -/
noncomputable def projBaseChangeHom :
    TauCeti.DescentDatum.Hom
      (TauCeti.DescentDatum.baseChange (Spec.algebraMap R S) (Over.mk (Proj.toSpecCoeff 𝒜)))
      ((baseChange R S A).proj fun n ↦ (𝒜 n).baseChange S) :=
  let ℬS : ℕ → Submodule S (S ⊗[R] A) := fun n ↦ (𝒜 n).baseChange S
  let _ : GradedRing fun n ↦ (ℬS n).restrictScalars R :=
    inferInstanceAs (GradedRing fun n ↦ (ℬS n).restrictScalars R)
  have hinv_fst : (Proj.baseChangeIso 𝒜 S).inv ≫ Proj.baseChangeProjection 𝒜 S =
      pullback.fst (Over.mk (Proj.toSpecCoeff 𝒜)).hom (Spec.algebraMap R S) := by
    change (Proj.baseChangeIso 𝒜 S).inv ≫ Proj.baseChangeProjection 𝒜 S =
      pullback.fst (Proj.toSpecCoeff 𝒜) (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    rw [← Proj.baseChangeIso_hom_fst 𝒜 S, Iso.inv_hom_id_assoc]
  have hinv_snd : (Proj.baseChangeIso 𝒜 S).inv ≫ Proj.toSpecCoeff ℬS =
      pullback.snd (Over.mk (Proj.toSpecCoeff 𝒜)).hom (Spec.algebraMap R S) := by
    change (Proj.baseChangeIso 𝒜 S).inv ≫ Proj.toSpecCoeff ℬS =
      pullback.snd (Proj.toSpecCoeff 𝒜) (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    rw [← Proj.baseChangeIso_hom_snd 𝒜 S, Iso.inv_hom_id_assoc]
  { hom := (Over.isoMk (Proj.baseChangeIso 𝒜 S).symm hinv_snd).hom
    map_act := by
      have hact_fst : ((baseChange R S A).proj ℬS).act ≫ Proj.baseChangeProjection 𝒜 S =
          pullback.snd _ _ ≫ Proj.baseChangeProjection 𝒜 S := by
        dsimp only [Over.mk_left, Over.mk_hom]
        rw [← cancel_epi (projActionIso R ℬS).hom, projActionIso_hom_proj_act_assoc,
          projActionIso_hom_snd_assoc, Proj.baseChangeProjection_def,
          Proj.baseChangeProjection_def, projRestrictScalarsIso_hom_eq]
        simp only [← Proj.map_comp]; refine Proj.map_congr ?_ _ _
        ext a; simp only [GradedRingHom.comp_apply]
        change (baseChange R S A).gradedCoaction ℬS (1 ⊗ₜ[R] a) = 1 ⊗ₜ[R] (1 ⊗ₜ[R] a)
        rw [coe_gradedCoaction]; simp
      have hact_snd : ((baseChange R S A).proj ℬS).act ≫ Proj.toSpecCoeff ℬS =
          pullback.fst _ _ := ((baseChange R S A).proj ℬS).act_hom
      rw [← cancel_mono (Proj.baseChangeIso 𝒜 S).hom]; refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, Proj.baseChangeIso_hom_fst, Over.isoMk_hom_left, Iso.symm_hom]
        rw [hact_fst, pullback.lift_snd_assoc, Category.assoc, hinv_fst,
          ← TauCeti.DescentDatum.baseChange_act_fst (Spec.algebraMap R S)
            (Over.mk (Proj.toSpecCoeff 𝒜))]
      · simp only [Category.assoc, Proj.baseChangeIso_hom_snd, Over.isoMk_hom_left, Iso.symm_hom]
        rw [hact_snd, pullback.lift_fst, Category.comp_id,
          ← TauCeti.DescentDatum.baseChange_act_snd (Spec.algebraMap R S)
            (Over.mk (Proj.toSpecCoeff 𝒜)), hinv_snd] }

/-- The underlying scheme morphism of `(projBaseChangeHom 𝒜 S).hom` is
`(Proj.baseChangeIso 𝒜 S).inv`. -/
@[simp] theorem projBaseChangeHom_hom_left :
    (projBaseChangeHom 𝒜 S).hom.left = (Proj.baseChangeIso 𝒜 S).inv := (rfl)

/-- `projBaseChangeHom 𝒜 S` is an isomorphism of scheme descent data. -/
instance isIso_projBaseChangeHom_hom : IsIso (projBaseChangeHom 𝒜 S).hom := by
  rw [projBaseChangeHom]; infer_instance

end BaseChangeCompat

section Effective

variable {R S B : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B] [Module.Flat R S]
  (D : DescentDatum R S B) (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] [D.IsGraded ℬ]

private theorem toBaseChangeDescended_mem {n : ℕ} {b : B} (hb : b ∈ ℬ n) :
    D.toBaseChangeDescended.toAlgHom b ∈ (D.descendedGrading ℬ n).baseChange S := by
  rw [toBaseChangeDescended_toAlgHom, ← D.baseChangeEquiv_mem_iff ℬ]; simpa using hb

/-- Isomorphism of scheme descent data between `(baseChange R S D.descended).proj` and `D.proj ℬ`
induced by flat graded algebra descent. -/
noncomputable def toBaseChangeDescendedProjHom :
    TauCeti.DescentDatum.Hom
      ((baseChange R S D.descended).proj fun n ↦ (D.descendedGrading ℬ n).baseChange S)
      (D.proj ℬ) :=
  Hom.proj D.toBaseChangeDescended (D.toBaseChangeDescended_mem ℬ) <|
    HomogeneousIdeal.irrelevant_le_map_of_surjective _ <| by
      change Function.Surjective D.toBaseChangeDescended.toAlgHom
      rw [toBaseChangeDescended_toAlgHom]; exact D.baseChangeEquiv.symm.surjective

/-- Definitional formula for `D.toBaseChangeDescendedProjHom ℬ` as `Hom.proj` applied to
`D.toBaseChangeDescended`. -/
theorem toBaseChangeDescendedProjHom_def :
    D.toBaseChangeDescendedProjHom ℬ =
      Hom.proj (ℬ' := fun n ↦ (D.descendedGrading ℬ n).baseChange S) D.toBaseChangeDescended
        (fun hb ↦ by
          rw [toBaseChangeDescended_toAlgHom, ← D.baseChangeEquiv_mem_iff ℬ]; simpa using hb)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ <| by
          change Function.Surjective D.toBaseChangeDescended.toAlgHom
          rw [toBaseChangeDescended_toAlgHom]; exact D.baseChangeEquiv.symm.surjective) :=
  (rfl)

/-- The underlying scheme morphism of `(D.toBaseChangeDescendedProjHom ℬ).hom` is `Proj.map` of
the graded ring homomorphism induced by `D.toBaseChangeDescended`. -/
@[simp]
theorem toBaseChangeDescendedProjHom_hom_left :
    (D.toBaseChangeDescendedProjHom ℬ).hom.left =
      Proj.map
        ({ toRingHom := D.toBaseChangeDescended.toAlgHom.toRingHom
           map_mem := fun hb ↦ by
             rw [toBaseChangeDescended_toAlgHom, ← D.baseChangeEquiv_mem_iff ℬ]
             simpa using hb } : ℬ →+*ᵍ fun n ↦ (D.descendedGrading ℬ n).baseChange S)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ <| by
          change Function.Surjective D.toBaseChangeDescended.toAlgHom
          rw [toBaseChangeDescended_toAlgHom]; exact D.baseChangeEquiv.symm.surjective) :=
  Hom.proj_hom_left ..

/-- `toBaseChangeDescendedProjHom` is an isomorphism over `Spec S`. -/
instance isIso_toBaseChangeDescendedProjHom_hom :
    IsIso (D.toBaseChangeDescendedProjHom ℬ).hom := by
  suffices IsIso ((Over.forget _).map (D.toBaseChangeDescendedProjHom ℬ).hom) from
    isIso_of_reflects_iso _ (Over.forget _)
  let fg : ℬ →+*ᵍ fun n ↦ (D.descendedGrading ℬ n).baseChange S :=
    { toRingHom := D.toBaseChangeDescended.toAlgHom.toRingHom
      map_mem := D.toBaseChangeDescended_mem ℬ }
  let gf : (fun n ↦ (D.descendedGrading ℬ n).baseChange S) →+*ᵍ ℬ :=
    { toRingHom := D.baseChangeEquiv.toRingHom, map_mem := (D.baseChangeEquiv_mem_iff ℬ).mpr }
  have hfg : Function.RightInverse gf fg := fun x ↦ by
    change D.toBaseChangeDescended.toAlgHom (D.baseChangeEquiv x) = x
    rw [toBaseChangeDescended_toAlgHom]; exact D.baseChangeEquiv.symm_apply_apply x
  have hgf : Function.LeftInverse gf fg := fun b ↦ by
    change D.baseChangeEquiv (D.toBaseChangeDescended.toAlgHom b) = b
    rw [toBaseChangeDescended_toAlgHom]; exact D.baseChangeEquiv.apply_symm_apply b
  have heq : (Over.forget _).map (D.toBaseChangeDescendedProjHom ℬ).hom =
      (Proj.mapIso fg gf hfg hgf).hom := by
    rw [Over.forget_map, toBaseChangeDescendedProjHom, Hom.proj_hom_left, Proj.mapIso_hom]
  rw [heq]; infer_instance

/-- **Flat effectivity of graded `Proj` descent.** If `S` is flat over `R`, the canonical base
change of `Proj (D.descendedGrading ℬ) ⟶ Spec R` along `Spec S ⟶ Spec R` is canonically isomorphic
as a scheme descent datum to `D.proj ℬ`. -/
noncomputable def projDescendedHom :
    TauCeti.DescentDatum.Hom
      (TauCeti.DescentDatum.baseChange (Spec.algebraMap R S)
        (Over.mk (Proj.toSpecCoeff (D.descendedGrading ℬ))))
      (D.proj ℬ) :=
  (D.toBaseChangeDescendedProjHom ℬ).comp (projBaseChangeHom (D.descendedGrading ℬ) S)

/-- Definitional factorization of `D.projDescendedHom ℬ` as the composition of
`D.toBaseChangeDescendedProjHom ℬ` with `projBaseChangeHom (D.descendedGrading ℬ) S`. -/
theorem projDescendedHom_def :
    D.projDescendedHom ℬ =
      (D.toBaseChangeDescendedProjHom ℬ).comp (projBaseChangeHom (D.descendedGrading ℬ) S) :=
  (rfl)

/-- `D.projDescendedHom ℬ` is an isomorphism of scheme descent data. -/
instance isIso_projDescendedHom_hom : IsIso (D.projDescendedHom ℬ).hom := by
  rw [projDescendedHom_def, TauCeti.DescentDatum.Hom.comp_hom]; infer_instance

/-- The inverse of `D.projDescendedHom ℬ` followed by the first projection to
`Proj (D.descendedGrading ℬ)` is `Proj.map (D.descendedGradedVal ℬ)`. -/
@[reassoc (attr := simp)]
theorem projDescendedHom_inv_fst :
    (CategoryTheory.inv (D.projDescendedHom ℬ).hom).left ≫
        pullback.fst (Proj.toSpecCoeff (D.descendedGrading ℬ))
          (Spec.algebraMap R S) =
      Proj.map (D.descendedGradedVal ℬ) (D.irrelevant_le_map_descendedGradedVal ℬ) := by
  rw [← TauCeti.DescentDatum.Hom.inv_hom]
  have hIsoF : IsIso ((Over.forget _).map (D.projDescendedHom ℬ).hom) := inferInstance
  have hIsoL : IsIso (D.projDescendedHom ℬ).hom.left := hIsoF
  rw [← cancel_epi (D.projDescendedHom ℬ).hom.left]
  have hcancel : (D.projDescendedHom ℬ).hom.left ≫ (D.projDescendedHom ℬ).inv.hom.left = 𝟙 _ := by
    rw [← Over.comp_left, ← TauCeti.DescentDatum.Hom.comp_hom,
      TauCeti.DescentDatum.Hom.inv_comp_self, TauCeti.DescentDatum.Hom.id_hom, Over.id_left]
  rw [← Category.assoc, hcancel, Category.id_comp, projDescendedHom_def,
    TauCeti.DescentDatum.Hom.comp_hom, Over.comp_left, projBaseChangeHom_hom_left,
    toBaseChangeDescendedProjHom, Hom.proj_hom_left]
  change pullback.fst (Proj.toSpecCoeff (D.descendedGrading ℬ)) (Spec.algebraMap R S) = _
  rw [← cancel_epi (Proj.baseChangeIso (D.descendedGrading ℬ) S).hom, Proj.baseChangeIso_hom_fst]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [Proj.baseChangeProjection_def, ← Proj.map_comp (ℬ := ℬ)]; refine Proj.map_congr ?_ _ _
  ext a; simp only [GradedRingHom.comp_apply]
  change 1 ⊗ₜ[R] a = D.toBaseChangeDescended.toAlgHom (D.descendedGradedVal ℬ a)
  rw [coe_descendedGradedVal, toBaseChangeDescended_toAlgHom]
  exact D.baseChangeEquiv.injective (by simp)

/-- Effectivity of `D.proj ℬ` along `Spec S ⟶ Spec R` when `S` is flat over `R`. -/
theorem exists_baseChange_hom_isIso_proj :
    ∃ (X₀ : Over (Spec (.of R)))
      (f : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange (Spec.algebraMap R S) X₀)
        (D.proj ℬ)),
      IsIso f.hom :=
  ⟨Over.mk (Proj.toSpecCoeff (D.descendedGrading ℬ)), D.projDescendedHom ℬ, inferInstance⟩

end Effective

section FaithfullyFlat

variable {R S B : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B] [Module.FaithfullyFlat R S]
  (D : DescentDatum R S B) (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] [D.IsGraded ℬ]

/-- Under `[Module.FaithfullyFlat R S]`, preimage along `Proj ℬ ⟶ Proj (D.descendedGrading ℬ)` is
an order isomorphism onto `(D.proj ℬ).StableOpens`. -/
noncomputable def projStableOpensOrderIso :
    (Proj (D.descendedGrading ℬ)).Opens ≃o (D.proj ℬ).StableOpens :=
  have ⟨_, _⟩ : Flat (Spec.algebraMap R S) ∧ Surjective (Spec.algebraMap R S) :=
    (flat_and_surjective_SpecMap_iff _).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  (TauCeti.DescentDatum.baseChangeStableOpensOrderIso (Spec.algebraMap R S)
    (Over.mk (Proj.toSpecCoeff (D.descendedGrading ℬ)))).trans
    (TauCeti.DescentDatum.stableOpensOrderIsoOfIso (D.projDescendedHom ℬ)).symm

/-- The underlying open subset of `D.projStableOpensOrderIso ℬ V₀` is the preimage of `V₀` along
`Proj.map (D.descendedGradedVal ℬ) (D.irrelevant_le_map_descendedGradedVal ℬ)`. -/
@[simp, grind =]
theorem coe_projStableOpensOrderIso_apply (V₀ : (Proj (D.descendedGrading ℬ)).Opens) :
    ((D.projStableOpensOrderIso ℬ V₀ : (D.proj ℬ).StableOpens) :
      (Over.mk (Proj.toSpecCoeff ℬ)).left.Opens) =
      Proj.map (D.descendedGradedVal ℬ) (D.irrelevant_le_map_descendedGradedVal ℬ) ⁻¹ᵁ V₀ := by
  rw [projStableOpensOrderIso, OrderIso.trans_apply,
    TauCeti.DescentDatum.coe_stableOpensOrderIsoOfIso_symm_apply,
    TauCeti.DescentDatum.coe_baseChangeStableOpensOrderIso_apply, ← Scheme.Hom.comp_preimage]
  simp only [TauCeti.DescentDatum.Hom.inv_hom, Over.mk_left, Over.pullback_obj_left,
    Over.mk_hom, D.projDescendedHom_inv_fst ℬ]

/-- **Unique open descent on `Proj`.** If `S` is faithfully flat over `R`, every `(D.proj ℬ)`-stable
open subset `V` of `Proj ℬ` is the preimage of a unique open `V₀` of `Proj (D.descendedGrading ℬ)`.
-/
theorem existsUnique_preimage_proj_map_eq_of_isStable {V : (Proj ℬ).Opens}
    (hV : (D.proj ℬ).IsStable V) :
    ∃! V₀ : (Proj (D.descendedGrading ℬ)).Opens,
      Proj.map (D.descendedGradedVal ℬ) (D.irrelevant_le_map_descendedGradedVal ℬ) ⁻¹ᵁ V₀ = V := by
  refine ⟨(D.projStableOpensOrderIso ℬ).symm ⟨V, hV⟩, ?_, fun V₀ hV₀ ↦ ?_⟩
  · dsimp only
    rw [← D.coe_projStableOpensOrderIso_apply ℬ, (D.projStableOpensOrderIso ℬ).apply_symm_apply]
  · apply (D.projStableOpensOrderIso ℬ).injective; apply Subtype.ext
    rw [D.coe_projStableOpensOrderIso_apply ℬ, hV₀,
      (D.projStableOpensOrderIso ℬ).apply_symm_apply]

/-- The unique open subset of `Proj (D.descendedGrading ℬ)` descended from a `(D.proj ℬ)`-stable
open subset `V` of `Proj ℬ` when `S` is faithfully flat over `R`. -/
noncomputable def descendProjOpen (V : (Proj ℬ).Opens) (hV : (D.proj ℬ).IsStable V) :
    (Proj (D.descendedGrading ℬ)).Opens :=
  (D.projStableOpensOrderIso ℬ).symm ⟨V, hV⟩

/-- Definitional formula for `D.descendProjOpen ℬ V hV` via the inverse of
`D.projStableOpensOrderIso ℬ`. -/
theorem descendProjOpen_def (V : (Proj ℬ).Opens) (hV : (D.proj ℬ).IsStable V) :
    D.descendProjOpen ℬ V hV = (D.projStableOpensOrderIso ℬ).symm ⟨V, hV⟩ := (rfl)

/-- The preimage of `D.descendProjOpen ℬ V hV` along
`Proj.map (D.descendedGradedVal ℬ) (D.irrelevant_le_map_descendedGradedVal ℬ)` is `V`. -/
@[simp, grind =]
theorem preimage_descendProjOpen (V : (Proj ℬ).Opens) (hV : (D.proj ℬ).IsStable V) :
    Proj.map (D.descendedGradedVal ℬ) (D.irrelevant_le_map_descendedGradedVal ℬ) ⁻¹ᵁ
      D.descendProjOpen ℬ V hV = V := by
  rw [descendProjOpen_def, ← D.coe_projStableOpensOrderIso_apply ℬ,
    (D.projStableOpensOrderIso ℬ).apply_symm_apply]

/-- Uniqueness characterization of `D.descendProjOpen ℬ V hV`. -/
theorem eq_descendProjOpen {V : (Proj ℬ).Opens} (hV : (D.proj ℬ).IsStable V)
    {V₀ : (Proj (D.descendedGrading ℬ)).Opens}
    (hV₀ : Proj.map (D.descendedGradedVal ℬ) (D.irrelevant_le_map_descendedGradedVal ℬ) ⁻¹ᵁ V₀ =
      V) :
    V₀ = D.descendProjOpen ℬ V hV :=
  (D.existsUnique_preimage_proj_map_eq_of_isStable ℬ hV).unique hV₀
    (D.preimage_descendProjOpen ℬ V hV)

private theorem range_projDescendedHom_comp_baseChangeHom {V : (Proj ℬ).Opens}
    (hV : (D.proj ℬ).IsStable V) :
    Set.range (((D.projDescendedHom ℬ).comp
      (TauCeti.DescentDatum.baseChangeHom (Spec.algebraMap R S)
        (Over.homMk (D.descendProjOpen ℬ V hV).ι :
          Over.mk ((D.descendProjOpen ℬ V hV).ι ≫ Proj.toSpecCoeff (D.descendedGrading ℬ)) ⟶
            Over.mk (Proj.toSpecCoeff (D.descendedGrading ℬ))))).hom.left) =
      Set.range V.ι := by
  let V₀ := D.descendProjOpen ℬ V hV
  let X₀ := Over.mk (Proj.toSpecCoeff (D.descendedGrading ℬ))
  let m := TauCeti.DescentDatum.baseChangeHom (Spec.algebraMap R S)
    (Over.homMk V₀.ι : Over.mk (V₀.ι ≫ X₀.hom) ⟶ X₀)
  have hm : IsPullback (pullback.fst (V₀.ι ≫ X₀.hom) (Spec.algebraMap R S)) m.hom.left
      V₀.ι (pullback.fst X₀.hom (Spec.algebraMap R S)) :=
    (TauCeti.DescentDatum.isPullback_baseChangeHom (Spec.algebraMap R S)
      (Over.homMk V₀.ι : Over.mk (V₀.ι ≫ X₀.hom) ⟶ X₀)).flip
  have hrange : Set.range m.hom.left =
      SetLike.coe ((pullback.fst X₀.hom (Spec.algebraMap R S) :
        ((Over.pullback (Spec.algebraMap R S)).obj X₀).left ⟶ X₀.left) ⁻¹ᵁ V₀) := by
    have h := Scheme.image_preimage_eq_of_isPullback hm Set.univ
    rw [Set.preimage_univ, Set.image_univ, Set.image_univ, Scheme.Opens.range_ι] at h; exact h
  have hpre : (pullback.fst X₀.hom (Spec.algebraMap R S) :
      ((Over.pullback (Spec.algebraMap R S)).obj X₀).left ⟶ X₀.left) ⁻¹ᵁ V₀ =
      (D.projDescendedHom ℬ).hom.left ⁻¹ᵁ V := by
    have hinv : (D.projDescendedHom ℬ).inv.hom.left ⁻¹ᵁ
        ((pullback.fst X₀.hom (Spec.algebraMap R S) :
          ((Over.pullback (Spec.algebraMap R S)).obj X₀).left ⟶ X₀.left) ⁻¹ᵁ V₀) = V := by
      rw [← Scheme.Hom.comp_preimage]
      dsimp only [X₀, Over.mk_left, Over.pullback_obj_left, Over.mk_hom]
      rw [TauCeti.DescentDatum.Hom.inv_hom, D.projDescendedHom_inv_fst ℬ]
      exact D.preimage_descendProjOpen ℬ V hV
    rw [← hinv, ← Scheme.Hom.comp_preimage, ← Over.comp_left, ← TauCeti.DescentDatum.Hom.comp_hom,
      TauCeti.DescentDatum.Hom.inv_comp_self, TauCeti.DescentDatum.Hom.id_hom, Over.id_left,
      Scheme.Hom.id_preimage]
  have hIsoF : IsIso ((Over.forget _).map (D.projDescendedHom ℬ).hom) := inferInstance
  have hIsoL : IsIso (D.projDescendedHom ℬ).hom.left := hIsoF
  have hcomp_range : Set.range (((D.projDescendedHom ℬ).comp m).hom.left) =
      (D.projDescendedHom ℬ).hom.left '' Set.range m.hom.left := by
    ext x
    simp only [TauCeti.DescentDatum.Hom.comp_hom, Over.comp_left, Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨m.hom.left z, ⟨z, rfl⟩, hz⟩, fun ⟨_, ⟨z, rfl⟩, hz⟩ ↦ ⟨z, hz⟩⟩
  rw [hcomp_range, hrange, hpre]
  exact (Set.image_preimage_eq (V : Set (Proj ℬ))
    (D.projDescendedHom ℬ).hom.left.surjective).trans (Scheme.Opens.range_ι V).symm

/-- **Faithfully flat descent of quasi-projective open subschemes.** For a `(D.proj ℬ)`-stable open
subset `V` of `Proj ℬ` with descended open `V₀ = D.descendProjOpen ℬ V hV`, the canonical descent
datum on `V₀ ×_{Spec R} Spec S` is canonically isomorphic to `(D.proj ℬ).restrict V hV`. -/
noncomputable def projRestrictDescendedHom (V : (Proj ℬ).Opens) (hV : (D.proj ℬ).IsStable V) :
    TauCeti.DescentDatum.Hom
      (TauCeti.DescentDatum.baseChange (Spec.algebraMap R S)
        (Over.mk ((D.descendProjOpen ℬ V hV).ι ≫ Proj.toSpecCoeff (D.descendedGrading ℬ))))
      ((D.proj ℬ).restrict V hV) :=
  (((D.projDescendedHom ℬ).comp
    (TauCeti.DescentDatum.baseChangeHom (Spec.algebraMap R S)
      (Over.homMk (D.descendProjOpen ℬ V hV).ι :
        Over.mk ((D.descendProjOpen ℬ V hV).ι ≫ Proj.toSpecCoeff (D.descendedGrading ℬ)) ⟶
          Over.mk (Proj.toSpecCoeff (D.descendedGrading ℬ))))).codRestrict hV
    ((range_projDescendedHom_comp_baseChangeHom D ℬ hV).trans (Scheme.Opens.range_ι V)).subset)

/-- Composing `(D.proj ℬ).restrictHom V hV` with `D.projRestrictDescendedHom ℬ V hV` recovers
`D.projDescendedHom ℬ` precomposed with the base change of the open immersion
`(D.descendProjOpen ℬ V hV).ι`. -/
@[simp] theorem restrictHom_comp_projRestrictDescendedHom (V : (Proj ℬ).Opens)
    (hV : (D.proj ℬ).IsStable V) :
    ((D.proj ℬ).restrictHom V hV).comp (D.projRestrictDescendedHom ℬ V hV) =
      (D.projDescendedHom ℬ).comp
        (TauCeti.DescentDatum.baseChangeHom (Spec.algebraMap R S)
          (Over.homMk (D.descendProjOpen ℬ V hV).ι)) :=
  TauCeti.DescentDatum.Hom.restrictHom_comp_codRestrict _ _ _

/-- `projRestrictDescendedHom` is an isomorphism of scheme descent data. -/
instance isIso_projRestrictDescendedHom_hom (V : (Proj ℬ).Opens) (hV : (D.proj ℬ).IsStable V) :
    IsIso (D.projRestrictDescendedHom ℬ V hV).hom := by
  suffices IsIso ((Over.forget _).map (D.projRestrictDescendedHom ℬ V hV).hom) from
    isIso_of_reflects_iso _ (Over.forget _)
  let V₀ := D.descendProjOpen ℬ V hV
  let X₀ := Over.mk (Proj.toSpecCoeff (D.descendedGrading ℬ))
  let m := TauCeti.DescentDatum.baseChangeHom (Spec.algebraMap R S)
    (Over.homMk V₀.ι : Over.mk (V₀.ι ≫ X₀.hom) ⟶ X₀)
  have hm : IsPullback (pullback.fst (V₀.ι ≫ X₀.hom) (Spec.algebraMap R S)) m.hom.left
      V₀.ι (pullback.fst X₀.hom (Spec.algebraMap R S)) :=
    (TauCeti.DescentDatum.isPullback_baseChangeHom (Spec.algebraMap R S)
      (Over.homMk V₀.ι : Over.mk (V₀.ι ≫ X₀.hom) ⟶ X₀)).flip
  have hOpenM : IsOpenImmersion m.hom.left := MorphismProperty.of_isPullback hm inferInstance
  have hIsoF : IsIso ((Over.forget _).map (D.projDescendedHom ℬ).hom) := inferInstance
  have hIsoL : IsIso (D.projDescendedHom ℬ).hom.left := hIsoF
  have hOpenFM : IsOpenImmersion ((D.projDescendedHom ℬ).comp m).hom.left := by
    rw [TauCeti.DescentDatum.Hom.comp_hom, Over.comp_left]; infer_instance
  let e := IsOpenImmersion.isoOfRangeEq ((D.projDescendedHom ℬ).comp m).hom.left V.ι
    (range_projDescendedHom_comp_baseChangeHom D ℬ hV)
  have heq : (Over.forget _).map (D.projRestrictDescendedHom ℬ V hV).hom = e.hom := by
    rw [← cancel_mono V.ι, Over.forget_map, projRestrictDescendedHom,
      TauCeti.DescentDatum.Hom.codRestrict_hom_left_ι, IsOpenImmersion.isoOfRangeEq_hom_fac]
  rw [heq]; infer_instance

end FaithfullyFlat

section ProjectiveLineWitness

/-- Concrete nontrivial witness on `ℙ¹_ℚ` base-changed along `ℚ → ℚ[X]`: the pullback of the
standard affine chart `D₊(X₀)` is a proper (`⊥ < V` and `V < ⊤`) descent-stable open subscheme. -/
theorem exists_proper_isStable_projectiveLine_baseChange :
    let 𝒜₀ := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)
    let ℬS : ℕ → Submodule (Polynomial ℚ)
        (Polynomial ℚ ⊗[ℚ] _root_.SymmetricAlgebra ℚ (Fin 2 → ℚ)) :=
      fun n ↦ (𝒜₀ n).baseChange (Polynomial ℚ)
    let D₀ := baseChange ℚ (Polynomial ℚ) (_root_.SymmetricAlgebra ℚ (Fin 2 → ℚ))
    ∃ V : (Proj ℬS).Opens, ⊥ < V ∧ V < ⊤ ∧ (D₀.proj ℬS).IsStable V := by
  intro 𝒜₀ ℬS D₀
  let U₀ := (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℚ 0).opensRange
  have hrange : (U₀ : Set (TauCeti.AlgebraicGeometry.projectiveLine ℚ)) =
      Set.range (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℚ 0) :=
    Scheme.Hom.coe_opensRange _
  have hbot : ⊥ < U₀ := bot_lt_iff_ne_bot.mpr fun hb ↦ by
    let pt : Spec (.of (Polynomial ℚ)) :=
      (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : ℚ)) ⊥ : PrimeSpectrum (Polynomial ℚ))
    have hmem : TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℚ 0 pt ∈
        (U₀ : Set (TauCeti.AlgebraicGeometry.projectiveLine ℚ)) := hrange ▸ ⟨pt, rfl⟩
    rw [hb] at hmem; exact hmem
  have htop : U₀ < ⊤ := lt_top_iff_ne_top.mpr fun ht ↦ by
    have hinf := TauCeti.AlgebraicGeometry.projectiveLine.infinity_notMem_range_polynomialChartι ℚ
    rw [← hrange, ht] at hinf; exact hinf trivial
  have ⟨_, _⟩ : Flat (Spec.algebraMap ℚ (Polynomial ℚ)) ∧
      Surjective (Spec.algebraMap ℚ (Polynomial ℚ)) :=
    (flat_and_surjective_SpecMap_iff _).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  let e : (TauCeti.AlgebraicGeometry.projectiveLine ℚ).Opens ≃o (D₀.proj ℬS).StableOpens :=
    (TauCeti.DescentDatum.baseChangeStableOpensOrderIso (Spec.algebraMap ℚ (Polynomial ℚ))
      (Over.mk (Proj.toSpecCoeff 𝒜₀))).trans
      (TauCeti.DescentDatum.stableOpensOrderIsoOfIso
        (projBaseChangeHom 𝒜₀ (Polynomial ℚ))).symm
  refine ⟨(e U₀).1, ?_, ?_, (e U₀).2⟩
  · change ((⊥ : (D₀.proj ℬS).StableOpens) :
        (Over.mk (Proj.toSpecCoeff ℬS)).left.Opens) < (e U₀).1
    exact Subtype.coe_lt_coe.mpr (by simpa only [map_bot] using e.lt_iff_lt.mpr hbot)
  · change (e U₀).1 <
        ((⊤ : (D₀.proj ℬS).StableOpens) : (Over.mk (Proj.toSpecCoeff ℬS)).left.Opens)
    exact Subtype.coe_lt_coe.mpr (by simpa only [map_top] using e.lt_iff_lt.mpr htop)

end ProjectiveLineWitness

end TauCeti.Algebra.DescentDatum
