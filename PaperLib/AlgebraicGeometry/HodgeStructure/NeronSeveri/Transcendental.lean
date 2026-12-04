module

public import PaperLib.AlgebraicGeometry.HodgeStructure.NeronSeveri.HodgeIndex

/-!
# Transcendental Hodge Substructures, Polarizations, and Ample Pairing Witnesses

This module constructs the transcendental Hodge substructure `T(H) = Hg^p(H)^⊥` attached to an
ample Hodge pairing on a finite-dimensional rational vector space `Vℚ`, proves the orthogonal
algebraic–transcendental splitting `Vℚ = Hg^p(H) ⊕ T(H)` (over `ℚ`, `ℂ`, and in the lattice of
rational Hodge substructures), establishes the Hodge-number identities
`h^{q, 2p - q}(T(H)) = h^{q, 2p - q}(H)` (`q ≠ p`) and `h^{p, p}(T(H)) = h^{p, p}(H) - ρ_p(H)`,
constructs the induced rational polarization `((p.negOnePow : ℚ) • Q)|_{T(H)}`, and exhibits
concrete `[Nontrivial]` weight-`0` and weight-`2` witnesses for satisfaction, `(-1)^p`-sign
sharpness, and failure of `PaperLib.AlgebraicGeometry.HodgeStructure.IsAmpleHodgePairing`.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

In `PaperLib.AlgebraicGeometry.HodgeStructure`:

* `IsAmpleHodgePairing.transcendentalSubstructure`,
  `IsAmpleHodgePairing.transcendentalSubstructure_le_primitiveSubstructure`,
  `IsAmpleHodgePairing.isCompl_algebraicSubstructure_transcendentalSubstructure`,
  `IsAmpleHodgePairing.rationalHodgeClasses_transcendentalSubstructure_eq_bot`:
  transcendental Hodge substructure `T(H) = Hg^p(H)^⊥` and its algebraic–transcendental splitting.
* `IsAmpleHodgePairing.piece_le_transcendentalSubstructure_WC`,
  `IsAmpleHodgePairing.transcendentalSubstructure_WC_inf_piece_of_ne`,
  `IsAmpleHodgePairing.transcendentalSubstructure_hodgeNumber_of_ne`,
  `IsAmpleHodgePairing.transcendentalSubstructure_hodgeNumber_self_add_picardRank`,
  `IsAmpleHodgePairing.transcendentalSubstructure_hodgeNumber_self`:
  Hodge-component and Hodge-number formulas for `T(H)`.
* `IsAmpleHodgePairing.isRatPolarization_transcendentalSubstructure`,
  `IsAmpleHodgePairing.transcendentalPolarization`,
  `IsAmpleHodgePairing.transcendentalPolarization_S`:
  induced rational polarization `((p.negOnePow : ℚ) • Q)|_{T(H)}`.
* `tateZeroProd`, `tateNegOneProd`, `tateEuclideanForm`, `tateHyperbolicForm`,
  `isAmpleHodgePairing_tateZeroProd`, `not_isAmpleHodgePairing_tateZeroProd_hyperbolic`,
  `not_isAmpleHodgePairing_tateZeroProd_snd`, `isAmpleHodgePairing_tateNegOneProd`:
  concrete `[Nontrivial]` witnesses on `(ℤ × ℤ, ℚ × ℚ, ℂ × ℂ)` exhibiting satisfaction in
  weights `0` and `2`, sharpness of the `(-1)^p` sign, and positivity failure.

## References

* D. Huybrechts, *Lectures on K3 Surfaces*, Cambridge University Press (2016),
  `doi:10.1017/cbo9781316594193`.
* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*,
  Math. USSR-Izv. **14** (1980), 103–167, `doi:10.1070/im1980v014n01abeh001060`.
* C. Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Cambridge University Press (2002),
  `doi:10.1017/cbo9780511615344`.
* Yu. G. Zarhin, *Hodge groups of K3 surfaces*, J. Reine Angew. Math. **341** (1983), 193–220,
  `doi:10.1515/crll.1983.341.193`.
-/

public section

open scoped ComplexOrder TensorProduct

namespace PaperLib.AlgebraicGeometry.HodgeStructure

open Module TauCeti TauCeti.Hodge

universe u v w

/-! ### Transcendental Hodge substructure, orthogonal splitting, and induced polarization -/

section Transcendental

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}

namespace IsAmpleHodgePairing

section FiniteDim

variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {n p : ℤ} {hs : HodgeStructure hℂ n} {hn : n = 2 * p}
variable {Q : LinearMap.BilinForm ℚ Vℚ} {ℓ : Vℚ} [FiniteDimensional ℚ Vℚ]

private theorem isCompl_rationalHodgeClasses_orthogonal
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    IsCompl (rationalHodgeClasses hℚ hℂ hs p)
      (Q.orthogonal (rationalHodgeClasses hℚ hℂ hs p)) :=
  (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hA.isSymm.isRefl).mpr
    hA.disjoint_rationalHodgeClasses_orthogonal

/-- **The transcendental Hodge substructure** `T(H) = Hg^p(H)^⊥` of `hs` under an ample Hodge
pairing on a finite-dimensional rational vector space `Vℚ`. -/
noncomputable def transcendentalSubstructure (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    RationalHodgeSubstructure hℚ hs where
  WQ := Q.orthogonal (rationalHodgeClasses hℚ hℂ hs p)
  hodge_spanning := by
    have hsub : hs.IsSubstructure
        (rationalToComplexSubmodule hℚ hℂ (Q.orthogonal (rationalHodgeClasses hℚ hℂ hs p))) := by
      rw [rationalToComplexSubmodule_orthogonal_eq_of_isCompl hℚ hℂ
        hA.isCompl_rationalHodgeClasses_orthogonal
        hA.disjoint_complex_rationalHodgeClasses_orthogonal]
      refine isSubstructure_complex_orthogonal_of_le_piece hℚ hℂ hn hA.orthogonal_F
        (rationalToComplexSubmodule_rationalHodgeClasses_le_piece hℚ hℂ hs) ?_
      intro x hx
      rw [← rationalToComplexSubmodule_conj hℚ hℂ]
      exact Submodule.mem_map_of_mem hx
    exact hsub.eq_iSup_inf_piece

/-- The rational subspace of `hA.transcendentalSubstructure` is
`Q.orthogonal (rationalHodgeClasses hℚ hℂ hs p)`. -/
@[simp, grind =]
theorem transcendentalSubstructure_WQ (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    hA.transcendentalSubstructure.WQ = Q.orthogonal (rationalHodgeClasses hℚ hℂ hs p) := by
  rfl

/-- The complexification of `hA.transcendentalSubstructure` is the complex orthogonal complement of
`(algebraicSubstructure hℚ hℂ hs p).WC` under `ratBilinFormToComplex hℚ hℂ Q`. -/
theorem transcendentalSubstructure_WC (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    hA.transcendentalSubstructure.WC =
      (ratBilinFormToComplex hℚ hℂ Q).orthogonal
        (algebraicSubstructure hℚ hℂ hs p).WC := by
  rw [RationalHodgeSubstructure.WC_def, transcendentalSubstructure_WQ,
    RationalHodgeSubstructure.WC_def, algebraicSubstructure_WQ]
  exact rationalToComplexSubmodule_orthogonal_eq_of_isCompl hℚ hℂ
    hA.isCompl_rationalHodgeClasses_orthogonal
    hA.disjoint_complex_rationalHodgeClasses_orthogonal

/-- The transcendental substructure is contained in the primitive orthogonal substructure `ℓ^⊥`. -/
theorem transcendentalSubstructure_le_primitiveSubstructure
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    hA.transcendentalSubstructure ≤ hA.primitiveSubstructure := by
  rw [RationalHodgeSubstructure.le_def, transcendentalSubstructure_WQ, primitiveSubstructure_WQ]
  exact LinearMap.BilinForm.orthogonal_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hA.mem_rationalHodgeClasses)

/-- **Rational algebraic–transcendental decomposition**:
`Vℚ = Hg^p(H) ⊕ T(H)`. -/
theorem isCompl_algebraicSubstructure_WQ_transcendentalSubstructure_WQ
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    IsCompl (algebraicSubstructure hℚ hℂ hs p).WQ hA.transcendentalSubstructure.WQ := by
  rw [algebraicSubstructure_WQ, transcendentalSubstructure_WQ]
  exact hA.isCompl_rationalHodgeClasses_orthogonal

/-- **Lattice-level algebraic–transcendental decomposition**:
`algebraicSubstructure` and `transcendentalSubstructure` are complements in
`RationalHodgeSubstructure hℚ hs`. -/
theorem isCompl_algebraicSubstructure_transcendentalSubstructure
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    IsCompl (algebraicSubstructure hℚ hℂ hs p) hA.transcendentalSubstructure :=
  RationalHodgeSubstructure.isCompl_iff_WQ.mpr
    hA.isCompl_algebraicSubstructure_WQ_transcendentalSubstructure_WQ

/-- **Complex algebraic–transcendental decomposition**:
`Vℂ = Hg^p(H)ℂ ⊕ T(H)ℂ`. -/
theorem isCompl_algebraicSubstructure_WC_transcendentalSubstructure_WC
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    IsCompl (algebraicSubstructure hℚ hℂ hs p).WC hA.transcendentalSubstructure.WC := by
  refine ⟨?_, ?_⟩
  · rw [transcendentalSubstructure_WC, RationalHodgeSubstructure.WC_def, algebraicSubstructure_WQ]
    exact hA.disjoint_complex_rationalHodgeClasses_orthogonal
  · rw [codisjoint_iff, RationalHodgeSubstructure.WC_def, RationalHodgeSubstructure.WC_def,
      ← rationalToComplexSubmodule_sup,
      hA.isCompl_algebraicSubstructure_WQ_transcendentalSubstructure_WQ.sup_eq_top,
      rationalToComplexSubmodule_top]

/-- **The transcendental substructure carries no nonzero rational `(p, p)`-Hodge classes**:
`Hg^p(T(H)) = ⊥`. -/
@[simp]
theorem rationalHodgeClasses_transcendentalSubstructure_eq_bot
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    rationalHodgeClasses
      (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
      hA.transcendentalSubstructure.hodgeStructure p = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ Subtype.ext ?_
  rw [mem_rationalHodgeClasses_iff, hA.transcendentalSubstructure.hodgeStructure_piece,
    Submodule.mem_comap] at hv
  have hsub : ((rationalToComplexSubmodule hℚ hℂ hA.transcendentalSubstructure.WQ).subtype
      (rationalToComplexMap
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
        (integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ) v)) =
      rationalToComplexMap hℚ ιℂ v.1 := by
    rw [← rationalMapToComplex_subtype hℚ hℂ hA.transcendentalSubstructure.WQ,
      rationalMapToComplex_rationalToComplexMap, Submodule.coe_subtype]
  rw [hsub] at hv
  have hv_alg : v.1 ∈ (algebraicSubstructure hℚ hℂ hs p).WQ := by
    rw [algebraicSubstructure_WQ, mem_rationalHodgeClasses_iff]
    exact hv
  exact Submodule.disjoint_def.mp
    hA.isCompl_algebraicSubstructure_WQ_transcendentalSubstructure_WQ.disjoint v.1 hv_alg v.2

/-- Every non-`(p, p)` Hodge component `H^{q, 2p - q}` (`q ≠ p`) lies entirely inside the
complexification of `transcendentalSubstructure`. -/
theorem piece_le_transcendentalSubstructure_WC (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    {q : ℤ} (hqp : q ≠ p) :
    hs.piece q ≤ hA.transcendentalSubstructure.WC := by
  rw [transcendentalSubstructure_WC]
  exact piece_le_complex_orthogonal_of_le_piece hℚ hℂ hn hA.orthogonal_F
    (algebraicSubstructure_WC_le_piece hℚ hℂ hs p) hqp

/-- For every `q ≠ p`, `T(H)ℂ ⊓ H^{q, 2p - q} = H^{q, 2p - q}`. -/
@[simp]
theorem transcendentalSubstructure_WC_inf_piece_of_ne (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    {q : ℤ} (hqp : q ≠ p) :
    hA.transcendentalSubstructure.WC ⊓ hs.piece q = hs.piece q :=
  inf_eq_right.mpr (hA.piece_le_transcendentalSubstructure_WC hqp)

/-- For every `q ≠ p`, `h^{q, 2p - q}(T(H)) = h^{q, 2p - q}(H)`. -/
theorem transcendentalSubstructure_hodgeNumber_of_ne (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    {q : ℤ} (hqp : q ≠ p) :
    hA.transcendentalSubstructure.hodgeStructure.hodgeNumber q = hs.hodgeNumber q := by
  rw [HodgeStructureOn.hodgeNumber_def, HodgeStructureOn.hodgeNumber_def,
    hA.transcendentalSubstructure.hodgeStructure_piece]
  let e : ↥((hs.piece q).comap
      (rationalToComplexSubmodule hℚ hℂ hA.transcendentalSubstructure.WQ).subtype) ≃ₗ[ℂ]
      ↥(hs.piece q) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hA.transcendentalSubstructure.WC_def ▸
        hA.piece_le_transcendentalSubstructure_WC hqp y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq

/-- Additive Hodge-number formula in degree `(p, p)`:
`h^{p, p}(T(H)) + ρ_p(H) = h^{p, p}(H)`. -/
theorem transcendentalSubstructure_hodgeNumber_self_add_picardRank
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    hA.transcendentalSubstructure.hodgeStructure.hodgeNumber p + picardRank hℚ hℂ hs p =
      hs.hodgeNumber p := by
  have : FiniteDimensional ℂ Vℂ :=
    Module.Finite.equiv (rationalToComplexLinearEquiv hℚ hℂ)
  have hsup := (algebraicSubstructure hℚ hℂ hs p).isSubstructure.piece_eq_sup
    hA.transcendentalSubstructure.isSubstructure
    hA.isCompl_algebraicSubstructure_WC_transcendentalSubstructure_WC p
  rw [algebraicSubstructure_WC_inf_piece_self] at hsup
  have hdisj : Disjoint (algebraicSubstructure hℚ hℂ hs p).WC
      (hA.transcendentalSubstructure.WC ⊓ hs.piece p) :=
    hA.isCompl_algebraicSubstructure_WC_transcendentalSubstructure_WC.disjoint.mono_right
      inf_le_left
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (algebraicSubstructure hℚ hℂ hs p).WC (hA.transcendentalSubstructure.WC ⊓ hs.piece p)
  rw [← hsup, hdisj.eq_bot, finrank_bot, add_zero, finrank_algebraicSubstructure_WC] at hdim
  have hTdim : Module.finrank ℂ ↥(hA.transcendentalSubstructure.WC ⊓ hs.piece p) =
      hA.transcendentalSubstructure.hodgeStructure.hodgeNumber p := by
    rw [HodgeStructureOn.hodgeNumber_def, hA.transcendentalSubstructure.hodgeStructure_piece,
      ← hA.transcendentalSubstructure.WC_def]
    let e : ↥(hA.transcendentalSubstructure.WC ⊓ hs.piece p) ≃ₗ[ℂ]
        ↥((hs.piece p).comap hA.transcendentalSubstructure.WC.subtype) :=
      { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun y ↦ ⟨y.1.1, ⟨y.1.2, y.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e.finrank_eq
  rw [hs.hodgeNumber_def]
  omega

/-- Subtraction form of the transcendental `(p, p)`-Hodge number:
`h^{p, p}(T(H)) = h^{p, p}(H) - ρ_p(H)`. -/
theorem transcendentalSubstructure_hodgeNumber_self
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    hA.transcendentalSubstructure.hodgeStructure.hodgeNumber p =
      hs.hodgeNumber p - picardRank hℚ hℂ hs p := by
  have h := hA.transcendentalSubstructure_hodgeNumber_self_add_picardRank
  omega

/-- **Polarization of the transcendental Hodge substructure**: `(-1)^p • Q` restricted to `T(H)`
is a rational polarization of `T(H)`. -/
theorem isRatPolarization_transcendentalSubstructure
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    IsRatPolarization
      (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
      hA.transcendentalSubstructure.hodgeStructure
      (((p.negOnePow : ℚ) • Q).restrict hA.transcendentalSubstructure.WQ) := by
  let f : hA.transcendentalSubstructure.WQ →ₗ[ℚ] hA.primitiveSubstructure.WQ :=
    Submodule.inclusion hA.transcendentalSubstructure_le_primitiveSubstructure
  have hf_inj : Function.Injective f :=
    Submodule.inclusion_injective hA.transcendentalSubstructure_le_primitiveSubstructure
  have hsub : rationalMapToComplex
      (isBaseChange_integralSubmoduleToRational hℚ hA.primitiveSubstructure.WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.primitiveSubstructure.WQ)
      hℚ hℂ hA.primitiveSubstructure.WQ.subtype ∘ₗ
      rationalMapToComplex
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToRational hℚ hA.primitiveSubstructure.WQ)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.primitiveSubstructure.WQ) f =
      (rationalToComplexSubmodule hℚ hℂ hA.transcendentalSubstructure.WQ).subtype := by
    rw [← rationalMapToComplex_comp,
      show hA.primitiveSubstructure.WQ.subtype ∘ₗ f = hA.transcendentalSubstructure.WQ.subtype by
        ext; rfl,
      rationalMapToComplex_subtype]
  have hf_morph : HodgeStructureOn.IsMorphism
      hA.transcendentalSubstructure.hodgeStructure
      hA.primitiveSubstructure.hodgeStructure
      (rationalMapToComplex
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToRational hℚ hA.primitiveSubstructure.WQ)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.primitiveSubstructure.WQ) f) := by
    refine ⟨fun x ↦ ?_, fun q ↦ ?_⟩
    · simpa only [latticeConjugation_toEquiv_apply] using
        rationalMapToComplex_commutes_conj _ _ _ _ f x
    · rintro _ ⟨x, hx, rfl⟩
      rw [hA.transcendentalSubstructure.hodgeStructure_F] at hx
      have hx' : (x : Vℂ) ∈ hs.F q := hx
      rw [hA.primitiveSubstructure.hodgeStructure_F, Submodule.mem_comap,
        ← rationalMapToComplex_subtype hℚ hℂ hA.primitiveSubstructure.WQ,
        ← LinearMap.comp_apply, hsub]
      exact hx'
  have hcomp_form :
      (((p.negOnePow : ℚ) • Q).restrict hA.primitiveSubstructure.WQ).comp f f =
        ((p.negOnePow : ℚ) • Q).restrict hA.transcendentalSubstructure.WQ := by
    ext x y
    rfl
  rw [← hcomp_form]
  exact hA.isRatPolarization_primitiveSubstructure.comp hf_inj hf_morph

/-- Bundled rational polarization `((p.negOnePow : ℚ) • Q)|_{T(H)}` on
`transcendentalSubstructure`. -/
noncomputable def transcendentalPolarization (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    RatPolarization
      (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
      hA.transcendentalSubstructure.hodgeStructure :=
  ⟨((p.negOnePow : ℚ) • Q).restrict hA.transcendentalSubstructure.WQ,
    hA.isRatPolarization_transcendentalSubstructure⟩

/-- The underlying rational bilinear form of `hA.transcendentalPolarization` is
`((p.negOnePow : ℚ) • Q).restrict hA.transcendentalSubstructure.WQ`. -/
@[simp]
theorem transcendentalPolarization_S (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    hA.transcendentalPolarization.S =
      ((p.negOnePow : ℚ) • Q).restrict hA.transcendentalSubstructure.WQ := by
  rfl

end FiniteDim

end IsAmpleHodgePairing

end Transcendental

/-! ### Concrete `[Nontrivial]` witnesses for `IsAmpleHodgePairing` -/

section AmpleWitnesses

open IsBaseChange

/-- Rank-`2` weight-`0` pure Hodge structure `ℤ(0) ⊕ ℤ(0)` on `(ℤ × ℤ, ℂ × ℂ)`. -/
noncomputable def tateZeroProd :
    HodgeStructure
      (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap) (-2 * (0 : ℤ)) :=
  (tate 0).prod (tate 0)
    (latticeConjugation_prodMap_toEquiv_apply
      isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)

/-- Unfolding identity for `tateZeroProd`. -/
theorem tateZeroProd_def :
    tateZeroProd =
      (tate 0).prod (tate 0)
        (latticeConjugation_prodMap_toEquiv_apply
          isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap) := by
  rfl

/-- Rank-`2` weight-`2` pure Hodge structure `ℤ(-1) ⊕ ℤ(-1)` on `(ℤ × ℤ, ℂ × ℂ)`. -/
noncomputable def tateNegOneProd :
    HodgeStructure
      (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap) (-2 * (-1 : ℤ)) :=
  (tate (-1)).prod (tate (-1))
    (latticeConjugation_prodMap_toEquiv_apply
      isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)

/-- Unfolding identity for `tateNegOneProd`. -/
theorem tateNegOneProd_def :
    tateNegOneProd =
      (tate (-1)).prod (tate (-1))
        (latticeConjugation_prodMap_toEquiv_apply
          isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap) := by
  rfl

/-- Positive-definite symmetric bilinear form `Q((x₁, x₂), (y₁, y₂)) = x₁ y₁ + x₂ y₂` on
`ℚ × ℚ`. -/
def tateEuclideanForm : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.BilinForm.prod (LinearMap.mul ℚ ℚ) (LinearMap.mul ℚ ℚ)

/-- Unfolding identity for `tateEuclideanForm`. -/
theorem tateEuclideanForm_def :
    tateEuclideanForm = LinearMap.BilinForm.prod (LinearMap.mul ℚ ℚ) (LinearMap.mul ℚ ℚ) := by
  rfl

/-- Coordinatewise evaluation of `tateEuclideanForm`. -/
@[simp, grind =]
theorem tateEuclideanForm_apply (x y : ℚ × ℚ) :
    tateEuclideanForm x y = x.1 * y.1 + x.2 * y.2 := by
  rw [tateEuclideanForm_def, LinearMap.BilinForm.prod_apply]
  simp

/-- Signature `(1, -1)` symmetric bilinear form `Q((x₁, x₂), (y₁, y₂)) = x₁ y₁ - x₂ y₂` on
`ℚ × ℚ`. -/
def tateHyperbolicForm : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.BilinForm.prod (LinearMap.mul ℚ ℚ) (-LinearMap.mul ℚ ℚ)

/-- Unfolding identity for `tateHyperbolicForm`. -/
theorem tateHyperbolicForm_def :
    tateHyperbolicForm = LinearMap.BilinForm.prod (LinearMap.mul ℚ ℚ) (-LinearMap.mul ℚ ℚ) := by
  rfl

/-- Coordinatewise evaluation of `tateHyperbolicForm`. -/
@[simp, grind =]
theorem tateHyperbolicForm_apply (x y : ℚ × ℚ) :
    tateHyperbolicForm x y = x.1 * y.1 - x.2 * y.2 := by
  rw [tateHyperbolicForm_def, LinearMap.BilinForm.prod_apply]
  simp [sub_eq_add_neg]

private theorem rationalToComplexMap_tateProd_apply (v : ℚ × ℚ) :
    rationalToComplexMap
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
        (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
      (tateLatticeMap.prodMap tateLatticeMap) v = ((v.1 : ℂ), (v.2 : ℂ)) := by
  have huniq :
      rationalToComplexLinearEquiv
        (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
          (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
        (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
          isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap) (1 ⊗ₜ[ℚ] v) =
      ((v.1 : ℂ), (v.2 : ℂ)) := by
    induction v using
        (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
          (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ)).inductionOn with
    | tmul z =>
      rw [rationalToComplexLinearEquiv_one_tmul_ι]
      ext <;> simp [tateLatticeMap]
    | smul q x hx =>
      have hq : (1 : ℂ) ⊗ₜ[ℚ] (q • x) = (q : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] x) := by
        rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ q]; rfl
      rw [hq, map_smul, hx]
      ext <;> simp
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, hx, hy]
      ext <;> simp
  rw [← rationalToComplexLinearEquiv_one_tmul
    (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
      (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
    (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
      isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)]
  exact huniq

private theorem ratBilinFormToComplex_tateEuclideanForm_apply (u w : ℂ × ℂ) :
    ratBilinFormToComplex
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
        (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
      tateEuclideanForm u w = u.1 * w.1 + u.2 * w.2 := by
  let B : LinearMap.BilinForm ℂ (ℂ × ℂ) :=
    LinearMap.BilinForm.prod (LinearMap.mul ℂ ℂ) (LinearMap.mul ℂ ℂ)
  have hB : B = ratBilinFormToComplex
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
        (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
      tateEuclideanForm := by
    refine ratBilinFormToComplex_unique _ _ tateEuclideanForm B fun x y ↦ ?_
    rw [rationalToComplexLinearEquiv_one_tmul, rationalToComplexLinearEquiv_one_tmul,
      rationalToComplexMap_tateProd_apply, rationalToComplexMap_tateProd_apply]
    simp [B, LinearMap.BilinForm.prod_apply]
  rw [← hB]
  simp [B, LinearMap.BilinForm.prod_apply]

private theorem ratBilinFormToComplex_tateHyperbolicForm_apply (u w : ℂ × ℂ) :
    ratBilinFormToComplex
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
        (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
      tateHyperbolicForm u w = u.1 * w.1 - u.2 * w.2 := by
  let B : LinearMap.BilinForm ℂ (ℂ × ℂ) :=
    LinearMap.BilinForm.prod (LinearMap.mul ℂ ℂ) (-LinearMap.mul ℂ ℂ)
  have hB : B = ratBilinFormToComplex
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
        (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
      tateHyperbolicForm := by
    refine ratBilinFormToComplex_unique _ _ tateHyperbolicForm B fun x y ↦ ?_
    rw [rationalToComplexLinearEquiv_one_tmul, rationalToComplexLinearEquiv_one_tmul,
      rationalToComplexMap_tateProd_apply, rationalToComplexMap_tateProd_apply]
    simp [B, LinearMap.BilinForm.prod_apply, sub_eq_add_neg]
  rw [← hB]
  simp [B, LinearMap.BilinForm.prod_apply, sub_eq_add_neg]

private theorem tateProd_orthogonal_F (m p : ℤ) (hn : -2 * m = 2 * p) (hm : m = -p)
    (Q : LinearMap.BilinForm ℚ (ℚ × ℚ)) :
    ∀ q, ∀ x ∈ ((tate m).prod (tate m)
        (latticeConjugation_prodMap_toEquiv_apply
          isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)).F q,
      ∀ y ∈ ((tate m).prod (tate m)
        (latticeConjugation_prodMap_toEquiv_apply
          isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)).F (-2 * m + 1 - q),
      ratBilinFormToComplex
        (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
          (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
        (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
          isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
        Q x y = 0 := by
  subst hm
  intro q x hx y hy
  rcases le_or_gt q p with hq | hq
  · have hy0 : y = 0 := by
      rw [HodgeStructureOn.prod_F, Submodule.mem_prod] at hy
      have hbot : (tate (-p)).F (-2 * (-p) + 1 - q) = ⊥ := by
        rw [tate_F]
        exact ite_eq_right (by omega)
      rw [hbot, Submodule.mem_bot, Submodule.mem_bot] at hy
      exact Prod.ext hy.1 hy.2
    rw [hy0, map_zero]
  · have hx0 : x = 0 := by
      rw [HodgeStructureOn.prod_F, Submodule.mem_prod] at hx
      have hbot : (tate (-p)).F q = ⊥ := by
        rw [tate_F]
        exact ite_eq_right (by omega)
      rw [hbot, Submodule.mem_bot, Submodule.mem_bot] at hx
      exact Prod.ext hx.1 hx.2
    rw [hx0, LinearMap.map_zero₂]

/-- Positive `[Nontrivial]` witness in weight `0` (`p = 0`): `(tateZeroProd, tateEuclideanForm,
(1, 0))` satisfies `IsAmpleHodgePairing`, as `(-1)^0 • Q = +Q` restricts to a positive
polarization on `(1, 0)^⊥`. -/
theorem isAmpleHodgePairing_tateZeroProd :
    IsAmpleHodgePairing
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
        (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
      tateZeroProd (p := 0) (by decide) tateEuclideanForm (1, 0) := by
  have hQsymm : tateEuclideanForm.IsSymm :=
    { eq := fun x y ↦ by simp [mul_comm] }
  have hQorth : ∀ q, ∀ x ∈ tateZeroProd.F q, ∀ y ∈ tateZeroProd.F (2 * 0 + 1 - q),
      ratBilinFormToComplex
        (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
          (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
        (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
          isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
        tateEuclideanForm x y = 0 := by
    simpa [tateZeroProd_def] using tateProd_orthogonal_F 0 0 (by decide) rfl tateEuclideanForm
  have hℓ : ((1 : ℚ), (0 : ℚ)) ∈ rationalHodgeClasses
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
        (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
      tateZeroProd 0 := by
    rw [mem_rationalHodgeClasses_iff, rationalToComplexMap_tateProd_apply]
    simp [tateZeroProd_def]
  have hpos : 0 < tateEuclideanForm (1, 0) (1, 0) := by
    simp
  refine ⟨hQsymm, hQorth, hℓ, hpos, ?_⟩
  let P := primitiveOrthogonalSubstructure
    (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
      (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
    (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
      isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
    tateZeroProd (by decide) tateEuclideanForm hQorth hℓ hpos.ne'
  have hmemP : ∀ v : ℚ × ℚ, v ∈ P.WQ ↔ v.1 = 0 := fun v ↦ by
    rw [primitiveOrthogonalSubstructure_WQ]
    change (∀ u ∈ (ℚ ∙ ((1 : ℚ), (0 : ℚ))), tateEuclideanForm u v = 0) ↔ v.1 = 0
    refine ⟨fun hv ↦ ?_, fun hv0 u hu ↦ ?_⟩
    · have h1 := hv (1, 0) (Submodule.mem_span_singleton_self _)
      simpa using h1
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      simp [hv0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    change (((0 : ℤ).negOnePow : ℚ) • tateEuclideanForm) y.1 x.1 =
      ((-2 * (0 : ℤ)).negOnePow : ℤ) * (((0 : ℤ).negOnePow : ℚ) • tateEuclideanForm) x.1 y.1
    simp [mul_comm]
  · refine ⟨fun x hx ↦ Subtype.ext ?_, fun y hy ↦ Subtype.ext ?_⟩
    · have hx1 : x.1.1 = 0 := (hmemP x.1).mp x.2
      have hpair := hx ⟨(0, 1), (hmemP (0, 1)).mpr rfl⟩
      change (((0 : ℤ).negOnePow : ℚ) • tateEuclideanForm) x.1 (0, 1) = 0 at hpair
      have hx2 : x.1.2 = 0 := by simpa [hx1] using hpair
      exact Prod.ext hx1 hx2
    · have hy1 : y.1.1 = 0 := (hmemP y.1).mp y.2
      have hpair := hy ⟨(0, 1), (hmemP (0, 1)).mpr rfl⟩
      change (((0 : ℤ).negOnePow : ℚ) • tateEuclideanForm) (0, 1) y.1 = 0 at hpair
      have hy2 : y.1.2 = 0 := by simpa [hy1] using hpair
      exact Prod.ext hy1 hy2
  · intro q x hx y hy
    rw [ratBilinFormToComplex_restrict, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply, ratBilinFormToComplex_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [P.hodgeStructure_F] at hx hy
    rw [hQorth q x.1 hx y.1 hy, mul_zero]
  · intro q x hx hx0
    rw [P.hodgeStructure_piece, Submodule.mem_comap] at hx
    rcases eq_or_ne q 0 with rfl | hq0
    · have hxWC : x.1 ∈ P.WC := P.WC_def.symm ▸ x.2
      rw [primitiveOrthogonalSubstructure_WC, rationalToComplexSubmodule_span_singleton,
        rationalToComplexMap_tateProd_apply] at hxWC
      have hpair0 := hxWC (1, 0) (by simp)
      rw [ratBilinFormToComplex_tateEuclideanForm_apply] at hpair0
      have hx1 : x.1.1 = 0 := by
        simp only [one_mul, zero_mul, add_zero] at hpair0
        exact hpair0
      have hx2_ne : x.1.2 ≠ 0 := fun h2 ↦ hx0 (Subtype.ext (Prod.ext hx1 h2))
      rw [show 2 * (0 : ℤ) - -2 * 0 = 0 by decide, zpow_zero, one_mul,
        ratBilinFormToComplex_restrict, LinearMap.BilinForm.restrict_apply,
        LinearMap.domRestrict_apply, coe_latticeConj_integralSubmoduleToComplex,
        ratBilinFormToComplex_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_eq_mul, ratBilinFormToComplex_tateEuclideanForm_apply]
      have hconj : latticeConj
          (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
            isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap) x.1 =
          (starRingEnd ℂ x.1.1, starRingEnd ℂ x.1.2) := by
        rw [latticeConj_prodMap isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap,
          latticeConj_tateLatticeMap, latticeConj_tateLatticeMap]
      rw [hconj, hx1]
      simpa [Complex.mul_conj] using Complex.normSq_pos.mpr hx2_ne
    · have hbot : tateZeroProd.piece q = ⊥ := by
        simp [tateZeroProd_def, tate_piece, hq0]
      rw [Submodule.coe_subtype, hbot, Submodule.mem_bot] at hx
      exact absurd (Subtype.ext hx) hx0

/-- Sign-sharpness witness in weight `0` (`p = 0`): `(tateZeroProd, tateHyperbolicForm, (1, 0))`
fails `IsAmpleHodgePairing` because `tateHyperbolicForm (0, 1) (0, 1) = -1 < 0` on
`(0, 1) ∈ (1, 0)^⊥`. -/
theorem not_isAmpleHodgePairing_tateZeroProd_hyperbolic :
    ¬ IsAmpleHodgePairing
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
        (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
      tateZeroProd (p := 0) (by decide) tateHyperbolicForm (1, 0) := by
  intro hA
  have h01 : ((0 : ℚ), (1 : ℚ)) ∈ rationalHodgeClasses
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
        (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
      tateZeroProd 0 := by
    rw [mem_rationalHodgeClasses_iff, rationalToComplexMap_tateProd_apply]
    simp [tateZeroProd_def]
  have hpos := hA.self_pos_of_mem_rationalHodgeClasses_of_orthogonal Even.zero h01
    (by simp) (by simp)
  norm_num at hpos

/-- Negative `[Nontrivial]` witness: `(tateZeroProd, tateHyperbolicForm, (0, 1))` fails
`IsAmpleHodgePairing` because `tateHyperbolicForm (0, 1) (0, 1) = -1 ≤ 0`. -/
theorem not_isAmpleHodgePairing_tateZeroProd_snd :
    ¬ IsAmpleHodgePairing
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
        (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
      tateZeroProd (p := 0) (by decide) tateHyperbolicForm (0, 1) := by
  intro hA
  have hpos := hA.self_pos
  norm_num at hpos

/-- Positive `[Nontrivial]` witness in weight `2` (`p = 1`): `(tateNegOneProd, tateHyperbolicForm,
(1, 0))` satisfies `IsAmpleHodgePairing`, as `(-1)^1 • Q = -Q` flips the `(1, -1)` signature to
positive definite on `(1, 0)^⊥`. -/
theorem isAmpleHodgePairing_tateNegOneProd :
    IsAmpleHodgePairing
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
        (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
      tateNegOneProd (p := 1) (by decide) tateHyperbolicForm (1, 0) := by
  have hQsymm : tateHyperbolicForm.IsSymm :=
    { eq := fun x y ↦ by simp [mul_comm] }
  have hQorth : ∀ q, ∀ x ∈ tateNegOneProd.F q, ∀ y ∈ tateNegOneProd.F (2 * 1 + 1 - q),
      ratBilinFormToComplex
        (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
          (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
        (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
          isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
        tateHyperbolicForm x y = 0 := by
    simpa [tateNegOneProd_def] using tateProd_orthogonal_F (-1) 1 (by decide) rfl tateHyperbolicForm
  have hℓ : ((1 : ℚ), (0 : ℚ)) ∈ rationalHodgeClasses
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
        (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
      tateNegOneProd 1 := by
    rw [mem_rationalHodgeClasses_iff, rationalToComplexMap_tateProd_apply]
    simp [tateNegOneProd_def]
  have hpos : 0 < tateHyperbolicForm (1, 0) (1, 0) := by
    simp
  refine ⟨hQsymm, hQorth, hℓ, hpos, ?_⟩
  let P := primitiveOrthogonalSubstructure
    (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
      (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
    (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
      isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)
    tateNegOneProd (by decide) tateHyperbolicForm hQorth hℓ hpos.ne'
  have hmemP : ∀ v : ℚ × ℚ, v ∈ P.WQ ↔ v.1 = 0 := fun v ↦ by
    rw [primitiveOrthogonalSubstructure_WQ]
    change (∀ u ∈ (ℚ ∙ ((1 : ℚ), (0 : ℚ))), tateHyperbolicForm u v = 0) ↔ v.1 = 0
    refine ⟨fun hv ↦ ?_, fun hv0 u hu ↦ ?_⟩
    · have h1 := hv (1, 0) (Submodule.mem_span_singleton_self _)
      simpa using h1
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      simp [hv0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    change (((1 : ℤ).negOnePow : ℚ) • tateHyperbolicForm) y.1 x.1 =
      ((-2 * (-1 : ℤ)).negOnePow : ℤ) *
        (((1 : ℤ).negOnePow : ℚ) • tateHyperbolicForm) x.1 y.1
    simp [mul_comm]
  · refine ⟨fun x hx ↦ Subtype.ext ?_, fun y hy ↦ Subtype.ext ?_⟩
    · have hx1 : x.1.1 = 0 := (hmemP x.1).mp x.2
      have hpair := hx ⟨(0, 1), (hmemP (0, 1)).mpr rfl⟩
      change (((1 : ℤ).negOnePow : ℚ) • tateHyperbolicForm) x.1 (0, 1) = 0 at hpair
      have hx2 : x.1.2 = 0 := by simpa [hx1] using hpair
      exact Prod.ext hx1 hx2
    · have hy1 : y.1.1 = 0 := (hmemP y.1).mp y.2
      have hpair := hy ⟨(0, 1), (hmemP (0, 1)).mpr rfl⟩
      change (((1 : ℤ).negOnePow : ℚ) • tateHyperbolicForm) (0, 1) y.1 = 0 at hpair
      have hy2 : y.1.2 = 0 := by simpa [hy1] using hpair
      exact Prod.ext hy1 hy2
  · intro q x hx y hy
    rw [ratBilinFormToComplex_restrict, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply, ratBilinFormToComplex_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [P.hodgeStructure_F] at hx hy
    rw [hQorth q x.1 hx y.1 hy, mul_zero]
  · intro q x hx hx0
    rw [P.hodgeStructure_piece, Submodule.mem_comap] at hx
    rcases eq_or_ne q 1 with rfl | hq1
    · have hxWC : x.1 ∈ P.WC := P.WC_def.symm ▸ x.2
      rw [primitiveOrthogonalSubstructure_WC, rationalToComplexSubmodule_span_singleton,
        rationalToComplexMap_tateProd_apply] at hxWC
      have hpair0 := hxWC (1, 0) (by simp)
      rw [ratBilinFormToComplex_tateHyperbolicForm_apply] at hpair0
      have hx1 : x.1.1 = 0 := by
        simp only [one_mul, zero_mul, sub_zero] at hpair0
        exact hpair0
      have hx2_ne : x.1.2 ≠ 0 := fun h2 ↦ hx0 (Subtype.ext (Prod.ext hx1 h2))
      rw [show 2 * (1 : ℤ) - -2 * (-1 : ℤ) = 0 by decide, zpow_zero, one_mul,
        ratBilinFormToComplex_restrict, LinearMap.BilinForm.restrict_apply,
        LinearMap.domRestrict_apply, coe_latticeConj_integralSubmoduleToComplex,
        ratBilinFormToComplex_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_eq_mul, ratBilinFormToComplex_tateHyperbolicForm_apply]
      have hconj : latticeConj
          (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
            isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap) x.1 =
          (starRingEnd ℂ x.1.1, starRingEnd ℂ x.1.2) := by
        rw [latticeConj_prodMap isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap,
          latticeConj_tateLatticeMap, latticeConj_tateLatticeMap]
      rw [hconj, hx1]
      simpa [Complex.mul_conj] using Complex.normSq_pos.mpr hx2_ne
    · have hbot : tateNegOneProd.piece q = ⊥ := by
        simp [tateNegOneProd_def, tate_piece, hq1]
      rw [Submodule.coe_subtype, hbot, Submodule.mem_bot] at hx
      exact absurd (Subtype.ext hx) hx0

end AmpleWitnesses

end PaperLib.AlgebraicGeometry.HodgeStructure
