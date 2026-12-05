module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.Algebra.Homology.SpectralSequence.Comparison
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Comparison
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Convergence
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing
public import TauCeti.Algebra.Homology.SpectralSequence.Reindex

/-!
# Spectral Sequence Convergence, Stabilization, and Five-Term Exact Sequence

Convergence theory, finite-step stabilization, edge morphisms, low-degree five-term and seven-term
exact sequences, two-row (Wang) long exact sequences, `E_2`-collapse identities, and the
Zeeman/Eilenberg-Moore comparison theorem for cohomological spectral sequences in an arbitrary
abelian category `C`, proved under standard Lean axioms on top of `CategoryTheory.SpectralSequence`
and TauCeti's spectral sequence library.

## Main declarations
* `CohomSpectralSeq`, `HomSpectralSeq`, `HomSpectralSeq.toCohom`, `CohomSpectralSeq.toHom`.
* `IsFirstQuadrant`, `FirstQuadrantStabilizes`, `eInftyPage`, `firstQuadrantPageXIsoEInfty`.
* `gradedPiece`, `ConvergesToFiltered`, `filtrationGradedPieceIsoPageX`,
  `finiteFiltration_firstQuadrantStabilizes`.
* `edgeHomBase`, `edgeHomFiber`, `lowDegree_fiveTerm_exact`, `lowDegree_sevenTerm_exact`.
* `IsConcentratedInTwoRows`, `twoRowGap_longExact_wang`, `twoRow_longExact_wang`.
* `CollapsesAt`, `collapseAtTwoGradedIso`, `collapseAtTwo_gradedIso`, `singleRowCollapseIso`,
  `singleColumnCollapseIso`, `collapseAtTwo_finrank_eq`.
* `FilteredConvergenceHom`, `comparison_iso_of_page_iso`.
-/

public section

open CategoryTheory Limits

namespace Algebra.SpectralConvergence

universe u v

/-! ### 0. Internal exactness, subobject, and homology helpers -/

section Helpers

variable {C : Type u} [Category.{v} C] [Abelian C]
private lemma exact_of_epi_precomp {X₀ X₁ X₂ X₃ : C} (e : X₀ ⟶ X₁) [Epi e]
    {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk (e ≫ f) g (by rw [Category.assoc, w, comp_zero])).Exact :=
  let φ : ShortComplex.mk (e ≫ f) g (by rw [Category.assoc, w, comp_zero]) ⟶
      ShortComplex.mk f g w := { τ₁ := e, τ₂ := 𝟙 X₂, τ₃ := 𝟙 X₃ }
  have : Epi φ.τ₁ := inferInstanceAs (Epi e)
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 X₂))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 X₃))
  (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr h

private lemma exact_of_comp_mono {X₁ X₂ X₃ X₄ : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    (m : X₃ ⟶ X₄) [Mono m] {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk f (g ≫ m) (by rw [reassoc_of% w, zero_comp])).Exact :=
  let φ : ShortComplex.mk f g w ⟶ ShortComplex.mk f (g ≫ m) (by rw [reassoc_of% w, zero_comp]) :=
    { τ₁ := 𝟙 X₁, τ₂ := 𝟙 X₂, τ₃ := m }
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 X₁))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 X₂))
  have : Mono φ.τ₃ := inferInstanceAs (Mono m)
  (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp h

private lemma exact_of_eq {X₁ X₂ X₃ : C} {f f' : X₁ ⟶ X₂} {g g' : X₂ ⟶ X₃}
    {w : f ≫ g = 0} {w' : f' ≫ g' = 0} (hf : f = f') (hg : g = g')
    (h : (ShortComplex.mk f g w).Exact) : (ShortComplex.mk f' g' w').Exact := by
  subst hf; subst hg; exact h

private noncomputable def isoOfEqTop {X : C} {P : Subobject X} (hP : P = ⊤) : (P : C) ≅ X :=
  have : IsIso P.arrow := (Subobject.isIso_arrow_iff_eq_top P).mpr hP
  asIso P.arrow

private lemma isZero_of_eq_bot {X : C} {P : Subobject X} (hP : P = ⊥) : IsZero (P : C) :=
  hP ▸ IsZero.of_iso (isZero_zero C) Subobject.botCoeIsoZero

omit [Abelian C] in
private lemma arrow_comp_isoOfEqTop_inv {X : C} {P Q : Subobject X} (hPQ : P ≤ Q) (hQ : Q = ⊤) :
    P.arrow ≫ (isoOfEqTop hQ).inv = Subobject.ofLE P Q hPQ := by
  rw [← cancel_mono Q.arrow, Category.assoc]
  have h1 : (isoOfEqTop hQ).inv ≫ Q.arrow = 𝟙 X := (isoOfEqTop hQ).inv_hom_id
  rw [h1, Category.comp_id, Subobject.ofLE_arrow]

private noncomputable def homologyIsoOfZeroD {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex C c) (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
    (h1 : K.d i j = 0) (h2 : K.d j k = 0) : K.homology j ≅ K.X j :=
  (K.isoHomologyπ i j hi h1).symm ≪≫ K.iCyclesIso j k hk h2
end Helpers

/-! ### 1. Cohomological and homological spectral sequences and reindexing -/

/-- A cohomological spectral sequence starting on page `r₀ : ℤ` (`d_r` of bidegree `(r, 1 - r)`). -/
abbrev CohomSpectralSeq (C : Type u) [Category.{v} C] [Abelian C] (r₀ : ℤ) :=
  CategoryTheory.CohomologicalSpectralSequence C r₀

/-- A homological spectral sequence starting on page `r₀ : ℤ` (`d_r` of bidegree `(-r, r - 1)`). -/
abbrev HomSpectralSeq (C : Type u) [Category.{v} C] [Abelian C] (r₀ : ℤ) :=
  CategoryTheory.SpectralSequence C (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) r₀

/-- The involutive bidegree negation `(p, q) ↦ (-p, -q)`. -/
@[expose] def homToCohomBidegreeEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun pq := (-pq.1, -pq.2); invFun pq := (-pq.1, -pq.2)
  left_inv pq := by ext <;> dsimp <;> lia
  right_inv pq := by ext <;> dsimp <;> lia

@[simp] lemma homToCohomBidegreeEquiv_apply (pq : ℤ × ℤ) :
    homToCohomBidegreeEquiv pq = (-pq.1, -pq.2) := rfl

@[simp] lemma homToCohomBidegreeEquiv_symm_apply (pq : ℤ × ℤ) :
    homToCohomBidegreeEquiv.symm pq = (-pq.1, -pq.2) := rfl

lemma homToCohomBidegreeEquiv_rel_iff (r : ℤ) (i j : ℤ × ℤ) :
    (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel i j ↔
      (ComplexShape.up' (⟨-(r + 0), r + 0 - 1⟩ : ℤ × ℤ)).Rel
        (homToCohomBidegreeEquiv i) (homToCohomBidegreeEquiv j) := by
  obtain ⟨p, q⟩ := i; obtain ⟨p', q'⟩ := j
  simp only [ComplexShape.up', homToCohomBidegreeEquiv_apply, Prod.mk_add_mk, Prod.mk.injEq]; lia

lemma cohomToHomBidegreeEquiv_rel_iff (r : ℤ) (i j : ℤ × ℤ) :
    (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).Rel i j ↔
      (ComplexShape.up' (⟨r + 0, 1 - (r + 0)⟩ : ℤ × ℤ)).Rel
        (homToCohomBidegreeEquiv i) (homToCohomBidegreeEquiv j) := by
  obtain ⟨p, q⟩ := i; obtain ⟨p', q'⟩ := j
  simp only [ComplexShape.up', homToCohomBidegreeEquiv_apply, Prod.mk_add_mk, Prod.mk.injEq]; lia

section Reindex

variable {C : Type u} [Category.{v} C] [Abelian C] {r₀ : ℤ}

/-- Reindex a homological spectral sequence into a cohomological one via `(p, q) ↦ (-p, -q)`. -/
@[expose] noncomputable def HomSpectralSeq.toCohom (E : HomSpectralSeq C r₀) :
    CohomSpectralSeq C r₀ :=
  E.reindex 0 homToCohomBidegreeEquiv homToCohomBidegreeEquiv_rel_iff (by lia)

/-- Reindex a cohomological spectral sequence into a homological one via `(p, q) ↦ (-p, -q)`. -/
@[expose] noncomputable def CohomSpectralSeq.toHom (E : CohomSpectralSeq C r₀) :
    HomSpectralSeq C r₀ :=
  E.reindex 0 homToCohomBidegreeEquiv cohomToHomBidegreeEquiv_rel_iff (by lia)

/-- Canonical isomorphism `(E.toCohom.page r).X (p, q) ≅ (E.page r).X (-p, -q)`. -/
noncomputable def HomSpectralSeq.toCohomPageXIso (E : HomSpectralSeq C r₀) (r : ℤ) (hr : r₀ ≤ r)
    (p q : ℤ) : (E.toCohom.page r hr).X (p, q) ≅ (E.page r (by lia)).X (-p, -q) :=
  CategoryTheory.SpectralSequence.reindexPageXIso 0 homToCohomBidegreeEquiv
    homToCohomBidegreeEquiv_rel_iff (by lia) E r r hr (add_zero r) (p, q) (-p, -q) rfl

/-- Canonical isomorphism `(E.toHom.page r).X (p, q) ≅ (E.page r).X (-p, -q)`. -/
noncomputable def CohomSpectralSeq.toHomPageXIso (E : CohomSpectralSeq C r₀) (r : ℤ) (hr : r₀ ≤ r)
    (p q : ℤ) : (E.toHom.page r hr).X (p, q) ≅ (E.page r (by lia)).X (-p, -q) :=
  CategoryTheory.SpectralSequence.reindexPageXIso 0 homToCohomBidegreeEquiv
    cohomToHomBidegreeEquiv_rel_iff (by lia) E r r hr (add_zero r) (p, q) (-p, -q) rfl

lemma prodComm_cohom_rel_iff (r : ℤ) (i j : ℤ × ℤ) :
    (ComplexShape.up' (⟨1 - r, r⟩ : ℤ × ℤ)).Rel i j ↔
      (ComplexShape.up' (⟨r + 0, 1 - (r + 0)⟩ : ℤ × ℤ)).Rel
        (Equiv.prodComm ℤ ℤ i) (Equiv.prodComm ℤ ℤ j) := by
  obtain ⟨q, p⟩ := i; obtain ⟨q', p'⟩ := j
  simp only [ComplexShape.up', Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk_add_mk,
    Prod.mk.injEq]; lia

/-- Reindex a cohomological spectral sequence along `Equiv.prodComm ℤ ℤ`. -/
@[expose] noncomputable def CohomSpectralSeq.swapBidegree (E : CohomSpectralSeq C r₀) :
    CategoryTheory.SpectralSequence C (fun r ↦ ComplexShape.up' (⟨1 - r, r⟩ : ℤ × ℤ)) r₀ :=
  E.reindex 0 (Equiv.prodComm ℤ ℤ) prodComm_cohom_rel_iff (by lia)

/-- Reindexing isomorphism bridging `CochainComplex.spectralSequence` via `Equiv.prodComm ℤ ℤ`. -/
noncomputable def filtrationSpectralSequenceSwapPageXIso {K : CochainComplex C ℤ}
    (F : ℤ → Subobject K) (hF : Monotone F) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (((CochainComplex.spectralSequence (CochainComplex.filtrationFunctor F hF)).reindex 0
      (Equiv.prodComm ℤ ℤ) prodComm_cohom_rel_iff (by lia)).page r hr).X (q, p) ≅
      ((CochainComplex.spectralSequence (CochainComplex.filtrationFunctor F hF)).page r
        (by lia)).X (p, q) :=
  CategoryTheory.SpectralSequence.reindexPageXIso 0 (Equiv.prodComm ℤ ℤ) prodComm_cohom_rel_iff
    (by lia) (CochainComplex.spectralSequence (CochainComplex.filtrationFunctor F hF)) r r hr
    (add_zero r) (q, p) (p, q) rfl
end Reindex

/-! ### 2. First-quadrant vanishing, finite-step stabilization, and `E_∞` -/

section Stabilization

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A cohomological spectral sequence `E` starting on page `r₀` is **first-quadrant** if all
entries `(p, q)` with `p < 0` or `q < 0` vanish on the initial page `r₀`. -/
@[expose] def IsFirstQuadrant {r₀ : ℤ} (E : CohomSpectralSeq C r₀) : Prop :=
  ∀ p q : ℤ, p < 0 ∨ q < 0 → Limits.IsZero ((E.page r₀ le_rfl).X (p, q))

lemma IsFirstQuadrant_iff {r₀ : ℤ} (E : CohomSpectralSeq C r₀) :
    IsFirstQuadrant E ↔ ∀ p q : ℤ, p < 0 ∨ q < 0 → Limits.IsZero ((E.page r₀ le_rfl).X (p, q)) :=
  Iff.rfl

lemma IsFirstQuadrant.isZero_page_X {r₀ : ℤ} {E : CohomSpectralSeq C r₀} (hE : IsFirstQuadrant E)
    {r : ℤ} (hr : r₀ ≤ r) {p q : ℤ} (hpq : p < 0 ∨ q < 0) :
    Limits.IsZero ((E.page r hr).X (p, q)) :=
  E.isZero_page_X_of_le le_rfl (hE p q hpq) r hr

/-- Every neighbor joined to `pq` by a differential on page
`s ≥ max r₀ (max (pq.1 + 1) (pq.2 + 2))` vanishes in a first-quadrant spectral sequence. -/
lemma IsFirstQuadrant.isZero_neighbor_of_bound {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    (hE : IsFirstQuadrant E) (pq : ℤ × ℤ) (s : ℤ)
    (hs : max r₀ (max (pq.1 + 1) (pq.2 + 2)) ≤ s) (pq' : ℤ × ℤ)
    (hrel : (ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).Rel pq pq' ∨
      (ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).Rel pq' pq) :
    Limits.IsZero ((E.page (max r₀ (max (pq.1 + 1) (pq.2 + 2))) (le_max_left _ _)).X pq') := by
  obtain ⟨p', q'⟩ := pq'; refine hE.isZero_page_X (le_max_left _ _) ?_
  rcases hrel with hrel | hrel
  · have hq : pq.2 + (1 - s) = q' := congrArg Prod.snd hrel; right; lia
  · have hp : p' + s = pq.1 := congrArg Prod.fst hrel; left; lia

/-- A cohomological spectral sequence `E` **stabilizes** if at every bidegree `pq : ℤ × ℤ` there
exists a threshold page `R ≥ r₀` on which every object connected to `pq` by a differential of any
later page `s ≥ R` vanishes. -/
@[expose] def FirstQuadrantStabilizes {r₀ : ℤ} (E : CohomSpectralSeq C r₀) : Prop :=
  ∀ pq : ℤ × ℤ, ∃ (R : ℤ) (hR : r₀ ≤ R), ∀ s : ℤ, R ≤ s → ∀ pq' : ℤ × ℤ,
    ((ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).Rel pq pq' ∨
      (ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).Rel pq' pq) →
    Limits.IsZero ((E.page R hR).X pq')

lemma FirstQuadrantStabilizes_iff {r₀ : ℤ} (E : CohomSpectralSeq C r₀) :
    FirstQuadrantStabilizes E ↔
      ∀ pq : ℤ × ℤ, ∃ (R : ℤ) (hR : r₀ ≤ R), ∀ s : ℤ, R ≤ s → ∀ pq' : ℤ × ℤ,
        ((ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).Rel pq pq' ∨
          (ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).Rel pq' pq) →
        Limits.IsZero ((E.page R hR).X pq') := Iff.rfl

/-- Every first-quadrant cohomological spectral sequence stabilizes at every bidegree `pq`, with
explicit stabilization threshold `R = max r₀ (max (pq.1 + 1) (pq.2 + 2))`. -/
theorem IsFirstQuadrant.firstQuadrantStabilizes {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    (hE : IsFirstQuadrant E) : FirstQuadrantStabilizes E :=
  fun pq ↦ ⟨max r₀ (max (pq.1 + 1) (pq.2 + 2)), le_max_left _ _, hE.isZero_neighbor_of_bound pq⟩

/-- A chosen stabilization page `R ≥ r₀` at bidegree `pq` for a stabilizing spectral sequence. -/
noncomputable def FirstQuadrantStabilizes.stabilizationPage {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    (h : FirstQuadrantStabilizes E) (pq : ℤ × ℤ) : ℤ := (h pq).choose

lemma FirstQuadrantStabilizes.le_stabilizationPage {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    (h : FirstQuadrantStabilizes E) (pq : ℤ × ℤ) : r₀ ≤ h.stabilizationPage pq :=
  (h pq).choose_spec.choose

lemma FirstQuadrantStabilizes.isZero_neighbor {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    (h : FirstQuadrantStabilizes E) (pq : ℤ × ℤ) (s : ℤ) (hs : h.stabilizationPage pq ≤ s)
    (pq' : ℤ × ℤ)
    (hrel : (ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).Rel pq pq' ∨
      (ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).Rel pq' pq) :
    Limits.IsZero ((E.page (h.stabilizationPage pq) (h.le_stabilizationPage pq)).X pq') :=
  (h pq).choose_spec.choose_spec s hs pq' hrel

/-- Stabilization isomorphism from page `r ≥ h.stabilizationPage pq` to the stabilization page. -/
noncomputable def FirstQuadrantStabilizes.pageXIsoOfLE {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    (h : FirstQuadrantStabilizes E) (pq : ℤ × ℤ) (r : ℤ) (hr : h.stabilizationPage pq ≤ r) :
    (E.page r ((h.le_stabilizationPage pq).trans hr)).X pq ≅
      (E.page (h.stabilizationPage pq) (h.le_stabilizationPage pq)).X pq :=
  E.pageXIsoOfLEOfIsZero (h.le_stabilizationPage pq) (h.isZero_neighbor pq) r hr

/-- Stabilization isomorphism between any two pages `r₁, r₂ ≥ h.stabilizationPage pq`. -/
noncomputable def FirstQuadrantStabilizes.pageXIsoBetween {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    (h : FirstQuadrantStabilizes E) (pq : ℤ × ℤ) (r₁ r₂ : ℤ)
    (hr₁ : h.stabilizationPage pq ≤ r₁) (hr₂ : h.stabilizationPage pq ≤ r₂) :
    (E.page r₁ ((h.le_stabilizationPage pq).trans hr₁)).X pq ≅
      (E.page r₂ ((h.le_stabilizationPage pq).trans hr₂)).X pq :=
  h.pageXIsoOfLE pq r₁ hr₁ ≪≫ (h.pageXIsoOfLE pq r₂ hr₂).symm

lemma FirstQuadrantStabilizes.page_d_eq_zero {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    (h : FirstQuadrantStabilizes E) (pq : ℤ × ℤ) (s : ℤ) (hs : h.stabilizationPage pq ≤ s)
    {i j : ℤ × ℤ} (hij : i = pq ∨ j = pq) :
    (E.page s ((h.le_stabilizationPage pq).trans hs)).d i j = 0 :=
  E.page_d_eq_zero_of_forall_isZero (h.le_stabilizationPage pq) (h.isZero_neighbor pq) s hs hij

/-- The limit object `E_∞^{p,q}` of a stabilizing cohomological spectral sequence `E`. -/
@[expose] noncomputable def eInftyPage {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    (h : FirstQuadrantStabilizes E) (p q : ℤ) : C :=
  (E.page (h.stabilizationPage (p, q)) (h.le_stabilizationPage (p, q))).X (p, q)

lemma eInftyPage_def {r₀ : ℤ} {E : CohomSpectralSeq C r₀} (h : FirstQuadrantStabilizes E)
    (p q : ℤ) :
    eInftyPage h p q =
      (E.page (h.stabilizationPage (p, q)) (h.le_stabilizationPage (p, q))).X (p, q) := rfl

/-- Identification of `(E.page r hr).X (p, q)` with `eInftyPage h p q` for `r ≥ R`. -/
noncomputable def eInftyPageIsoOfLE {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    (h : FirstQuadrantStabilizes E) (p q r : ℤ) (hr : h.stabilizationPage (p, q) ≤ r) :
    (E.page r ((h.le_stabilizationPage (p, q)).trans hr)).X (p, q) ≅ eInftyPage h p q :=
  h.pageXIsoOfLE (p, q) r hr

@[simp] lemma eInftyPageIsoOfLE_stabilizationPage {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    (h : FirstQuadrantStabilizes E) (p q : ℤ) :
    eInftyPageIsoOfLE h p q (h.stabilizationPage (p, q)) le_rfl = Iso.refl _ :=
  E.pageXIsoOfLEOfIsZero_self _ _

/-- Identification `eInftyPage h₁ p q ≅ eInftyPage h₂ p q` between two stabilization proofs. -/
noncomputable def eInftyPageIsoOfStabilizes {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    (h₁ h₂ : FirstQuadrantStabilizes E) (p q : ℤ) : eInftyPage h₁ p q ≅ eInftyPage h₂ p q :=
  let R := max (h₁.stabilizationPage (p, q)) (h₂.stabilizationPage (p, q))
  (eInftyPageIsoOfLE h₁ p q R (le_max_left _ _)).symm ≪≫
    eInftyPageIsoOfLE h₂ p q R (le_max_right _ _)

/-- Explicit stabilization isomorphism `(E.page r _).X (p, q) ≅ E_∞^{p,q}` for first-quadrant
spectral sequences once `r ≥ max r₀ (max (p + 1) (q + 2))`. -/
noncomputable def firstQuadrantPageXIsoEInfty {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    (hE : IsFirstQuadrant E) (p q r : ℤ) (hr : max r₀ (max (p + 1) (q + 2)) ≤ r) :
    (E.page r ((le_max_left _ _).trans hr)).X (p, q) ≅
      eInftyPage hE.firstQuadrantStabilizes p q :=
  let R₁ := hE.firstQuadrantStabilizes.stabilizationPage (p, q); let R := max r R₁
  E.pageXIsoOfLEOfIsZero (le_max_left _ _) (hE.isZero_neighbor_of_bound (p, q)) r hr ≪≫
    (E.pageXIsoOfLEOfIsZero (le_max_left _ _) (hE.isZero_neighbor_of_bound (p, q)) R
      (hr.trans (le_max_left r R₁))).symm ≪≫
    eInftyPageIsoOfLE hE.firstQuadrantStabilizes p q R (le_max_right r R₁)
end Stabilization

/-! ### 3. Associated graded pieces and bounded decreasing filtration convergence -/

section Convergence

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The `p`-th associated graded piece `gr^p H^n = F^p H^n / F^{p+1} H^n` of a decreasing
filtration `F : ℤ → ∀ n : ℤ, Subobject (H n)` of a graded object `H : ℤ → C`. -/
@[expose] noncomputable def gradedPiece {H : ℤ → C} (F : ℤ → ∀ n : ℤ, Subobject (H n))
    (hF : ∀ n : ℤ, Antitone (F · n)) (p n : ℤ) : C :=
  Limits.cokernel (Subobject.ofLE (F (p + 1) n) (F p n) (hF n (Int.le_add_one le_rfl)))

lemma gradedPiece_def {H : ℤ → C} (F : ℤ → ∀ n : ℤ, Subobject (H n))
    (hF : ∀ n : ℤ, Antitone (F · n)) (p n : ℤ) :
    gradedPiece F hF p n =
      Limits.cokernel (Subobject.ofLE (F (p + 1) n) (F p n) (hF n (Int.le_add_one le_rfl))) := rfl

/-- The canonical projection `F^p H^n ⟶ gr^p H^n`. -/
@[expose] noncomputable def gradedPieceπ {H : ℤ → C} (F : ℤ → ∀ n : ℤ, Subobject (H n))
    (hF : ∀ n : ℤ, Antitone (F · n)) (p n : ℤ) : (F p n : C) ⟶ gradedPiece F hF p n :=
  cokernel.π (Subobject.ofLE (F (p + 1) n) (F p n) (hF n (Int.le_add_one le_rfl)))

instance epi_gradedPieceπ {H : ℤ → C} (F : ℤ → ∀ n : ℤ, Subobject (H n))
    (hF : ∀ n : ℤ, Antitone (F · n)) (p n : ℤ) : Epi (gradedPieceπ F hF p n) :=
  inferInstanceAs (Epi (cokernel.π _))

@[reassoc (attr := simp)] lemma ofLE_comp_gradedPieceπ {H : ℤ → C}
    (F : ℤ → ∀ n : ℤ, Subobject (H n)) (hF : ∀ n : ℤ, Antitone (F · n)) (p n : ℤ) :
    Subobject.ofLE (F (p + 1) n) (F p n) (hF n (Int.le_add_one le_rfl)) ≫
      gradedPieceπ F hF p n = 0 := cokernel.condition _

/-- Convergence `E_r^{p,q} ⇒ H^{p+q}` of a cohomological spectral sequence `E` to a graded
object `H : ℤ → C` equipped with a bounded decreasing filtration `F p n : Subobject (H n)`. -/
structure ConvergesToFiltered {r₀ : ℤ} (E : CohomSpectralSeq C r₀)
    (H : ℤ → C) (F : ℤ → ∀ n : ℤ, Subobject (H n)) where
  /-- The spectral sequence stabilizes at every bidegree. -/
  stabilizes : FirstQuadrantStabilizes E
  /-- The filtration on each `H n` is decreasing (`p ≤ p' → F p' n ≤ F p n`). -/
  antitone : ∀ n : ℤ, Antitone (F · n)
  /-- In each degree `n`, the filtration is exhaustive (`F a n = ⊤`) and Hausdorff (`F b n = ⊥`). -/
  bounded : ∀ n : ℤ, ∃ a b : ℤ, F a n = ⊤ ∧ F b n = ⊥
  /-- Identification of the `p`-th graded piece of `H^{p+q}` with `E_∞^{p,q}`. -/
  gradedIso (p q : ℤ) : gradedPiece F antitone p (p + q) ≅ eInftyPage stabilizes p q

/-- When `F (p + 1) n = ⊥`, `gradedPieceπ` identifies `gr^p H^n` with `F^p H^n`. -/
noncomputable def gradedPieceIsoOfEqBot {H : ℤ → C} (F : ℤ → ∀ n : ℤ, Subobject (H n))
    (hF : ∀ n : ℤ, Antitone (F · n)) (p n : ℤ) (hbot : F (p + 1) n = ⊥) :
    gradedPiece F hF p n ≅ (F p n : C) :=
  have : IsIso (gradedPieceπ F hF p n) := cokernel.π_of_zero ((isZero_of_eq_bot hbot).eq_of_src _ _)
  (asIso (gradedPieceπ F hF p n)).symm

@[reassoc (attr := simp)] lemma gradedPieceIsoOfEqBot_π_hom {H : ℤ → C}
    (F : ℤ → ∀ n : ℤ, Subobject (H n)) (hF : ∀ n : ℤ, Antitone (F · n)) (p n : ℤ)
    (hbot : F (p + 1) n = ⊥) :
    gradedPieceπ F hF p n ≫ (gradedPieceIsoOfEqBot F hF p n hbot).hom = 𝟙 (F p n : C) := by
  have : IsIso (gradedPieceπ F hF p n) := cokernel.π_of_zero ((isZero_of_eq_bot hbot).eq_of_src _ _)
  dsimp [gradedPieceIsoOfEqBot]; exact IsIso.hom_inv_id (gradedPieceπ F hF p n)

/-- When `F (p + 1) n = F p n`, the `p`-th graded piece `gr^p H^n` is zero. -/
lemma isZero_gradedPiece_of_eq {H : ℤ → C} (F : ℤ → ∀ n : ℤ, Subobject (H n))
    (hF : ∀ n : ℤ, Antitone (F · n)) (p n : ℤ) (heq : F (p + 1) n = F p n) :
    IsZero (gradedPiece F hF p n) := by
  have hi : IsIso (Subobject.ofLE (F (p + 1) n) (F p n) (hF n (Int.le_add_one le_rfl))) := by
    change IsIso (Subobject.isoOfEq _ _ heq).hom; infer_instance
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (gradedPieceπ F hF p n),
    ← cancel_epi (Subobject.ofLE (F (p + 1) n) (F p n) (hF n (Int.le_add_one le_rfl))),
    ofLE_comp_gradedPieceπ_assoc, zero_comp, comp_zero, comp_zero]

/-- The canonical short exact sequence `0 ⟶ F^{p+1} H^n ⟶ F^p H^n ⟶ gr^p H^n ⟶ 0`. -/
lemma filtration_shortExact {H : ℤ → C} (F : ℤ → ∀ n : ℤ, Subobject (H n))
    (hF : ∀ n : ℤ, Antitone (F · n)) (p n : ℤ) :
    (ShortComplex.mk (Subobject.ofLE (F (p + 1) n) (F p n) (hF n (Int.le_add_one le_rfl)))
      (gradedPieceπ F hF p n) (ofLE_comp_gradedPieceπ F hF p n)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    inferInstance inferInstance

/-- Bridge to TauCeti's finite-filtration convergence for an increasing filtration `F_inc`. -/
noncomputable def filtrationGradedPieceIsoPageX {K : CochainComplex C ℤ}
    (F_inc : ℤ → Subobject K) (hF_inc : Monotone F_inc) {a b : ℤ}
    (ha : F_inc a = ⊥) (hb : F_inc b = ⊤) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ)
    (hra : -p - 1 - r + 2 ≤ a) (hrb : b ≤ -p - 1 + r - 1) :
    cokernel ((CochainComplex.spectralObject
      (CochainComplex.filtrationFunctor F_inc hF_inc)).abutmentFiltrationMap (-p - 1) (p + q)) ≅
      ((CochainComplex.spectralSequence
        (CochainComplex.filtrationFunctor F_inc hF_inc)).page r hr).X (2 * p + q + 1, -p - 1) :=
  (CochainComplex.filtrationSpectralSequencePageXIsoGradedOfFinite F_inc hF_inc ha hb r hr
    (2 * p + q + 1, -p - 1) (by dsimp; lia) (by dsimp; lia) ≪≫
    eqToIso (by dsimp only; rw [show 2 * p + q + 1 + (-p - 1) = p + q by lia])).symm

/-- Every finite decreasing filtration `F : ℤ → Subobject K` (`F a = ⊥` and `F b = ⊤`) of a
cochain complex `K` induces a spectral sequence satisfying `FirstQuadrantStabilizes`. -/
theorem finiteFiltration_firstQuadrantStabilizes {K : CochainComplex C ℤ}
    (F : ℤ → Subobject K) (hF : Antitone F) {a b : ℤ} (ha : F a = ⊥) (hb : F b = ⊤) :
    FirstQuadrantStabilizes (CochainComplex.decreasingFiltrationSpectralSequence F hF) := by
  intro pq
  refine ⟨max 1 (max (a - pq.1) (pq.1 - b + 1)), le_max_left _ _, fun s hs pq' hrel ↦ ?_⟩
  have h1 : IsZero (((CochainComplex.decreasingFiltrationSpectralSequence F hF).page 1).X pq') := by
    refine IsZero.of_iso ?_
      (CochainComplex.decreasingFiltrationSpectralSequenceFirstPageXIso F hF pq'.1 pq'.2)
    have hpq' : a ≤ pq'.1 ∨ pq'.1 < b := by
      rcases hrel with hrel | hrel
      · have hp : pq.1 + s = pq'.1 := congrArg Prod.fst hrel; left; lia
      · have hp : pq'.1 + s = pq.1 := congrArg Prod.fst hrel; right; lia
    rcases hpq' with hle | hlt
    · exact (HomologicalComplex.homologyFunctor C _ (pq'.1 + pq'.2)).map_isZero
        (IsZero.of_epi (cokernel.π _) (isZero_of_eq_bot (le_bot_iff.mp ((hF hle).trans ha.le))))
    · have heq : F (pq'.1 + 1) = F pq'.1 :=
        (top_le_iff.mp (hb.ge.trans (hF (by lia)))).trans
          (top_le_iff.mp (hb.ge.trans (hF (by lia)))).symm
      have hi : IsIso (Subobject.ofLE (F (pq'.1 + 1)) (F pq'.1) (hF (by lia))) := by
        change IsIso (Subobject.isoOfEq _ _ heq).hom; infer_instance
      have hz : IsZero (cokernel (Subobject.ofLE (F (pq'.1 + 1)) (F pq'.1) (hF (by lia)))) := by
        rw [IsZero.iff_id_eq_zero, ← cancel_epi (cokernel.π _),
          ← cancel_epi (Subobject.ofLE (F (pq'.1 + 1)) (F pq'.1) (hF (by lia))),
          cokernel.condition_assoc, zero_comp, comp_zero, comp_zero]
      exact (HomologicalComplex.homologyFunctor C _ (pq'.1 + pq'.2)).map_isZero hz
  exact (CochainComplex.decreasingFiltrationSpectralSequence F hF).isZero_page_X_of_le
    le_rfl h1 _ (le_max_left _ _)

/-- In a converging spectral sequence, if `E_∞^{p, n - p} = 0` then `F (p + 1) n = F p n`. -/
lemma ConvergesToFiltered.filtration_eq_of_isZero_eInfty {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    {H : ℤ → C} {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (p n : ℤ) (hz : IsZero (eInftyPage hconv.stabilizes p (n - p))) : F (p + 1) n = F p n := by
  have hgr : IsZero (gradedPiece F hconv.antitone p n) := by
    have e := hconv.gradedIso p (n - p); rw [show p + (n - p) = n by lia] at e
    exact IsZero.of_iso hz e
  have : Epi (Subobject.ofLE (F (p + 1) n) (F p n) (hconv.antitone n (by lia))) :=
    Preadditive.epi_of_isZero_cokernel _ hgr
  have : IsIso (Subobject.ofLE (F (p + 1) n) (F p n) (hconv.antitone n (by lia))) :=
    isIso_of_mono_of_epi _
  exact le_antisymm (hconv.antitone n (by lia))
    (Subobject.le_of_comm (inv (Subobject.ofLE (F (p + 1) n) (F p n) (hconv.antitone n (by lia))))
      (by simp))

/-- If `E_∞^{p', n - p'} = 0` for all `p' < p`, then `F p n = ⊤`. -/
lemma ConvergesToFiltered.filtration_eq_top_of_isZero_lt {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    {H : ℤ → C} {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (n p : ℤ) (hz : ∀ p' : ℤ, p' < p → IsZero (eInftyPage hconv.stabilizes p' (n - p'))) :
    F p n = ⊤ := by
  obtain ⟨a, _, ha, _⟩ := hconv.bounded n
  by_cases hpa : p ≤ a
  · exact top_le_iff.mp (ha.ge.trans (hconv.antitone n hpa))
  · exact (Int.leInduction (motive := fun k _ ↦ k ≤ p → F k n = ⊤) (fun _ ↦ ha) (fun k _ ih hk ↦
      (hconv.filtration_eq_of_isZero_eInfty k n (hz k (by lia))).trans (ih (by lia)))
      p (by lia)) le_rfl

/-- If `E_∞^{p', n - p'} = 0` for all `p' ≥ p`, then `F p n = ⊥`. -/
lemma ConvergesToFiltered.filtration_eq_bot_of_isZero_ge {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    {H : ℤ → C} {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (n p : ℤ) (hz : ∀ p' : ℤ, p ≤ p' → IsZero (eInftyPage hconv.stabilizes p' (n - p'))) :
    F p n = ⊥ := by
  obtain ⟨_, b, _, hb⟩ := hconv.bounded n
  by_cases hbp : b ≤ p
  · exact le_bot_iff.mp ((hconv.antitone n hbp).trans hb.le)
  · refine (Int.leInductionDown (motive := fun k _ ↦ p ≤ k → F k n = ⊥) (fun _ ↦ hb)
      (fun k _ ih hk ↦ ?_) p (by lia)) le_rfl
    have heq := hconv.filtration_eq_of_isZero_eInfty (k - 1) n (hz (k - 1) (by lia))
    rw [show k - 1 + 1 = k by lia] at heq; exact heq.symm.trans (ih (by lia))

lemma ConvergesToFiltered.filtration_zero_eq_top {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    {H : ℤ → C} {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrant E) (n : ℤ) : F 0 n = ⊤ :=
  hconv.filtration_eq_top_of_isZero_lt n 0 fun p' hp' ↦
    hFQ.isZero_page_X (hconv.stabilizes.le_stabilizationPage (p', n - p')) (Or.inl hp')

lemma ConvergesToFiltered.filtration_succ_eq_bot {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    {H : ℤ → C} {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrant E) (n : ℤ) : F (n + 1) n = ⊥ :=
  hconv.filtration_eq_bot_of_isZero_ge n (n + 1) fun p' hp' ↦
    hFQ.isZero_page_X (hconv.stabilizes.le_stabilizationPage (p', n - p')) (Or.inr (by lia))

/-- In a converging first-quadrant spectral sequence, `(E.page r _).X (p, q) ≅ E_∞^{p, q}` once
`r ≥ max r₀ (max (p + 1) (q + 2))`. -/
noncomputable def ConvergesToFiltered.pageXIsoEInftyOfFirstQuadrant {r₀ : ℤ}
    {E : CohomSpectralSeq C r₀} {H : ℤ → C} {F : ℤ → ∀ n : ℤ, Subobject (H n)}
    (hconv : ConvergesToFiltered E H F) (hFQ : IsFirstQuadrant E) (p q r : ℤ)
    (hr : max r₀ (max (p + 1) (q + 2)) ≤ r) :
    (E.page r ((le_max_left _ _).trans hr)).X (p, q) ≅ eInftyPage hconv.stabilizes p q :=
  firstQuadrantPageXIsoEInfty hFQ p q r hr ≪≫
    eInftyPageIsoOfStabilizes hFQ.firstQuadrantStabilizes hconv.stabilizes p q

private lemma arrow_comp_isoOfEqTop_inv_gradedPieceπ {H : ℤ → C}
    (F : ℤ → ∀ n : ℤ, Subobject (H n)) (hF : ∀ n : ℤ, Antitone (F · n)) {p n : ℤ}
    (htop : F p n = ⊤) :
    (F (p + 1) n).arrow ≫ (isoOfEqTop htop).inv ≫ gradedPieceπ F hF p n = 0 := by
  rw [← Category.assoc, arrow_comp_isoOfEqTop_inv (hF n (Int.le_add_one le_rfl)) htop]
  exact ofLE_comp_gradedPieceπ F hF p n

private lemma exact_subobject_quot_of_eq_top {H : ℤ → C} (F : ℤ → ∀ n : ℤ, Subobject (H n))
    (hF : ∀ n : ℤ, Antitone (F · n)) {p n : ℤ} (htop : F p n = ⊤) :
    (ShortComplex.mk (F (p + 1) n).arrow ((isoOfEqTop htop).inv ≫ gradedPieceπ F hF p n)
      (arrow_comp_isoOfEqTop_inv_gradedPieceπ F hF htop)).Exact := by
  let e : ShortComplex.mk (F (p + 1) n).arrow ((isoOfEqTop htop).inv ≫ gradedPieceπ F hF p n)
        (arrow_comp_isoOfEqTop_inv_gradedPieceπ F hF htop) ≅
      ShortComplex.mk (Subobject.ofLE (F (p + 1) n) (F p n) (hF n (Int.le_add_one le_rfl)))
        (gradedPieceπ F hF p n) (ofLE_comp_gradedPieceπ F hF p n) :=
    ShortComplex.isoMk (Iso.refl _) (isoOfEqTop htop).symm (Iso.refl _)
      (by simpa using (arrow_comp_isoOfEqTop_inv (hF n (Int.le_add_one le_rfl)) htop).symm)
      (by simp)
  exact (ShortComplex.exact_iff_of_iso e).mpr (filtration_shortExact F hF p n).exact
end Convergence

/-! ### 4. First-quadrant page steps and horizontal/vertical edge morphisms -/

section EdgeMorphisms

variable {C : Type u} [Category.{v} C] [Abelian C]
lemma IsFirstQuadrant.page_d_from_base_eq_zero {E : CohomSpectralSeq C 2}
    (hFQ : IsFirstQuadrant E) (p r : ℤ) (hr : 2 ≤ r) (pq' : ℤ × ℤ) :
    (E.page r hr).d (p, 0) pq' = 0 := by
  by_cases hrel : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel (p, 0) pq'
  · have h2 : 0 + (1 - r) = pq'.2 := congrArg Prod.snd hrel
    exact E.page_d_eq_zero_of_le le_rfl (Or.inr (hFQ pq'.1 pq'.2 (Or.inr (by lia)))) r hr
  · exact (E.page r hr).shape (p, 0) pq' hrel

lemma IsFirstQuadrant.page_d_to_fiber_eq_zero {E : CohomSpectralSeq C 2}
    (hFQ : IsFirstQuadrant E) (q r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    (E.page r hr).d pq (0, q) = 0 := by
  by_cases hrel : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel pq (0, q)
  · have h1 : pq.1 + r = 0 := congrArg Prod.fst hrel
    exact E.page_d_eq_zero_of_le le_rfl (Or.inl (hFQ pq.1 pq.2 (Or.inl (by lia)))) r hr
  · exact (E.page r hr).shape pq (0, q) hrel

/-- One-step quotient map `E_r^{p, 0} ⟶ E_{r+1}^{p, 0}` on the horizontal axis (`r ≥ 2`). -/
noncomputable def basePageStep {E : CohomSpectralSeq C 2} (hFQ : IsFirstQuadrant E)
    (p r : ℤ) (hr : 2 ≤ r) : (E.page r hr).X (p, 0) ⟶ (E.page (r + 1) (by lia)).X (p, 0) :=
  (E.page r hr).pOpcycles (p, 0) ≫ ((E.page r hr).isoHomologyι (p, 0) ((p, 0) + (r, 1 - r))
    ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).next_eq' rfl)
    (hFQ.page_d_from_base_eq_zero p r hr _)).inv ≫ (E.iso r (r + 1) (p, 0) rfl hr).hom

instance epi_basePageStep {E : CohomSpectralSeq C 2} (hFQ : IsFirstQuadrant E)
    (p r : ℤ) (hr : 2 ≤ r) : Epi (basePageStep hFQ p r hr) := by
  dsimp [basePageStep]; infer_instance

/-- One-step inclusion map `E_{r+1}^{0, q} ⟶ E_r^{0, q}` on the vertical axis (`r ≥ 2`). -/
noncomputable def fiberPageStep {E : CohomSpectralSeq C 2} (hFQ : IsFirstQuadrant E)
    (q r : ℤ) (hr : 2 ≤ r) : (E.page (r + 1) (by lia)).X (0, q) ⟶ (E.page r hr).X (0, q) :=
  (E.iso r (r + 1) (0, q) rfl hr).inv ≫
    ((E.page r hr).isoHomologyπ (0 - r, q - (1 - r)) (0, q)
      ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev_eq' (Prod.ext (by dsimp; lia) (by dsimp; lia)))
      (hFQ.page_d_to_fiber_eq_zero q r hr _)).inv ≫ (E.page r hr).iCycles (0, q)

instance mono_fiberPageStep {E : CohomSpectralSeq C 2} (hFQ : IsFirstQuadrant E)
    (q r : ℤ) (hr : 2 ≤ r) : Mono (fiberPageStep hFQ q r hr) := by
  dsimp [fiberPageStep]; infer_instance

private lemma isIso_basePageStep_of_gt {E : CohomSpectralSeq C 2} (hFQ : IsFirstQuadrant E)
    (p r : ℤ) (hr : 2 ≤ r) (hpr : p < r) : IsIso (basePageStep hFQ p r hr) := by
  dsimp [basePageStep]
  have : IsIso ((E.page r hr).pOpcycles (p, 0)) :=
    (E.page r hr).isIso_pOpcycles (p - r, r - 1) (p, 0)
      ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev_eq' (Prod.ext (by dsimp; lia) (by dsimp; lia)))
      (E.page_d_eq_zero_of_le le_rfl (Or.inl (hFQ (p - r) (r - 1) (Or.inl (by lia)))) r hr)
  infer_instance

/-- Iterated quotient map `E_2^{p, 0} ⟶ E_{2 + k}^{p, 0}` on the horizontal axis. -/
noncomputable def basePageStepIter {E : CohomSpectralSeq C 2} (hFQ : IsFirstQuadrant E) (p : ℤ) :
    (k : ℕ) → (E.page 2 le_rfl).X (p, 0) ⟶ (E.page (2 + k) (by lia)).X (p, 0)
  | 0 => (E.pageXIsoOfEq (p, 0) 2 (2 + (0 : ℕ)) (by lia)).hom
  | k + 1 => basePageStepIter hFQ p k ≫ basePageStep hFQ p (2 + k) (by lia) ≫
      (E.pageXIsoOfEq (p, 0) (2 + k + 1) (2 + ((k + 1 : ℕ) : ℤ)) (by push_cast; lia)).hom

instance epi_basePageStepIter {E : CohomSpectralSeq C 2} (hFQ : IsFirstQuadrant E) (p : ℤ) :
    ∀ k : ℕ, Epi (basePageStepIter hFQ p k)
  | 0 => by dsimp [basePageStepIter]; infer_instance
  | k + 1 => by have := epi_basePageStepIter hFQ p k; dsimp [basePageStepIter]; infer_instance

/-- Iterated inclusion map `E_{2 + k}^{0, q} ⟶ E_2^{0, q}` on the vertical axis. -/
noncomputable def fiberPageStepIter {E : CohomSpectralSeq C 2} (hFQ : IsFirstQuadrant E) (q : ℤ) :
    (k : ℕ) → (E.page (2 + k) (by lia)).X (0, q) ⟶ (E.page 2 le_rfl).X (0, q)
  | 0 => (E.pageXIsoOfEq (0, q) (2 + (0 : ℕ)) 2 (by lia)).hom
  | k + 1 => (E.pageXIsoOfEq (0, q) (2 + ((k + 1 : ℕ) : ℤ)) (2 + k + 1) (by push_cast; lia)).hom ≫
      fiberPageStep hFQ q (2 + k) (by lia) ≫ fiberPageStepIter hFQ q k

instance mono_fiberPageStepIter {E : CohomSpectralSeq C 2} (hFQ : IsFirstQuadrant E) (q : ℤ) :
    ∀ k : ℕ, Mono (fiberPageStepIter hFQ q k)
  | 0 => by dsimp [fiberPageStepIter]; infer_instance
  | k + 1 => by have := mono_fiberPageStepIter hFQ q k; dsimp [fiberPageStepIter]; infer_instance

/-- The horizontal edge morphism `E_2^{n, 0} ⟶ H^n` (`n ≥ 0`). -/
noncomputable def edgeHomBase {E : CohomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrant E) (n : ℕ) : (E.page 2 le_rfl).X (n, 0) ⟶ H n :=
  basePageStepIter hFQ n n ≫ (hconv.pageXIsoEInftyOfFirstQuadrant hFQ n 0 (2 + n) (by lia)).hom ≫
    (hconv.gradedIso n 0).inv ≫ eqToHom (by rw [add_zero]) ≫
    (gradedPieceIsoOfEqBot F hconv.antitone n n (hconv.filtration_succ_eq_bot hFQ n)).hom ≫
    (F n n).arrow

/-- The vertical edge morphism `H^n ⟶ E_2^{0, n}` (`n ≥ 0`). -/
noncomputable def edgeHomFiber {E : CohomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrant E) (n : ℕ) : H n ⟶ (E.page 2 le_rfl).X (0, n) :=
  (isoOfEqTop (hconv.filtration_zero_eq_top hFQ n)).inv ≫ gradedPieceπ F hconv.antitone 0 n ≫
    eqToHom (by rw [zero_add]) ≫ (hconv.gradedIso 0 n).hom ≫
    (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 0 n (2 + n) (by lia)).inv ≫ fiberPageStepIter hFQ n n

/-- The canonical epimorphism `E_2^{n, 0} ↠ E_∞^{n, 0}` on the horizontal axis. -/
noncomputable def baseToEInfty {E : CohomSpectralSeq C 2} (hFQ : IsFirstQuadrant E)
    (hstab : FirstQuadrantStabilizes E) (n : ℕ) :
    (E.page 2 le_rfl).X (n, 0) ⟶ eInftyPage hstab n 0 :=
  basePageStepIter hFQ n n ≫ (firstQuadrantPageXIsoEInfty hFQ n 0 (2 + n) (by lia)).hom ≫
    (eInftyPageIsoOfStabilizes hFQ.firstQuadrantStabilizes hstab n 0).hom

instance epi_baseToEInfty {E : CohomSpectralSeq C 2} (hFQ : IsFirstQuadrant E)
    (hstab : FirstQuadrantStabilizes E) (n : ℕ) : Epi (baseToEInfty hFQ hstab n) := by
  dsimp [baseToEInfty]; infer_instance

/-- The canonical monomorphism `E_∞^{0, n} ↪ E_2^{0, n}` on the vertical axis. -/
noncomputable def eInftyToFiber {E : CohomSpectralSeq C 2} (hFQ : IsFirstQuadrant E)
    (hstab : FirstQuadrantStabilizes E) (n : ℕ) :
    eInftyPage hstab 0 n ⟶ (E.page 2 le_rfl).X (0, n) :=
  (eInftyPageIsoOfStabilizes hFQ.firstQuadrantStabilizes hstab 0 n).inv ≫
    (firstQuadrantPageXIsoEInfty hFQ 0 n (2 + n) (by lia)).inv ≫ fiberPageStepIter hFQ n n

instance mono_eInftyToFiber {E : CohomSpectralSeq C 2} (hFQ : IsFirstQuadrant E)
    (hstab : FirstQuadrantStabilizes E) (n : ℕ) : Mono (eInftyToFiber hFQ hstab n) := by
  dsimp [eInftyToFiber]; infer_instance

instance isIso_edgeHomBase_zero {E : CohomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrant E) : IsIso (edgeHomBase hconv hFQ 0) := by
  dsimp [edgeHomBase, basePageStepIter]
  have : IsIso (F 0 0).arrow :=
    (Subobject.isIso_arrow_iff_eq_top (F 0 0)).mpr (hconv.filtration_zero_eq_top hFQ 0)
  infer_instance

instance isIso_edgeHomFiber_zero {E : CohomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrant E) : IsIso (edgeHomFiber hconv hFQ 0) := by
  dsimp [edgeHomFiber, fiberPageStepIter]
  have : IsIso (gradedPieceπ F hconv.antitone 0 0) :=
    cokernel.π_of_zero ((isZero_of_eq_bot (hconv.filtration_succ_eq_bot hFQ 0)).eq_of_src _ _)
  infer_instance

instance mono_edgeHomBase_one {E : CohomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrant E) : Mono (edgeHomBase hconv hFQ 1) := by
  have : IsIso (basePageStep hFQ 1 2 le_rfl) := isIso_basePageStep_of_gt hFQ 1 2 le_rfl (by lia)
  dsimp [edgeHomBase, basePageStepIter]; infer_instance

@[reassoc (attr := simp)] lemma fiberPageStep_comp_d_two {E : CohomSpectralSeq C 2}
    (hFQ : IsFirstQuadrant E) (q : ℤ) :
    fiberPageStep hFQ q 2 le_rfl ≫ (E.page 2 le_rfl).d (0, q) (2, q - 1) = 0 := by
  dsimp [fiberPageStep]
  rw [Category.assoc, Category.assoc, (E.page 2 le_rfl).iCycles_d, comp_zero, comp_zero]

@[reassoc (attr := simp)] lemma d_two_comp_basePageStep {E : CohomSpectralSeq C 2}
    (hFQ : IsFirstQuadrant E) (p : ℤ) :
    (E.page 2 le_rfl).d (p - 2, 1) (p, 0) ≫ basePageStep hFQ p 2 le_rfl = 0 := by
  dsimp [basePageStep]; rw [(E.page 2 le_rfl).d_pOpcycles_assoc, zero_comp]

/-- Exactness of `0 ⟶ E_3^{0, q} ⟶ E_2^{0, q} ⟶[d_2] E_2^{2, q - 1}` at `E_2^{0, q}`. -/
theorem exact_fiberPageStep_d_two {E : CohomSpectralSeq C 2} (hFQ : IsFirstQuadrant E) (q : ℤ) :
    (ShortComplex.mk (fiberPageStep hFQ q 2 le_rfl) ((E.page 2 le_rfl).d (0, q) (2, q - 1))
      (fiberPageStep_comp_d_two hFQ q)).Exact := by
  let e : (E.page 3 (by lia)).X (0, q) ≅ (E.page 2 le_rfl).cycles (0, q) :=
    (E.iso 2 3 (0, q) rfl le_rfl).symm ≪≫
      ((E.page 2 le_rfl).isoHomologyπ (0 - 2, q - (1 - 2)) (0, q)
        ((ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev_eq' (Prod.ext rfl (by dsimp; lia)))
        (hFQ.page_d_to_fiber_eq_zero q 2 le_rfl _)).symm
  exact ShortComplex.exact_of_f_is_kernel _ (IsLimit.ofIsoLimit ((E.page 2 le_rfl).cyclesIsKernel
    (0, q) (2, q - 1) ((ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next_eq'
      (Prod.ext rfl (by dsimp; lia)))) (Fork.ext e.symm (by simp [e, fiberPageStep])))

/-- Exactness of `E_2^{p - 2, 1} ⟶[d_2] E_2^{p, 0} ⟶ E_3^{p, 0} ⟶ 0` at `E_2^{p, 0}`. -/
theorem exact_d_two_basePageStep {E : CohomSpectralSeq C 2} (hFQ : IsFirstQuadrant E) (p : ℤ) :
    (ShortComplex.mk ((E.page 2 le_rfl).d (p - 2, 1) (p, 0)) (basePageStep hFQ p 2 le_rfl)
      (d_two_comp_basePageStep hFQ p)).Exact := by
  let e : (E.page 2 le_rfl).opcycles (p, 0) ≅ (E.page 3 (by lia)).X (p, 0) :=
    ((E.page 2 le_rfl).isoHomologyι (p, 0) ((p, 0) + (2, 1 - 2))
      ((ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next_eq' rfl)
      (hFQ.page_d_from_base_eq_zero p 2 le_rfl _)).symm ≪≫ E.iso 2 3 (p, 0) rfl le_rfl
  exact ShortComplex.exact_of_g_is_cokernel _ (IsColimit.ofIsoColimit
    ((E.page 2 le_rfl).opcyclesIsCokernel (p - 2, 1) (p, 0)
      ((ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev_eq' (Prod.ext (by dsimp; lia) rfl)))
    (Cofork.ext e (by simp [e, basePageStep])))
end EdgeMorphisms

/-! ### 5. Low-degree five-term and seven-term exact sequences -/

section FiveTerm

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The intermediate filtration object `F^1 H^2 = ker(H^2 ⟶ E_2^{0, 2})` appearing in the
seven-term exact sequence. -/
noncomputable def kerEdgeFiberTwo {E : CohomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (_hconv : ConvergesToFiltered E H F) : C :=
  (F 1 2 : C)

/-- The canonical map `E_2^{2, 0} ⟶ F^1 H^2` into `F^1 H^2 = ker(H^2 ⟶ E_2^{0, 2})`. -/
noncomputable def edgeBaseTwoToF1 {E : CohomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrant E) : (E.page 2 le_rfl).X (2, 0) ⟶ (F 1 2 : C) :=
  basePageStep hFQ 2 2 le_rfl ≫
    (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 2 0 3 (by lia)).hom ≫
    (hconv.gradedIso 2 0).inv ≫ eqToHom (by norm_num) ≫
    (gradedPieceIsoOfEqBot F hconv.antitone 2 2 (hconv.filtration_succ_eq_bot hFQ 2)).hom ≫
    Subobject.ofLE (F 2 2) (F 1 2) (hconv.antitone 2 (by lia))

/-- The canonical map `F^1 H^2 ⟶ E_2^{1, 1}` in the seven-term exact sequence. -/
noncomputable def f1H2ToE2OneOne {E : CohomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrant E) : (F 1 2 : C) ⟶ (E.page 2 le_rfl).X (1, 1) :=
  gradedPieceπ F hconv.antitone 1 2 ≫ eqToHom (by norm_num) ≫ (hconv.gradedIso 1 1).hom ≫
    (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 1 1 3 (by lia)).inv ≫
    (E.iso 2 3 (1, 1) rfl le_rfl).inv ≫
    ((E.page 2 le_rfl).isoHomologyπ (-1, 2) (1, 1)
      ((ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev_eq' (Prod.ext rfl rfl))
      (E.page_d_eq_zero_of_le le_rfl (Or.inl (hFQ (-1) 2 (Or.inl (by lia)))) 2 le_rfl)).inv ≫
    (E.page 2 le_rfl).iCycles (1, 1)

/-- In a first-quadrant converging spectral sequence, `F^1 H^2` is the kernel of the vertical edge
morphism `edgeHomFiber hconv hFQ 2 : H^2 ⟶ E_2^{0, 2}`. -/
theorem exact_f1H2_edgeHomFiber_two {E : CohomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrant E) :
    (ShortComplex.mk (F 1 2).arrow (edgeHomFiber hconv hFQ 2) (by
      dsimp [edgeHomFiber]
      have h0 : (F 1 2).arrow ≫ (isoOfEqTop (hconv.filtration_zero_eq_top hFQ 2)).inv ≫
          gradedPieceπ F hconv.antitone 0 2 = 0 :=
        arrow_comp_isoOfEqTop_inv_gradedPieceπ F hconv.antitone (hconv.filtration_zero_eq_top hFQ 2)
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        Category.assoc (F 1 2).arrow, h0, zero_comp, zero_comp, zero_comp])).Exact := by
  let m : gradedPiece F hconv.antitone 0 2 ⟶ (E.page 2 le_rfl).X (0, 2) :=
    eqToHom (by rw [zero_add]) ≫ (hconv.gradedIso 0 2).hom ≫
      (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 0 2 (2 + (2 : ℕ)) (by lia)).inv ≫
      fiberPageStepIter hFQ 2 2
  have : Mono m := by dsimp [m]; infer_instance
  exact exact_of_eq rfl (by dsimp [edgeHomFiber, m]; simp only [Category.assoc])
    (exact_of_comp_mono m (exact_subobject_quot_of_eq_top F hconv.antitone
      (hconv.filtration_zero_eq_top hFQ 2)))

/-- Exactness of the low-degree **five-term exact sequence**
`0 ⟶ E_2^{1, 0} ⟶ H^1 ⟶ E_2^{0, 1} ⟶[d_2] E_2^{2, 0} ⟶ H^2`
for any first-quadrant cohomological spectral sequence `E_2^{p, q} ⇒ H^{p + q}` in an abelian
category `C`. -/
theorem lowDegree_fiveTerm_exact {E : CohomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrant E) :
    Mono (edgeHomBase hconv hFQ 1) ∧
      (∃ w₁ : edgeHomBase hconv hFQ 1 ≫ edgeHomFiber hconv hFQ 1 = 0,
        (ShortComplex.mk (edgeHomBase hconv hFQ 1) (edgeHomFiber hconv hFQ 1) w₁).Exact) ∧
      (∃ w₂ : edgeHomFiber hconv hFQ 1 ≫ (E.page 2 le_rfl).d (0, 1) (2, 0) = 0,
        (ShortComplex.mk (edgeHomFiber hconv hFQ 1) ((E.page 2 le_rfl).d (0, 1) (2, 0)) w₂).Exact) ∧
      (∃ w₃ : (E.page 2 le_rfl).d (0, 1) (2, 0) ≫ edgeHomBase hconv hFQ 2 = 0,
        (ShortComplex.mk ((E.page 2 le_rfl).d (0, 1) (2, 0))
          (edgeHomBase hconv hFQ 2) w₃).Exact) := by
  have : IsIso (basePageStep hFQ 1 2 le_rfl) := isIso_basePageStep_of_gt hFQ 1 2 le_rfl (by lia)
  have : IsIso (basePageStepIter hFQ 1 1) := by dsimp [basePageStepIter]; infer_instance
  let i1 : (E.page 2 le_rfl).X (1, 0) ⟶ (F 1 1 : C) :=
    basePageStepIter hFQ 1 1 ≫ (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 1 0 (2 + (1 : ℕ))
      (by lia)).hom ≫ (hconv.gradedIso 1 0).inv ≫ eqToHom (by norm_num) ≫
      (gradedPieceIsoOfEqBot F hconv.antitone 1 1 (hconv.filtration_succ_eq_bot hFQ 1)).hom
  have : Epi i1 := by dsimp [i1]; infer_instance
  let m1 : gradedPiece F hconv.antitone 0 1 ⟶ (E.page 2 le_rfl).X (0, 1) :=
    eqToHom (by rw [zero_add]) ≫ (hconv.gradedIso 0 1).hom ≫
      (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 0 1 (2 + (1 : ℕ)) (by lia)).inv ≫
      fiberPageStepIter hFQ 1 1
  have : Mono m1 := by dsimp [m1]; infer_instance
  have hbase1 : i1 ≫ (F 1 1).arrow = edgeHomBase hconv hFQ 1 := by
    dsimp [edgeHomBase, i1]; simp only [Category.assoc]
  have hfiber1 : ((isoOfEqTop (hconv.filtration_zero_eq_top hFQ 1)).inv ≫
      gradedPieceπ F hconv.antitone 0 1) ≫ m1 = edgeHomFiber hconv hFQ 1 := by
    dsimp [edgeHomFiber, m1]; simp only [Category.assoc]
  have hw1 : edgeHomBase hconv hFQ 1 ≫ edgeHomFiber hconv hFQ 1 = 0 := by
    have h0 : (F 1 1).arrow ≫ (isoOfEqTop (hconv.filtration_zero_eq_top hFQ 1)).inv ≫
        gradedPieceπ F hconv.antitone 0 1 = 0 :=
      arrow_comp_isoOfEqTop_inv_gradedPieceπ F hconv.antitone (hconv.filtration_zero_eq_top hFQ 1)
    rw [← hbase1, ← hfiber1, Category.assoc, ← Category.assoc (F 1 1).arrow, h0, zero_comp,
      comp_zero]
  have hex1 : (ShortComplex.mk (edgeHomBase hconv hFQ 1) (edgeHomFiber hconv hFQ 1) hw1).Exact :=
    exact_of_eq hbase1 hfiber1 (exact_of_epi_precomp i1 (exact_of_comp_mono m1
      (exact_subobject_quot_of_eq_top F hconv.antitone (hconv.filtration_zero_eq_top hFQ 1))))
  let p1 : H 1 ⟶ (E.page 3 (by lia)).X (0, 1) :=
    (isoOfEqTop (hconv.filtration_zero_eq_top hFQ 1)).inv ≫ gradedPieceπ F hconv.antitone 0 1 ≫
      eqToHom (by rw [zero_add]) ≫ (hconv.gradedIso 0 1).hom ≫
      (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 0 1 (2 + (1 : ℕ)) (by lia)).inv ≫
      (E.pageXIsoOfEq (0, 1) (2 + (1 : ℕ)) 3 (by lia)).hom
  have : Epi p1 := by dsimp [p1]; infer_instance
  have hfiber1_eq : p1 ≫ fiberPageStep hFQ 1 2 le_rfl = edgeHomFiber hconv hFQ 1 := by
    dsimp [edgeHomFiber, p1, fiberPageStepIter]; simp only [Category.assoc]
    change _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 _; rw [Category.comp_id]
  have hw2 : edgeHomFiber hconv hFQ 1 ≫ (E.page 2 le_rfl).d (0, 1) (2, 0) = 0 := by
    have h0 : fiberPageStep hFQ 1 2 le_rfl ≫ (E.page 2 le_rfl).d (0, 1) (2, 0) = 0 :=
      fiberPageStep_comp_d_two hFQ 1
    rw [← hfiber1_eq, Category.assoc, h0, comp_zero]
  have hex2 :
      (ShortComplex.mk (edgeHomFiber hconv hFQ 1) ((E.page 2 le_rfl).d (0, 1) (2, 0)) hw2).Exact :=
    exact_of_eq hfiber1_eq rfl (exact_of_epi_precomp p1 (exact_fiberPageStep_d_two hFQ 1))
  have : IsIso (basePageStep hFQ 2 3 (by lia)) := isIso_basePageStep_of_gt hFQ 2 3 (by lia) (by lia)
  let m2 : (E.page 3 (by lia)).X (2, 0) ⟶ H 2 :=
    basePageStep hFQ 2 3 (by lia) ≫ (E.pageXIsoOfEq (2, 0) (3 + 1) (2 + (2 : ℕ)) (by lia)).hom ≫
      (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 2 0 (2 + (2 : ℕ)) (by lia)).hom ≫
      (hconv.gradedIso 2 0).inv ≫ eqToHom (by norm_num) ≫
      (gradedPieceIsoOfEqBot F hconv.antitone 2 2 (hconv.filtration_succ_eq_bot hFQ 2)).hom ≫
      (F 2 2).arrow
  have : Mono m2 := by dsimp [m2]; infer_instance
  have hbase2_eq : basePageStep hFQ 2 2 le_rfl ≫ m2 = edgeHomBase hconv hFQ 2 := by
    dsimp [edgeHomBase, basePageStepIter, m2]; simp only [Category.assoc]
    change _ = 𝟙 _ ≫ basePageStep hFQ 2 2 le_rfl ≫ 𝟙 _ ≫ _; simp only [Category.id_comp]
  have hw3 : (E.page 2 le_rfl).d (0, 1) (2, 0) ≫ edgeHomBase hconv hFQ 2 = 0 := by
    have h0 : (E.page 2 le_rfl).d (0, 1) (2, 0) ≫ basePageStep hFQ 2 2 le_rfl = 0 :=
      d_two_comp_basePageStep hFQ 2
    rw [← hbase2_eq, ← Category.assoc, h0, zero_comp]
  have hex3 :
      (ShortComplex.mk ((E.page 2 le_rfl).d (0, 1) (2, 0)) (edgeHomBase hconv hFQ 2) hw3).Exact :=
    exact_of_eq rfl hbase2_eq (exact_of_comp_mono m2 (exact_d_two_basePageStep hFQ 2))
  exact ⟨mono_edgeHomBase_one hconv hFQ, ⟨hw1, hex1⟩, ⟨hw2, hex2⟩, ⟨hw3, hex3⟩⟩

/-- Exactness of the low-degree **seven-term exact sequence** extending the 5-term sequence through
`F^1 H^2 = ker(H^2 ⟶ E_2^{0, 2})` and `E_2^{1, 1} ⟶[d_2] E_2^{3, 0}`. -/
theorem lowDegree_sevenTerm_exact {E : CohomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrant E) :
    (∃ w₂₀ : (E.page 2 le_rfl).d (0, 1) (2, 0) ≫ edgeBaseTwoToF1 hconv hFQ = 0,
      (ShortComplex.mk ((E.page 2 le_rfl).d (0, 1) (2, 0)) (edgeBaseTwoToF1 hconv hFQ)
        w₂₀).Exact) ∧
    (∃ wF1 : edgeBaseTwoToF1 hconv hFQ ≫ f1H2ToE2OneOne hconv hFQ = 0,
      (ShortComplex.mk (edgeBaseTwoToF1 hconv hFQ) (f1H2ToE2OneOne hconv hFQ) wF1).Exact) ∧
    (∃ w11 : f1H2ToE2OneOne hconv hFQ ≫ (E.page 2 le_rfl).d (1, 1) (3, 0) = 0,
      (ShortComplex.mk (f1H2ToE2OneOne hconv hFQ) ((E.page 2 le_rfl).d (1, 1) (3, 0))
        w11).Exact) := by
  let mF1 : (E.page 3 (by lia)).X (2, 0) ⟶ (F 1 2 : C) :=
    (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 2 0 3 (by lia)).hom ≫ (hconv.gradedIso 2 0).inv ≫
      eqToHom (by norm_num) ≫
      (gradedPieceIsoOfEqBot F hconv.antitone 2 2 (hconv.filtration_succ_eq_bot hFQ 2)).hom ≫
      Subobject.ofLE (F 2 2) (F 1 2) (hconv.antitone 2 (by lia))
  have : Mono mF1 := by dsimp [mF1]; infer_instance
  have h1_eq : basePageStep hFQ 2 2 le_rfl ≫ mF1 = edgeBaseTwoToF1 hconv hFQ := rfl
  have hw20 : (E.page 2 le_rfl).d (0, 1) (2, 0) ≫ edgeBaseTwoToF1 hconv hFQ = 0 := by
    have h0 : (E.page 2 le_rfl).d (0, 1) (2, 0) ≫ basePageStep hFQ 2 2 le_rfl = 0 :=
      d_two_comp_basePageStep hFQ 2
    rw [← h1_eq, ← Category.assoc, h0, zero_comp]
  have hex20 : (ShortComplex.mk ((E.page 2 le_rfl).d (0, 1) (2, 0))
      (edgeBaseTwoToF1 hconv hFQ) hw20).Exact :=
    exact_of_eq rfl h1_eq (exact_of_comp_mono mF1 (exact_d_two_basePageStep hFQ 2))
  let eF2 : (E.page 2 le_rfl).X (2, 0) ⟶ (F 2 2 : C) :=
    basePageStep hFQ 2 2 le_rfl ≫ (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 2 0 3 (by lia)).hom ≫
      (hconv.gradedIso 2 0).inv ≫ eqToHom (by norm_num) ≫
      (gradedPieceIsoOfEqBot F hconv.antitone 2 2 (hconv.filtration_succ_eq_bot hFQ 2)).hom
  have : Epi eF2 := by dsimp [eF2]; infer_instance
  let m11 : gradedPiece F hconv.antitone 1 2 ⟶ (E.page 2 le_rfl).X (1, 1) :=
    eqToHom (by norm_num) ≫ (hconv.gradedIso 1 1).hom ≫
      (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 1 1 3 (by lia)).inv ≫
      (E.iso 2 3 (1, 1) rfl le_rfl).inv ≫
      ((E.page 2 le_rfl).isoHomologyπ (-1, 2) (1, 1)
        ((ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev_eq' (Prod.ext rfl rfl))
        (E.page_d_eq_zero_of_le le_rfl (Or.inl (hFQ (-1) 2 (Or.inl (by lia)))) 2 le_rfl)).inv ≫
      (E.page 2 le_rfl).iCycles (1, 1)
  have : Mono m11 := by dsimp [m11]; infer_instance
  have hbase_fac : eF2 ≫ Subobject.ofLE (F 2 2) (F 1 2) (hconv.antitone 2 (by lia)) =
      edgeBaseTwoToF1 hconv hFQ := by dsimp [edgeBaseTwoToF1, eF2]; simp only [Category.assoc]
  have hf1_fac : gradedPieceπ F hconv.antitone 1 2 ≫ m11 = f1H2ToE2OneOne hconv hFQ := rfl
  have hwF1 : edgeBaseTwoToF1 hconv hFQ ≫ f1H2ToE2OneOne hconv hFQ = 0 := by
    have h0 : Subobject.ofLE (F 2 2) (F 1 2) (hconv.antitone 2 (by lia)) ≫
        gradedPieceπ F hconv.antitone 1 2 = 0 := ofLE_comp_gradedPieceπ F hconv.antitone 1 2
    rw [← hbase_fac, ← hf1_fac, Category.assoc, reassoc_of% h0, zero_comp, comp_zero]
  have hexF1 :
      (ShortComplex.mk (edgeBaseTwoToF1 hconv hFQ) (f1H2ToE2OneOne hconv hFQ) hwF1).Exact :=
    exact_of_eq hbase_fac hf1_fac (exact_of_epi_precomp eF2
      (exact_of_comp_mono m11 (filtration_shortExact F hconv.antitone 1 2).exact))
  let p11 : (F 1 2 : C) ⟶ (E.page 2 le_rfl).cycles (1, 1) :=
    gradedPieceπ F hconv.antitone 1 2 ≫ eqToHom (by norm_num) ≫ (hconv.gradedIso 1 1).hom ≫
      (hconv.pageXIsoEInftyOfFirstQuadrant hFQ 1 1 3 (by lia)).inv ≫
      (E.iso 2 3 (1, 1) rfl le_rfl).inv ≫
      ((E.page 2 le_rfl).isoHomologyπ (-1, 2) (1, 1)
        ((ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).prev_eq' (Prod.ext rfl rfl))
        (E.page_d_eq_zero_of_le le_rfl (Or.inl (hFQ (-1) 2 (Or.inl (by lia)))) 2 le_rfl)).inv
  have : Epi p11 := by dsimp [p11]; infer_instance
  have hf1_cyc : p11 ≫ (E.page 2 le_rfl).iCycles (1, 1) = f1H2ToE2OneOne hconv hFQ := by
    dsimp [f1H2ToE2OneOne, p11]; simp only [Category.assoc]
  have hw11 : f1H2ToE2OneOne hconv hFQ ≫ (E.page 2 le_rfl).d (1, 1) (3, 0) = 0 := by
    rw [← hf1_cyc, Category.assoc, (E.page 2 le_rfl).iCycles_d, comp_zero]
  have hex11 : (ShortComplex.mk (f1H2ToE2OneOne hconv hFQ)
      ((E.page 2 le_rfl).d (1, 1) (3, 0)) hw11).Exact :=
    exact_of_eq hf1_cyc rfl (exact_of_epi_precomp p11 (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk ((E.page 2 le_rfl).iCycles (1, 1)) ((E.page 2 le_rfl).d (1, 1) (3, 0))
        ((E.page 2 le_rfl).iCycles_d _ _))
      ((E.page 2 le_rfl).cyclesIsKernel (1, 1) (3, 0)
        ((ComplexShape.up' (⟨2, 1 - 2⟩ : ℤ × ℤ)).next_eq' (Prod.ext rfl rfl)))))
  exact ⟨⟨hw20, hex20⟩, ⟨hwF1, hexF1⟩, ⟨hw11, hex11⟩⟩
end FiveTerm

/-! ### 6. Two-row (Wang) long exact sequences -/

section TwoRowWang

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A cohomological spectral sequence `E` starting on page `r₀` is **concentrated in two rows**
`q = 0` and `q = k` if every entry on page `r₀` with `q ≠ 0` and `q ≠ k` vanishes. -/
@[expose] def IsConcentratedInTwoRows {r₀ : ℤ} (E : CohomSpectralSeq C r₀) (k : ℤ) : Prop :=
  ∀ p q : ℤ, q ≠ 0 → q ≠ k → IsZero ((E.page r₀ le_rfl).X (p, q))

lemma IsConcentratedInTwoRows_iff {r₀ : ℤ} (E : CohomSpectralSeq C r₀) (k : ℤ) :
    IsConcentratedInTwoRows E k ↔
      ∀ p q : ℤ, q ≠ 0 → q ≠ k → IsZero ((E.page r₀ le_rfl).X (p, q)) := Iff.rfl

/-- For a spectral sequence concentrated in rows `q = 0` and `q = k` (`2 ≤ r₀ ≤ k + 1`), every
differential on pages `r₀ ≤ r < k + 1` vanishes, giving `E_{k+1}^{p, q} ≅ E_{r₀}^{p, q}`. -/
noncomputable def twoRowPageIsoBeforeTransgression {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    {k : ℤ} (hr₀ : 2 ≤ r₀) (hk : r₀ ≤ k + 1) (h2 : IsConcentratedInTwoRows E k) (p q : ℤ) :
    (E.page (k + 1) hk).X (p, q) ≅ (E.page r₀ le_rfl).X (p, q) :=
  (Int.leInduction (motive := fun r hr ↦ r ≤ k + 1 →
      ((E.page r hr).X (p, q) ≅ (E.page r₀ le_rfl).X (p, q)))
    (fun _ ↦ Iso.refl _)
    (fun r hr ih hr' ↦
      have hd_in : (E.page r hr).d (p - r, q + r - 1) (p, q) = 0 := by
        by_cases hq : q = 0 ∨ q = k
        · rcases hq with rfl | rfl <;>
            exact E.page_d_eq_zero_of_le le_rfl (Or.inl (h2 _ _ (by lia) (by lia))) r hr
        · push Not at hq; exact E.page_d_eq_zero_of_le le_rfl (Or.inr (h2 p q hq.1 hq.2)) r hr
      have hd_out : (E.page r hr).d (p, q) (p + r, q + 1 - r) = 0 := by
        by_cases hq : q = 0 ∨ q = k
        · rcases hq with rfl | rfl <;>
            exact E.page_d_eq_zero_of_le le_rfl (Or.inr (h2 _ _ (by lia) (by lia))) r hr
        · push Not at hq; exact E.page_d_eq_zero_of_le le_rfl (Or.inl (h2 p q hq.1 hq.2)) r hr
      (E.iso r (r + 1) (p, q) rfl hr).symm ≪≫
        homologyIsoOfZeroD (E.page r hr) (p - r, q + r - 1) (p, q) (p + r, q + 1 - r)
          ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev_eq'
            (Prod.ext (by dsimp; lia) (by dsimp; lia)))
          ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).next_eq' (Prod.ext rfl (by dsimp; lia)))
          hd_in hd_out ≪≫ ih (by lia))
    (k + 1) hk) le_rfl

/-- After page `k + 1`, a spectral sequence concentrated in rows `q = 0` and `q = k` stabilizes:
`E_{k+2}^{p, q} ≅ E_∞^{p, q}`. -/
noncomputable def twoRowPageIsoAfterTransgression {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    {H : ℤ → C} {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    {k : ℤ} (hk : r₀ ≤ k + 1) (hkpos : 1 ≤ k) (h2 : IsConcentratedInTwoRows E k) (p q : ℤ) :
    (E.page (k + 2) (by lia)).X (p, q) ≅ eInftyPage hconv.stabilizes p q := by
  by_cases hq : q = 0 ∨ q = k
  · have hnb : ∀ s : ℤ, k + 2 ≤ s → ∀ pq' : ℤ × ℤ,
        ((ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).Rel (p, q) pq' ∨
          (ComplexShape.up' (⟨s, 1 - s⟩ : ℤ × ℤ)).Rel pq' (p, q)) →
        IsZero ((E.page (k + 2) (by lia)).X pq') := fun s hs pq' hrel ↦ by
      refine E.isZero_page_X_of_le le_rfl (h2 pq'.1 pq'.2 ?_ ?_) (k + 2) (by lia) <;>
        (rcases hq with rfl | rfl <;> rcases hrel with hrel | hrel <;>
          (have h2' := congrArg Prod.snd hrel; dsimp at h2'; lia))
    let R := max (k + 2) (hconv.stabilizes.stabilizationPage (p, q))
    exact (E.pageXIsoOfLEOfIsZero (by lia) hnb R (le_max_left _ _)).symm ≪≫
      eInftyPageIsoOfLE hconv.stabilizes p q R (le_max_right _ _)
  · push Not at hq
    exact (E.isZero_page_X_of_le le_rfl (h2 p q hq.1 hq.2) (k + 2) (by lia)).iso
      (E.isZero_page_X_of_le le_rfl (h2 p q hq.1 hq.2) _ (hconv.stabilizes.le_stabilizationPage _))

/-- **General two-row (Wang / Gysin) long exact sequence**: if `E_2^{p, q} ⇒ H^{p + q}` is
concentrated in rows `q = 0` and `q = k` (`k ≥ 1`), then `d_{k+1} : E_2^{n - k, k} ⟶ E_2^{n + 1, 0}`
fits into `⋯ ⟶ E_2^{n - k - 1, k} ⟶ E_2^{n, 0} ⟶ H^n ⟶ E_2^{n - k, k} ⟶ E_2^{n + 1, 0} ⟶ ⋯`. -/
theorem twoRowGap_longExact_wang {E : CohomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    {k : ℤ} (hk : 1 ≤ k) (h2 : IsConcentratedInTwoRows E k) :
    ∃ (d : ∀ n : ℤ, (E.page 2 le_rfl).X (n - k, k) ⟶ (E.page 2 le_rfl).X (n + 1, 0))
      (ι : ∀ n : ℤ, (E.page 2 le_rfl).X (n, 0) ⟶ H n)
      (π : ∀ n : ℤ, H n ⟶ (E.page 2 le_rfl).X (n - k, k)),
      ∀ n : ℤ,
        (∃ w₁ : d (n - 1) ≫ eqToHom (by congr 1; exact Prod.ext (by lia) rfl) ≫ ι n = 0,
          (ShortComplex.mk (d (n - 1))
            (eqToHom (by congr 1; exact Prod.ext (by lia) rfl) ≫ ι n) w₁).Exact) ∧
        (∃ w₂ : ι n ≫ π n = 0, (ShortComplex.mk (ι n) (π n) w₂).Exact) ∧
        (∃ w₃ : π n ≫ d n = 0, (ShortComplex.mk (π n) (d n) w₃).Exact) := by
  have hk2 : (2 : ℤ) ≤ k + 1 := by lia
  let d : ∀ n : ℤ, (E.page 2 le_rfl).X (n - k, k) ⟶ (E.page 2 le_rfl).X (n + 1, 0) := fun n ↦
    (twoRowPageIsoBeforeTransgression le_rfl hk2 h2 (n - k) k).inv ≫
      (E.page (k + 1) hk2).d (n - k, k) (n + 1, 0) ≫
      (twoRowPageIsoBeforeTransgression le_rfl hk2 h2 (n + 1) 0).hom
  have hF_top : ∀ n : ℤ, F (n - k) n = ⊤ := fun n ↦
    hconv.filtration_eq_top_of_isZero_lt n (n - k) fun p' hp' ↦
      E.isZero_page_X_of_le le_rfl (h2 p' (n - p') (by lia) (by lia)) _
        (hconv.stabilizes.le_stabilizationPage _)
  have hF_bot : ∀ n : ℤ, F (n + 1) n = ⊥ := fun n ↦
    hconv.filtration_eq_bot_of_isZero_ge n (n + 1) fun p' hp' ↦
      E.isZero_page_X_of_le le_rfl (h2 p' (n - p') (by lia) (by lia)) _
        (hconv.stabilizes.le_stabilizationPage _)
  have hF_mid : ∀ n : ℤ, F n n = F (n - k + 1) n := fun n ↦
    (Int.leInduction (motive := fun m _ ↦ m ≤ n → F m n = F (n - k + 1) n)
      (fun _ ↦ rfl) (fun m hm ih hmn ↦
        (hconv.filtration_eq_of_isZero_eInfty m n
          (E.isZero_page_X_of_le le_rfl (h2 m (n - m) (by lia) (by lia)) _
            (hconv.stabilizes.le_stabilizationPage _))).trans (ih (by lia)))
      n (by lia)) le_rfl
  have hd_from_base : ∀ n : ℤ,
      (E.page (k + 1) hk2).d (n, 0) ((n, 0) + (k + 1, 1 - (k + 1))) = 0 := fun n ↦
    E.page_d_eq_zero_of_le le_rfl (Or.inr (h2 _ _ (by dsimp; lia) (by dsimp; lia))) (k + 1) hk2
  have hd_to_top : ∀ n : ℤ,
      (E.page (k + 1) hk2).d (n - k - (k + 1), k - (1 - (k + 1))) (n - k, k) = 0 := fun n ↦
    E.page_d_eq_zero_of_le le_rfl (Or.inl (h2 _ _ (by lia) (by lia))) (k + 1) hk2
  let qBase : ∀ n : ℤ, (E.page (k + 1) hk2).X (n, 0) ⟶ (E.page (k + 2) (by lia)).X (n, 0) :=
    fun n ↦ (E.page (k + 1) hk2).pOpcycles (n, 0) ≫
      ((E.page (k + 1) hk2).isoHomologyι (n, 0) ((n, 0) + (k + 1, 1 - (k + 1)))
        ((ComplexShape.up' (⟨k + 1, 1 - (k + 1)⟩ : ℤ × ℤ)).next_eq' rfl) (hd_from_base n)).inv ≫
      (E.iso (k + 1) (k + 2) (n, 0) (by lia) hk2).hom
  let iTop : ∀ n : ℤ,
      (E.page (k + 2) (by lia)).X (n - k, k) ⟶ (E.page (k + 1) hk2).X (n - k, k) := fun n ↦
    (E.iso (k + 1) (k + 2) (n - k, k) (by lia) hk2).inv ≫
      ((E.page (k + 1) hk2).isoHomologyπ (n - k - (k + 1), k - (1 - (k + 1))) (n - k, k)
        ((ComplexShape.up' (⟨k + 1, 1 - (k + 1)⟩ : ℤ × ℤ)).prev_eq'
          (Prod.ext (by dsimp; lia) (by dsimp; lia))) (hd_to_top n)).inv ≫
      (E.page (k + 1) hk2).iCycles (n - k, k)
  let ι : ∀ n : ℤ, (E.page 2 le_rfl).X (n, 0) ⟶ H n := fun n ↦
    (twoRowPageIsoBeforeTransgression le_rfl hk2 h2 n 0).inv ≫ qBase n ≫
      (twoRowPageIsoAfterTransgression hconv hk2 hk h2 n 0).hom ≫
      (hconv.gradedIso n 0).inv ≫ eqToHom (by rw [add_zero]) ≫
      (gradedPieceIsoOfEqBot F hconv.antitone n n (hF_bot n)).hom ≫ (F n n).arrow
  let π : ∀ n : ℤ, H n ⟶ (E.page 2 le_rfl).X (n - k, k) := fun n ↦
    (isoOfEqTop (hF_top n)).inv ≫ gradedPieceπ F hconv.antitone (n - k) n ≫
      eqToHom (by rw [sub_add_cancel]) ≫ (hconv.gradedIso (n - k) k).hom ≫
      (twoRowPageIsoAfterTransgression hconv hk2 hk h2 (n - k) k).inv ≫
      iTop n ≫ (twoRowPageIsoBeforeTransgression le_rfl hk2 h2 (n - k) k).hom
  refine ⟨d, ι, π, fun n ↦ ?_⟩
  have : Epi (qBase n) := by dsimp [qBase]; infer_instance
  have : Mono (iTop n) := by dsimp [iTop]; infer_instance
  have hd_qBase : (E.page (k + 1) hk2).d (n - 1 - k, k) (n, 0) ≫ qBase n = 0 := by
    dsimp [qBase]; rw [(E.page (k + 1) hk2).d_pOpcycles_assoc, zero_comp]
  have hex_qBase : (ShortComplex.mk ((E.page (k + 1) hk2).d (n - 1 - k, k) (n, 0))
      (qBase n) hd_qBase).Exact := by
    let e : (E.page (k + 1) hk2).opcycles (n, 0) ≅ (E.page (k + 2) (by lia)).X (n, 0) :=
      ((E.page (k + 1) hk2).isoHomologyι (n, 0) ((n, 0) + (k + 1, 1 - (k + 1)))
        ((ComplexShape.up' (⟨k + 1, 1 - (k + 1)⟩ : ℤ × ℤ)).next_eq' rfl)
        (hd_from_base n)).symm ≪≫ E.iso (k + 1) (k + 2) (n, 0) (by lia) hk2
    refine ShortComplex.exact_of_g_is_cokernel _ (IsColimit.ofIsoColimit
      ((E.page (k + 1) hk2).opcyclesIsCokernel (n - 1 - k, k) (n, 0)
        ((ComplexShape.up' (⟨k + 1, 1 - (k + 1)⟩ : ℤ × ℤ)).prev_eq'
          (Prod.ext (by dsimp; lia) (by dsimp; lia)))) (Cofork.ext e (by simp [e, qBase])))
  have hcast_eq : ∀ {a b : ℤ} (hab : a = b),
      (twoRowPageIsoBeforeTransgression le_rfl hk2 h2 a 0).hom ≫ eqToHom (by rw [hab]) =
        eqToHom (by rw [hab]) ≫ (twoRowPageIsoBeforeTransgression le_rfl hk2 h2 b 0).hom := by
    rintro a _ rfl; simp
  have hd_cast : ∀ {a b : ℤ} (hab : a = b),
      (E.page (k + 1) hk2).d (n - 1 - k, k) (a, 0) ≫ eqToHom (by rw [hab]) =
        (E.page (k + 1) hk2).d (n - 1 - k, k) (b, 0) := by rintro a _ rfl; simp
  have hw1 : d (n - 1) ≫ eqToHom (by congr 1; exact Prod.ext (by lia) rfl) ≫ ι n = 0 := by
    dsimp [d, ι]; simp only [Category.assoc]
    have h1 := hcast_eq (show n - 1 + 1 = n by lia)
    have h2' := hd_cast (show n - 1 + 1 = n by lia)
    rw [reassoc_of% h1, Iso.hom_inv_id_assoc, reassoc_of% h2', reassoc_of% hd_qBase, zero_comp,
      comp_zero]
  have hex1 : (ShortComplex.mk (d (n - 1))
      (eqToHom (by congr 1; exact Prod.ext (by lia) rfl) ≫ ι n) hw1).Exact := by
    let m : (E.page (k + 2) (by lia)).X (n, 0) ⟶ H n :=
      (twoRowPageIsoAfterTransgression hconv hk2 hk h2 n 0).hom ≫ (hconv.gradedIso n 0).inv ≫
        eqToHom (by rw [add_zero]) ≫
        (gradedPieceIsoOfEqBot F hconv.antitone n n (hF_bot n)).hom ≫ (F n n).arrow
    have : Mono m := by dsimp [m]; infer_instance
    let e : ShortComplex.mk ((E.page (k + 1) hk2).d (n - 1 - k, k) (n, 0)) (qBase n ≫ m)
          (by rw [reassoc_of% hd_qBase, zero_comp]) ≅
        ShortComplex.mk (d (n - 1))
          (eqToHom (by congr 1; exact Prod.ext (by lia) rfl) ≫ ι n) hw1 :=
      ShortComplex.isoMk (twoRowPageIsoBeforeTransgression le_rfl hk2 h2 (n - 1 - k) k)
        (twoRowPageIsoBeforeTransgression le_rfl hk2 h2 n 0 ≪≫
          eqToIso (by congr 1; exact Prod.ext (by lia) rfl)) (Iso.refl _)
        (by
          dsimp [d]; simp only [Iso.hom_inv_id_assoc]
          have h1 := hcast_eq (show n - 1 + 1 = n by lia)
          have h2' := hd_cast (show n - 1 + 1 = n by lia)
          rw [← cancel_mono (eqToHom (show (E.page 2 le_rfl).X (n - 1 + 1, 0) =
            (E.page 2 le_rfl).X (n, 0) by congr 1; exact Prod.ext (by lia) rfl))]
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          rw [h1, ← Category.assoc, h2'])
        (by dsimp [ι, m]; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, Iso.hom_inv_id_assoc, Category.comp_id])
    exact (ShortComplex.exact_iff_of_iso e).mp (exact_of_comp_mono m hex_qBase)
  let eL : (E.page 2 le_rfl).X (n, 0) ⟶ (F (n - k + 1) n : C) :=
    (twoRowPageIsoBeforeTransgression le_rfl hk2 h2 n 0).inv ≫ qBase n ≫
      (twoRowPageIsoAfterTransgression hconv hk2 hk h2 n 0).hom ≫
      (hconv.gradedIso n 0).inv ≫ eqToHom (by rw [add_zero]) ≫
      (gradedPieceIsoOfEqBot F hconv.antitone n n (hF_bot n)).hom ≫
      (Subobject.isoOfEq (F n n) (F (n - k + 1) n) (hF_mid n)).hom
  have : Epi eL := by dsimp [eL]; infer_instance
  let mR : gradedPiece F hconv.antitone (n - k) n ⟶ (E.page 2 le_rfl).X (n - k, k) :=
    eqToHom (by rw [sub_add_cancel]) ≫ (hconv.gradedIso (n - k) k).hom ≫
      (twoRowPageIsoAfterTransgression hconv hk2 hk h2 (n - k) k).inv ≫
      iTop n ≫ (twoRowPageIsoBeforeTransgression le_rfl hk2 h2 (n - k) k).hom
  have : Mono mR := by dsimp [mR]; infer_instance
  have hι_eq : eL ≫ (F (n - k + 1) n).arrow = ι n := by
    dsimp [ι, eL]; simp only [Category.assoc]
    have hEq : (Subobject.isoOfEq (F n n) (F (n - k + 1) n) (hF_mid n)).hom ≫
        (F (n - k + 1) n).arrow = (F n n).arrow := Subobject.ofLE_arrow _
    rw [hEq]
  have hπ_eq : ((isoOfEqTop (hF_top n)).inv ≫ gradedPieceπ F hconv.antitone (n - k) n) ≫ mR =
      π n := by dsimp [π, mR]; simp only [Category.assoc]
  have hw2 : ι n ≫ π n = 0 := by
    rw [← hι_eq, ← hπ_eq, Category.assoc, ← Category.assoc (F (n - k + 1) n).arrow,
      arrow_comp_isoOfEqTop_inv_gradedPieceπ F hconv.antitone (hF_top n), zero_comp, comp_zero]
  have hex2 : (ShortComplex.mk (ι n) (π n) hw2).Exact :=
    exact_of_eq hι_eq hπ_eq (exact_of_epi_precomp eL (exact_of_comp_mono mR
      (exact_subobject_quot_of_eq_top F hconv.antitone (hF_top n))))
  have hiTop_d : iTop n ≫ (E.page (k + 1) hk2).d (n - k, k) (n + 1, 0) = 0 := by
    dsimp [iTop]; rw [Category.assoc, Category.assoc, (E.page (k + 1) hk2).iCycles_d, comp_zero,
      comp_zero]
  have hex_iTop :
      (ShortComplex.mk (iTop n) ((E.page (k + 1) hk2).d (n - k, k) (n + 1, 0)) hiTop_d).Exact := by
    let e : (E.page (k + 2) (by lia)).X (n - k, k) ≅ (E.page (k + 1) hk2).cycles (n - k, k) :=
      (E.iso (k + 1) (k + 2) (n - k, k) (by lia) hk2).symm ≪≫
        ((E.page (k + 1) hk2).isoHomologyπ (n - k - (k + 1), k - (1 - (k + 1))) (n - k, k)
          ((ComplexShape.up' (⟨k + 1, 1 - (k + 1)⟩ : ℤ × ℤ)).prev_eq'
            (Prod.ext (by dsimp; lia) (by dsimp; lia))) (hd_to_top n)).symm
    refine ShortComplex.exact_of_f_is_kernel _ (IsLimit.ofIsoLimit
      ((E.page (k + 1) hk2).cyclesIsKernel (n - k, k) (n + 1, 0)
        ((ComplexShape.up' (⟨k + 1, 1 - (k + 1)⟩ : ℤ × ℤ)).next_eq'
          (Prod.ext (by dsimp; lia) (by dsimp; lia)))) (Fork.ext e.symm (by simp [e, iTop])))
  have hw3 : π n ≫ d n = 0 := by
    dsimp [π, d]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hiTop_d, zero_comp, comp_zero, comp_zero, comp_zero, comp_zero, comp_zero]
  have hex3 : (ShortComplex.mk (π n) (d n) hw3).Exact := by
    let p : H n ⟶ (E.page (k + 2) (by lia)).X (n - k, k) :=
      (isoOfEqTop (hF_top n)).inv ≫ gradedPieceπ F hconv.antitone (n - k) n ≫
        eqToHom (by rw [sub_add_cancel]) ≫ (hconv.gradedIso (n - k) k).hom ≫
        (twoRowPageIsoAfterTransgression hconv hk2 hk h2 (n - k) k).inv
    have : Epi p := by dsimp [p]; infer_instance
    let e : ShortComplex.mk (p ≫ iTop n) ((E.page (k + 1) hk2).d (n - k, k) (n + 1, 0))
          (by rw [Category.assoc, hiTop_d, comp_zero]) ≅ ShortComplex.mk (π n) (d n) hw3 :=
      ShortComplex.isoMk (Iso.refl _)
        (twoRowPageIsoBeforeTransgression le_rfl hk2 h2 (n - k) k)
        (twoRowPageIsoBeforeTransgression le_rfl hk2 h2 (n + 1) 0)
        (by simp [π, p, Category.assoc]) (by simp [d])
    exact (ShortComplex.exact_iff_of_iso e).mp (exact_of_epi_precomp p hex_iTop)
  exact ⟨⟨hw1, hex1⟩, ⟨hw2, hex2⟩, ⟨hw3, hex3⟩⟩

/-- **Adjacent two-row Wang long exact sequence** (`q ∈ {0, 1}`): specialization to `k = 1`. -/
theorem twoRow_longExact_wang {E : CohomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (h2 : IsConcentratedInTwoRows E 1) :
    ∃ (d : ∀ n : ℤ, (E.page 2 le_rfl).X (n - 1, 1) ⟶ (E.page 2 le_rfl).X (n + 1, 0))
      (ι : ∀ n : ℤ, (E.page 2 le_rfl).X (n, 0) ⟶ H n)
      (π : ∀ n : ℤ, H n ⟶ (E.page 2 le_rfl).X (n - 1, 1)),
      ∀ n : ℤ,
        (∃ w₁ : d (n - 1) ≫ eqToHom (by congr 1; exact Prod.ext (by lia) rfl) ≫ ι n = 0,
          (ShortComplex.mk (d (n - 1))
            (eqToHom (by congr 1; exact Prod.ext (by lia) rfl) ≫ ι n) w₁).Exact) ∧
        (∃ w₂ : ι n ≫ π n = 0, (ShortComplex.mk (ι n) (π n) w₂).Exact) ∧
        (∃ w₃ : π n ≫ d n = 0, (ShortComplex.mk (π n) (d n) w₃).Exact) :=
  twoRowGap_longExact_wang hconv le_rfl h2
end TwoRowWang

/-! ### 7. `E_2`-collapse, single-row/column degeneration, and dimension sum -/

section Collapse

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A cohomological spectral sequence `E` starting on page `r₀` **collapses at page `r₁`** if
every differential on every page `r ≥ r₁` vanishes identically. -/
@[expose] def CollapsesAt {r₀ : ℤ} (E : CohomSpectralSeq C r₀) (r₁ : ℤ) (hr₁ : r₀ ≤ r₁) : Prop :=
  ∀ (r : ℤ) (hr : r₁ ≤ r) (i j : ℤ × ℤ), (E.page r (hr₁.trans hr)).d i j = 0

lemma CollapsesAt_iff {r₀ : ℤ} (E : CohomSpectralSeq C r₀) (r₁ : ℤ) (hr₁ : r₀ ≤ r₁) :
    CollapsesAt E r₁ hr₁ ↔
      ∀ (r : ℤ) (hr : r₁ ≤ r) (i j : ℤ × ℤ), (E.page r (hr₁.trans hr)).d i j = 0 := Iff.rfl

/-- Stabilization isomorphism `(E.page r _).X pq ≅ (E.page r₁ _).X pq` when `E` collapses at
page `r₁`. -/
noncomputable def CollapsesAt.pageXIso {r₀ : ℤ} {E : CohomSpectralSeq C r₀} {r₁ : ℤ}
    {hr₁ : r₀ ≤ r₁} (hcol : CollapsesAt E r₁ hr₁) (pq : ℤ × ℤ) (r : ℤ) (hr : r₁ ≤ r) :
    (E.page r (hr₁.trans hr)).X pq ≅ (E.page r₁ hr₁).X pq :=
  Int.leInduction (motive := fun s hs ↦ (E.page s (hr₁.trans hs)).X pq ≅ (E.page r₁ hr₁).X pq)
    (Iso.refl _)
    (fun s hs ih ↦ (E.iso s (s + 1) pq rfl (hr₁.trans hs)).symm ≪≫
      homologyIsoOfZeroD (E.page s (hr₁.trans hs)) _ pq _ rfl rfl
        (hcol s hs _ _) (hcol s hs _ _) ≪≫ ih) r hr

/-- **`E_2`-degeneration graded isomorphism**: `gr^p H^{p + q} ≅ E_2^{p, q}`. -/
noncomputable def collapseAtTwoGradedIso {E : CohomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hcol : CollapsesAt E 2 le_rfl) (p q : ℤ) :
    gradedPiece F hconv.antitone p (p + q) ≅ (E.page 2 le_rfl).X (p, q) :=
  hconv.gradedIso p q ≪≫ hcol.pageXIso (p, q) (hconv.stabilizes.stabilizationPage (p, q))
    (hconv.stabilizes.le_stabilizationPage (p, q))

/-- **`E_2`-degeneration theorem**: when a converging spectral sequence collapses at `E_2`, each
associated graded piece `gr^p H^{p + q}` is isomorphic to `E_2^{p, q}`. -/
theorem collapseAtTwo_gradedIso {E : CohomSpectralSeq C 2} {H : ℤ → C}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hcol : CollapsesAt E 2 le_rfl) (p q : ℤ) :
    Nonempty (gradedPiece F hconv.antitone p (p + q) ≅ (E.page 2 le_rfl).X (p, q)) :=
  ⟨collapseAtTwoGradedIso hconv hcol p q⟩

private noncomputable def singleAxisCollapseIso {r₀ : ℤ} {E : CohomSpectralSeq C r₀}
    {H : ℤ → C} {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hcol : CollapsesAt E r₀ le_rfl) (n p₀ : ℤ)
    (hz : ∀ p' : ℤ, p' ≠ p₀ → IsZero ((E.page r₀ le_rfl).X (p', n - p'))) :
    H n ≅ (E.page r₀ le_rfl).X (p₀, n - p₀) := by
  have htop : F p₀ n = ⊤ := hconv.filtration_eq_top_of_isZero_lt n p₀ fun p' hp' ↦
    E.isZero_page_X_of_le le_rfl (hz p' (by lia)) _ (hconv.stabilizes.le_stabilizationPage _)
  have hbot : F (p₀ + 1) n = ⊥ := hconv.filtration_eq_bot_of_isZero_ge n (p₀ + 1) fun p' hp' ↦
    E.isZero_page_X_of_le le_rfl (hz p' (by lia)) _ (hconv.stabilizes.le_stabilizationPage _)
  exact (isoOfEqTop htop).symm ≪≫ (gradedPieceIsoOfEqBot F hconv.antitone p₀ n hbot).symm ≪≫
    eqToIso (by rw [add_sub_cancel]) ≪≫ hconv.gradedIso p₀ (n - p₀) ≪≫
    hcol.pageXIso (p₀, n - p₀) (hconv.stabilizes.stabilizationPage (p₀, n - p₀))
      (hconv.stabilizes.le_stabilizationPage (p₀, n - p₀))

/-- **Single-row collapse**: if `E` (`r₀ ≥ 2`) is concentrated on row `q = q₀`, then
`H^n ≅ E_{r₀}^{n - q₀, q₀}`. -/
noncomputable def singleRowCollapseIso {r₀ : ℤ} (hr₀ : 2 ≤ r₀) {E : CohomSpectralSeq C r₀}
    {H : ℤ → C} {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (q₀ : ℤ) (hrow : ∀ p q : ℤ, q ≠ q₀ → IsZero ((E.page r₀ le_rfl).X (p, q))) (n : ℤ) :
    H n ≅ (E.page r₀ le_rfl).X (n - q₀, q₀) := by
  have hcol : CollapsesAt E r₀ le_rfl := fun r hr i j ↦ by
    by_cases hrel : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel i j
    · by_cases hi : i.2 = q₀
      · have h2 : i.2 + (1 - r) = j.2 := congrArg Prod.snd hrel
        exact E.page_d_eq_zero_of_le le_rfl (Or.inr (hrow j.1 j.2 (by lia))) r hr
      · exact E.page_d_eq_zero_of_le le_rfl (Or.inl (hrow i.1 i.2 hi)) r hr
    · exact (E.page r hr).shape i j hrel
  exact singleAxisCollapseIso hconv hcol n (n - q₀) (fun p' hp' ↦ hrow p' (n - p') (by lia)) ≪≫
    eqToIso (by congr 1; exact Prod.ext rfl (by lia))

/-- **Single-column collapse**: if `E` (`r₀ ≥ 1`) is concentrated on column `p = p₀`, then
`H^n ≅ E_{r₀}^{p₀, n - p₀}`. -/
noncomputable def singleColumnCollapseIso {r₀ : ℤ} (hr₀ : 1 ≤ r₀) {E : CohomSpectralSeq C r₀}
    {H : ℤ → C} {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (p₀ : ℤ) (hcol_zero : ∀ p q : ℤ, p ≠ p₀ → IsZero ((E.page r₀ le_rfl).X (p, q))) (n : ℤ) :
    H n ≅ (E.page r₀ le_rfl).X (p₀, n - p₀) := by
  have hcol : CollapsesAt E r₀ le_rfl := fun r hr i j ↦ by
    by_cases hrel : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel i j
    · by_cases hi : i.1 = p₀
      · have h1 : i.1 + r = j.1 := congrArg Prod.fst hrel
        exact E.page_d_eq_zero_of_le le_rfl (Or.inr (hcol_zero j.1 j.2 (by lia))) r hr
      · exact E.page_d_eq_zero_of_le le_rfl (Or.inl (hcol_zero i.1 i.2 hi)) r hr
    · exact (E.page r hr).shape i j hrel
  exact singleAxisCollapseIso hconv hcol n p₀ (fun p' hp' ↦ hcol_zero p' (n - p') hp')
end Collapse

/-! ### 8. `E_2`-degeneration dimension sum for finite-dimensional vector spaces -/

section FinrankIdentity

private lemma finrank_shortExact_moduleCat {K : Type u} [DivisionRing K]
    {S : ShortComplex (ModuleCat.{u} K)} (hS : S.ShortExact) [Module.Finite K S.X₂] :
    Module.finrank K S.X₂ = Module.finrank K S.X₁ + Module.finrank K S.X₃ := by
  have : Mono S.f := hS.mono_f; have : Epi S.g := hS.epi_g
  have hfin := LinearMap.finrank_range_add_finrank_ker S.g.hom
  have hker_eq : LinearMap.ker S.g.hom = LinearMap.range S.f.hom := by
    have hex := (ShortComplex.moduleCat_exact_iff S).mp hS.exact
    ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]
    exact ⟨fun hx ↦ hex x hx, fun ⟨y, hy⟩ ↦ by rw [← hy]; exact congrArg (fun φ ↦ φ.hom y) S.zero⟩
  have h1 : Module.finrank K (LinearMap.range S.g.hom) = Module.finrank K S.X₃ := by
    rw [LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective S.g).mp inferInstance)]
    exact finrank_top K S.X₃
  have h2 : Module.finrank K (LinearMap.ker S.g.hom) = Module.finrank K S.X₁ := by
    rw [hker_eq]
    exact LinearMap.finrank_range_of_inj ((ModuleCat.mono_iff_injective S.f).mp inferInstance)
  lia

/-- **`E_2`-degeneration dimension identity**: for a first-quadrant cohomological spectral sequence
of vector spaces over a division ring `K` collapsing at `E_2` and converging to finite-dimensional
`H^n`, `dim_K H^n = ∑_{p=0}^n dim_K E_2^{p, n - p}`. -/
theorem collapseAtTwo_finrank_eq {K : Type u} [DivisionRing K]
    {E : CohomSpectralSeq (ModuleCat.{u} K) 2} {H : ℤ → ModuleCat.{u} K}
    {F : ℤ → ∀ n : ℤ, Subobject (H n)} (hconv : ConvergesToFiltered E H F)
    (hFQ : IsFirstQuadrant E) (hcol : CollapsesAt E 2 le_rfl) (n : ℕ) [Module.Finite K (H n)] :
    Module.finrank K (H n) =
      ∑ p ∈ Finset.range (n + 1),
        Module.finrank K ((E.page 2 le_rfl).X ((p : ℤ), (n : ℤ) - (p : ℤ))) := by
  have hfd_sub : ∀ k : ℕ, Module.Finite K (F (k : ℤ) (n : ℤ) : ModuleCat.{u} K) := fun k ↦
    Module.Finite.of_injective ((F (k : ℤ) (n : ℤ)).arrow.hom)
      ((ModuleCat.mono_iff_injective (F (k : ℤ) (n : ℤ)).arrow).mp inferInstance)
  have hstep : ∀ k : ℕ, Module.finrank K (F (k : ℤ) (n : ℤ) : ModuleCat.{u} K) =
      Module.finrank K (F ((k + 1 : ℕ) : ℤ) (n : ℤ) : ModuleCat.{u} K) +
        Module.finrank K ((E.page 2 le_rfl).X ((k : ℤ), (n : ℤ) - (k : ℤ))) := fun k ↦ by
    have := hfd_sub k
    have hse := finrank_shortExact_moduleCat (filtration_shortExact F hconv.antitone (k : ℤ) n)
    have hgr_iso : gradedPiece F hconv.antitone (k : ℤ) n ≅
        (E.page 2 le_rfl).X ((k : ℤ), (n : ℤ) - (k : ℤ)) :=
      eqToIso (by congr 1; lia) ≪≫ collapseAtTwoGradedIso hconv hcol (k : ℤ) ((n : ℤ) - (k : ℤ))
    have hgr_eq := hgr_iso.toLinearEquiv.finrank_eq
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; rfl, ← hgr_eq]; exact hse
  have hind : ∀ m : ℕ, Module.finrank K (F 0 (n : ℤ) : ModuleCat.{u} K) =
      Module.finrank K (F (m : ℤ) (n : ℤ) : ModuleCat.{u} K) +
        ∑ p ∈ Finset.range m,
          Module.finrank K ((E.page 2 le_rfl).X ((p : ℤ), (n : ℤ) - (p : ℤ))) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ih, hstep m]; lia
  have htop := (isoOfEqTop (hconv.filtration_zero_eq_top hFQ n)).symm.toLinearEquiv.finrank_eq
  have hbot : Module.finrank K (F ((n + 1 : ℕ) : ℤ) (n : ℤ) : ModuleCat.{u} K) = 0 := by
    have hz : IsZero (F ((n + 1 : ℕ) : ℤ) (n : ℤ) : ModuleCat.{u} K) := by
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; rfl]
      exact isZero_of_eq_bot (hconv.filtration_succ_eq_bot hFQ n)
    have : Subsingleton (F ((n + 1 : ℕ) : ℤ) (n : ℤ) : ModuleCat.{u} K) :=
      ⟨fun x y ↦ by
        have h0 : 𝟙 (F ((n + 1 : ℕ) : ℤ) (n : ℤ) : ModuleCat.{u} K) = 0 :=
          (IsZero.iff_id_eq_zero _).mp hz
        exact (by simpa using congrArg (fun φ ↦ φ.hom x) h0 : x = 0).trans
          (by simpa using congrArg (fun φ ↦ φ.hom y) h0 : y = 0).symm⟩
    exact Module.finrank_zero_of_subsingleton
  rw [htop, hind (n + 1), hbot, zero_add]
end FinrankIdentity

/-! ### 9. Zeeman / Eilenberg–Moore spectral-sequence comparison theorem -/

section Comparison

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A morphism of converging filtered spectral sequences consists of a spectral-sequence morphism
`specMap : E₁ ⟶ E₂` and filtration-preserving abutment maps `abutMap n : H₁ n ⟶ H₂ n` whose
induced graded maps agree with `specMap` on stabilized pages. -/
structure FilteredConvergenceHom {r₀ : ℤ} {E₁ E₂ : CohomSpectralSeq C r₀}
    {H₁ H₂ : ℤ → C} {F₁ : ℤ → ∀ n : ℤ, Subobject (H₁ n)} {F₂ : ℤ → ∀ n : ℤ, Subobject (H₂ n)}
    (h₁ : ConvergesToFiltered E₁ H₁ F₁) (h₂ : ConvergesToFiltered E₂ H₂ F₂) where
  /-- The underlying morphism of spectral sequences. -/
  specMap : E₁ ⟶ E₂
  /-- The induced morphisms on the abutments `H₁ n ⟶ H₂ n`. -/
  abutMap (n : ℤ) : H₁ n ⟶ H₂ n
  /-- Each `abutMap n` preserves the decreasing filtration `F₁ p n ≤ F₂ p n`. -/
  preservesFiltration (p n : ℤ) : (F₂ p n).Factors ((F₁ p n).arrow ≫ abutMap n)
  /-- Compatibility of the induced map on `gr^p H^{p + q}` with `specMap` on stabilized pages. -/
  comm_graded (p q r : ℤ)
    (hr₁ : h₁.stabilizes.stabilizationPage (p, q) ≤ r)
    (hr₂ : h₂.stabilizes.stabilizationPage (p, q) ≤ r) :
    cokernel.map
      (Subobject.ofLE (F₁ (p + 1) (p + q)) (F₁ p (p + q)) (h₁.antitone (p + q) (by lia)))
      (Subobject.ofLE (F₂ (p + 1) (p + q)) (F₂ p (p + q)) (h₂.antitone (p + q) (by lia)))
      (Subobject.factorThru (F₂ (p + 1) (p + q)) ((F₁ (p + 1) (p + q)).arrow ≫ abutMap (p + q))
        (preservesFiltration (p + 1) (p + q)))
      (Subobject.factorThru (F₂ p (p + q)) ((F₁ p (p + q)).arrow ≫ abutMap (p + q))
        (preservesFiltration p (p + q)))
      (by rw [← cancel_mono (F₂ p (p + q)).arrow]; simp [Subobject.factorThru_arrow]) ≫
      (h₂.gradedIso p q).hom ≫ (eInftyPageIsoOfLE h₂.stabilizes p q r hr₂).inv =
      (h₁.gradedIso p q).hom ≫ (eInftyPageIsoOfLE h₁.stabilizes p q r hr₁).inv ≫
        (specMap.hom r ((h₁.stabilizes.le_stabilizationPage (p, q)).trans hr₁)).f (p, q)

private noncomputable def FilteredConvergenceHom.subMap {r₀ : ℤ} {E₁ E₂ : CohomSpectralSeq C r₀}
    {H₁ H₂ : ℤ → C} {F₁ : ℤ → ∀ n : ℤ, Subobject (H₁ n)} {F₂ : ℤ → ∀ n : ℤ, Subobject (H₂ n)}
    {h₁ : ConvergesToFiltered E₁ H₁ F₁} {h₂ : ConvergesToFiltered E₂ H₂ F₂}
    (Φ : FilteredConvergenceHom h₁ h₂) (p n : ℤ) : (F₁ p n : C) ⟶ (F₂ p n : C) :=
  Subobject.factorThru (F₂ p n) ((F₁ p n).arrow ≫ Φ.abutMap n) (Φ.preservesFiltration p n)

private noncomputable def FilteredConvergenceHom.grMap {r₀ : ℤ} {E₁ E₂ : CohomSpectralSeq C r₀}
    {H₁ H₂ : ℤ → C} {F₁ : ℤ → ∀ n : ℤ, Subobject (H₁ n)} {F₂ : ℤ → ∀ n : ℤ, Subobject (H₂ n)}
    {h₁ : ConvergesToFiltered E₁ H₁ F₁} {h₂ : ConvergesToFiltered E₂ H₂ F₂}
    (Φ : FilteredConvergenceHom h₁ h₂) (p n : ℤ) :
    gradedPiece F₁ h₁.antitone p n ⟶ gradedPiece F₂ h₂.antitone p n :=
  cokernel.map (Subobject.ofLE (F₁ (p + 1) n) (F₁ p n) (h₁.antitone n (by lia)))
    (Subobject.ofLE (F₂ (p + 1) n) (F₂ p n) (h₂.antitone n (by lia)))
    (Φ.subMap (p + 1) n) (Φ.subMap p n)
    (by rw [← cancel_mono (F₂ p n).arrow]; simp [FilteredConvergenceHom.subMap])

private lemma comparison_gr_iso {r₀ : ℤ} {E₁ E₂ : CohomSpectralSeq C r₀}
    {H₁ H₂ : ℤ → C} {F₁ : ℤ → ∀ n : ℤ, Subobject (H₁ n)} {F₂ : ℤ → ∀ n : ℤ, Subobject (H₂ n)}
    {h₁ : ConvergesToFiltered E₁ H₁ F₁} {h₂ : ConvergesToFiltered E₂ H₂ F₂}
    (Φ : FilteredConvergenceHom h₁ h₂) (r : ℤ) (hr : r₀ ≤ r)
    (hiso : ∀ pq : ℤ × ℤ, IsIso ((Φ.specMap.hom r hr).f pq)) (p q : ℤ) :
    IsIso (Φ.grMap p (p + q)) := by
  let R := max r (max (h₁.stabilizes.stabilizationPage (p, q))
    (h₂.stabilizes.stabilizationPage (p, q)))
  have hR₁ : h₁.stabilizes.stabilizationPage (p, q) ≤ R :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hR₂ : h₂.stabilizes.stabilizationPage (p, q) ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  have : IsIso ((Φ.specMap.hom R (hr.trans (le_max_left _ _))).f (p, q)) :=
    CategoryTheory.SpectralSequence.Hom.isIso_hom_f_of_le Φ.specMap r hr hiso R (le_max_left _ _) _
  have hRHS : IsIso ((h₁.gradedIso p q).hom ≫ (eInftyPageIsoOfLE h₁.stabilizes p q R hR₁).inv ≫
      (Φ.specMap.hom R ((h₁.stabilizes.le_stabilizationPage (p, q)).trans hR₁)).f (p, q)) :=
    inferInstance
  let g₂ := (h₂.gradedIso p q).hom ≫ (eInftyPageIsoOfLE h₂.stabilizes p q R hR₂).inv
  have : IsIso g₂ := IsIso.comp_isIso
  have hcomp : IsIso (Φ.grMap p (p + q) ≫ g₂) := (Φ.comm_graded p q R hR₁ hR₂).symm ▸ hRHS
  exact IsIso.of_isIso_comp_right _ g₂

/-- **Zeeman / Eilenberg–Moore spectral-sequence comparison theorem**: if a morphism
`Φ : FilteredConvergenceHom h₁ h₂` induces an isomorphism on some page `r ≥ r₀` at every bidegree,
then `Φ.abutMap n : H₁ n ⟶ H₂ n` is an isomorphism in every degree `n : ℤ`. -/
theorem comparison_iso_of_page_iso {r₀ : ℤ} {E₁ E₂ : CohomSpectralSeq C r₀}
    {H₁ H₂ : ℤ → C} {F₁ : ℤ → ∀ n : ℤ, Subobject (H₁ n)} {F₂ : ℤ → ∀ n : ℤ, Subobject (H₂ n)}
    {h₁ : ConvergesToFiltered E₁ H₁ F₁} {h₂ : ConvergesToFiltered E₂ H₂ F₂}
    (Φ : FilteredConvergenceHom h₁ h₂) (r : ℤ) (hr : r₀ ≤ r)
    (hiso : ∀ pq : ℤ × ℤ, IsIso ((Φ.specMap.hom r hr).f pq)) (n : ℤ) :
    IsIso (Φ.abutMap n) := by
  obtain ⟨a₁, b₁, ha₁, hb₁⟩ := h₁.bounded n; obtain ⟨a₂, b₂, ha₂, hb₂⟩ := h₂.bounded n
  let a := min (min a₁ a₂) (max b₁ b₂); let b := max b₁ b₂
  have ha₁' : F₁ a n = ⊤ :=
    top_le_iff.mp (ha₁.ge.trans (h₁.antitone n ((min_le_left _ _).trans (min_le_left _ _))))
  have ha₂' : F₂ a n = ⊤ :=
    top_le_iff.mp (ha₂.ge.trans (h₂.antitone n ((min_le_left _ _).trans (min_le_right _ _))))
  have hb₁' : F₁ b n = ⊥ := le_bot_iff.mp ((h₁.antitone n (le_max_left _ _)).trans hb₁.le)
  have hb₂' : F₂ b n = ⊥ := le_bot_iff.mp ((h₂.antitone n (le_max_right _ _)).trans hb₂.le)
  have hsub_iso : ∀ p : ℤ, p ≤ b → IsIso (Φ.subMap p n) := fun p hpb ↦
    Int.leInductionDown (motive := fun k _ ↦ IsIso (Φ.subMap k n))
      (by
        have hz1 := isZero_of_eq_bot hb₁'; have hz2 := isZero_of_eq_bot hb₂'
        rw [hz1.eq_of_src (Φ.subMap b n) (hz1.iso hz2).hom]; infer_instance)
      (fun k _ ih ↦ by
        let φS : ShortComplex.mk
              (Subobject.ofLE (F₁ (k - 1 + 1) n) (F₁ (k - 1) n) (h₁.antitone n (by lia)))
              (gradedPieceπ F₁ h₁.antitone (k - 1) n) (ofLE_comp_gradedPieceπ F₁ h₁.antitone _ n) ⟶
            ShortComplex.mk
              (Subobject.ofLE (F₂ (k - 1 + 1) n) (F₂ (k - 1) n) (h₂.antitone n (by lia)))
              (gradedPieceπ F₂ h₂.antitone (k - 1) n) (ofLE_comp_gradedPieceπ F₂ h₂.antitone _ n) :=
          { τ₁ := Φ.subMap (k - 1 + 1) n, τ₂ := Φ.subMap (k - 1) n, τ₃ := Φ.grMap (k - 1) n
            comm₁₂ := by
              dsimp [FilteredConvergenceHom.subMap]
              rw [← cancel_mono (F₂ (k - 1) n).arrow]; simp [Subobject.factorThru_arrow]
            comm₂₃ := (cokernel.π_desc _ _ _).symm }
        have : IsIso φS.τ₁ := by dsimp [φS]; rw [show k - 1 + 1 = k by lia]; exact ih
        have : IsIso φS.τ₃ := by
          have hgr := comparison_gr_iso Φ r hr hiso (k - 1) (n - (k - 1))
          rw [show (k - 1) + (n - (k - 1)) = n by lia] at hgr; exact hgr
        exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φS
          (filtration_shortExact F₁ h₁.antitone (k - 1) n)
          (filtration_shortExact F₂ h₂.antitone (k - 1) n)) p hpb
  have : IsIso (Φ.subMap a n) := hsub_iso a (min_le_right _ _)
  have : IsIso (F₁ a n).arrow := (Subobject.isIso_arrow_iff_eq_top (F₁ a n)).mpr ha₁'
  have : IsIso (F₂ a n).arrow := (Subobject.isIso_arrow_iff_eq_top (F₂ a n)).mpr ha₂'
  have hfac : (F₁ a n).arrow ≫ Φ.abutMap n = Φ.subMap a n ≫ (F₂ a n).arrow := by
    simp [FilteredConvergenceHom.subMap]
  have : IsIso ((F₁ a n).arrow ≫ Φ.abutMap n) := by rw [hfac]; infer_instance
  exact IsIso.of_isIso_comp_left (F₁ a n).arrow (Φ.abutMap n)
end Comparison

/-! ### 10. Non-degenerate witnesses -/

section Witnesses
open ZeroObject

/-- A constant cohomological spectral sequence concentrated in bidegree `(0, 0)` with value `X`,
zero differentials on every page `r ≥ 2`, and identity page-transition isomorphisms. -/
noncomputable def constantZeroZeroSpectralSeq {C : Type u} [Category.{v} C] [Abelian C] (X : C) :
    CohomSpectralSeq C 2 where
  page r _ :=
    { X := fun pq ↦ if pq = (0, 0) then X else 0, d := fun _ _ ↦ 0, shape := fun _ _ _ ↦ rfl }
  iso r r' pq _ _ := (homologyIsoOfZeroD _ _ pq _ rfl rfl rfl rfl).trans (Iso.refl _)

/-- Non-degenerate witness: for `X = ModuleCat.of ℚ ℚ`, `constantZeroZeroSpectralSeq X` is
first-quadrant, collapses at `E_2`, converges to the graded object concentrated in degree `0` with
value `X`, and has nontrivial `E_∞^{0, 0} ≅ X`. -/
theorem exists_nontrivial_convergesToFiltered :
    ∃ (E : CohomSpectralSeq (ModuleCat.{0} ℚ) 2) (H : ℤ → ModuleCat.{0} ℚ)
      (F : ℤ → ∀ n : ℤ, Subobject (H n)) (hconv : ConvergesToFiltered E H F),
      IsFirstQuadrant E ∧ CollapsesAt E 2 le_rfl ∧
        Nonempty (eInftyPage hconv.stabilizes 0 0 ≅ ModuleCat.of ℚ ℚ) := by
  let X : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let E : CohomSpectralSeq (ModuleCat.{0} ℚ) 2 := constantZeroZeroSpectralSeq X
  let H : ℤ → ModuleCat.{0} ℚ := fun n ↦ if n = 0 then X else 0
  let F : ℤ → ∀ n : ℤ, Subobject (H n) := fun p n ↦ if p ≤ 0 then ⊤ else ⊥
  have hFQ : IsFirstQuadrant E := fun p q hpq ↦ by
    dsimp [E, constantZeroZeroSpectralSeq]
    rw [ite_eq_right_iff.mpr fun h ↦ by rcases hpq with h1 | h2 <;> simp_all]
    exact isZero_zero _
  have hcol : CollapsesAt E 2 le_rfl := fun _ _ _ _ ↦ rfl
  have hF_anti : ∀ n : ℤ, Antitone (F · n) := fun n p₁ p₂ hle ↦ by
    dsimp [F]; split_ifs <;> first | exact le_rfl | exact bot_le | lia
  have hconv : ConvergesToFiltered E H F :=
    { stabilizes := hFQ.firstQuadrantStabilizes, antitone := hF_anti
      bounded := fun n ↦ ⟨0, 1, by simp [F], by simp [F]⟩
      gradedIso := fun p q ↦ by
        by_cases hpq : (p, q) = (0, 0)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
          exact gradedPieceIsoOfEqBot F hF_anti 0 0 (by simp [F]) ≪≫ isoOfEqTop (by simp [F]) ≪≫
            eqToIso (by simp [H]) ≪≫
            (eqToIso (by simp [E, constantZeroZeroSpectralSeq]) : X ≅ (E.page 2 le_rfl).X (0, 0)) ≪≫
            (hcol.pageXIso (0, 0) (hFQ.firstQuadrantStabilizes.stabilizationPage (0, 0))
              (hFQ.firstQuadrantStabilizes.le_stabilizationPage (0, 0))).symm
        · have hz1 : IsZero (gradedPiece F hF_anti p (p + q)) := by
            by_cases hp : p = 0
            · subst hp; have hq : q ≠ 0 := fun h ↦ hpq (Prod.ext rfl h)
              have hH : IsZero (H (0 + q)) := by
                dsimp [H]; rw [ite_eq_right_iff.mpr fun h ↦ by lia]; exact isZero_zero _
              exact IsZero.of_epi (gradedPieceπ F hF_anti 0 (0 + q))
                (IsZero.of_iso hH (isoOfEqTop (by simp [F])))
            · exact isZero_gradedPiece_of_eq F hF_anti p (p + q)
                (by dsimp [F]; split_ifs <;> first | rfl | lia)
          have hz2 : IsZero (eInftyPage hFQ.firstQuadrantStabilizes p q) :=
            E.isZero_page_X_of_le le_rfl (by
              dsimp [E, constantZeroZeroSpectralSeq]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]; exact isZero_zero _)
              _ (hFQ.firstQuadrantStabilizes.le_stabilizationPage (p, q))
          exact hz1.iso hz2 }
  exact ⟨E, H, F, hconv, hFQ, hcol, ⟨hcol.pageXIso (0, 0)
    (hconv.stabilizes.stabilizationPage (0, 0)) (hconv.stabilizes.le_stabilizationPage (0, 0)) ≪≫
    (eqToIso (by simp [E, constantZeroZeroSpectralSeq, X]) :
      (E.page 2 le_rfl).X (0, 0) ≅ ModuleCat.of ℚ ℚ)⟩⟩
end Witnesses
end Algebra.SpectralConvergence
