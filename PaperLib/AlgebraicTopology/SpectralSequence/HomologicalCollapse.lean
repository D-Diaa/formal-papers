/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SpectralSequence.ExactCouple
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Indexing

/-!
# Homological Spectral Sequence Collapse and Finite-Filtration Abutment

Single-column, single-row, and even-total-degree parity collapse criteria for general homological
spectral sequences in an abelian category `C`, together with total-vanishing and single-column
abutment theorems for finite increasing filtrations `F : ℤ → Subobject K` (`F a = ⊥`, `F b = ⊤`),
and concrete `[Nontrivial]` `ModuleCat R` witnesses. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CochainComplex.homologicalFiltrationSingleColumnAbutmentIso`: canonical single-column abutment
  isomorphism `E¹_{p₀, q} ≅ K.homology (-(p₀ + q))` for a finite increasing filtration.
* `CochainComplex.singleColumnStepFiltration`: step filtration concentrated at a single jump `p₀`.
* `CochainComplex.twoTermIdComplex`: two-term contractible cochain complex over `ModuleCat R`.
* `CochainComplex.twoStepAcyclicFiltration`: two-step finite filtration on
  `twoTermIdComplex R 0 ⊞ twoTermIdComplex R 1`.

## Main results

* `CategoryTheory.SpectralSequence.isCollapsedFrom_homological_of_single_column`,
  `CategoryTheory.SpectralSequence.isCollapsedFrom_homological_of_single_row`,
  `CategoryTheory.SpectralSequence.isCollapsedFrom_homological_of_odd_total_isZero`: single-column,
  single-row, and even-total-degree parity collapse criteria for homological spectral sequences.
* `CochainComplex.isZero_homology_of_homologicalFiltration_firstPage_isZero`,
  `CochainComplex.isZero_homology_of_homologicalFiltration_firstPage_isZero_all`: total-degree and
  global `E¹`-vanishing theorems forcing homology vanishing and acyclicity.
* `CochainComplex.homologicalFiltration_singleColumn_isZero_homology_iff`,
  `CochainComplex.homologicalFiltration_singleColumn_exists_not_isZero_iff`: homology vanishing
  and nonvanishing equivalences under single-column concentration of `E¹`.
* `CochainComplex.homologicalFiltration_singleColumnStep_witness`,
  `CochainComplex.isZero_twoTermIdComplex_homology`,
  `CochainComplex.homologicalFiltration_acyclic_witness`: concrete `[Nontrivial]` `ModuleCat R`
  realizability and acyclicity results.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics, vol. 38, Cambridge University Press, 1994, ISBN 0-521-43500-5,
  doi:10.1017/cbo9781139644136.
* John McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press,
  2000, doi:10.1017/cbo9780511626289.

## Tags

spectral sequence, homological filtration, collapse, abutment, cochain complex
-/

public section

universe u

open CategoryTheory Category Limits ZeroObject

/-! ### 1. Homological single-column, single-row, and parity collapse -/

namespace CategoryTheory.SpectralSequence

section HomologicalCollapse

variable {C : Type*} [Category* C] [Abelian C] {r₀ : ℤ}

private lemma isCollapsedFrom_homological_of_rel_isZero
    {E : SpectralSequence C (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) r₀} {r₁ : ℤ}
    (hr₀ : r₀ ≤ r₁)
    (hz : ∀ r, r₁ ≤ r → ∀ pq pq',
      (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).Rel pq pq' →
        IsZero ((E.page r₁ hr₀).X pq) ∨ IsZero ((E.page r₁ hr₀).X pq')) :
    E.IsCollapsedFrom r₁ hr₀ := fun r hr pq pq' ↦ by
  by_cases hrel : (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).Rel pq pq'
  · exact E.page_d_eq_zero_of_le hr₀ (hz r hr pq pq' hrel) r hr
  · exact (E.page r (hr₀.trans hr)).shape pq pq' hrel

/-- **Single-column collapse (homological)**: if a homological spectral sequence is concentrated
in column `p₀` on page `r₁ ≥ 1` (`r₀ ≤ r₁`), then it collapses from page `r₁`. -/
theorem isCollapsedFrom_homological_of_single_column
    (E : SpectralSequence C (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) r₀) {r₁ p₀ : ℤ}
    (hr₀ : r₀ ≤ r₁) (hr₁ : 1 ≤ r₁)
    (hcol : ∀ p q : ℤ, p ≠ p₀ → IsZero ((E.page r₁ hr₀).X (p, q))) :
    E.IsCollapsedFrom r₁ hr₀ :=
  isCollapsedFrom_homological_of_rel_isZero hr₀ fun r hr pq pq' hrel ↦ by
    have h1 : pq.1 + (-r) = pq'.1 := congrArg (·.1) hrel
    exact (by omega : pq.1 ≠ p₀ ∨ pq'.1 ≠ p₀).imp (hcol pq.1 pq.2) (hcol pq'.1 pq'.2)

/-- **Single-row collapse (homological)**: if a homological spectral sequence is concentrated in
row `q₀` on page `r₁ ≥ 2` (`r₀ ≤ r₁`), then it collapses from page `r₁`. -/
theorem isCollapsedFrom_homological_of_single_row
    (E : SpectralSequence C (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) r₀) {r₁ q₀ : ℤ}
    (hr₀ : r₀ ≤ r₁) (hr₂ : 2 ≤ r₁)
    (hrow : ∀ p q : ℤ, q ≠ q₀ → IsZero ((E.page r₁ hr₀).X (p, q))) :
    E.IsCollapsedFrom r₁ hr₀ :=
  isCollapsedFrom_homological_of_rel_isZero hr₀ fun r hr pq pq' hrel ↦ by
    have h2 : pq.2 + (r - 1) = pq'.2 := congrArg (·.2) hrel
    exact (by omega : pq.2 ≠ q₀ ∨ pq'.2 ≠ q₀).imp (hrow pq.1 pq.2) (hrow pq'.1 pq'.2)

/-- **Even-total-degree parity collapse (homological)**: if all odd-total-degree terms vanish on
page `r₁` (`r₀ ≤ r₁`), then the homological spectral sequence collapses from page `r₁`. -/
theorem isCollapsedFrom_homological_of_odd_total_isZero
    (E : SpectralSequence C (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) r₀) {r₁ : ℤ}
    (hr₀ : r₀ ≤ r₁)
    (hodd : ∀ p q : ℤ, Odd (p + q) → IsZero ((E.page r₁ hr₀).X (p, q))) :
    E.IsCollapsedFrom r₁ hr₀ :=
  isCollapsedFrom_homological_of_rel_isZero hr₀ fun r _ pq pq' hrel ↦ by
    have h1 : pq.1 + (-r) = pq'.1 := congrArg (·.1) hrel
    have h2 : pq.2 + (r - 1) = pq'.2 := congrArg (·.2) hrel
    rcases Int.even_or_odd (pq.1 + pq.2) with ⟨k, hk⟩ | hod
    · exact Or.inr (hodd pq'.1 pq'.2 ⟨k - 1, by omega⟩)
    · exact Or.inl (hodd pq.1 pq.2 hod)

end HomologicalCollapse

end CategoryTheory.SpectralSequence

/-! ### 2. Finite increasing filtration abutment theorems -/

namespace CochainComplex

section FiniteFiltrationAbutment

variable {C : Type*} [Category* C] [Abelian C] {K : CochainComplex C ℤ}
  (F : ℤ → Subobject K) (hF : Monotone F)

private lemma isZero_eInfty_of_homologicalFiltration_firstPage_isZero {a b : ℤ}
    (ha : F a = ⊥) (hb : F b = ⊤) {p q : ℤ} (hap : a < p) (hpb : p ≤ b)
    (hz : IsZero (((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p, q))) :
    IsZero ((spectralObject (filtrationFunctor F hF)).EInfty (p - 1) (-(p + q))) := by
  let r : ℤ := max 1 (b - a + 1)
  have hz_r := (homologicalFiltrationSpectralSequence F hF).isZero_page_X_of_le
    le_rfl hz r (le_max_left 1 _)
  have e₁ := homologicalFiltrationSpectralSequencePageXIsoGradedOfFinite F hF ha hb r
    (le_max_left 1 _) p q (by lia) (by lia)
  have e₂ := (spectralObject (filtrationFunctor F hF)).EInftyIsoCokernel (p - 1) (-(p + q))
  exact IsZero.of_iso (IsZero.of_iso hz_r e₁.symm) e₂

/-- **Total-degree vanishing on `E¹` forces homology vanishing**: for a finite increasing
filtration `F a = ⊥`, `F b = ⊤`, if every `E¹_{p, n - p}` vanishes for `a < p ≤ b`, then
`K.homology (-n)` is zero. -/
theorem isZero_homology_of_homologicalFiltration_firstPage_isZero {a b : ℤ}
    (ha : F a = ⊥) (hb : F b = ⊤) (n : ℤ)
    (h : ∀ p : ℤ, a < p → p ≤ b →
      IsZero (((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p, n - p))) :
    IsZero (K.homology (-n)) := by
  by_cases hab : a ≤ b
  · let X := spectralObject (filtrationFunctor F hF)
    have hstep : ∀ q : ℤ, a ≤ q → q < b →
        IsIso (X.abutmentFiltrationMap q (-n)) := fun q haq hqb ↦ by
      have hE : IsZero (X.EInfty q (-n)) := by
        simpa only [show q + 1 - 1 = q by lia,
          show -(q + 1 + (n - (q + 1))) = -n by lia] using
          isZero_eInfty_of_homologicalFiltration_firstPage_isZero F hF ha hb
            (by lia : a < q + 1) (by lia : q + 1 ≤ b) (h (q + 1) (by lia) (by lia))
      have : Mono (X.abutmentFiltrationMap q (-n)) :=
        mono_of_mono_fac (X.abutmentFiltrationMap_ι q (-n))
      have : Epi (X.abutmentFiltrationMap q (-n)) := Preadditive.epi_of_isZero_cokernel _
        (IsZero.of_iso hE (X.EInftyIsoCokernel q (-n)).symm)
      exact isIso_of_mono_of_epi _
    have hzb : IsZero (X.abutmentFiltration b (-n)) :=
      (Int.leInduction (motive := fun q _ ↦ q ≤ b → IsZero (X.abutmentFiltration q (-n)))
        (fun _ ↦ isZero_filtrationAbutmentFiltration F hF ha (-n))
        (fun q haq ih _ ↦ by
          have := hstep q haq (by lia)
          exact IsZero.of_iso (ih (by lia)) (asIso (X.abutmentFiltrationMap q (-n))).symm)
        b hab) le_rfl
    have := isIso_filtrationAbutmentFiltrationι F hF hb (-n)
    exact IsZero.of_iso (IsZero.of_iso hzb (asIso (X.abutmentFiltrationι b (-n))).symm)
      (filtrationAbutmentIso F hF (-n)).symm
  · have hFbot : F b = ⊥ := le_bot_iff.mp (ha ▸ hF (by lia : b ≤ a))
    have : IsIso (F b).arrow := by rw [hb]; infer_instance
    exact IsZero.of_iso ((F b).isZero_homology_of_eq_bot hFbot (-n))
      ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (-n)).mapIso
        (asIso (F b).arrow)).symm

/-- **Global `E¹`-vanishing forces acyclicity**: for a finite increasing filtration
`F a = ⊥`, `F b = ⊤`, if `E¹_{p, q}` vanishes for all `p, q : ℤ`, then `K` is acyclic. -/
theorem isZero_homology_of_homologicalFiltration_firstPage_isZero_all {a b : ℤ}
    (ha : F a = ⊥) (hb : F b = ⊤)
    (h : ∀ p q : ℤ,
      IsZero (((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p, q)))
    (n : ℤ) : IsZero (K.homology n) := by
  simpa only [neg_neg] using isZero_homology_of_homologicalFiltration_firstPage_isZero
    F hF ha hb (-n) fun p _ _ ↦ h p (-n - p)

/-- **Single-column abutment isomorphism**: for a finite increasing filtration `F a = ⊥`,
`F b = ⊤` with `a < p₀ ≤ b`, if `E¹_{p, q}` vanishes for all `p ≠ p₀`, then for every `q : ℤ`
there is a canonical isomorphism `E¹_{p₀, q} ≅ K.homology (-(p₀ + q))`. -/
@[expose] noncomputable def homologicalFiltrationSingleColumnAbutmentIso {a b p₀ : ℤ}
    (ha : F a = ⊥) (hb : F b = ⊤) (hap₀ : a < p₀) (hp₀b : p₀ ≤ b)
    (hcol : ∀ p q : ℤ, p ≠ p₀ →
      IsZero (((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p, q)))
    (q : ℤ) :
    ((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p₀, q) ≅
      K.homology (-(p₀ + q)) := by
  let E := homologicalFiltrationSpectralSequence F hF
  let X := spectralObject (filtrationFunctor F hF)
  let r : ℤ := max 1 (b - a + 1)
  have hcoll : E.IsCollapsedFrom 1 le_rfl :=
    SpectralSequence.isCollapsedFrom_homological_of_single_column E le_rfl le_rfl hcol
  have hE : ∀ q' : ℤ, a ≤ q' → q' < b → q' ≠ p₀ - 1 → IsZero (X.EInfty q' (-(p₀ + q))) :=
    fun q' haq' hq'b hne ↦ by
      simpa only [show q' + 1 - 1 = q' by lia,
        show -(q' + 1 + (p₀ + q - (q' + 1))) = -(p₀ + q) by lia] using
        isZero_eInfty_of_homologicalFiltration_firstPage_isZero F hF ha hb
          (by lia : a < q' + 1) (by lia : q' + 1 ≤ b)
          (hcol (q' + 1) (p₀ + q - (q' + 1)) (by lia))
  exact (hcoll.pageXIso (p₀, q) r (le_max_left 1 _)).symm ≪≫
    homologicalFiltrationSpectralSequencePageXIsoGradedOfFinite F hF ha hb r
      (le_max_left 1 _) p₀ q (by lia) (by lia) ≪≫
    (X.EInftyIsoCokernel (p₀ - 1) (-(p₀ + q))).symm ≪≫
    Abelian.SpectralObject.singleStepAbutmentIso X (by lia : a ≤ p₀ - 1) (by lia : p₀ - 1 < b)
      (isZero_filtrationAbutmentFiltration F hF ha (-(p₀ + q)))
      (isIso_filtrationAbutmentFiltrationι F hF hb (-(p₀ + q))) hE ≪≫
    filtrationAbutmentIso F hF (-(p₀ + q))

/-- Under single-column concentration of `E¹` at `p₀` (`a < p₀ ≤ b`), `K.homology (-(p₀ + q))`
is zero if and only if `E¹_{p₀, q}` is zero. -/
theorem homologicalFiltration_singleColumn_isZero_homology_iff {a b p₀ : ℤ}
    (ha : F a = ⊥) (hb : F b = ⊤) (hap₀ : a < p₀) (hp₀b : p₀ ≤ b)
    (hcol : ∀ p q : ℤ, p ≠ p₀ →
      IsZero (((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p, q)))
    (q : ℤ) :
    IsZero (K.homology (-(p₀ + q))) ↔
      IsZero (((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p₀, q)) :=
  have e := homologicalFiltrationSingleColumnAbutmentIso F hF ha hb hap₀ hp₀b hcol q
  ⟨fun h ↦ IsZero.of_iso h e, fun h ↦ IsZero.of_iso h e.symm⟩

/-- Under single-column concentration of `E¹` at `p₀` (`a < p₀ ≤ b`), `K` has nonvanishing
homology in some degree if and only if the `p₀`-column of `E¹` has a nonvanishing entry. -/
theorem homologicalFiltration_singleColumn_exists_not_isZero_iff {a b p₀ : ℤ}
    (ha : F a = ⊥) (hb : F b = ⊤) (hap₀ : a < p₀) (hp₀b : p₀ ≤ b)
    (hcol : ∀ p q : ℤ, p ≠ p₀ →
      IsZero (((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p, q))) :
    (∃ n : ℤ, ¬ IsZero (K.homology n)) ↔
      (∃ q : ℤ,
        ¬ IsZero (((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p₀, q))) := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n - p₀, fun hz ↦ hn ?_⟩
    rw [show n = -(p₀ + (-n - p₀)) by lia]
    exact (homologicalFiltration_singleColumn_isZero_homology_iff F hF ha hb hap₀ hp₀b hcol
      (-n - p₀)).mpr hz
  · rintro ⟨q, hq⟩
    exact ⟨-(p₀ + q), fun hz ↦ hq ((homologicalFiltration_singleColumn_isZero_homology_iff
      F hF ha hb hap₀ hp₀b hcol q).mp hz)⟩

end FiniteFiltrationAbutment

/-! ### 3. Concrete `[Nontrivial]` witnesses -/

section Witnesses

private noncomputable def cokernelOfLEBotIso {C : Type*} [Category* C] [Abelian C]
    {X : C} (Q : Subobject X) :
    cokernel (Subobject.ofLE (⊥ : Subobject X) Q bot_le) ≅ (Q : C) :=
  have hzero : Subobject.ofLE (⊥ : Subobject X) Q bot_le = 0 :=
    (IsZero.of_iso (isZero_zero _) Subobject.botCoeIsoZero).eq_of_src _ _
  cokernelIsoOfEq hzero ≪≫ cokernelZeroIsoTarget

private lemma not_isZero_moduleCat_self (R : Type u) [Ring R] [Nontrivial R] :
    ¬ IsZero (ModuleCat.of R R) := fun hz ↦ by
  rw [ModuleCat.isZero_iff_subsingleton] at hz
  exact false_of_nontrivial_of_subsingleton R

private lemma isZero_firstPage_of_subobject_eq {C : Type*} [Category* C] [Abelian C]
    {K : CochainComplex C ℤ} (F : ℤ → Subobject K) (hF : Monotone F) {p q : ℤ}
    (heq : F (p - 1) = F p) :
    IsZero (((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p, q)) := by
  have : IsIso (Subobject.ofLE (F p) (F p) le_rfl) := by
    rw [Subobject.ofLE_refl]
    infer_instance
  have hzcok : IsZero ((cokernel (Subobject.ofLE (F p) (F p) le_rfl)).homology (-(p + q))) :=
    (HomologicalComplex.acyclic_of_isZero _ (isZero_cokernel_of_epi _) _).isZero_homology
  have e₁ : cokernel (Subobject.ofLE (F (p - 1)) (F p) (hF (by lia))) ≅
      cokernel (Subobject.ofLE (F p) (F p) le_rfl) :=
    Subobject.cokernelOfLEIsoOfEq heq rfl _ _
  have e₂ : ((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p, q) ≅
      (cokernel (Subobject.ofLE (F p) (F p) le_rfl)).homology (-(p + q)) :=
    homologicalFiltrationSpectralSequenceFirstPageXIso F hF p q ≪≫
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (-(p + q))).mapIso e₁
  exact IsZero.of_iso hzcok e₂

/-- Step filtration concentrated at jump `p₀`: `⊥` for `p < p₀` and `⊤` for `p ≥ p₀`. -/
@[expose] noncomputable def singleColumnStepFiltration {C : Type*} [Category* C] [Abelian C]
    {K : CochainComplex C ℤ} (p₀ : ℤ) (p : ℤ) : Subobject K :=
  if p < p₀ then ⊥ else ⊤

/-- Definitional unfolding of `singleColumnStepFiltration`. -/
theorem singleColumnStepFiltration_def {C : Type*} [Category* C] [Abelian C]
    {K : CochainComplex C ℤ} (p₀ p : ℤ) :
    singleColumnStepFiltration (K := K) p₀ p = if p < p₀ then ⊥ else ⊤ := rfl

/-- Below `p₀`, `singleColumnStepFiltration p₀` equals `⊥`. -/
@[simp, grind =]
theorem singleColumnStepFiltration_of_lt {C : Type*} [Category* C] [Abelian C]
    {K : CochainComplex C ℤ} (p₀ : ℤ) {p : ℤ} (hp : p < p₀) :
    singleColumnStepFiltration (K := K) p₀ p = ⊥ :=
  ite_eq_left hp

/-- From `p₀` upward, `singleColumnStepFiltration p₀` equals `⊤`. -/
@[simp, grind =]
theorem singleColumnStepFiltration_of_le {C : Type*} [Category* C] [Abelian C]
    {K : CochainComplex C ℤ} (p₀ : ℤ) {p : ℤ} (hp : p₀ ≤ p) :
    singleColumnStepFiltration (K := K) p₀ p = ⊤ :=
  ite_eq_right (not_lt.mpr hp)

/-- Monotonicity of `singleColumnStepFiltration`. -/
theorem monotone_singleColumnStepFiltration {C : Type*} [Category* C] [Abelian C]
    {K : CochainComplex C ℤ} (p₀ : ℤ) : Monotone (singleColumnStepFiltration (K := K) p₀) := by
  intro p₁ p₂ hp
  dsimp [singleColumnStepFiltration]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact bot_le
  · lia
  · exact le_rfl

/-- **Single-column `[Nontrivial]` witness**: filtering `single (ModuleCat R) (up ℤ) 0 R` by
`singleColumnStepFiltration p₀` concentrates `E¹` in column `p₀`, gives `¬ IsZero E¹_{p₀, -p₀}`,
and yields `¬ IsZero (K.homology 0)` via `homologicalFiltrationSingleColumnAbutmentIso`. -/
theorem homologicalFiltration_singleColumnStep_witness (R : Type u) [Ring R] [Nontrivial R]
    (p₀ : ℤ) :
    let K := (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of R R)
    let F := singleColumnStepFiltration (K := K) p₀
    let hF := monotone_singleColumnStepFiltration (K := K) p₀
    (∀ p q : ℤ, p ≠ p₀ →
      IsZero (((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p, q))) ∧
    ¬ IsZero (((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p₀, -p₀)) ∧
    ¬ IsZero (K.homology 0) := by
  intro K F hF
  have ha : F (p₀ - 1) = ⊥ := singleColumnStepFiltration_of_lt p₀ (by lia)
  have hb : F p₀ = ⊤ := singleColumnStepFiltration_of_le p₀ le_rfl
  have hcol : ∀ p q : ℤ, p ≠ p₀ →
      IsZero (((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p, q)) :=
    fun p q hp ↦ isZero_firstPage_of_subobject_eq F hF (by
      dsimp [F, singleColumnStepFiltration]
      split_ifs <;> first | rfl | lia)
  have hcok_iso : cokernel (Subobject.ofLE (F (p₀ - 1)) (F p₀) (hF (by lia))) ≅ K :=
    Subobject.cokernelOfLEIsoOfEq ha hb _ bot_le ≪≫
      cokernelOfLEBotIso (⊤ : Subobject K) ≪≫ asIso (⊤ : Subobject K).arrow
  have hk_iso : K.homology 0 ≅ ModuleCat.of R R :=
    (K.isoHomologyπ (-1) 0 ((ComplexShape.up ℤ).prev_eq' (by rw [ComplexShape.up_Rel]; lia))
        (HomologicalComplex.single_obj_d _ _ _ _ _)).symm ≪≫
      K.iCyclesIso 0 1 ((ComplexShape.up ℤ).next_eq' (by rw [ComplexShape.up_Rel]; lia))
        (HomologicalComplex.single_obj_d _ _ _ _ _) ≪≫
      HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R)
  have he1_iso : ((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p₀, -p₀) ≅
      ModuleCat.of R R :=
    homologicalFiltrationSpectralSequenceFirstPageXIso F hF p₀ (-p₀) ≪≫
      eqToIso (by rw [show -(p₀ + -p₀) = (0 : ℤ) by lia]) ≪≫
      HomologicalComplex.homologyMapIso hcok_iso 0 ≪≫ hk_iso
  have hne1 : ¬ IsZero
      (((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p₀, -p₀)) :=
    fun hz ↦ not_isZero_moduleCat_self R (IsZero.of_iso hz he1_iso.symm)
  have habut : ((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p₀, -p₀) ≅
      K.homology 0 :=
    homologicalFiltrationSingleColumnAbutmentIso F hF ha hb (by lia : p₀ - 1 < p₀) le_rfl
      hcol (-p₀) ≪≫ eqToIso (by rw [show -(p₀ + -p₀) = (0 : ℤ) by lia])
  exact ⟨hcol, hne1, fun hz ↦ hne1 (IsZero.of_iso hz habut)⟩

/-- Two-term contractible cochain complex over `ModuleCat R` with carrier `R` in degrees `k` and
`k + 1` and identity differential `d k (k + 1)`. -/
@[expose, simps X]
def twoTermIdComplex (R : Type u) [Ring R] (k : ℤ) : CochainComplex (ModuleCat.{u} R) ℤ where
  X n := if n = k ∨ n = k + 1 then ModuleCat.of R R else ModuleCat.of R PUnit
  d n m := if h : n = k ∧ m = k + 1 then
      eqToHom (ite_eq_left (Or.inl h.1)) ≫ 𝟙 (ModuleCat.of R R) ≫
        eqToHom (ite_eq_left (Or.inr h.2)).symm
    else 0
  shape _ _ hnm := dite_eq_right fun ⟨hn, hm⟩ ↦ hnm (by rw [ComplexShape.up_Rel, hn, hm])
  d_comp_d' n m l _ _ := by
    by_cases h₁ : n = k ∧ m = k + 1
    · have h₂ : ¬ (m = k ∧ l = k + 1) := fun _ ↦ by lia
      rw [dite_eq_right h₂, comp_zero]
    · rw [dite_eq_right h₁, zero_comp]

/-- Homology of `twoTermIdComplex R k` vanishes in every degree `n : ℤ`. -/
theorem isZero_twoTermIdComplex_homology (R : Type u) [Ring R] (k n : ℤ) :
    IsZero ((twoTermIdComplex R k).homology n) := by
  let K := twoTermIdComplex R k
  have hleft : K.X k = ModuleCat.of R R := ite_eq_left (Or.inl rfl)
  have hright : K.X (k + 1) = ModuleCat.of R R := ite_eq_left (Or.inr rfl)
  have hd_self : K.d k (k + 1) =
      eqToHom hleft ≫ 𝟙 (ModuleCat.of R R) ≫ eqToHom hright.symm :=
    dite_eq_left ⟨rfl, rfl⟩
  have : IsIso (K.d k (k + 1)) := by
    rw [hd_self]
    infer_instance
  by_cases hnk : n = k
  · subst hnk
    have hcyc : K.iCycles n = 0 := by
      rw [← cancel_mono (K.d n (n + 1)), K.iCycles_d, zero_comp]
    have hzc : IsZero (K.cycles n) := (IsZero.iff_id_eq_zero _).mpr (by
      rw [← cancel_mono (K.iCycles n), id_comp, zero_comp, hcyc])
    exact IsZero.of_epi (K.homologyπ n) hzc
  · by_cases hnk1 : n = k + 1
    · subst hnk1
      have hop : K.pOpcycles (k + 1) = 0 := by
        rw [← cancel_epi (K.d k (k + 1)), K.d_pOpcycles, comp_zero]
      have hzop : IsZero (K.opcycles (k + 1)) := (IsZero.iff_id_eq_zero _).mpr (by
        rw [← cancel_epi (K.pOpcycles (k + 1)), comp_id, comp_zero, hop])
      exact IsZero.of_mono (K.homologyι (k + 1)) hzop
    · have hx_eq : K.X n = ModuleCat.of R PUnit := ite_eq_right (fun h ↦ h.elim hnk hnk1)
      have hzx : IsZero (K.X n) := IsZero.of_iso
        ((ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of R PUnit)).mpr inferInstance)
        (eqToIso hx_eq)
      exact (K.sc n).isZero_homology_of_isZero_X₂ hzx

/-- Two-step finite increasing filtration on `twoTermIdComplex R 0 ⊞ twoTermIdComplex R 1`:
`⊥` for `p ≤ 0`, `Subobject.mk biprod.inl` at `p = 1`, and `⊤` for `p ≥ 2`. -/
@[expose] noncomputable def twoStepAcyclicFiltration (R : Type u) [Ring R] (p : ℤ) :
    Subobject (twoTermIdComplex R 0 ⊞ twoTermIdComplex R 1) :=
  if p ≤ 0 then ⊥
  else if p = 1 then
    Subobject.mk (biprod.inl : twoTermIdComplex R 0 ⟶ twoTermIdComplex R 0 ⊞ twoTermIdComplex R 1)
  else ⊤

/-- Definitional unfolding of `twoStepAcyclicFiltration`. -/
theorem twoStepAcyclicFiltration_def (R : Type u) [Ring R] (p : ℤ) :
    twoStepAcyclicFiltration R p =
      if p ≤ 0 then ⊥
      else if p = 1 then
        Subobject.mk
          (biprod.inl : twoTermIdComplex R 0 ⟶ twoTermIdComplex R 0 ⊞ twoTermIdComplex R 1)
      else ⊤ := rfl

/-- For `p ≤ 0`, `twoStepAcyclicFiltration R p` equals `⊥`. -/
@[simp, grind =]
theorem twoStepAcyclicFiltration_of_nonpos (R : Type u) [Ring R] {p : ℤ} (hp : p ≤ 0) :
    twoStepAcyclicFiltration R p = ⊥ :=
  ite_eq_left hp

/-- At `p = 1`, `twoStepAcyclicFiltration R 1` equals `Subobject.mk biprod.inl`. -/
@[simp, grind =]
theorem twoStepAcyclicFiltration_one (R : Type u) [Ring R] :
    twoStepAcyclicFiltration R 1 =
      Subobject.mk
        (biprod.inl : twoTermIdComplex R 0 ⟶ twoTermIdComplex R 0 ⊞ twoTermIdComplex R 1) := by
  rw [twoStepAcyclicFiltration_def, ite_eq_right (by lia), ite_eq_left rfl]

/-- For `2 ≤ p`, `twoStepAcyclicFiltration R p` equals `⊤`. -/
@[simp, grind =]
theorem twoStepAcyclicFiltration_of_two_le (R : Type u) [Ring R] {p : ℤ} (hp : 2 ≤ p) :
    twoStepAcyclicFiltration R p = ⊤ := by
  rw [twoStepAcyclicFiltration_def, ite_eq_right (by lia), ite_eq_right (by lia)]

/-- Monotonicity of `twoStepAcyclicFiltration`. -/
theorem monotone_twoStepAcyclicFiltration (R : Type u) [Ring R] :
    Monotone (twoStepAcyclicFiltration R) := by
  intro p₁ p₂ hp
  dsimp [twoStepAcyclicFiltration]
  split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | lia

/-- **Acyclic two-step `[Nontrivial]` witness**: on the nontrivial complex
`twoTermIdComplex R 0 ⊞ twoTermIdComplex R 1` (`[Nontrivial R]`), the non-constant two-step
filtration `twoStepAcyclicFiltration R` has `E¹_{p, q} = 0` for all `p, q : ℤ` and therefore
forces `IsZero (K.homology n)` for all `n : ℤ`. -/
theorem homologicalFiltration_acyclic_witness (R : Type u) [Ring R] [Nontrivial R] :
    let K := twoTermIdComplex R 0 ⊞ twoTermIdComplex R 1
    let F := twoStepAcyclicFiltration R
    let hF := monotone_twoStepAcyclicFiltration R
    ¬ IsZero (K.X 0) ∧
    F 0 < F 1 ∧ F 1 < F 2 ∧
    (∀ p q : ℤ,
      IsZero (((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p, q))) ∧
    (∀ n : ℤ, IsZero (K.homology n)) := by
  intro K F hF
  let K₀ := twoTermIdComplex R 0
  let K₁ := twoTermIdComplex R 1
  -- Step 1: Verify nontriviality of `K₀.X 0`, `K₁.X 2`, and `K.X 0`.
  have hK₀0 : K₀.X 0 = ModuleCat.of R R := by
    rw [twoTermIdComplex_X, ite_eq_left (Or.inl rfl)]
  have hK₁2 : K₁.X 2 = ModuleCat.of R R := by
    rw [twoTermIdComplex_X, ite_eq_left (Or.inr (by lia))]
  have hntK₀0 : ¬ IsZero (K₀.X 0) := fun hz ↦
    not_isZero_moduleCat_self R (IsZero.of_iso hz (eqToIso hK₀0.symm))
  have hntK₁2 : ¬ IsZero (K₁.X 2) := fun hz ↦
    not_isZero_moduleCat_self R (IsZero.of_iso hz (eqToIso hK₁2.symm))
  have hntK0 : ¬ IsZero (K.X 0) := fun hz ↦ by
    have hsplit : (biprod.inl : K₀ ⟶ K).f 0 ≫ (biprod.fst : K ⟶ K₀).f 0 = 𝟙 (K₀.X 0) :=
      HomologicalComplex.biprod_inl_fst_f K₀ K₁ 0
    have hid0 : 𝟙 (K₀.X 0) = 0 := by
      rw [← hsplit, hz.eq_of_tgt ((biprod.inl : K₀ ⟶ K).f 0) 0, zero_comp]
    exact hntK₀0 ((IsZero.iff_id_eq_zero _).mpr hid0)
  -- Step 2: Establish strict filtration inclusions `F 0 < F 1 < F 2`.
  have hF0 : F 0 = ⊥ := twoStepAcyclicFiltration_of_nonpos R le_rfl
  have hF1 : F 1 = Subobject.mk (biprod.inl : K₀ ⟶ K) := twoStepAcyclicFiltration_one R
  have hF2 : F 2 = ⊤ := twoStepAcyclicFiltration_of_two_le R le_rfl
  have hlt01 : F 0 < F 1 := lt_of_le_of_ne (hF (by lia)) fun heq ↦ by
    have hbot : Subobject.mk (biprod.inl : K₀ ⟶ K) = ⊥ := hF1.symm.trans (heq.symm.trans hF0)
    have hzar : (biprod.inl : K₀ ⟶ K) = 0 := by
      have har := Subobject.arrow_congr _ _ hbot
      rw [Subobject.bot_arrow, comp_zero] at har
      rw [← Subobject.underlyingIso_arrow (biprod.inl : K₀ ⟶ K), ← har, comp_zero]
    have hsplit := HomologicalComplex.biprod_inl_fst_f K₀ K₁ 0
    rw [hzar, HomologicalComplex.zero_f, zero_comp] at hsplit
    exact hntK₀0 ((IsZero.iff_id_eq_zero _).mpr hsplit.symm)
  have hlt12 : F 1 < F 2 := lt_of_le_of_ne (hF (by lia)) fun heq ↦ by
    have htop : Subobject.mk (biprod.inl : K₀ ⟶ K) = ⊤ := hF1.symm.trans (heq.trans hF2)
    have : IsIso (Subobject.mk (biprod.inl : K₀ ⟶ K)).arrow := by rw [htop]; infer_instance
    have : IsIso (biprod.inl : K₀ ⟶ K) := by
      rw [← Subobject.underlyingIso_arrow (biprod.inl : K₀ ⟶ K)]
      exact IsIso.comp_isIso
    have : Epi (biprod.inl : K₀ ⟶ K) := inferInstance
    have hsnd0 : (biprod.snd : K ⟶ K₁) = 0 := by
      rw [← cancel_epi (biprod.inl : K₀ ⟶ K), biprod.inl_snd, comp_zero]
    have hsplit : (biprod.inr : K₁ ⟶ K).f 2 ≫ (biprod.snd : K ⟶ K₁).f 2 = 𝟙 (K₁.X 2) := by
      rw [← HomologicalComplex.comp_f, biprod.inr_snd, HomologicalComplex.id_f]
    rw [hsnd0, HomologicalComplex.zero_f, comp_zero] at hsplit
    exact hntK₁2 ((IsZero.iff_id_eq_zero _).mpr hsplit.symm)
  -- Step 3: Show every `E¹_{p, q}` entry vanishes across `p = 1`, `p = 2`, and `p ∉ {1, 2}`.
  have he1 : ∀ p q : ℤ,
      IsZero (((homologicalFiltrationSpectralSequence F hF).page 1 le_rfl).X (p, q)) := by
    intro p q
    by_cases hp1 : p = 1
    · subst hp1
      have hcok1 : cokernel (Subobject.ofLE (F (1 - 1)) (F 1) (hF (by lia))) ≅ K₀ :=
        Subobject.cokernelOfLEIsoOfEq hF0 hF1 _ bot_le ≪≫
          cokernelOfLEBotIso (Subobject.mk (biprod.inl : K₀ ⟶ K)) ≪≫
          Subobject.underlyingIso (biprod.inl : K₀ ⟶ K)
      exact IsZero.of_iso (isZero_twoTermIdComplex_homology R 0 (-(1 + q)))
        (homologicalFiltrationSpectralSequenceFirstPageXIso F hF 1 q ≪≫
          HomologicalComplex.homologyMapIso hcok1 (-(1 + q)))
    · by_cases hp2 : p = 2
      · subst hp2
        have hfac : ((Subobject.underlyingIso (biprod.inl : K₀ ⟶ K)).inv ≫
              Subobject.ofLE (Subobject.mk (biprod.inl : K₀ ⟶ K)) (⊤ : Subobject K) le_top) ≫
            (⊤ : Subobject K).arrow = (biprod.inl : K₀ ⟶ K) := by
          rw [assoc, Subobject.ofLE_arrow, Subobject.underlyingIso_arrow]
        have hcok2 : cokernel (Subobject.ofLE (F (2 - 1)) (F 2) (hF (by lia))) ≅ K₁ :=
          Subobject.cokernelOfLEIsoOfEq hF1 hF2 _ le_top ≪≫
            (cokernelEpiComp (Subobject.underlyingIso (biprod.inl : K₀ ⟶ K)).inv _).symm ≪≫
            (cokernelCompIsIso _ (⊤ : Subobject K).arrow).symm ≪≫
            cokernelIsoOfEq hfac ≪≫
            cokernelBiprodInlIso
        exact IsZero.of_iso (isZero_twoTermIdComplex_homology R 1 (-(2 + q)))
          (homologicalFiltrationSpectralSequenceFirstPageXIso F hF 2 q ≪≫
            HomologicalComplex.homologyMapIso hcok2 (-(2 + q)))
      · exact isZero_firstPage_of_subobject_eq F hF (by
          dsimp [F, twoStepAcyclicFiltration]
          split_ifs <;> first | rfl | lia)
  -- Step 4: Conclude total acyclicity from global `E¹`-vanishing.
  exact ⟨hntK0, hlt01, hlt12, he1,
    isZero_homology_of_homologicalFiltration_firstPage_isZero_all F hF hF0 hF2 he1⟩

end Witnesses

end CochainComplex
