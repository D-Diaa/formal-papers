module

public import PaperLib.AlgebraicTopology.SpectralSequence.ExactCouple

import Mathlib.Algebra.FiveLemma

/-!
# Motivic Effective Spectral Sequence Degrees, Collapse, and the Graded Five Lemma

This module provides reusable Layer 3 infrastructure for trigraded motivic effective spectral
sequences over `ℤ × ℤ × ℤ` and graded long-exact-sequence comparisons:

1. **Trigraded motivic effective degrees (`MotivicEffective`)**: canonical coordinate projections
   `stem` (`s`), `adamsNovikovFiltration` (`f = 2q - s`), `motivicWeight` (`w`), `coweight`
   (`s - w`), and `effectiveFiltration` (`(s + f) / 2`), with parity theorems and full `@[simp]`
   APIs.
2. **Effective differential degree and degeneration (`ComplexShape.effective`,
   `CategoryTheory.SpectralSequence`)**: `MotivicEffective.diffDeg r = (-1, 2 * r + 1, 0)`
   satisfying `coweight (d + diffDeg r) = coweight d - 1`, `effectiveFiltration (d + diffDeg r) =
   effectiveFiltration d + r`, and parity preservation, together with specializations of
   `CategoryTheory.SpectralSequence.page_d_eq_zero_of_forall_isZero`, `pageXIsoOfLEOfIsZero`, and
   `IsCollapsedFrom` (including coweight-band and effective-filtration-band collapse).
3. **Graded Five Lemma (`AddMonoidHom`)**: pointwise and global five-lemma bijectivity for
   `κ`-indexed long exact sequences of additive groups with arbitrary shift `δ : κ`.
4. **Nontrivial and sharpness witnesses**: a concrete `ModuleCat ℤ` complex of shape
   `ComplexShape.effective 1` with active differential `d₁ : (4, 0, 2) ⟶ (3, 3, 2)`,
   `[Nontrivial]` homology and spectral sequence survival, plus a sharpness witness confirming why
   `diffDeg 1 = (-1, 3, 0)` and not `(-1, 1, 0)`.

## Main declarations

* `MotivicEffective.stem`, `MotivicEffective.adamsNovikovFiltration`,
  `MotivicEffective.motivicWeight`, `MotivicEffective.coweight`,
  `MotivicEffective.effectiveFiltration`, `MotivicEffective.two_mul_effectiveFiltration_eq`,
  `MotivicEffective.adamsNovikovFiltration_eq_two_mul_effective_sub_stem`,
  `MotivicEffective.diffDeg`, `MotivicEffective.coweight_add_diffDeg`,
  `MotivicEffective.effectiveFiltration_add_diffDeg`, `MotivicEffective.parity_add_diffDeg`
* `ComplexShape.effective`,
  `CategoryTheory.SpectralSequence.page_d_effective_eq_zero_of_forall_isZero`,
  `CategoryTheory.SpectralSequence.pageXIsoOfNeighborsIsZero`,
  `CategoryTheory.SpectralSequence.isCollapsedFrom_effective_of_forall_isZero`,
  `CategoryTheory.SpectralSequence.pageXIsoOfCoweightNotMem`,
  `CategoryTheory.SpectralSequence.isCollapsedFrom_effective_of_coweight_not_mem`,
  `CategoryTheory.SpectralSequence.isCollapsedFrom_effective_of_effectiveFiltration_band`
* `AddMonoidHom.bijective_of_longExact`, `AddMonoidHom.forall_bijective_of_longExact`
* `MotivicEffective.witnessComplex`, `MotivicEffective.witnessSpectralSequence`,
  `MotivicEffective.witnessComplex_d_ne_zero`,
  `MotivicEffective.witnessComplex_homology_nontrivial`,
  `MotivicEffective.witnessSpectralSequence_survival`, `MotivicEffective.diffDeg_sharpness_witness`
-/

@[expose] public section

/-! ### 1. Trigraded motivic effective degrees and differential shift calculus -/

namespace MotivicEffective

/-- Topological stem `s` of a trigraded degree `(s, f, w) : ℤ × ℤ × ℤ`. -/
def stem (d : ℤ × ℤ × ℤ) : ℤ := d.1

/-- Adams–Novikov filtration `f` (`f = 2q - s`) of a trigraded degree `(s, f, w) : ℤ × ℤ × ℤ`. -/
def adamsNovikovFiltration (d : ℤ × ℤ × ℤ) : ℤ := d.2.1

/-- Motivic weight `w` of a trigraded degree `(s, f, w) : ℤ × ℤ × ℤ`. -/
def motivicWeight (d : ℤ × ℤ × ℤ) : ℤ := d.2.2

/-- Motivic coweight `s - w` of a trigraded degree `(s, f, w) : ℤ × ℤ × ℤ`. -/
def coweight (d : ℤ × ℤ × ℤ) : ℤ := d.1 - d.2.2

/-- Effective filtration `q = (s + f) / 2` of a trigraded degree `(s, f, w) : ℤ × ℤ × ℤ`. -/
def effectiveFiltration (d : ℤ × ℤ × ℤ) : ℤ := (d.1 + d.2.1) / 2

/-- Page-`r` differential tridegree `(-1, 2 * r + 1, 0)` in `(s, f, w)`-coordinates. -/
def diffDeg (r : ℤ) : ℤ × ℤ × ℤ := (-1, 2 * r + 1, 0)

/-- Definitional unfolding of `stem`. -/
theorem stem_def (d : ℤ × ℤ × ℤ) : stem d = d.1 := rfl

/-- Definitional unfolding of `adamsNovikovFiltration`. -/
theorem adamsNovikovFiltration_def (d : ℤ × ℤ × ℤ) : adamsNovikovFiltration d = d.2.1 := rfl

/-- Definitional unfolding of `motivicWeight`. -/
theorem motivicWeight_def (d : ℤ × ℤ × ℤ) : motivicWeight d = d.2.2 := rfl

/-- Definitional unfolding of `coweight`. -/
theorem coweight_def (d : ℤ × ℤ × ℤ) : coweight d = d.1 - d.2.2 := rfl

/-- Definitional unfolding of `effectiveFiltration`. -/
theorem effectiveFiltration_def (d : ℤ × ℤ × ℤ) : effectiveFiltration d = (d.1 + d.2.1) / 2 := rfl

/-- Definitional unfolding of `diffDeg`. -/
theorem diffDeg_def (r : ℤ) : diffDeg r = (-1, 2 * r + 1, 0) := rfl

@[simp, grind =] theorem stem_mk (s f w : ℤ) : stem (s, f, w) = s := rfl

@[simp, grind =] theorem stem_zero : stem 0 = 0 := rfl

@[simp, grind =] theorem stem_add (d₁ d₂ : ℤ × ℤ × ℤ) : stem (d₁ + d₂) = stem d₁ + stem d₂ := rfl

@[simp, grind =] theorem stem_neg (d : ℤ × ℤ × ℤ) : stem (-d) = -stem d := rfl

@[simp, grind =] theorem stem_sub (d₁ d₂ : ℤ × ℤ × ℤ) : stem (d₁ - d₂) = stem d₁ - stem d₂ := rfl

@[simp, grind =] theorem stem_smul (n : ℤ) (d : ℤ × ℤ × ℤ) : stem (n • d) = n * stem d := rfl

@[simp, grind =] theorem adamsNovikovFiltration_mk (s f w : ℤ) :
    adamsNovikovFiltration (s, f, w) = f := rfl

@[simp, grind =] theorem adamsNovikovFiltration_zero : adamsNovikovFiltration 0 = 0 := rfl

@[simp, grind =] theorem adamsNovikovFiltration_add (d₁ d₂ : ℤ × ℤ × ℤ) :
    adamsNovikovFiltration (d₁ + d₂) =
      adamsNovikovFiltration d₁ + adamsNovikovFiltration d₂ := rfl

@[simp, grind =] theorem adamsNovikovFiltration_neg (d : ℤ × ℤ × ℤ) :
    adamsNovikovFiltration (-d) = -adamsNovikovFiltration d := rfl

@[simp, grind =] theorem adamsNovikovFiltration_sub (d₁ d₂ : ℤ × ℤ × ℤ) :
    adamsNovikovFiltration (d₁ - d₂) =
      adamsNovikovFiltration d₁ - adamsNovikovFiltration d₂ := rfl

@[simp, grind =] theorem adamsNovikovFiltration_smul (n : ℤ) (d : ℤ × ℤ × ℤ) :
    adamsNovikovFiltration (n • d) = n * adamsNovikovFiltration d := rfl

@[simp, grind =] theorem motivicWeight_mk (s f w : ℤ) : motivicWeight (s, f, w) = w := rfl

@[simp, grind =] theorem motivicWeight_zero : motivicWeight 0 = 0 := rfl

@[simp, grind =] theorem motivicWeight_add (d₁ d₂ : ℤ × ℤ × ℤ) :
    motivicWeight (d₁ + d₂) = motivicWeight d₁ + motivicWeight d₂ := rfl

@[simp, grind =] theorem motivicWeight_neg (d : ℤ × ℤ × ℤ) :
    motivicWeight (-d) = -motivicWeight d := rfl

@[simp, grind =] theorem motivicWeight_sub (d₁ d₂ : ℤ × ℤ × ℤ) :
    motivicWeight (d₁ - d₂) = motivicWeight d₁ - motivicWeight d₂ := rfl

@[simp, grind =] theorem motivicWeight_smul (n : ℤ) (d : ℤ × ℤ × ℤ) :
    motivicWeight (n • d) = n * motivicWeight d := rfl

@[simp, grind =] theorem coweight_mk (s f w : ℤ) : coweight (s, f, w) = s - w := rfl

@[simp, grind =] theorem coweight_zero : coweight 0 = 0 := rfl

/-- Coweight expressed as `stem d - motivicWeight d`. -/
theorem coweight_eq_stem_sub_motivicWeight (d : ℤ × ℤ × ℤ) :
    coweight d = stem d - motivicWeight d := rfl

@[simp, grind =] theorem coweight_add (d₁ d₂ : ℤ × ℤ × ℤ) :
    coweight (d₁ + d₂) = coweight d₁ + coweight d₂ := by
  simp only [coweight_def, Prod.fst_add, Prod.snd_add]; ring

@[simp, grind =] theorem coweight_neg (d : ℤ × ℤ × ℤ) :
    coweight (-d) = -coweight d := by
  simp only [coweight_def, Prod.fst_neg, Prod.snd_neg]; ring

@[simp, grind =] theorem coweight_sub (d₁ d₂ : ℤ × ℤ × ℤ) :
    coweight (d₁ - d₂) = coweight d₁ - coweight d₂ := by
  simp only [coweight_def, Prod.fst_sub, Prod.snd_sub]; ring

/-- Motivic coweight is $\mathbb{Z}$-homogeneous under scalar multiplication:
`coweight (n • d) = n * coweight d`. -/
@[grind =] theorem coweight_smul (n : ℤ) (d : ℤ × ℤ × ℤ) :
    coweight (n • d) = n * coweight d := by
  simp only [coweight_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

@[simp, grind =] theorem effectiveFiltration_mk (s f w : ℤ) :
    effectiveFiltration (s, f, w) = (s + f) / 2 := rfl

@[simp, grind =] theorem effectiveFiltration_zero : effectiveFiltration 0 = 0 := rfl

/-- Parity recovery: when `2 ∣ s + f`, `2 * effectiveFiltration d = s + f`. -/
theorem two_mul_effectiveFiltration_eq {d : ℤ × ℤ × ℤ} (hd : 2 ∣ d.1 + d.2.1) :
    2 * effectiveFiltration d = d.1 + d.2.1 :=
  Int.mul_ediv_cancel' hd

/-- Expresses Adams–Novikov filtration as `2 * q - s` under even total parity `2 ∣ s + f`. -/
theorem adamsNovikovFiltration_eq_two_mul_effective_sub_stem {d : ℤ × ℤ × ℤ}
    (hd : 2 ∣ d.1 + d.2.1) :
    adamsNovikovFiltration d = 2 * effectiveFiltration d - stem d := by
  rw [two_mul_effectiveFiltration_eq hd, stem_def, adamsNovikovFiltration_def]; ring

/-- Additivity of `effectiveFiltration` when both summands satisfy the parity condition. -/
theorem effectiveFiltration_add_of_dvd {d₁ d₂ : ℤ × ℤ × ℤ}
    (hd₁ : 2 ∣ d₁.1 + d₁.2.1) (hd₂ : 2 ∣ d₂.1 + d₂.2.1) :
    effectiveFiltration (d₁ + d₂) = effectiveFiltration d₁ + effectiveFiltration d₂ := by
  have hsum : 2 ∣ (d₁ + d₂).1 + (d₁ + d₂).2.1 := by
    have h := dvd_add hd₁ hd₂
    simpa [add_assoc, add_left_comm, add_comm] using h
  have hmul : 2 * effectiveFiltration (d₁ + d₂) =
      2 * (effectiveFiltration d₁ + effectiveFiltration d₂) := by
    rw [two_mul_effectiveFiltration_eq hsum, mul_add, two_mul_effectiveFiltration_eq hd₁,
      two_mul_effectiveFiltration_eq hd₂]
    simp only [Prod.fst_add, Prod.snd_add]; ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hmul

@[simp, grind =] theorem stem_diffDeg (r : ℤ) : stem (diffDeg r) = -1 := rfl

@[simp, grind =] theorem adamsNovikovFiltration_diffDeg (r : ℤ) :
    adamsNovikovFiltration (diffDeg r) = 2 * r + 1 := rfl

@[simp, grind =] theorem motivicWeight_diffDeg (r : ℤ) : motivicWeight (diffDeg r) = 0 := rfl

@[simp, grind =] theorem coweight_diffDeg (r : ℤ) : coweight (diffDeg r) = -1 := rfl

/-- Adding `diffDeg r` decreases coweight by `1`. -/
@[grind =] theorem coweight_add_diffDeg (d : ℤ × ℤ × ℤ) (r : ℤ) :
    coweight (d + diffDeg r) = coweight d - 1 := by
  rw [coweight_add, coweight_diffDeg, sub_eq_add_neg]

/-- Subtracting `diffDeg r` increases coweight by `1`. -/
@[grind =] theorem coweight_sub_diffDeg (d : ℤ × ℤ × ℤ) (r : ℤ) :
    coweight (d - diffDeg r) = coweight d + 1 := by
  rw [coweight_sub, coweight_diffDeg, sub_neg_eq_add]

/-- Adding `diffDeg r` shifts effective filtration `(s + f) / 2` unconditionally by `+ r`. -/
@[simp, grind =] theorem effectiveFiltration_add_diffDeg (d : ℤ × ℤ × ℤ) (r : ℤ) :
    effectiveFiltration (d + diffDeg r) = effectiveFiltration d + r := by
  simp only [effectiveFiltration_def, diffDeg_def, Prod.fst_add, Prod.snd_add]
  have h : d.1 + -1 + (d.2.1 + (2 * r + 1)) = d.1 + d.2.1 + r * 2 := by ring
  rw [h, Int.add_mul_ediv_right _ _ (by norm_num : (2 : ℤ) ≠ 0)]

/-- Adding `diffDeg r` preserves the even parity invariant `2 ∣ s + f`. -/
theorem parity_add_diffDeg {d : ℤ × ℤ × ℤ} (r : ℤ) (hd : 2 ∣ d.1 + d.2.1) :
    2 ∣ (d + diffDeg r).1 + (d + diffDeg r).2.1 := by
  have h : (d + diffDeg r).1 + (d + diffDeg r).2.1 = (d.1 + d.2.1) + 2 * r := by
    simp only [diffDeg_def, Prod.fst_add, Prod.snd_add]; ring
  rw [h]
  exact dvd_add hd (dvd_mul_right 2 r)

/-- Sharpness of `diffDeg r` over arbitrary tridegrees: replacing `2 * r + 1` by `2 * r - 1`
shifts effective filtration by `r - 1` instead of `r`. -/
theorem diffDeg_sharpness_general (d : ℤ × ℤ × ℤ) (r : ℤ) :
    (-1, 2 * r - 1, 0) ≠ diffDeg r ∧
      effectiveFiltration (d + (-1, 2 * r - 1, 0)) = effectiveFiltration d + (r - 1) ∧
      effectiveFiltration (d + (-1, 2 * r - 1, 0)) ≠ effectiveFiltration d + r := by
  have heq : effectiveFiltration (d + (-1, 2 * r - 1, 0)) = effectiveFiltration d + (r - 1) := by
    simp only [effectiveFiltration_def, Prod.fst_add, Prod.snd_add]
    have h : d.1 + -1 + (d.2.1 + (2 * r - 1)) = d.1 + d.2.1 + (r - 1) * 2 := by ring
    rw [h, Int.add_mul_ediv_right _ _ (by norm_num : (2 : ℤ) ≠ 0)]
  refine ⟨?_, heq, ?_⟩
  · intro h
    have h2 : (2 * r - 1 : ℤ) = 2 * r + 1 := congrArg (·.2.1) h
    omega
  · rw [heq]; omega

/-- Concrete numerical sharpness witness at `(4, 0, 2)` and page `r = 1`:
`(4, 0, 2) + (-1, 2 * 1 - 1, 0) = (3, 1, 2) ≠ (3, 3, 2)` and fails to raise `(s + f) / 2` by `1`. -/
theorem diffDeg_sharpness_witness :
    ((4, 0, 2) : ℤ × ℤ × ℤ) + (-1, 2 * 1 - 1, 0) = (3, 1, 2) ∧
      (4, 0, 2) + diffDeg 1 = (3, 3, 2) ∧
      ((3, 1, 2) : ℤ × ℤ × ℤ) ≠ (3, 3, 2) ∧
      effectiveFiltration (((4, 0, 2) : ℤ × ℤ × ℤ) + (-1, 2 * 1 - 1, 0)) ≠
        effectiveFiltration (4, 0, 2) + 1 := by
  decide

end MotivicEffective

/-! ### 2. Effective complex shape and spectral sequence degeneration -/

namespace ComplexShape

/-- Complex shape on trigraded degrees `ℤ × ℤ × ℤ` for the page-`r` differential of a motivic
effective spectral sequence, shifting `(s, f, w)` by `MotivicEffective.diffDeg r`. -/
def effective (r : ℤ) : ComplexShape (ℤ × ℤ × ℤ) :=
  ComplexShape.up' (MotivicEffective.diffDeg r)

/-- Definitional unfolding of `ComplexShape.effective`. -/
theorem effective_def (r : ℤ) :
    effective r = ComplexShape.up' (MotivicEffective.diffDeg r) := rfl

/-- Relation characterization for `ComplexShape.effective r`. -/
@[simp, grind =] theorem effective_rel_iff (r : ℤ) (d d' : ℤ × ℤ × ℤ) :
    (effective r).Rel d d' ↔ d + MotivicEffective.diffDeg r = d' := Iff.rfl

end ComplexShape

namespace CategoryTheory.SpectralSequence

open Limits

section EffectiveDegeneration

variable {C : Type*} [Category* C] [Abelian C] {r₀ : ℤ}
  (E : SpectralSequence C ComplexShape.effective r₀)

/-- Differentials into and out of `d` vanish on all pages `s ≥ r` when all effective neighbors
`d ± diffDeg s` vanish on page `r`. -/
theorem page_d_effective_eq_zero_of_forall_isZero {r : ℤ} (hr₀ : r₀ ≤ r) {d : ℤ × ℤ × ℤ}
    (hout : ∀ s, r ≤ s → IsZero ((E.page r hr₀).X (d + MotivicEffective.diffDeg s)))
    (hin : ∀ s, r ≤ s → IsZero ((E.page r hr₀).X (d - MotivicEffective.diffDeg s)))
    (s : ℤ) (hrs : r ≤ s) {i j : ℤ × ℤ × ℤ} (hij : i = d ∨ j = d) :
    (E.page s (hr₀.trans hrs)).d i j = 0 := by
  refine E.page_d_eq_zero_of_forall_isZero hr₀ (fun t hrt d' hd' ↦ ?_) s hrs hij
  rcases hd' with h | h
  · rw [ComplexShape.effective_rel_iff] at h
    subst h
    exact hout t hrt
  · rw [ComplexShape.effective_rel_iff] at h
    have hsub : d' = d - MotivicEffective.diffDeg t := eq_sub_of_add_eq h
    subst hsub
    exact hin t hrt

/-- **Survival under vanishing effective neighbors**: `(E.page r' _).X d ≅ (E.page r hr₀).X d`
for every `r' ≥ r` whenever `d + diffDeg s` and `d - diffDeg s` vanish on page `r` for all
`s ≥ r`. -/
noncomputable def pageXIsoOfNeighborsIsZero {r : ℤ} (hr₀ : r₀ ≤ r) {d : ℤ × ℤ × ℤ}
    (hout : ∀ s, r ≤ s → IsZero ((E.page r hr₀).X (d + MotivicEffective.diffDeg s)))
    (hin : ∀ s, r ≤ s → IsZero ((E.page r hr₀).X (d - MotivicEffective.diffDeg s)))
    (r' : ℤ) (hrr' : r ≤ r') :
    (E.page r' (hr₀.trans hrr')).X d ≅ (E.page r hr₀).X d :=
  E.pageXIsoOfLEOfIsZero hr₀ (fun t hrt d' hd' ↦ by
    rcases hd' with h | h
    · rw [ComplexShape.effective_rel_iff] at h
      subst h
      exact hout t hrt
    · rw [ComplexShape.effective_rel_iff] at h
      have hsub : d' = d - MotivicEffective.diffDeg t := eq_sub_of_add_eq h
      subst hsub
      exact hin t hrt) r' hrr'

/-- On page `r` itself, `pageXIsoOfNeighborsIsZero` is the identity isomorphism. -/
@[simp] theorem pageXIsoOfNeighborsIsZero_self {r : ℤ} (hr₀ : r₀ ≤ r) {d : ℤ × ℤ × ℤ}
    (hout : ∀ s, r ≤ s → IsZero ((E.page r hr₀).X (d + MotivicEffective.diffDeg s)))
    (hin : ∀ s, r ≤ s → IsZero ((E.page r hr₀).X (d - MotivicEffective.diffDeg s))) :
    E.pageXIsoOfNeighborsIsZero hr₀ hout hin r le_rfl = Iso.refl _ :=
  E.pageXIsoOfLEOfIsZero_self hr₀ _

/-- **Effective collapse criterion**: `E` collapses from page `r₁ ≥ r₀` if on page `r₁`, for every
page `r ≥ r₁` and every tridegree `d`, at least one endpoint of `d ↦ d + diffDeg r` is zero. -/
theorem isCollapsedFrom_effective_of_forall_isZero {r₁ : ℤ} (hr₀ : r₀ ≤ r₁)
    (hz : ∀ r, r₁ ≤ r → ∀ d : ℤ × ℤ × ℤ,
      IsZero ((E.page r₁ hr₀).X d) ∨ IsZero ((E.page r₁ hr₀).X (d + MotivicEffective.diffDeg r))) :
    E.IsCollapsedFrom r₁ hr₀ := by
  intro r hr d d'
  by_cases hrel : (ComplexShape.effective r).Rel d d'
  · rw [ComplexShape.effective_rel_iff] at hrel
    subst hrel
    exact E.page_d_eq_zero_of_le hr₀ (hz r hr d) r hr
  · exact (E.page r (hr₀.trans hr)).shape d d' hrel

/-- **Coweight-band survival**: if page `r` is supported in coweights `S : Set ℤ` and neither
`coweight d - 1` nor `coweight d + 1` belongs to `S`, then `(E.page r hr₀).X d` survives to all
later pages `r' ≥ r`. -/
noncomputable def pageXIsoOfCoweightNotMem {r : ℤ} (hr₀ : r₀ ≤ r) (S : Set ℤ)
    (hS : ∀ d', MotivicEffective.coweight d' ∉ S → IsZero ((E.page r hr₀).X d'))
    {d : ℤ × ℤ × ℤ} (hminus : MotivicEffective.coweight d - 1 ∉ S)
    (hplus : MotivicEffective.coweight d + 1 ∉ S) (r' : ℤ) (hrr' : r ≤ r') :
    (E.page r' (hr₀.trans hrr')).X d ≅ (E.page r hr₀).X d :=
  E.pageXIsoOfNeighborsIsZero hr₀
    (fun s _ ↦ hS _ (by rw [MotivicEffective.coweight_add_diffDeg]; exact hminus))
    (fun s _ ↦ hS _ (by rw [MotivicEffective.coweight_sub_diffDeg]; exact hplus))
    r' hrr'

/-- **Coweight-band collapse**: if page `r₁` vanishes outside a coweight set `S : Set ℤ` closed
against unit downward steps (`c ∈ S → c - 1 ∉ S`, e.g., a singleton `{c₀}` or parity band),
then `E` collapses from page `r₁`. -/
theorem isCollapsedFrom_effective_of_coweight_not_mem {r₁ : ℤ} (hr₀ : r₀ ≤ r₁) (S : Set ℤ)
    (hS : ∀ d', MotivicEffective.coweight d' ∉ S → IsZero ((E.page r₁ hr₀).X d'))
    (hstep : ∀ c ∈ S, c - 1 ∉ S) :
    E.IsCollapsedFrom r₁ hr₀ :=
  E.isCollapsedFrom_effective_of_forall_isZero hr₀ fun r _ d ↦ by
    by_cases hc : MotivicEffective.coweight d ∈ S
    · right
      apply hS
      rw [MotivicEffective.coweight_add_diffDeg]
      exact hstep _ hc
    · left
      exact hS d hc

/-- **Effective-filtration band collapse**: if page `r₁` vanishes outside
`q₀ ≤ effectiveFiltration d ≤ q₁` and `q₁ - q₀ < r₁`, then `E` collapses from page `r₁`. -/
theorem isCollapsedFrom_effective_of_effectiveFiltration_band {r₁ q₀ q₁ : ℤ} (hr₀ : r₀ ≤ r₁)
    (hband : ∀ d', MotivicEffective.effectiveFiltration d' < q₀ ∨
      q₁ < MotivicEffective.effectiveFiltration d' → IsZero ((E.page r₁ hr₀).X d'))
    (hr₁ : q₁ - q₀ < r₁) :
    E.IsCollapsedFrom r₁ hr₀ :=
  E.isCollapsedFrom_effective_of_forall_isZero hr₀ fun r hr d ↦ by
    by_cases hq : q₀ ≤ MotivicEffective.effectiveFiltration d
    · right
      apply hband
      right
      rw [MotivicEffective.effectiveFiltration_add_diffDeg]
      omega
    · left
      exact hband d (Or.inl (not_le.mp hq))

end EffectiveDegeneration

end CategoryTheory.SpectralSequence

/-! ### 3. Graded Five Lemma for long exact sequences -/

namespace AddMonoidHom

section LongExactFiveLemma

variable {κ : Type*} [AddGroup κ] {δ : κ}
variable {A B B' C D D' : κ → Type*}
variable [∀ k, AddGroup (A k)] [∀ k, AddGroup (B k)] [∀ k, AddGroup (B' k)]
variable [∀ k, AddGroup (C k)] [∀ k, AddGroup (D k)] [∀ k, AddGroup (D' k)]

private lemma bijective_of_longExact_aux
    (iAB : ∀ k, A k →+ B k) (iBB' : ∀ k, B k →+ B' k) (d : ∀ k, B' k →+ A (k - δ))
    (jCD : ∀ k, C k →+ D k) (jDD' : ∀ k, D k →+ D' k) (d' : ∀ k, D' k →+ C (k - δ))
    (fA : ∀ k, A k →+ C k) (fB : ∀ k, B k →+ D k) (fB' : ∀ k, B' k →+ D' k)
    (hcommAB : ∀ k, (jCD k).comp (fA k) = (fB k).comp (iAB k))
    (hcommBB' : ∀ k, (jDD' k).comp (fB k) = (fB' k).comp (iBB' k))
    (hcommB'A : ∀ k, (d' k).comp (fB' k) = (fA (k - δ)).comp (d k))
    (hexactAB : ∀ k, Function.Exact (iAB k) (iBB' k))
    (hexactBB' : ∀ k, Function.Exact (iBB' k) (d k))
    (hexactB'A : ∀ k, Function.Exact (d k) (iAB (k - δ)))
    (hexactCD : ∀ k, Function.Exact (jCD k) (jDD' k))
    (hexactDD' : ∀ k, Function.Exact (jDD' k) (d' k))
    (hexactD'C : ∀ k, Function.Exact (d' k) (jCD (k - δ)))
    (k k' : κ) (hk : k' - δ = k)
    (hfB_succ : Function.Surjective (fB k'))
    (hfB'_succ : Function.Bijective (fB' k'))
    (hfB_k : Function.Bijective (fB k))
    (hfB'_k : Function.Injective (fB' k)) :
    Function.Bijective (fA k) := by
  subst hk
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (iBB' k') (d k') (iAB (k' - δ)) (iBB' (k' - δ))
    (jDD' k') (d' k') (jCD (k' - δ)) (jDD' (k' - δ))
    (fB k') (fB' k') (fA (k' - δ)) (fB (k' - δ)) (fB' (k' - δ))
    (hcommBB' k') (hcommB'A k') (hcommAB (k' - δ)) (hcommBB' (k' - δ))
    (hexactBB' k') (hexactB'A k') (hexactAB (k' - δ))
    (hexactDD' k') (hexactD'C k') (hexactCD (k' - δ))
    hfB_succ hfB'_succ hfB_k hfB'_k

/-- **Pointwise graded Five Lemma for long exact sequences**: given two `κ`-indexed long exact
sequences `... → A k → B k → B' k → A (k - δ) → ...` and `... → C k → D k → D' k → C (k - δ) →
...` connected by commuting homomorphisms `fA`, `fB`, `fB'`, if at degree `k` we have
`Surjective (fB (k + δ))`, `Bijective (fB' (k + δ))`, `Bijective (fB k)`, and
`Injective (fB' k)`, then `fA k` is bijective. -/
theorem bijective_of_longExact
    (iAB : ∀ k, A k →+ B k) (iBB' : ∀ k, B k →+ B' k) (d : ∀ k, B' k →+ A (k - δ))
    (jCD : ∀ k, C k →+ D k) (jDD' : ∀ k, D k →+ D' k) (d' : ∀ k, D' k →+ C (k - δ))
    (fA : ∀ k, A k →+ C k) (fB : ∀ k, B k →+ D k) (fB' : ∀ k, B' k →+ D' k)
    (hcommAB : ∀ k, (jCD k).comp (fA k) = (fB k).comp (iAB k))
    (hcommBB' : ∀ k, (jDD' k).comp (fB k) = (fB' k).comp (iBB' k))
    (hcommB'A : ∀ k, (d' k).comp (fB' k) = (fA (k - δ)).comp (d k))
    (hexactAB : ∀ k, Function.Exact (iAB k) (iBB' k))
    (hexactBB' : ∀ k, Function.Exact (iBB' k) (d k))
    (hexactB'A : ∀ k, Function.Exact (d k) (iAB (k - δ)))
    (hexactCD : ∀ k, Function.Exact (jCD k) (jDD' k))
    (hexactDD' : ∀ k, Function.Exact (jDD' k) (d' k))
    (hexactD'C : ∀ k, Function.Exact (d' k) (jCD (k - δ)))
    (k : κ)
    (hfB_succ : Function.Surjective (fB (k + δ)))
    (hfB'_succ : Function.Bijective (fB' (k + δ)))
    (hfB_k : Function.Bijective (fB k))
    (hfB'_k : Function.Injective (fB' k)) :
    Function.Bijective (fA k) :=
  bijective_of_longExact_aux iAB iBB' d jCD jDD' d' fA fB fB'
    hcommAB hcommBB' hcommB'A hexactAB hexactBB' hexactB'A
    hexactCD hexactDD' hexactD'C k (k + δ) (add_sub_cancel_right k δ)
    hfB_succ hfB'_succ hfB_k hfB'_k

/-- **Global graded Five Lemma for long exact sequences**: if `fB` and `fB'` are bijective at
every degree `k : κ` in a commuting morphism between `κ`-indexed long exact sequences of shift
`δ : κ`, then `fA` is bijective at every degree `k : κ`. -/
theorem forall_bijective_of_longExact
    (iAB : ∀ k, A k →+ B k) (iBB' : ∀ k, B k →+ B' k) (d : ∀ k, B' k →+ A (k - δ))
    (jCD : ∀ k, C k →+ D k) (jDD' : ∀ k, D k →+ D' k) (d' : ∀ k, D' k →+ C (k - δ))
    (fA : ∀ k, A k →+ C k) (fB : ∀ k, B k →+ D k) (fB' : ∀ k, B' k →+ D' k)
    (hcommAB : ∀ k, (jCD k).comp (fA k) = (fB k).comp (iAB k))
    (hcommBB' : ∀ k, (jDD' k).comp (fB k) = (fB' k).comp (iBB' k))
    (hcommB'A : ∀ k, (d' k).comp (fB' k) = (fA (k - δ)).comp (d k))
    (hexactAB : ∀ k, Function.Exact (iAB k) (iBB' k))
    (hexactBB' : ∀ k, Function.Exact (iBB' k) (d k))
    (hexactB'A : ∀ k, Function.Exact (d k) (iAB (k - δ)))
    (hexactCD : ∀ k, Function.Exact (jCD k) (jDD' k))
    (hexactDD' : ∀ k, Function.Exact (jDD' k) (d' k))
    (hexactD'C : ∀ k, Function.Exact (d' k) (jCD (k - δ)))
    (hfB : ∀ k, Function.Bijective (fB k))
    (hfB' : ∀ k, Function.Bijective (fB' k)) (k : κ) :
    Function.Bijective (fA k) :=
  bijective_of_longExact iAB iBB' d jCD jDD' d' fA fB fB'
    hcommAB hcommBB' hcommB'A hexactAB hexactBB' hexactB'A
    hexactCD hexactDD' hexactD'C k
    (hfB (k + δ)).2 (hfB' (k + δ)) (hfB k) (hfB' k).1

end LongExactFiveLemma

end AddMonoidHom

/-! ### 4. Nontrivial trigraded `ModuleCat ℤ` witnesses -/

namespace MotivicEffective

open CategoryTheory CategoryTheory.Limits

/-- Concrete nontrivial trigraded `HomologicalComplex` over `ModuleCat ℤ` of shape
`ComplexShape.effective 1 = ComplexShape.up' (diffDeg 1)` with `d₁ : (4, 0, 2) ⟶ (3, 3, 2)`
given by multiplication by `2`. -/
def witnessComplex : HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.effective 1) where
  X d := if d = (4, 0, 2) ∨ d = (3, 3, 2) then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit
  d i j :=
    if h : i = (4, 0, 2) ∧ j = (3, 3, 2) then
      eqToHom (by simp [h.1]) ≫
        ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ≫
        eqToHom (by simp [h.2])
    else 0
  shape i j hij := dite_eq_right_of_eq_false (eq_false fun ⟨hi, hj⟩ ↦
    hij (by subst hi hj; rw [ComplexShape.effective_rel_iff]; decide))
  d_comp_d' i j k _ _ := by
    by_cases h1 : i = (4, 0, 2) ∧ j = (3, 3, 2)
    · have h2 : ¬ (j = (4, 0, 2) ∧ k = (3, 3, 2)) := by
        rintro ⟨hj, _⟩; exact (by decide : ((3, 3, 2) : ℤ × ℤ × ℤ) ≠ (4, 0, 2)) (h1.2.symm.trans hj)
      simp [h2]
    · simp [h1]

/-- The differential `d₁ : (4, 0, 2) ⟶ (3, 3, 2)` in `witnessComplex` is nonzero. -/
theorem witnessComplex_d_ne_zero :
    witnessComplex.d (4, 0, 2) (3, 3, 2) ≠ 0 := by
  intro h
  have happ := congrArg (fun f ↦ f (1 : ℤ)) h
  change (2 : ℤ) = (0 : ℤ) at happ
  omega

/-- The homology of `witnessComplex` at `(3, 3, 2)` is nontrivial (`ℤ ⧸ 2ℤ`). -/
theorem witnessComplex_homology_nontrivial :
    Nontrivial (witnessComplex.homology (3, 3, 2)) := by
  have hnext : (ComplexShape.effective 1).next (3, 3, 2) = (2, 6, 2) :=
    (ComplexShape.effective 1).next_eq' (by rw [ComplexShape.effective_rel_iff]; decide)
  have hprev : (ComplexShape.effective 1).prev (3, 3, 2) = (4, 0, 2) :=
    (ComplexShape.effective 1).prev_eq' (by rw [ComplexShape.effective_rel_iff]; decide)
  let iIso := witnessComplex.iCyclesIso (3, 3, 2) (2, 6, 2) hnext rfl
  let z : witnessComplex.cycles (3, 3, 2) := iIso.inv (1 : ℤ)
  refine ⟨⟨0, witnessComplex.homologyπ (3, 3, 2) z, fun hz ↦ ?_⟩⟩
  let T := ShortComplex.mk (witnessComplex.toCycles (4, 0, 2) (3, 3, 2))
    (witnessComplex.homologyπ (3, 3, 2)) (witnessComplex.toCycles_comp_homologyπ _ _)
  have hT := ShortComplex.exact_of_g_is_cokernel T
    (witnessComplex.homologyIsCokernel (4, 0, 2) (3, 3, 2) hprev)
  obtain ⟨x, hx⟩ := (T.moduleCat_exact_iff.mp hT) z hz.symm
  have hix : (witnessComplex.iCycles (3, 3, 2)) ((witnessComplex.toCycles (4, 0, 2) (3, 3, 2)) x) =
      (witnessComplex.iCycles (3, 3, 2)) z := congrArg (witnessComplex.iCycles (3, 3, 2)) hx
  have hdx : (witnessComplex.d (4, 0, 2) (3, 3, 2)) x = (1 : ℤ) := by
    have hl : (witnessComplex.iCycles (3, 3, 2))
        ((witnessComplex.toCycles (4, 0, 2) (3, 3, 2)) x) =
        (witnessComplex.d (4, 0, 2) (3, 3, 2)) x :=
      congr($(witnessComplex.toCycles_i (4, 0, 2) (3, 3, 2)) x)
    have hr : (witnessComplex.iCycles (3, 3, 2)) z = (1 : ℤ) := by
      have hiso : iIso.inv ≫ witnessComplex.iCycles (3, 3, 2) = 𝟙 _ := iIso.inv_hom_id
      exact congrArg (fun f ↦ f (1 : ℤ)) hiso
    exact hl.symm.trans (hix.trans hr)
  let n : ℤ := x
  have hn : (2 : ℤ) * n = (1 : ℤ) := by
    change (2 : ℤ) • n = (1 : ℤ) at hdx
    rwa [zsmul_eq_mul] at hdx
  omega

/-- Page-`r` homological complex for `witnessSpectralSequence`: `witnessComplex` at `r = 1`
and `witnessComplex.homology` with zero differentials for `r ≠ 1`. -/
noncomputable def witnessSpectralSequencePage (r : ℤ) :
    HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.effective r) where
  X d := if r = 1 then witnessComplex.X d else witnessComplex.homology d
  d p q :=
    if hr : r = 1 then
      eqToHom (by simp [hr]) ≫ witnessComplex.d p q ≫ eqToHom (by simp [hr])
    else 0
  shape p q hrel := by
    by_cases hr : r = 1
    · subst hr; simp [witnessComplex.shape p q hrel]
    · simp [hr]
  d_comp_d' p q t _ _ := by
    by_cases hr : r = 1
    · subst hr; simp
    · simp [hr]

/-- Canonical isomorphism identifying `witnessSpectralSequencePage 1` with `witnessComplex`. -/
noncomputable def witnessSpectralSequencePageOneIso :
    witnessSpectralSequencePage 1 ≅ witnessComplex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun _ ↦ Iso.refl _)
    (fun p q _ ↦ by dsimp [witnessSpectralSequencePage]; simp)

/-- Concrete `ModuleCat ℤ` motivic effective spectral sequence starting at page `1` with
`page 1 = witnessComplex` and zero differentials from page `2` onward. -/
noncomputable def witnessSpectralSequence :
    SpectralSequence (ModuleCat.{0} ℤ) ComplexShape.effective 1 where
  page r _ := witnessSpectralSequencePage r
  iso r r' d hrr' _ := by
    by_cases hr1 : r = 1
    · have hr'1 : r' ≠ 1 := by lia
      subst hr1
      exact HomologicalComplex.homologyMapIso witnessSpectralSequencePageOneIso d ≪≫
        eqToIso (by dsimp [witnessSpectralSequencePage]; simp [hr'1])
    · have hr'1 : r' ≠ 1 := by lia
      have h_out : (witnessSpectralSequencePage r).d d (d + MotivicEffective.diffDeg r) = 0 := by
        dsimp [witnessSpectralSequencePage]
        exact dite_eq_right_of_eq_false (eq_false hr1)
      have h_in : (witnessSpectralSequencePage r).d (d - MotivicEffective.diffDeg r) d = 0 := by
        dsimp [witnessSpectralSequencePage]
        exact dite_eq_right_of_eq_false (eq_false hr1)
      have hK : (witnessSpectralSequencePage r).homology d ≅
          (witnessSpectralSequencePage r).X d :=
        ((witnessSpectralSequencePage r).isoHomologyπ (d - MotivicEffective.diffDeg r) d
          ((ComplexShape.effective r).prev_eq' (sub_add_cancel d _)) h_in).symm ≪≫
        (witnessSpectralSequencePage r).iCyclesIso d (d + MotivicEffective.diffDeg r)
          ((ComplexShape.effective r).next_eq' rfl) h_out
      exact hK ≪≫ eqToIso (by dsimp [witnessSpectralSequencePage]; simp [hr1, hr'1])

/-- `witnessSpectralSequence` collapses from page `2` and has `[Nontrivial]` survival at
`(3, 3, 2)` on every page `r ≥ 2`. -/
theorem witnessSpectralSequence_survival (r : ℤ) (hr : 2 ≤ r) :
    witnessSpectralSequence.IsCollapsedFrom 2 (by lia) ∧
      Nontrivial ((witnessSpectralSequence.page r (by lia)).X (3, 3, 2)) := by
  have hcol : witnessSpectralSequence.IsCollapsedFrom 2 (by lia) := by
    intro s hs p q
    have hs1 : s ≠ 1 := by lia
    dsimp [witnessSpectralSequence, witnessSpectralSequencePage]
    exact dite_eq_right_of_eq_false (eq_false hs1)
  have h21 : (2 : ℤ) ≠ 1 := by norm_num
  have hX2 : Nontrivial ((witnessSpectralSequence.page 2 (by lia)).X (3, 3, 2)) := by
    have heq : (witnessSpectralSequence.page 2 (by lia)).X (3, 3, 2) =
        witnessComplex.homology (3, 3, 2) := by
      simp [witnessSpectralSequence, witnessSpectralSequencePage, h21]
    rw [heq]
    exact witnessComplex_homology_nontrivial
  have hiso : (witnessSpectralSequence.page r (by lia)).X (3, 3, 2) ≅
      (witnessSpectralSequence.page 2 (by lia)).X (3, 3, 2) :=
    hcol.pageXIso (3, 3, 2) r hr
  exact ⟨hcol, ((ModuleCat.mono_iff_injective hiso.inv).mp inferInstance).nontrivial⟩

end MotivicEffective
