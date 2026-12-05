module

public import PaperLib.Geometry.Hodge.MixedNumber
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Convergence
public import TauCeti.Geometry.Hodge.Mixed.Prod

import TauCeti.Algebra.Homology.SpectralSequence.Degeneration

import all TauCeti.Geometry.Hodge.Mixed.Basic

/-!
# Filtered Spectral Exhaustion and Deligne–Nori Mixed Hodge Connectivity

Homological and mixed-Hodge-theoretic weight-doubling mechanism underlying Nori's connectivity
theorem on canonical `TauCeti` carriers:

1. **Filtered spectral exhaustion**: for a finite increasing filtration `F : ℤ → Subobject K`
   (`F a = ⊥`, `F b = ⊤`), vanishing of `E_{r₀}^{n - q, q}` (`2 ≤ r₀`) forces `E_∞^{q, n} = 0` and
   makes `F_q H^n(K) ⟶ F_{q + 1} H^n(K)` an isomorphism, giving `F_{q₀} H^n(K) = 0`,
   `F_{q₀} H^n(K) ≅ H^n(K)`, and `H^n(K) = 0`.
2. **Hodge thresholds & Nori connectivity**: `HasWeightsAtMost`, `HasWeightsAtLeast`,
   `HasHodgeAbove` on `MixedHodgeStructure`, and `HasNoriConnectivity`.
3. **Deligne bigrading truncation & weight doubling**: `F^{m + 1} = ⊤` kills `I^{p, q}` for
   `p ≤ m ∨ q ≤ m` and forces `W_{2m + 1} = ⊥` (dually `F^b = ⊥` forces `W_{2b - 2} = ⊤`).
4. **Nori–Green connectivity & Tate sharpness**: Koszul–Hodge concentration implies
   `HasNoriConnectivity`, with sharpness on `tateMixed (-m - 1)` and witnesses on `mixedTatePair`.

## Main declarations

* `CategoryTheory.Abelian.SpectralObject.isIso_abutmentFiltrationMap_iff_isZero_EInfty`,
  `CochainComplex.isZero_filtrationAbutmentFiltration_of_forall_isZero_page`,
  `CochainComplex.isIso_filtrationAbutmentFiltrationι_of_forall_isZero_page`,
  `CochainComplex.filtrationAbutmentFiltrationIso`,
  `CochainComplex.isZero_homology_of_forall_isZero_page`
* `TauCeti.Hodge.MixedHodgeStructure.HasWeightsAtMost`,
  `TauCeti.Hodge.MixedHodgeStructure.HasWeightsAtLeast`,
  `TauCeti.Hodge.MixedHodgeStructure.HasHodgeAbove`, `TauCeti.Hodge.HasNoriConnectivity`
* `TauCeti.Hodge.MixedHodgeStructure.F_eq_top_iff_forall_deligneSplitting_eq_bot`,
  `TauCeti.Hodge.MixedHodgeStructure.deligneSplitting_eq_bot_of_hasHodgeAbove`,
  `TauCeti.Hodge.MixedHodgeStructure.WQ_two_mul_add_one_eq_bot_of_F_eq_top`,
  `TauCeti.Hodge.MixedHodgeStructure.subsingleton_rat_of_hasHodgeAbove_of_hasWeightsAtMost`,
  `TauCeti.Hodge.hasNoriConnectivity_of_koszulHodgeAbove`,
  `TauCeti.Hodge.tateMixed_neg_sub_one_sharpness`
-/

public section

open CategoryTheory Limits
open scoped TensorProduct
/-! ### 1. Filtered spectral sequence sub-filtration vanishing and abutment exhaustion -/

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type*} [Category* C] [Abelian C] (X : SpectralObject C EInt)

/-- Each transition map `F_q H^n ⟶ F_{q + 1} H^n` of the abutment filtration is a monomorphism. -/
instance instMonoAbutmentFiltrationMap (q n : ℤ) : Mono (X.abutmentFiltrationMap q n) :=
  mono_of_mono_fac (X.abutmentFiltrationMap_ι q n)

/-- In an abelian category, `F_q H^n ⟶ F_{q + 1} H^n` is an isomorphism if and only if
`E_∞^{q, n}` vanishes. -/
theorem isIso_abutmentFiltrationMap_iff_isZero_EInfty (q n : ℤ) :
    IsIso (X.abutmentFiltrationMap q n) ↔ IsZero (X.EInfty q n) := by
  refine ⟨fun _ ↦ IsZero.of_iso ?_ (X.EInftyIsoCokernel q n), fun hz ↦ ?_⟩
  · rw [IsZero.iff_id_eq_zero]; exact coequalizer.hom_ext (by simp [cokernel.π_of_epi])
  · have hcok : IsZero (cokernel (X.abutmentFiltrationMap q n)) :=
      IsZero.of_iso hz (X.EInftyIsoCokernel q n).symm
    have : Epi (X.abutmentFiltrationMap q n) :=
      Preadditive.epi_of_isZero_cokernel (X.abutmentFiltrationMap q n) hcok
    exact isIso_of_mono_of_epi _

end CategoryTheory.Abelian.SpectralObject
namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] {K : CochainComplex C ℤ}
  (F : ℤ → Subobject K) (hF : Monotone F)

/-- Vanishing of `E_{r₀}^{n - q, q}` (`2 ≤ r₀`) forces `E_∞^{q, n} = 0` for finite `F`. -/
theorem isZero_filtrationEInfty_of_isZero_page {a b r₀ : ℤ} (ha : F a = ⊥) (hb : F b = ⊤)
    (hr₀ : 2 ≤ r₀) {q n : ℤ}
    (hz : IsZero (((spectralSequence (filtrationFunctor F hF)).page r₀).X (n - q, q))) :
    IsZero ((spectralObject (filtrationFunctor F hF)).EInfty q n) := by
  let r : ℤ := max r₀ (max (q - a + 2) (b - q + 1))
  have hrr₀ : r₀ ≤ r := le_max_left _ _
  have hr2 : 2 ≤ r := hr₀.trans hrr₀
  have hzr : IsZero (((spectralSequence (filtrationFunctor F hF)).page r).X (n - q, q)) :=
    (spectralSequence (filtrationFunctor F hF)).isZero_page_X_of_le hr₀ hz r hrr₀
  have hcok : IsZero
      (cokernel ((spectralObject (filtrationFunctor F hF)).abutmentFiltrationMap q (n - q + q))) :=
    IsZero.of_iso hzr
      (filtrationSpectralSequencePageXIsoGradedOfFinite F hF ha hb r hr2 (n - q, q)
        (by omega) (by omega)).symm
  rw [sub_add_cancel] at hcok
  exact IsZero.of_iso hcok ((spectralObject (filtrationFunctor F hF)).EInftyIsoCokernel q n)

/-- Single-step transition isomorphism `F_q H^n(K) ⟶ F_{q + 1} H^n(K)` from page vanishing. -/
theorem isIso_filtrationAbutmentFiltrationMap_of_isZero_page {a b r₀ : ℤ}
    (ha : F a = ⊥) (hb : F b = ⊤) (hr₀ : 2 ≤ r₀) {q n : ℤ}
    (hz : IsZero (((spectralSequence (filtrationFunctor F hF)).page r₀).X (n - q, q))) :
    IsIso ((spectralObject (filtrationFunctor F hF)).abutmentFiltrationMap q n) :=
  ((spectralObject (filtrationFunctor F hF)).isIso_abutmentFiltrationMap_iff_isZero_EInfty q n).2
    (isZero_filtrationEInfty_of_isZero_page F hF ha hb hr₀ hz)

/-- **Lower sub-filtration vanishing**: `F_{q₀} H^n(K) = 0` when `E_{r₀}^{n - q, q} = 0` on
`[a, q₀)`. -/
theorem isZero_filtrationAbutmentFiltration_of_forall_isZero_page {a b r₀ : ℤ}
    (ha : F a = ⊥) (hb : F b = ⊤) (hr₀ : 2 ≤ r₀) {q₀ n : ℤ} (haq₀ : a ≤ q₀)
    (hz : ∀ ⦃q : ℤ⦄, a ≤ q → q < q₀ →
      IsZero (((spectralSequence (filtrationFunctor F hF)).page r₀).X (n - q, q))) :
    IsZero ((spectralObject (filtrationFunctor F hF)).abutmentFiltration q₀ n) := by
  have key : ∀ q : ℤ, a ≤ q → q ≤ q₀ →
      IsZero ((spectralObject (filtrationFunctor F hF)).abutmentFiltration q n) := by
    refine Int.leInduction (fun _ ↦ isZero_filtrationAbutmentFiltration F hF ha n) ?_
    intro q haq ih _
    have := isIso_filtrationAbutmentFiltrationMap_of_isZero_page F hF ha hb hr₀
      (hz haq (by omega))
    exact IsZero.of_iso (ih (by omega))
      (asIso ((spectralObject (filtrationFunctor F hF)).abutmentFiltrationMap q n)).symm
  exact key q₀ haq₀ le_rfl

/-- **Upper filtration exhaustion**: `F_{q₀} H^n(K) ⟶ H^n(⊥ ≤ ⊤)` is iso when `E_{r₀}` vanishes
on `[q₀, b)`. -/
theorem isIso_filtrationAbutmentFiltrationι_of_forall_isZero_page {a b r₀ : ℤ}
    (ha : F a = ⊥) (hb : F b = ⊤) (hr₀ : 2 ≤ r₀) {q₀ n : ℤ} (hq₀b : q₀ ≤ b)
    (hz : ∀ ⦃q : ℤ⦄, q₀ ≤ q → q < b →
      IsZero (((spectralSequence (filtrationFunctor F hF)).page r₀).X (n - q, q))) :
    IsIso ((spectralObject (filtrationFunctor F hF)).abutmentFiltrationι q₀ n) := by
  have key : ∀ q : ℤ, q ≤ b → q₀ ≤ q →
      IsIso ((spectralObject (filtrationFunctor F hF)).abutmentFiltrationι q n) := by
    refine Int.leInductionDown (fun _ ↦ isIso_filtrationAbutmentFiltrationι F hF hb n) ?_
    intro q hqb ih hq₀
    have : IsIso ((spectralObject (filtrationFunctor F hF)).abutmentFiltrationMap (q - 1) n) :=
      isIso_filtrationAbutmentFiltrationMap_of_isZero_page F hF ha hb hr₀ (hz hq₀ (by omega))
    have hpq : q - 1 + 1 = q := sub_add_cancel q 1
    have : IsIso ((spectralObject (filtrationFunctor F hF)).abutmentFiltrationι (q - 1 + 1) n) :=
      hpq.symm ▸ ih (by omega)
    rw [← (spectralObject (filtrationFunctor F hF)).abutmentFiltrationMap_ι (q - 1) n]
    exact IsIso.comp_isIso
  exact key q₀ hq₀b le_rfl

/-- Bundled abutment-exhaustion isomorphism `F_{q₀} H^n(K) ≅ H^n(K)` from page vanishing on
`[q₀, b)`. -/
noncomputable def filtrationAbutmentFiltrationIso {a b r₀ : ℤ}
    (ha : F a = ⊥) (hb : F b = ⊤) (hr₀ : 2 ≤ r₀) {q₀ n : ℤ} (hq₀b : q₀ ≤ b)
    (hz : ∀ ⦃q : ℤ⦄, q₀ ≤ q → q < b →
      IsZero (((spectralSequence (filtrationFunctor F hF)).page r₀).X (n - q, q))) :
    (spectralObject (filtrationFunctor F hF)).abutmentFiltration q₀ n ≅ K.homology n :=
  have := isIso_filtrationAbutmentFiltrationι_of_forall_isZero_page F hF ha hb hr₀ hq₀b hz
  asIso ((spectralObject (filtrationFunctor F hF)).abutmentFiltrationι q₀ n) ≪≫
    filtrationAbutmentIso F hF n

/-- The forward morphism of `filtrationAbutmentFiltrationIso` factors through
`abutmentFiltrationι` and `filtrationAbutmentIso`. -/
@[simp]
theorem filtrationAbutmentFiltrationIso_hom {a b r₀ : ℤ}
    (ha : F a = ⊥) (hb : F b = ⊤) (hr₀ : 2 ≤ r₀) {q₀ n : ℤ} (hq₀b : q₀ ≤ b)
    (hz : ∀ ⦃q : ℤ⦄, q₀ ≤ q → q < b →
      IsZero (((spectralSequence (filtrationFunctor F hF)).page r₀).X (n - q, q))) :
    (filtrationAbutmentFiltrationIso F hF ha hb hr₀ hq₀b hz).hom =
      (spectralObject (filtrationFunctor F hF)).abutmentFiltrationι q₀ n ≫
        (filtrationAbutmentIso F hF n).hom := by rfl

/-- Composing `toFiltrationAbutmentFiltration` with `filtrationAbutmentFiltrationIso` gives
`H^n(F_{q₀} ⟶ K)`. -/
@[reassoc]
theorem toFiltrationAbutmentFiltration_comp_iso_hom {a b r₀ : ℤ}
    (ha : F a = ⊥) (hb : F b = ⊤) (hr₀ : 2 ≤ r₀) {q₀ n : ℤ} (hq₀b : q₀ ≤ b)
    (hz : ∀ ⦃q : ℤ⦄, q₀ ≤ q → q < b →
      IsZero (((spectralSequence (filtrationFunctor F hF)).page r₀).X (n - q, q))) :
    toFiltrationAbutmentFiltration F hF q₀ n ≫
        (filtrationAbutmentFiltrationIso F hF ha hb hr₀ hq₀b hz).hom =
      HomologicalComplex.homologyMap (F q₀).arrow n := by simp

/-- **Total abutment vanishing**: `H^n(K) = 0` when `E_{r₀}^{n - q, q} = 0` for all `a ≤ q < b`. -/
theorem isZero_homology_of_forall_isZero_page {a b r₀ : ℤ}
    (ha : F a = ⊥) (hb : F b = ⊤) (hab : a ≤ b) (hr₀ : 2 ≤ r₀) {n : ℤ}
    (hz : ∀ ⦃q : ℤ⦄, a ≤ q → q < b →
      IsZero (((spectralSequence (filtrationFunctor F hF)).page r₀).X (n - q, q))) :
    IsZero (K.homology n) := by
  have hzb := isZero_filtrationAbutmentFiltration_of_forall_isZero_page F hF ha hb hr₀ hab hz
  have := isIso_filtrationAbutmentFiltrationι F hF hb n
  exact IsZero.of_iso hzb
    (asIso ((spectralObject (filtrationFunctor F hF)).abutmentFiltrationι b n) ≪≫
      filtrationAbutmentIso F hF n).symm

end CochainComplex
/-! ### 2. Hodge-filtration thresholds, Deligne truncation, and Deligne–Nori weight doubling -/

namespace TauCeti.Hodge

private lemma tateMixed_eq_ofPure (m : ℤ) :
    tateMixed m =
      MixedHodgeStructure.ofPure (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (tate m) := by rfl

namespace MixedHodgeStructure

section SingleCarrier
universe u v w
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

/-- A mixed Hodge structure has **weights at most `k`** if `W_k Vℚ = ⊤`. -/
def HasWeightsAtMost (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) : Prop := mhs.WQ k = ⊤

/-- Propositional unfolding of `HasWeightsAtMost`. -/
theorem hasWeightsAtMost_def (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    mhs.HasWeightsAtMost k = (mhs.WQ k = ⊤) := by rfl

/-- Characterization of `HasWeightsAtMost` via `W_k Vℚ = ⊤`. -/
@[simp, grind =] theorem hasWeightsAtMost_iff {mhs : MixedHodgeStructure hℚ hℂ} {k : ℤ} :
    mhs.HasWeightsAtMost k ↔ mhs.WQ k = ⊤ := Iff.rfl

/-- A mixed Hodge structure has **weights at least `k`** if `W_{k - 1} Vℚ = ⊥`. -/
def HasWeightsAtLeast (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) : Prop := mhs.WQ (k - 1) = ⊥

/-- Propositional unfolding of `HasWeightsAtLeast`. -/
theorem hasWeightsAtLeast_def (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    mhs.HasWeightsAtLeast k = (mhs.WQ (k - 1) = ⊥) := by rfl

/-- Characterization of `HasWeightsAtLeast` via `W_{k - 1} Vℚ = ⊥`. -/
@[simp, grind =] theorem hasWeightsAtLeast_iff {mhs : MixedHodgeStructure hℚ hℂ} {k : ℤ} :
    mhs.HasWeightsAtLeast k ↔ mhs.WQ (k - 1) = ⊥ := Iff.rfl

/-- A mixed Hodge structure has **Hodge filtration concentrated above `m`** (`F^{m + 1} Vℂ = ⊤`). -/
def HasHodgeAbove (mhs : MixedHodgeStructure hℚ hℂ) (m : ℤ) : Prop := mhs.F (m + 1) = ⊤

/-- Propositional unfolding of `HasHodgeAbove`. -/
theorem hasHodgeAbove_def (mhs : MixedHodgeStructure hℚ hℂ) (m : ℤ) :
    mhs.HasHodgeAbove m = (mhs.F (m + 1) = ⊤) := by rfl

/-- Characterization of `HasHodgeAbove` via `F^{m + 1} Vℂ = ⊤`. -/
@[simp, grind =] theorem hasHodgeAbove_iff {mhs : MixedHodgeStructure hℚ hℂ} {m : ℤ} :
    mhs.HasHodgeAbove m ↔ mhs.F (m + 1) = ⊤ := Iff.rfl

private lemma WC_eq_top_iff (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    mhs.WC k = ⊤ ↔ mhs.WQ k = ⊤ := by
  rw [mhs.WC_def, ← top_le_iff, ← rationalToComplexSubmodule_top hℚ hℂ,
    rationalToComplexSubmodule_le_iff, top_le_iff]

private lemma WC_eq_bot_iff (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    mhs.WC k = ⊥ ↔ mhs.WQ k = ⊥ := by
  rw [mhs.WC_def, rationalToComplexSubmodule_eq_bot_iff]

/-- Faithful flatness of `ℂ` over `ℚ` characterizes `HasWeightsAtMost k` via `WC k = ⊤`. -/
theorem hasWeightsAtMost_iff_WC_eq_top (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    mhs.HasWeightsAtMost k ↔ mhs.WC k = ⊤ :=
  hasWeightsAtMost_iff.trans (mhs.WC_eq_top_iff k).symm

/-- Faithful flatness of `ℂ` over `ℚ` characterizes `HasWeightsAtLeast k` via `WC (k - 1) = ⊥`. -/
theorem hasWeightsAtLeast_iff_WC_eq_bot (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    mhs.HasWeightsAtLeast k ↔ mhs.WC (k - 1) = ⊥ :=
  hasWeightsAtLeast_iff.trans (mhs.WC_eq_bot_iff (k - 1)).symm

/-- Increasing the upper bound preserves `HasWeightsAtMost`. -/
theorem HasWeightsAtMost.mono {mhs : MixedHodgeStructure hℚ hℂ} {k k' : ℤ}
    (hk : mhs.HasWeightsAtMost k) (hkk' : k ≤ k') : mhs.HasWeightsAtMost k' :=
  hasWeightsAtMost_iff.2 (top_unique ((hasWeightsAtMost_iff.1 hk) ▸ mhs.WQ_monotone hkk'))

/-- Decreasing the lower bound preserves `HasWeightsAtLeast`. -/
theorem HasWeightsAtLeast.mono {mhs : MixedHodgeStructure hℚ hℂ} {k k' : ℤ}
    (hk : mhs.HasWeightsAtLeast k) (hk'k : k' ≤ k) : mhs.HasWeightsAtLeast k' :=
  hasWeightsAtLeast_iff.2
    (le_bot_iff.1 ((mhs.WQ_monotone (by omega)).trans_eq (hasWeightsAtLeast_iff.1 hk)))

/-- Decreasing `m` preserves `HasHodgeAbove` because `F` is antitone. -/
theorem HasHodgeAbove.mono {mhs : MixedHodgeStructure hℚ hℂ} {m m' : ℤ}
    (hm : mhs.HasHodgeAbove m) (hm'm : m' ≤ m) : mhs.HasHodgeAbove m' :=
  hasHodgeAbove_iff.2 (top_unique ((hasHodgeAbove_iff.1 hm) ▸ mhs.F_antitone (by omega)))

/-- Every mixed Hodge structure has weights bounded above. -/
theorem exists_hasWeightsAtMost (mhs : MixedHodgeStructure hℚ hℂ) :
    ∃ k : ℤ, mhs.HasWeightsAtMost k := mhs.WQ_top

/-- Every mixed Hodge structure has weights bounded below. -/
theorem exists_hasWeightsAtLeast (mhs : MixedHodgeStructure hℚ hℂ) :
    ∃ k : ℤ, mhs.HasWeightsAtLeast k :=
  let ⟨k, hk⟩ := mhs.WQ_bot
  ⟨k + 1, by simpa only [hasWeightsAtLeast_iff, add_sub_cancel_right] using hk⟩

/-- Every mixed Hodge structure has Hodge filtration concentrated above some integer. -/
theorem exists_hasHodgeAbove (mhs : MixedHodgeStructure hℚ hℂ) :
    ∃ m : ℤ, mhs.HasHodgeAbove m :=
  let ⟨p, hp⟩ := mhs.F_top
  ⟨p - 1, by simpa only [hasHodgeAbove_iff, sub_add_cancel] using hp⟩

/-- `ofPure hs` (of weight `n`) has weights at most `k` whenever `n ≤ k`. -/
theorem ofPure_hasWeightsAtMost_of_le (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n k : ℤ} (hs : HodgeStructure hℂ n) (hnk : n ≤ k) :
    (ofPure (Vℚ := Vℚ) hℚ hℂ hs).HasWeightsAtMost k := by simp [hnk]

/-- On a nontrivial rational carrier, `ofPure hs` has weights at most `k` iff `n ≤ k`. -/
theorem ofPure_hasWeightsAtMost_iff [Nontrivial Vℚ] (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n k : ℤ} (hs : HodgeStructure hℂ n) :
    (ofPure (Vℚ := Vℚ) hℚ hℂ hs).HasWeightsAtMost k ↔ n ≤ k := by
  rcases le_or_gt n k with h | h <;> simp [h, Int.not_le.mpr, bot_ne_top]

/-- `ofPure hs` (of weight `n`) has weights at least `k` whenever `k ≤ n`. -/
theorem ofPure_hasWeightsAtLeast_of_le (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n k : ℤ} (hs : HodgeStructure hℂ n) (hkn : k ≤ n) :
    (ofPure (Vℚ := Vℚ) hℚ hℂ hs).HasWeightsAtLeast k := by
  have hlt : k - 1 < n := by omega
  simp [hlt]

/-- On a nontrivial rational carrier, `ofPure hs` has weights at least `k` iff `k ≤ n`. -/
theorem ofPure_hasWeightsAtLeast_iff [Nontrivial Vℚ] (hℚ : IsBaseChange ℚ ιℚ)
    (hℂ : IsBaseChange ℂ ιℂ) {n k : ℤ} (hs : HodgeStructure hℂ n) :
    (ofPure (Vℚ := Vℚ) hℚ hℂ hs).HasWeightsAtLeast k ↔ k ≤ n := by
  rcases le_or_gt k n with h | h
  · have hlt : k - 1 < n := by omega
    simp [h, hlt]
  · have hle : n ≤ k - 1 := by omega
    simp [Int.not_le.mpr h, hle, top_ne_bot]

/-- `ofPure hs` has Hodge filtration concentrated above `m` iff `hs.F (m + 1) = ⊤`. -/
theorem ofPure_hasHodgeAbove_iff (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {n m : ℤ} (hs : HodgeStructure hℂ n) :
    (ofPure (Vℚ := Vℚ) hℚ hℂ hs).HasHodgeAbove m ↔ hs.F (m + 1) = ⊤ := by simp

/-! #### Deligne bigrading truncation and conjugate vanishing -/

/-- **Deligne bigrading characterization of Hodge exhaustion**: `F^{m + 1} Vℂ = ⊤` if and only if
every Deligne splitting component `I^{p, q}` with `p ≤ m` vanishes. -/
theorem F_eq_top_iff_forall_deligneSplitting_eq_bot (mhs : MixedHodgeStructure hℚ hℂ) (m : ℤ) :
    mhs.F (m + 1) = ⊤ ↔ ∀ ⦃p : ℤ⦄, p ≤ m → ∀ q : ℤ, mhs.deligneSplitting p q = ⊥ := by
  constructor
  · intro hF p hp q
    have hind : Disjoint (mhs.deligneSplitting p q)
        (⨆ (rs : ℤ × ℤ) (_ : rs ≠ (p, q)), mhs.deligneSplittingFamily rs) := by
      simpa only [deligneSplittingFamily_apply] using mhs.iSupIndep_deligneSplittingFamily (p, q)
    have htop : (⨆ (rs : ℤ × ℤ) (_ : rs ≠ (p, q)), mhs.deligneSplittingFamily rs) = ⊤ := by
      refine top_unique ?_
      rw [← hF, mhs.F_eq_iSup_deligneSplitting (m + 1)]
      refine iSup₂_le fun rs hrs ↦ ?_
      have hne : rs ≠ (p, q) := fun h ↦ by have := congrArg Prod.fst h; omega
      exact le_iSup₂_of_le rs hne (by simp)
    rw [htop] at hind; exact hind.eq_bot_of_le le_top
  · intro hI; refine top_unique ?_
    rw [← mhs.iSup_deligneSplittingFamily_eq_top, mhs.F_eq_iSup_deligneSplitting (m + 1)]
    refine iSup_le fun rs ↦ ?_
    rw [deligneSplittingFamily_apply]
    rcases le_or_gt (m + 1) rs.1 with h | h
    · exact le_iSup₂_of_le rs h le_rfl
    · rw [hI (by omega) rs.2]; exact bot_le

/-- `HasHodgeAbove m` holds if and only if `I^{p, q} = ⊥` for all `p ≤ m` and `q : ℤ`. -/
theorem hasHodgeAbove_iff_forall_deligneSplitting_eq_bot (mhs : MixedHodgeStructure hℚ hℂ)
    (m : ℤ) :
    mhs.HasHodgeAbove m ↔ ∀ ⦃p : ℤ⦄, p ≤ m → ∀ q : ℤ, mhs.deligneSplitting p q = ⊥ :=
  hasHodgeAbove_iff.trans (mhs.F_eq_top_iff_forall_deligneSplitting_eq_bot m)

/-- When `F^{m + 1} Vℂ = ⊤`, `I^{p, q}` vanishes whenever `p ≤ m`. -/
theorem deligneSplitting_eq_bot_of_F_eq_top_left {mhs : MixedHodgeStructure hℚ hℂ} {m : ℤ}
    (hF : mhs.F (m + 1) = ⊤) {p q : ℤ} (hp : p ≤ m) :
    mhs.deligneSplitting p q = ⊥ :=
  (mhs.F_eq_top_iff_forall_deligneSplitting_eq_bot m).1 hF hp q

/-- **Conjugate Deligne vanishing**: if `F^{m + 1} Vℂ = ⊤` and `q ≤ m`, then `I^{p, q} = ⊥`. -/
theorem deligneSplitting_eq_bot_of_F_eq_top_right {mhs : MixedHodgeStructure hℚ hℂ} {m : ℤ}
    (hF : mhs.F (m + 1) = ⊤) {p q : ℤ} (hq : q ≤ m) :
    mhs.deligneSplitting p q = ⊥ := by
  have hswap : mhs.deligneSplitting q p = ⊥ :=
    mhs.deligneSplitting_eq_bot_of_F_eq_top_left hF hq
  have hconj : (mhs.deligneSplitting p q).map (latticeConj hℂ) ≤ mhs.WC (p + q - 1) := by
    refine (mhs.map_latticeConj_deligneSplitting_le_sup_WC p q).trans ?_
    rw [hswap, bot_sup_eq]; exact mhs.WC_monotone (by omega)
  have hle : mhs.deligneSplitting p q ≤ mhs.WC (p + q - 1) := fun x hx ↦ by
    rw [← mhs.WC_conj (p + q - 1)]
    exact ⟨latticeConj hℂ x, hconj (Submodule.mem_map_of_mem hx), latticeConj_apply_apply hℂ x⟩
  exact (mhs.deligneSplitting_disjoint_WC p q).eq_bot_of_le hle

/-- Symmetric Deligne vanishing under `F^{m + 1} Vℂ = ⊤` when `p ≤ m ∨ q ≤ m`. -/
theorem deligneSplitting_eq_bot_of_F_eq_top {mhs : MixedHodgeStructure hℚ hℂ} {m : ℤ}
    (hF : mhs.F (m + 1) = ⊤) {p q : ℤ} (hpq : p ≤ m ∨ q ≤ m) :
    mhs.deligneSplitting p q = ⊥ :=
  hpq.elim (mhs.deligneSplitting_eq_bot_of_F_eq_top_left hF)
    (mhs.deligneSplitting_eq_bot_of_F_eq_top_right hF)

/-- Symmetric Deligne vanishing under `HasHodgeAbove m`: `I^{p, q} = ⊥` whenever `p ≤ m ∨ q ≤ m`. -/
theorem deligneSplitting_eq_bot_of_hasHodgeAbove {mhs : MixedHodgeStructure hℚ hℂ} {m : ℤ}
    (hm : mhs.HasHodgeAbove m) {p q : ℤ} (hpq : p ≤ m ∨ q ≤ m) :
    mhs.deligneSplitting p q = ⊥ :=
  mhs.deligneSplitting_eq_bot_of_F_eq_top (hasHodgeAbove_iff.mp hm) hpq

/-- **Dual upper Deligne bigrading truncation**: `F^b Vℂ = ⊥` if and only if `I^{p, q} = ⊥` for all
`b ≤ p` and `q : ℤ`. -/
theorem F_eq_bot_iff_forall_deligneSplitting_eq_bot (mhs : MixedHodgeStructure hℚ hℂ) (b : ℤ) :
    mhs.F b = ⊥ ↔ ∀ ⦃p : ℤ⦄, b ≤ p → ∀ q : ℤ, mhs.deligneSplitting p q = ⊥ := by
  refine ⟨fun hb p hbp q ↦ mhs.deligneSplitting_eq_bot_of_F_eq_bot_left hb hbp, fun hI ↦ ?_⟩
  rw [mhs.F_eq_iSup_deligneSplitting b, ← le_bot_iff]
  exact iSup₂_le fun rs hrs ↦ le_of_eq (hI hrs rs.2)

/-- Symmetric upper Deligne vanishing: if `F^b Vℂ = ⊥` and `b ≤ p ∨ b ≤ q`, then `I^{p, q} = ⊥`. -/
theorem deligneSplitting_eq_bot_of_F_eq_bot {mhs : MixedHodgeStructure hℚ hℂ} {b : ℤ}
    (hb : mhs.F b = ⊥) {p q : ℤ} (hpq : b ≤ p ∨ b ≤ q) :
    mhs.deligneSplitting p q = ⊥ :=
  hpq.elim (mhs.deligneSplitting_eq_bot_of_F_eq_bot_left hb)
    (mhs.deligneSplitting_eq_bot_of_F_eq_bot_right hb)

/-! #### Deligne–Nori weight-filtration doubling and carrier vanishing -/

private lemma subsingleton_of_top_eq_bot {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (h : (⊤ : Submodule R M) = ⊥) : Subsingleton M :=
  subsingleton_of_forall_eq 0 fun x ↦ (Submodule.mem_bot R).1 (h ▸ Submodule.mem_top (x := x))

/-- **Lower Hodge weight doubling (complex)**: if `F^{m + 1} Vℂ = ⊤`, then `W_{2m + 1} Vℂ = ⊥`. -/
theorem WC_two_mul_add_one_eq_bot_of_F_eq_top {mhs : MixedHodgeStructure hℚ hℂ} {m : ℤ}
    (hF : mhs.F (m + 1) = ⊤) : mhs.WC (2 * m + 1) = ⊥ := by
  rw [mhs.WC_eq_iSup_deligneSplitting (2 * m + 1), ← le_bot_iff]
  exact iSup₂_le fun _ _ ↦ le_of_eq (mhs.deligneSplitting_eq_bot_of_F_eq_top hF (by omega))

/-- **Lower Hodge weight doubling (rational)**: if `F^{m + 1} Vℂ = ⊤`, then `W_{2m + 1} Vℚ = ⊥`. -/
theorem WQ_two_mul_add_one_eq_bot_of_F_eq_top {mhs : MixedHodgeStructure hℚ hℂ} {m : ℤ}
    (hF : mhs.F (m + 1) = ⊤) : mhs.WQ (2 * m + 1) = ⊥ :=
  (mhs.WC_eq_bot_iff (2 * m + 1)).1 (mhs.WC_two_mul_add_one_eq_bot_of_F_eq_top hF)

/-- `HasHodgeAbove m` forces weights to be at least `2 * m + 2`. -/
theorem HasHodgeAbove.hasWeightsAtLeast_two_mul_add_two {mhs : MixedHodgeStructure hℚ hℂ} {m : ℤ}
    (hm : mhs.HasHodgeAbove m) : mhs.HasWeightsAtLeast (2 * m + 2) := by
  rw [hasWeightsAtLeast_iff, show 2 * m + 2 - 1 = 2 * m + 1 by ring]
  exact mhs.WQ_two_mul_add_one_eq_bot_of_F_eq_top (hasHodgeAbove_iff.mp hm)

/-- **Deligne–Nori rational vanishing**: `HasHodgeAbove m` and `HasWeightsAtMost k` (`k ≤ 2m + 1`)
force `Vℚ` to be subsingleton. -/
theorem subsingleton_rat_of_hasHodgeAbove_of_hasWeightsAtMost (mhs : MixedHodgeStructure hℚ hℂ)
    {m k : ℤ} (hm : mhs.HasHodgeAbove m) (hk : mhs.HasWeightsAtMost k) (hkm : k ≤ 2 * m + 1) :
    Subsingleton Vℚ :=
  subsingleton_of_top_eq_bot ((hasWeightsAtMost_iff.mp (hk.mono hkm)).symm.trans
    (mhs.WQ_two_mul_add_one_eq_bot_of_F_eq_top (hasHodgeAbove_iff.mp hm)))

/-- **Deligne–Nori complex vanishing**: `HasHodgeAbove m` and `HasWeightsAtMost k` (`k ≤ 2m + 1`)
force `Vℂ` to be subsingleton. -/
theorem subsingleton_complex_of_hasHodgeAbove_of_hasWeightsAtMost
    (mhs : MixedHodgeStructure hℚ hℂ) {m k : ℤ} (hm : mhs.HasHodgeAbove m)
    (hk : mhs.HasWeightsAtMost k) (hkm : k ≤ 2 * m + 1) : Subsingleton Vℂ :=
  subsingleton_of_top_eq_bot
    (((mhs.hasWeightsAtMost_iff_WC_eq_top (2 * m + 1)).1 (hk.mono hkm)).symm.trans
      (mhs.WC_two_mul_add_one_eq_bot_of_F_eq_top (hasHodgeAbove_iff.mp hm)))

/-- **Deligne–Nori integral vanishing**: when `ιℚ` is injective, `HasHodgeAbove m` and
`HasWeightsAtMost k` (`k ≤ 2m + 1`) force `Vℤ` to be subsingleton. -/
theorem subsingleton_int_of_hasHodgeAbove_of_hasWeightsAtMost (mhs : MixedHodgeStructure hℚ hℂ)
    (hinj : Function.Injective ιℚ) {m k : ℤ} (hm : mhs.HasHodgeAbove m)
    (hk : mhs.HasWeightsAtMost k) (hkm : k ≤ 2 * m + 1) : Subsingleton Vℤ :=
  have := mhs.subsingleton_rat_of_hasHodgeAbove_of_hasWeightsAtMost hm hk hkm
  hinj.subsingleton

/-- **Upper Hodge weight doubling (complex)**: if `F^b Vℂ = ⊥`, then `W_{2b - 2} Vℂ = ⊤`. -/
theorem WC_two_mul_sub_two_eq_top_of_F_eq_bot {mhs : MixedHodgeStructure hℚ hℂ} {b : ℤ}
    (hb : mhs.F b = ⊥) : mhs.WC (2 * b - 2) = ⊤ := by
  refine top_unique ?_
  rw [← mhs.iSup_deligneSplittingFamily_eq_top, mhs.WC_eq_iSup_deligneSplitting (2 * b - 2)]
  refine iSup_le fun rs ↦ ?_
  rw [deligneSplittingFamily_apply]
  rcases le_or_gt (rs.1 + rs.2) (2 * b - 2) with h | h
  · exact le_iSup₂_of_le rs h le_rfl
  · rw [mhs.deligneSplitting_eq_bot_of_F_eq_bot hb (by omega)]; exact bot_le

/-- **Upper Hodge weight doubling (rational)**: if `F^b Vℂ = ⊥`, then `W_{2b - 2} Vℚ = ⊤`. -/
theorem WQ_two_mul_sub_two_eq_top_of_F_eq_bot {mhs : MixedHodgeStructure hℚ hℂ} {b : ℤ}
    (hb : mhs.F b = ⊥) : mhs.WQ (2 * b - 2) = ⊤ :=
  (mhs.WC_eq_top_iff (2 * b - 2)).1 (mhs.WC_two_mul_sub_two_eq_top_of_F_eq_bot hb)

/-- Vanishing of `F^b Vℂ` forces weights to be at most `2 * b - 2`. -/
theorem hasWeightsAtMost_two_mul_sub_two_of_F_eq_bot {mhs : MixedHodgeStructure hℚ hℂ} {b : ℤ}
    (hb : mhs.F b = ⊥) : mhs.HasWeightsAtMost (2 * b - 2) :=
  hasWeightsAtMost_iff.mpr (mhs.WQ_two_mul_sub_two_eq_top_of_F_eq_bot hb)

/-- **Dual upper Deligne–Nori rational vanishing**: if `F^b Vℂ = ⊥` and `HasWeightsAtLeast k` holds
with `2 * b - 1 ≤ k`, then `Vℚ` is subsingleton. -/
theorem subsingleton_rat_of_F_eq_bot_of_hasWeightsAtLeast (mhs : MixedHodgeStructure hℚ hℂ)
    {b k : ℤ} (hb : mhs.F b = ⊥) (hk : mhs.HasWeightsAtLeast k) (hbk : 2 * b - 1 ≤ k) :
    Subsingleton Vℚ :=
  subsingleton_of_top_eq_bot ((hasWeightsAtMost_iff.mp
    ((mhs.hasWeightsAtMost_two_mul_sub_two_of_F_eq_bot hb).mono (by omega))).symm.trans
    (hasWeightsAtLeast_iff.mp hk))

/-- **Dual upper Deligne–Nori complex vanishing**: if `F^b Vℂ = ⊥` and `HasWeightsAtLeast k` holds
with `2 * b - 1 ≤ k`, then `Vℂ` is subsingleton. -/
theorem subsingleton_complex_of_F_eq_bot_of_hasWeightsAtLeast (mhs : MixedHodgeStructure hℚ hℂ)
    {b k : ℤ} (hb : mhs.F b = ⊥) (hk : mhs.HasWeightsAtLeast k) (hbk : 2 * b - 1 ≤ k) :
    Subsingleton Vℂ :=
  subsingleton_of_top_eq_bot (((mhs.hasWeightsAtMost_iff_WC_eq_top (k - 1)).1
    ((mhs.hasWeightsAtMost_two_mul_sub_two_of_F_eq_bot hb).mono (by omega))).symm.trans
    ((mhs.hasWeightsAtLeast_iff_WC_eq_bot k).1 hk))

/-- **Dual upper Deligne–Nori integral vanishing**: when `ιℚ` is injective, `F^b Vℂ = ⊥` and
`HasWeightsAtLeast k` (`2 * b - 1 ≤ k`) force `Vℤ` to be subsingleton. -/
theorem subsingleton_int_of_F_eq_bot_of_hasWeightsAtLeast (mhs : MixedHodgeStructure hℚ hℂ)
    (hinj : Function.Injective ιℚ) {b k : ℤ} (hb : mhs.F b = ⊥)
    (hk : mhs.HasWeightsAtLeast k) (hbk : 2 * b - 1 ≤ k) : Subsingleton Vℤ :=
  have := mhs.subsingleton_rat_of_F_eq_bot_of_hasWeightsAtLeast hb hk hbk
  hinj.subsingleton

end SingleCarrier
section ProdThresholds
universe u v w u' v' w'
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w} {V'ℤ : Type u'} {V'ℚ : Type v'} {V'ℂ : Type w'}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ] [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ} {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {h'ℚ : IsBaseChange ℚ ι'ℚ} {h'ℂ : IsBaseChange ℂ ι'ℂ}

private lemma submodule_prod_eq_top_iff {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {A : Submodule R M} {B : Submodule R N} :
    A.prod B = ⊤ ↔ A = ⊤ ∧ B = ⊤ :=
  ⟨fun h ↦ ⟨Submodule.eq_top_iff'.2 fun x ↦
      (Submodule.mem_prod.1 (h.symm ▸ Submodule.mem_top : (x, (0 : N)) ∈ A.prod B)).1,
    Submodule.eq_top_iff'.2 fun y ↦
      (Submodule.mem_prod.1 (h.symm ▸ Submodule.mem_top : ((0 : M), y) ∈ A.prod B)).2⟩,
  fun ⟨hA, hB⟩ ↦ by rw [hA, hB, Submodule.prod_top]⟩

private lemma submodule_prod_eq_bot_iff {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] {A : Submodule R M} {B : Submodule R N} :
    A.prod B = ⊥ ↔ A = ⊥ ∧ B = ⊥ :=
  ⟨fun h ↦ ⟨eq_bot_iff.2 fun x hx ↦ (Submodule.mem_bot R).2
      (Prod.mk.inj ((Submodule.mem_bot R).1 (h ▸ Submodule.mem_prod.2 ⟨hx, zero_mem B⟩))).1,
    eq_bot_iff.2 fun y hy ↦ (Submodule.mem_bot R).2
      (Prod.mk.inj ((Submodule.mem_bot R).1 (h ▸ Submodule.mem_prod.2 ⟨zero_mem A, hy⟩))).2⟩,
  fun ⟨hA, hB⟩ ↦ by rw [hA, hB, Submodule.prod_bot]⟩

/-- A product mixed Hodge structure has weights at most `k` iff both factors do. -/
theorem prod_hasWeightsAtMost_iff (X : MixedHodgeStructure hℚ hℂ)
    (Y : MixedHodgeStructure h'ℚ h'ℂ) (k : ℤ) :
    (X.prod Y).HasWeightsAtMost k ↔ X.HasWeightsAtMost k ∧ Y.HasWeightsAtMost k := by
  rw [hasWeightsAtMost_iff, prod_WQ, submodule_prod_eq_top_iff, hasWeightsAtMost_iff,
    hasWeightsAtMost_iff]

/-- A product mixed Hodge structure has weights at least `k` iff both factors do. -/
theorem prod_hasWeightsAtLeast_iff (X : MixedHodgeStructure hℚ hℂ)
    (Y : MixedHodgeStructure h'ℚ h'ℂ) (k : ℤ) :
    (X.prod Y).HasWeightsAtLeast k ↔ X.HasWeightsAtLeast k ∧ Y.HasWeightsAtLeast k := by
  rw [hasWeightsAtLeast_iff, prod_WQ, submodule_prod_eq_bot_iff, hasWeightsAtLeast_iff,
    hasWeightsAtLeast_iff]

/-- A product mixed Hodge structure has `HasHodgeAbove m` iff both factors do. -/
theorem prod_hasHodgeAbove_iff (X : MixedHodgeStructure hℚ hℂ)
    (Y : MixedHodgeStructure h'ℚ h'ℂ) (m : ℤ) :
    (X.prod Y).HasHodgeAbove m ↔ X.HasHodgeAbove m ∧ Y.HasHodgeAbove m := by
  rw [hasHodgeAbove_iff, prod_F, submodule_prod_eq_top_iff, hasHodgeAbove_iff, hasHodgeAbove_iff]

/-- `HasWeightsAtMost` is closed under binary products of mixed Hodge structures. -/
theorem HasWeightsAtMost.prod {X : MixedHodgeStructure hℚ hℂ} {Y : MixedHodgeStructure h'ℚ h'ℂ}
    {k : ℤ} (hX : X.HasWeightsAtMost k) (hY : Y.HasWeightsAtMost k) :
    (X.prod Y).HasWeightsAtMost k := (prod_hasWeightsAtMost_iff X Y k).2 ⟨hX, hY⟩

/-- `HasWeightsAtLeast` is closed under binary products of mixed Hodge structures. -/
theorem HasWeightsAtLeast.prod {X : MixedHodgeStructure hℚ hℂ} {Y : MixedHodgeStructure h'ℚ h'ℂ}
    {k : ℤ} (hX : X.HasWeightsAtLeast k) (hY : Y.HasWeightsAtLeast k) :
    (X.prod Y).HasWeightsAtLeast k := (prod_hasWeightsAtLeast_iff X Y k).2 ⟨hX, hY⟩

/-- `HasHodgeAbove` is closed under binary products of mixed Hodge structures. -/
theorem HasHodgeAbove.prod {X : MixedHodgeStructure hℚ hℂ} {Y : MixedHodgeStructure h'ℚ h'ℂ}
    {m : ℤ} (hX : X.HasHodgeAbove m) (hY : Y.HasHodgeAbove m) :
    (X.prod Y).HasHodgeAbove m := (prod_hasHodgeAbove_iff X Y m).2 ⟨hX, hY⟩

end ProdThresholds
end MixedHodgeStructure
/-- Exact characterization of `HasWeightsAtMost` on `tateMixed d` (pure of weight `-2 * d`). -/
theorem tateMixed_hasWeightsAtMost_iff (d k : ℤ) : (tateMixed d).HasWeightsAtMost k ↔ -2 * d ≤ k :=
  tateMixed_eq_ofPure d ▸ MixedHodgeStructure.ofPure_hasWeightsAtMost_iff _ _ (tate d)

/-- Exact characterization of `HasWeightsAtLeast` on `tateMixed d` (pure of weight `-2 * d`). -/
theorem tateMixed_hasWeightsAtLeast_iff (d k : ℤ) :
    (tateMixed d).HasWeightsAtLeast k ↔ k ≤ -2 * d :=
  tateMixed_eq_ofPure d ▸ MixedHodgeStructure.ofPure_hasWeightsAtLeast_iff _ _ (tate d)

/-- Exact characterization of `HasHodgeAbove` on `tateMixed d` (pure of bidegree `(-d, -d)`). -/
theorem tateMixed_hasHodgeAbove_iff (d m : ℤ) :
    (tateMixed d).HasHodgeAbove m ↔ m + 1 ≤ -d := by
  rw [MixedHodgeStructure.hasHodgeAbove_iff, tateMixed_F, tate_F]
  by_cases h : m + 1 ≤ -d <;> simp [h, bot_ne_top]
/-! ### 3. Multidegree Nori connectivity, Koszul–Hodge deduction, and Tate sharpness -/

/-- **Nori connectivity of fiber dimension `n`**: for each `c : ℕ`, `H a k` vanishes for
`k ≤ 2 * n + 2 * c` whenever `∀ j, N_c ≤ a j`. -/
def HasNoriConnectivity (n : ℕ) {h : ℕ} (H : (Fin h → ℕ) → ℕ → Type*)
    [∀ a k, AddCommMonoid (H a k)] : Prop :=
  ∀ c : ℕ, ∃ N_c : ℕ, ∀ a : Fin h → ℕ, (∀ j : Fin h, N_c ≤ a j) →
    ∀ ⦃k : ℕ⦄, k ≤ 2 * n + 2 * c → ∀ x : H a k, x = 0

/-- Characterization of `HasNoriConnectivity` in terms of `Subsingleton` vanishing. -/
@[grind =]
theorem hasNoriConnectivity_iff {n h : ℕ} {H : (Fin h → ℕ) → ℕ → Type*}
    [∀ a k, AddCommMonoid (H a k)] :
    HasNoriConnectivity n H ↔
      ∀ c : ℕ, ∃ N_c : ℕ, ∀ a : Fin h → ℕ, (∀ j : Fin h, N_c ≤ a j) →
        ∀ ⦃k : ℕ⦄, k ≤ 2 * n + 2 * c → Subsingleton (H a k) :=
  forall_congr' fun _ ↦ exists_congr fun _ ↦ forall_congr' fun _ ↦
    imp_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
      ⟨subsingleton_of_forall_eq 0, fun _ x ↦ Subsingleton.elim x 0⟩

/-- Propositional unfolding of `HasNoriConnectivity` in terms of `Subsingleton`. -/
theorem hasNoriConnectivity_def (n : ℕ) {h : ℕ} (H : (Fin h → ℕ) → ℕ → Type*)
    [∀ a k, AddCommMonoid (H a k)] :
    HasNoriConnectivity n H =
      (∀ c : ℕ, ∃ N_c : ℕ, ∀ a : Fin h → ℕ, (∀ j : Fin h, N_c ≤ a j) →
        ∀ ⦃k : ℕ⦄, k ≤ 2 * n + 2 * c → Subsingleton (H a k)) :=
  propext hasNoriConnectivity_iff

/-- Elementwise-zero characterization of `HasNoriConnectivity`. -/
theorem hasNoriConnectivity_iff_forall_eq_zero {n h : ℕ} {H : (Fin h → ℕ) → ℕ → Type*}
    [∀ a k, AddCommMonoid (H a k)] :
    HasNoriConnectivity n H ↔
      ∀ c : ℕ, ∃ N_c : ℕ, ∀ a : Fin h → ℕ, (∀ j : Fin h, N_c ≤ a j) →
        ∀ ⦃k : ℕ⦄, k ≤ 2 * n + 2 * c → ∀ x : H a k, x = 0 := Iff.rfl

/-- Middle-degree (`c = 0`) specialization: `H a k` is subsingleton for `k ≤ 2 * n` above `N₀`. -/
theorem HasNoriConnectivity.connectivity_two_mul {n h : ℕ} {H : (Fin h → ℕ) → ℕ → Type*}
    [∀ a k, AddCommMonoid (H a k)] (hH : HasNoriConnectivity n H) :
    ∃ N₀ : ℕ, ∀ a : Fin h → ℕ, (∀ j : Fin h, N₀ ≤ a j) →
      ∀ ⦃k : ℕ⦄, k ≤ 2 * n → Subsingleton (H a k) := by
  simpa only [mul_zero, add_zero] using (hasNoriConnectivity_iff.mp hH) 0

/-- Monotonicity of `HasNoriConnectivity` in the fiber dimension (`m ≤ n`). -/
theorem HasNoriConnectivity.mono {m n h : ℕ} {H : (Fin h → ℕ) → ℕ → Type*}
    [∀ a k, AddCommMonoid (H a k)] (hH : HasNoriConnectivity n H) (hmn : m ≤ n) :
    HasNoriConnectivity m H := by
  rw [hasNoriConnectivity_iff] at hH ⊢
  exact fun c ↦ let ⟨N_c, hN⟩ := hH c; ⟨N_c, fun a ha k hk ↦ hN a ha (by omega)⟩

/-- Transfer of `HasNoriConnectivity` across a family of equivalences. -/
theorem HasNoriConnectivity.congr {n h : ℕ} {H : (Fin h → ℕ) → ℕ → Type*}
    {H' : (Fin h → ℕ) → ℕ → Type*} [∀ a k, AddCommMonoid (H a k)]
    [∀ a k, AddCommMonoid (H' a k)] (e : ∀ a k, H a k ≃ H' a k)
    (hH : HasNoriConnectivity n H) : HasNoriConnectivity n H' := by
  rw [hasNoriConnectivity_iff] at hH ⊢
  intro c; obtain ⟨N_c, hN⟩ := hH c
  exact ⟨N_c, fun a ha k hk ↦ have := hN a ha hk; (e a k).symm.injective.subsingleton⟩

/-- Closure of `HasNoriConnectivity` under componentwise products of families. -/
theorem HasNoriConnectivity.prod {n h : ℕ} {H : (Fin h → ℕ) → ℕ → Type*}
    {H' : (Fin h → ℕ) → ℕ → Type*} [∀ a k, AddCommMonoid (H a k)]
    [∀ a k, AddCommMonoid (H' a k)] (hH : HasNoriConnectivity n H)
    (hH' : HasNoriConnectivity n H') :
    HasNoriConnectivity n (fun a k ↦ H a k × H' a k) := by
  rw [hasNoriConnectivity_iff] at hH hH' ⊢
  intro c; obtain ⟨N₁, hN₁⟩ := hH c; obtain ⟨N₂, hN₂⟩ := hH' c
  refine ⟨max N₁ N₂, fun a ha k hk ↦ ?_⟩
  have := hN₁ a (fun j ↦ (le_max_left _ _).trans (ha j)) hk
  have := hN₂ a (fun j ↦ (le_max_right _ _).trans (ha j)) hk
  infer_instance
section KoszulConnectivity
universe u v w
variable {h : ℕ} {Vℤ : (Fin h → ℕ) → ℕ → Type u} {Vℚ : (Fin h → ℕ) → ℕ → Type v}
variable {Vℂ : (Fin h → ℕ) → ℕ → Type w} [∀ a k, AddCommGroup (Vℤ a k)]
variable [∀ a k, AddCommGroup (Vℚ a k)] [∀ a k, Module ℚ (Vℚ a k)]
variable [∀ a k, AddCommGroup (Vℂ a k)] [∀ a k, Module ℂ (Vℂ a k)]
variable {ιℚ : ∀ a k, Vℤ a k →ₗ[ℤ] Vℚ a k} {ιℂ : ∀ a k, Vℤ a k →ₗ[ℤ] Vℂ a k}
variable {hℚ : ∀ a k, IsBaseChange ℚ (ιℚ a k)} {hℂ : ∀ a k, IsBaseChange ℂ (ιℂ a k)}

/-- **Nori–Green connectivity deduction (rational)**: Koszul–Hodge concentration above `n + c`
on mixed Hodge structures of weights at most `k` implies `HasNoriConnectivity n Vℚ`. -/
theorem hasNoriConnectivity_of_koszulHodgeAbove {n : ℕ}
    (mhs : ∀ a k, MixedHodgeStructure (hℚ a k) (hℂ a k))
    (hw : ∀ a k, (mhs a k).HasWeightsAtMost (k : ℤ))
    (hF : ∀ c : ℕ, ∃ N_c : ℕ, ∀ a : Fin h → ℕ, (∀ j : Fin h, N_c ≤ a j) →
      ∀ ⦃k : ℕ⦄, k ≤ 2 * n + 2 * c → (mhs a k).HasHodgeAbove (n + c)) :
    HasNoriConnectivity n Vℚ := by
  rw [hasNoriConnectivity_iff]; intro c; obtain ⟨N_c, hN⟩ := hF c
  exact ⟨N_c, fun a ha k hk ↦
    (mhs a k).subsingleton_rat_of_hasHodgeAbove_of_hasWeightsAtMost
      (hN a ha hk) (hw a k) (by omega)⟩

/-- **Nori–Green connectivity deduction (complex)** for `Vℂ` under Koszul–Hodge concentration. -/
theorem hasNoriConnectivity_complex_of_koszulHodgeAbove {n : ℕ}
    (mhs : ∀ a k, MixedHodgeStructure (hℚ a k) (hℂ a k))
    (hw : ∀ a k, (mhs a k).HasWeightsAtMost (k : ℤ))
    (hF : ∀ c : ℕ, ∃ N_c : ℕ, ∀ a : Fin h → ℕ, (∀ j : Fin h, N_c ≤ a j) →
      ∀ ⦃k : ℕ⦄, k ≤ 2 * n + 2 * c → (mhs a k).HasHodgeAbove (n + c)) :
    HasNoriConnectivity n Vℂ := by
  rw [hasNoriConnectivity_iff]; intro c; obtain ⟨N_c, hN⟩ := hF c
  exact ⟨N_c, fun a ha k hk ↦
    (mhs a k).subsingleton_complex_of_hasHodgeAbove_of_hasWeightsAtMost
      (hN a ha hk) (hw a k) (by omega)⟩

/-- **Nori–Green connectivity deduction (integral)** for `Vℤ` when each `ιℚ a k` is injective. -/
theorem hasNoriConnectivity_int_of_koszulHodgeAbove {n : ℕ}
    (mhs : ∀ a k, MixedHodgeStructure (hℚ a k) (hℂ a k))
    (hinj : ∀ a k, Function.Injective (ιℚ a k))
    (hw : ∀ a k, (mhs a k).HasWeightsAtMost (k : ℤ))
    (hF : ∀ c : ℕ, ∃ N_c : ℕ, ∀ a : Fin h → ℕ, (∀ j : Fin h, N_c ≤ a j) →
      ∀ ⦃k : ℕ⦄, k ≤ 2 * n + 2 * c → (mhs a k).HasHodgeAbove (n + c)) :
    HasNoriConnectivity n Vℤ := by
  rw [hasNoriConnectivity_iff]; intro c; obtain ⟨N_c, hN⟩ := hF c
  exact ⟨N_c, fun a ha k hk ↦
    (mhs a k).subsingleton_int_of_hasHodgeAbove_of_hasWeightsAtMost
      (hinj a k) (hN a ha hk) (hw a k) (by omega)⟩

end KoszulConnectivity
section SharpnessAndWitnesses

/-- `ℤ(-m - 1)` of weight `2 * m + 2` has Hodge filtration concentrated above `m`. -/
theorem tateMixed_neg_sub_one_hasHodgeAbove (m : ℤ) :
    (tateMixed (-m - 1)).HasHodgeAbove m := by
  rw [tateMixed_hasHodgeAbove_iff]; omega

/-- `ℤ(-m - 1)` has weights at most `2 * m + 2`. -/
theorem tateMixed_neg_sub_one_hasWeightsAtMost (m : ℤ) :
    (tateMixed (-m - 1)).HasWeightsAtMost (2 * m + 2) := by
  rw [tateMixed_hasWeightsAtMost_iff]; omega

/-- On `ℤ(-m - 1)`, the rational weight step `W_{2m + 1} ℚ` vanishes. -/
theorem tateMixed_neg_sub_one_WQ_two_mul_add_one_eq_bot (m : ℤ) :
    (tateMixed (-m - 1)).WQ (2 * m + 1) = ⊥ :=
  (tateMixed (-m - 1)).WQ_two_mul_add_one_eq_bot_of_F_eq_top
    (MixedHodgeStructure.hasHodgeAbove_iff.mp (tateMixed_neg_sub_one_hasHodgeAbove m))

/-- `ℤ(-m - 1)` does not have weights at most `2 * m + 1`. -/
theorem not_tateMixed_neg_sub_one_hasWeightsAtMost_two_mul_add_one (m : ℤ) :
    ¬ (tateMixed (-m - 1)).HasWeightsAtMost (2 * m + 1) := by
  rw [tateMixed_hasWeightsAtMost_iff]; omega

/-- **Tate sharpness at `k = 2 * m + 2`**: `tateMixed (-m - 1)` has `HasHodgeAbove m`,
`HasWeightsAtMost (2 * m + 2)`, and `WQ (2 * m + 1) = ⊥`, while `¬ Subsingleton ℚ`. -/
theorem tateMixed_neg_sub_one_sharpness (m : ℤ) :
    (tateMixed (-m - 1)).HasHodgeAbove m ∧
      (tateMixed (-m - 1)).HasWeightsAtMost (2 * m + 2) ∧
      (tateMixed (-m - 1)).WQ (2 * m + 1) = ⊥ ∧
      ¬ Subsingleton ℚ :=
  ⟨tateMixed_neg_sub_one_hasHodgeAbove m, tateMixed_neg_sub_one_hasWeightsAtMost m,
    tateMixed_neg_sub_one_WQ_two_mul_add_one_eq_bot m, not_subsingleton ℚ⟩

/-- Non-pure rank-two mixed Hodge witness `ℤ(1) ⊕ ℤ(0)` on `(ℤ × ℤ, ℚ × ℚ, ℂ × ℂ)` with distinct
nonzero graded weights `-2` and `0`. -/
noncomputable def mixedTatePair :
    MixedHodgeStructure
      (IsBaseChange.prodMap (Algebra.linearMap ℤ ℚ) (Algebra.linearMap ℤ ℚ)
        (IsBaseChange.linearMap ℤ ℚ) (IsBaseChange.linearMap ℤ ℚ))
      (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap) :=
  (tateMixed 1).prod (tateMixed 0)

/-- Unfolding identity for `mixedTatePair`. -/
theorem mixedTatePair_def : mixedTatePair = (tateMixed 1).prod (tateMixed 0) := by rfl

/-- Positive and negative witnesses on the nontrivial mixed carrier `ℚ × ℚ` (`mixedTatePair`) for
`HasWeightsAtMost`, `HasWeightsAtLeast`, and `HasHodgeAbove`. -/
theorem mixedTatePair_threshold_witnesses :
    mixedTatePair.HasWeightsAtMost 0 ∧
      ¬ mixedTatePair.HasWeightsAtMost (-1) ∧
      mixedTatePair.HasWeightsAtLeast (-2) ∧
      ¬ mixedTatePair.HasWeightsAtLeast (-1) ∧
      mixedTatePair.HasHodgeAbove (-2) ∧
      ¬ mixedTatePair.HasHodgeAbove (-1) := by
  rw [mixedTatePair_def, MixedHodgeStructure.prod_hasWeightsAtMost_iff,
    MixedHodgeStructure.prod_hasWeightsAtMost_iff, MixedHodgeStructure.prod_hasWeightsAtLeast_iff,
    MixedHodgeStructure.prod_hasWeightsAtLeast_iff, MixedHodgeStructure.prod_hasHodgeAbove_iff,
    MixedHodgeStructure.prod_hasHodgeAbove_iff]
  simp only [tateMixed_hasWeightsAtMost_iff, tateMixed_hasWeightsAtLeast_iff,
    tateMixed_hasHodgeAbove_iff]
  norm_num

private lemma subsingleton_zero_complexCarrier :
    Subsingleton (MixedHodgeStructureCat.zero : MixedHodgeStructureCat.{0}).complexCarrier := by
  let Z : MixedHodgeStructureCat.{0} := MixedHodgeStructureCat.zero
  have : Subsingleton Z.ratCarrier := MixedHodgeStructureCat.subsingleton_zero_ratCarrier
  let e := rationalToComplexLinearEquiv Z.isBaseChangeRat Z.isBaseChangeComplex
  refine subsingleton_of_forall_eq 0 fun v ↦ ?_
  have hv : e.symm v = 0 :=
    TensorProduct.inductionOn (e.symm v)
      (fun _ q ↦ by rw [Subsingleton.elim q 0, TensorProduct.tmul_zero])
      (fun _ _ hx hy ↦ by rw [hx, hy, add_zero])
  exact e.symm.injective (by simpa only [map_zero] using hv)

/-- Bundled mixed Hodge family on `(Fin 1 → ℕ) × ℕ` that vanishes for `k ≤ 2 * n + 2 * a 0` and
equals `mixedTatePair` (`ℚ × ℚ`) for `k > 2 * n + 2 * a 0`. -/
noncomputable def noriMixedWitnessObj (n : ℕ) (a : Fin 1 → ℕ) (k : ℕ) :
    MixedHodgeStructureCat.{0} :=
  if k ≤ 2 * n + 2 * a 0 then MixedHodgeStructureCat.zero
  else MixedHodgeStructureCat.of _ _ mixedTatePair

/-- Unfolding identity for `noriMixedWitnessObj`. -/
theorem noriMixedWitnessObj_def (n : ℕ) (a : Fin 1 → ℕ) (k : ℕ) :
    noriMixedWitnessObj n a k =
      if k ≤ 2 * n + 2 * a 0 then MixedHodgeStructureCat.zero
      else MixedHodgeStructureCat.of _ _ mixedTatePair := by rfl

/-- Below or at the connectivity threshold `2 * n + 2 * a 0`, `noriMixedWitnessObj` is zero. -/
@[simp] theorem noriMixedWitnessObj_of_le {n : ℕ} {a : Fin 1 → ℕ} {k : ℕ}
    (hk : k ≤ 2 * n + 2 * a 0) : noriMixedWitnessObj n a k = MixedHodgeStructureCat.zero := by
  simp only [noriMixedWitnessObj_def, hk, ↓reduceIte]

/-- Above the connectivity threshold `2 * n + 2 * a 0`, `noriMixedWitnessObj` is
`mixedTatePair`. -/
@[simp] theorem noriMixedWitnessObj_of_gt {n : ℕ} {a : Fin 1 → ℕ} {k : ℕ}
    (hk : 2 * n + 2 * a 0 < k) :
    noriMixedWitnessObj n a k = MixedHodgeStructureCat.of _ _ mixedTatePair := by
  simp only [noriMixedWitnessObj_def, Nat.not_le.mpr hk, ↓reduceIte]

/-- Every member `(noriMixedWitnessObj n a k).hs` has weights at most `k`. -/
theorem noriMixedWitnessObj_hasWeightsAtMost (n : ℕ) (a : Fin 1 → ℕ) (k : ℕ) :
    (noriMixedWitnessObj n a k).hs.HasWeightsAtMost (k : ℤ) := by
  by_cases hk : k ≤ 2 * n + 2 * a 0
  · rw [noriMixedWitnessObj_of_le hk, MixedHodgeStructure.hasWeightsAtMost_iff]
    have := MixedHodgeStructureCat.subsingleton_zero_ratCarrier.{0}
    exact Subsingleton.elim _ _
  · rw [noriMixedWitnessObj_of_gt (Nat.lt_of_not_ge hk)]
    exact mixedTatePair_threshold_witnesses.1.mono (Int.natCast_nonneg k)

/-- Active `[Nontrivial]` positive witness: `noriMixedWitnessObj n` satisfies
`HasNoriConnectivity n`, with nontrivial carrier `ℚ × ℚ` at degree `2 * n + 2 * a 0 + 1`. -/
theorem hasNoriConnectivity_noriMixedWitnessObj (n : ℕ) :
    HasNoriConnectivity n (fun a k ↦ (noriMixedWitnessObj n a k).ratCarrier) ∧
      ∀ a : Fin 1 → ℕ,
        Nontrivial ((noriMixedWitnessObj n a (2 * n + 2 * a 0 + 1)).ratCarrier) := by
  refine ⟨hasNoriConnectivity_of_koszulHodgeAbove
    (fun a k ↦ (noriMixedWitnessObj n a k).hs)
    (noriMixedWitnessObj_hasWeightsAtMost n) ?_, fun a ↦ ?_⟩
  · intro c
    refine ⟨c, fun a ha k hk ↦ ?_⟩
    have ha0 : c ≤ a 0 := ha 0
    rw [noriMixedWitnessObj_of_le (by omega : k ≤ 2 * n + 2 * a 0),
      MixedHodgeStructure.hasHodgeAbove_iff]
    have := subsingleton_zero_complexCarrier
    exact Subsingleton.elim _ _
  · rw [noriMixedWitnessObj_of_gt (Nat.lt_succ_self _)]
    infer_instance

/-- Negative `[Nontrivial]` witness: constant `ℚ × ℚ` (`mixedTatePair`) fails
`HasNoriConnectivity n`. -/
theorem not_hasNoriConnectivity_constMixedTatePair (n : ℕ) :
    ¬ HasNoriConnectivity n (fun (_ : Fin 1 → ℕ) (_ : ℕ) ↦ ℚ × ℚ) := by
  rw [hasNoriConnectivity_iff]
  push Not
  exact ⟨0, fun N₀ ↦ ⟨fun _ ↦ N₀, fun _ ↦ le_rfl, 0, Nat.zero_le _, inferInstance⟩⟩

end SharpnessAndWitnesses
end TauCeti.Hodge
