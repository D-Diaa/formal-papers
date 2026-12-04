module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.OppositeFiltration
public import PaperLib.Geometry.Hodge.RealSplitting.Bilinear
import Mathlib.Algebra.Polynomial.Roots

/-!
# Cattani–Kaplan–Schmid Real Splittings and All-Weight Polarized Isometry

This module develops the Cattani–Kaplan–Schmid real splitting operator `cksDelta`
(`δ = -(i/2) log u`) and the associated `ℝ`-split mixed Hodge structure `cksRealSplitting`
(`F₁ = exp(i δ) F`) under standard Lean axioms, and proves all-weight `Q_ℂ`-isometry of Deligne's
real-splitting flow together with preservation of polarized limiting mixed Hodge structures of
arbitrary central weight `w : ℤ`.

## Main declarations

* `TauCeti.Hodge.MixedHodgeStructure.cksDelta`,
  `TauCeti.Hodge.MixedHodgeStructure.cksRealSplitting`:
  the real CKS splitting operator `δ = -(i/2) • realSplittingLog` and the associated `ℝ`-split
  mixed Hodge structure `(WQ, exp(i δ) F)` whose Deligne bigrading is `mhs.realSplitting`.
* `TauCeti.Hodge.MixedHodgeStructure.cksRealSplitting_deligneSplitting`,
  `TauCeti.Hodge.MixedHodgeStructure.cksRealSplitting_complexGradedHodgeStructure`,
  `TauCeti.Hodge.MixedHodgeStructure.cksRealSplitting_gradedHodgeStructure`:
  Deligne bigrading identification `I_{H₁}^{p, q} = J₁^{p, q}` and equality of complex and
  rational weight-graded pure Hodge structures.
* `TauCeti.Hodge.IsPolarizedLimitingMHS.ratBilinFormToComplex_swappedConj`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.isInfinitesimalIsometry_cksDelta`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.ratBilinFormToComplex_realSplittingMod`,
  `TauCeti.Hodge.IsPolarizedLimitingMHS.cksRealSplitting`,
  `TauCeti.Hodge.PolarizedLimitingMHS.cksRealSplitting`:
  all-weight `Q_ℂ`-isometry of `swappedConj`, `realSplittingUnipotent`, `realSplittingFlow`, and
  `realSplittingMod`, infinitesimal `Q_ℂ`-isometry of `realSplittingLog` and `cksDelta`, and
  preservation of polarized limiting mixed Hodge structures.
-/

public section

open scoped DirectSum Polynomial TensorProduct

namespace TauCeti.Hodge

section CksRealSplittingIsometry

/-- Canonical `ℚ`-algebra structure on `Module.End ℂ W` induced by `algebraMap ℚ ℂ`. -/
noncomputable local instance instAlgebraRatEndComplexIsometry {W : Type*} [AddCommGroup W]
    [Module ℂ W] : Algebra ℚ (Module.End ℂ W) :=
  Algebra.compHom (Module.End ℂ W) (algebraMap ℚ ℂ)

universe u v w
variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

/-! ### 1. Cattani–Kaplan–Schmid operator `δ` and real-split mixed Hodge structure -/

namespace MixedHodgeStructure

/-- **Cattani–Kaplan–Schmid real splitting operator** `δ = -(i / 2) • log u`, normalized so that
`δ` commutes with `latticeConj hℂ` and `exp(i • δ) = mhs.realSplittingMod`. -/
noncomputable def cksDelta (mhs : MixedHodgeStructure hℚ hℂ) : Module.End ℂ Vℂ :=
  (-(Complex.I / 2)) • mhs.realSplittingLog

/-- Definitional formula for `MixedHodgeStructure.cksDelta`. -/
theorem cksDelta_def (mhs : MixedHodgeStructure hℚ hℂ) :
    mhs.cksDelta = (-(Complex.I / 2)) • mhs.realSplittingLog := by
  rw [cksDelta]

/-- Multiplying `cksDelta` by `Complex.I` gives `(1 / 2) • mhs.realSplittingLog`. -/
@[simp]
theorem I_smul_cksDelta (mhs : MixedHodgeStructure hℚ hℂ) :
    Complex.I • mhs.cksDelta = (1 / 2 : ℂ) • mhs.realSplittingLog := by
  rw [cksDelta_def, smul_smul]
  congr 1
  calc
    Complex.I * -(Complex.I / 2) = -(Complex.I ^ 2) / 2 := by ring
    _ = 1 / 2 := by rw [Complex.I_sq]; ring

/-- Multiplying `cksDelta` by `2 * Complex.I` recovers `mhs.realSplittingLog`. -/
@[simp]
theorem two_mul_I_smul_cksDelta (mhs : MixedHodgeStructure hℚ hℂ) :
    (2 * Complex.I) • mhs.cksDelta = mhs.realSplittingLog := by
  rw [show (2 * Complex.I : ℂ) = (2 : ℂ) * Complex.I from rfl, mul_smul, mhs.I_smul_cksDelta,
    smul_smul]
  norm_num

/-- Multiplying `cksDelta` by `-2 * Complex.I` gives `-mhs.realSplittingLog`. -/
theorem neg_two_mul_I_smul_cksDelta (mhs : MixedHodgeStructure hℚ hℂ) :
    (-2 * Complex.I) • mhs.cksDelta = -mhs.realSplittingLog := by
  rw [show (-2 * Complex.I : ℂ) = -(2 * Complex.I) by ring, neg_smul,
    mhs.two_mul_I_smul_cksDelta]

/-- Conjugating `cksDelta` by `latticeConj hℂ` fixes `cksDelta` (`cksDelta` is real). -/
theorem latticeConj_cksDelta (mhs : MixedHodgeStructure hℚ hℂ) (x : Vℂ) :
    latticeConj hℂ (mhs.cksDelta (latticeConj hℂ x)) = mhs.cksDelta x := by
  rw [cksDelta_def, LinearMap.smul_apply, map_smulₛₗ, mhs.latticeConj_realSplittingLog_latticeConj,
    smul_neg]
  have hstar : -(starRingEnd ℂ (-(Complex.I / 2))) = -(Complex.I / 2) := by
    simp only [map_neg, map_div₀, Complex.conj_I, map_ofNat]
    ring
  rw [← neg_smul, hstar, ← LinearMap.smul_apply]

/-- `cksDelta` commutes with `latticeConj hℂ`. -/
theorem cksDelta_latticeConj (mhs : MixedHodgeStructure hℚ hℂ) (x : Vℂ) :
    mhs.cksDelta (latticeConj hℂ x) = latticeConj hℂ (mhs.cksDelta x) := by
  have h := mhs.latticeConj_cksDelta (latticeConj hℂ x)
  rw [latticeConj_apply_apply] at h
  exact h.symm

/-- `cksDelta` drops the complexified weight filtration by at least two steps. -/
theorem cksDelta_map_WC_le (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    (mhs.WC k).map mhs.cksDelta ≤ mhs.WC (k - 2) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [cksDelta_def, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (mhs.realSplittingLog_map_WC_le k ⟨x, hx, rfl⟩)

/-- `cksDelta` is nilpotent. -/
theorem isNilpotent_cksDelta (mhs : MixedHodgeStructure hℚ hℂ) :
    IsNilpotent mhs.cksDelta := by
  obtain ⟨K, hK⟩ := mhs.isNilpotent_realSplittingLog
  exact ⟨K, by rw [cksDelta_def, smul_pow, hK, smul_zero]⟩

/-- `IsNilpotent.exp (t • mhs.realSplittingLog)` agrees with `mhs.realSplittingFlow t`. -/
theorem exp_smul_realSplittingLog (mhs : MixedHodgeStructure hℚ hℂ) (t : ℂ) :
    IsNilpotent.exp (t • mhs.realSplittingLog) = mhs.realSplittingFlow t := by
  obtain ⟨K, hK⟩ := mhs.isNilpotent_realSplittingLog
  have htK : (t • mhs.realSplittingLog) ^ K = 0 := by rw [smul_pow, hK, smul_zero]
  rw [IsNilpotent.exp_eq_sum htK, mhs.realSplittingFlow_eq_sum hK t]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change algebraMap ℚ ℂ ((i.factorial : ℚ)⁻¹) • (t • mhs.realSplittingLog) ^ i =
    (t ^ i / (i.factorial : ℂ)) • mhs.realSplittingLog ^ i
  rw [smul_pow, smul_smul, map_inv₀, map_natCast, div_eq_inv_mul]

/-- Exponentiating `Complex.I • mhs.cksDelta` yields Deligne's real-splitting automorphism
`mhs.realSplittingMod.toLinearMap`. -/
theorem exp_I_smul_cksDelta_eq_realSplittingMod (mhs : MixedHodgeStructure hℚ hℂ) :
    IsNilpotent.exp (Complex.I • mhs.cksDelta) = mhs.realSplittingMod.toLinearMap := by
  rw [mhs.I_smul_cksDelta, mhs.exp_smul_realSplittingLog, mhs.realSplittingMod_toLinearMap]

/-- Exponentiating `-(Complex.I • mhs.cksDelta)` yields `mhs.realSplittingMod.symm.toLinearMap`. -/
theorem exp_neg_I_smul_cksDelta_eq_realSplittingMod_symm (mhs : MixedHodgeStructure hℚ hℂ) :
    IsNilpotent.exp (-(Complex.I • mhs.cksDelta)) = mhs.realSplittingMod.symm.toLinearMap := by
  rw [mhs.I_smul_cksDelta, ← neg_smul, mhs.exp_smul_realSplittingLog,
    mhs.realSplittingMod_symm_toLinearMap]
  norm_num

/-- Exponentiating `(2 * Complex.I) • mhs.cksDelta` recovers `mhs.realSplittingUnipotent`. -/
theorem exp_two_mul_I_smul_cksDelta_eq_realSplittingUnipotent (mhs : MixedHodgeStructure hℚ hℂ) :
    IsNilpotent.exp ((2 * Complex.I) • mhs.cksDelta) = mhs.realSplittingUnipotent := by
  rw [mhs.two_mul_I_smul_cksDelta, ← one_smul ℂ mhs.realSplittingLog,
    mhs.exp_smul_realSplittingLog, mhs.realSplittingFlow_one]

/-- Exponentiating `(-2 * Complex.I) • mhs.cksDelta` yields `mhs.realSplittingFlow (-1)`. -/
theorem exp_neg_two_mul_I_smul_cksDelta_eq_realSplittingFlow_neg_one
    (mhs : MixedHodgeStructure hℚ hℂ) :
    IsNilpotent.exp ((-2 * Complex.I) • mhs.cksDelta) = mhs.realSplittingFlow (-1) := by
  rw [mhs.neg_two_mul_I_smul_cksDelta, show -mhs.realSplittingLog = (-1 : ℂ) • mhs.realSplittingLog
    by simp, mhs.exp_smul_realSplittingLog]

/-- Deligne's real splitting `mhs.realSplittingFamily` is a Hodge bigrading for `mhs.WQ` and the
transported Hodge filtration `p ↦ (mhs.F p).map mhs.realSplittingMod.toLinearMap`. -/
theorem isHodgeBigrading_realSplittingFamily (mhs : MixedHodgeStructure hℚ hℂ) :
    IsHodgeBigrading hℚ hℂ mhs.WQ (fun p ↦ (mhs.F p).map mhs.realSplittingMod.toLinearMap)
      mhs.realSplittingFamily where
  iSupIndep := mhs.iSupIndep_realSplittingFamily
  rationalToComplexSubmodule_eq_iSup k := by
    simpa only [realSplittingFamily_apply] using mhs.WC_eq_iSup_realSplitting k
  F_eq_iSup p := by
    rw [mhs.F_eq_iSup_deligneSplitting p, Submodule.map_iSup]
    refine iSup_congr fun pq ↦ ?_
    rw [Submodule.map_iSup]
    refine iSup_congr fun _ ↦ ?_
    rw [realSplittingFamily_apply, realSplitting_def]
  map_latticeConj_le pq := by
    rw [realSplittingFamily_apply, mhs.map_latticeConj_realSplitting]
    exact le_sup_of_le_left (by simp [realSplittingFamily_apply])

/-- **Cattani–Kaplan–Schmid real-split mixed Hodge structure** `(mhs.WQ, exp(i δ) F)` attached to
`mhs`. -/
@[expose]
noncomputable def cksRealSplitting (mhs : MixedHodgeStructure hℚ hℂ) :
    MixedHodgeStructure hℚ hℂ where
  WQ := mhs.WQ
  WQ_monotone := mhs.WQ_monotone
  WQ_top := mhs.WQ_top
  WQ_bot := mhs.WQ_bot
  F p := (mhs.F p).map mhs.realSplittingMod.toLinearMap
  F_antitone := mhs.isHodgeBigrading_realSplittingFamily.antitone
  F_top :=
    let ⟨p, hp⟩ := mhs.F_top
    ⟨p, by rw [hp, Submodule.map_top, LinearEquiv.range]⟩
  F_bot :=
    let ⟨p, hp⟩ := mhs.F_bot
    ⟨p, by rw [hp, Submodule.map_bot]⟩
  graded_pure :=
    mhs.isHodgeBigrading_realSplittingFamily.exists_hodgeStructure_F_eq_gradedF
      (let ⟨p, hp⟩ := mhs.F_top; ⟨p, by rw [hp, Submodule.map_top, LinearEquiv.range]⟩)

/-- The rational weight filtration of `mhs.cksRealSplitting` is `mhs.WQ`. -/
@[simp]
theorem cksRealSplitting_WQ (mhs : MixedHodgeStructure hℚ hℂ) :
    mhs.cksRealSplitting.WQ = mhs.WQ := rfl

/-- The complexified weight filtration of `mhs.cksRealSplitting` is `mhs.WC`. -/
theorem cksRealSplitting_WC (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    mhs.cksRealSplitting.WC k = mhs.WC k := rfl

/-- The Hodge filtration of `mhs.cksRealSplitting` is `(mhs.F p).map mhs.realSplittingMod`. -/
@[simp]
theorem cksRealSplitting_F (mhs : MixedHodgeStructure hℚ hℂ) (p : ℤ) :
    mhs.cksRealSplitting.F p = (mhs.F p).map mhs.realSplittingMod.toLinearMap := rfl

/-- `mhs.cksRealSplitting.F p` equals `⨆ (a ≥ p) (q : ℤ), mhs.realSplitting a q`. -/
theorem cksRealSplitting_F_eq_iSup_realSplitting (mhs : MixedHodgeStructure hℚ hℂ) (p : ℤ) :
    mhs.cksRealSplitting.F p = ⨆ (a : ℤ) (_ : p ≤ a) (q : ℤ), mhs.realSplitting a q := by
  rw [cksRealSplitting_F, mhs.isHodgeBigrading_realSplittingFamily.F_eq_iSup p]
  refine le_antisymm
    (iSup₂_le fun pq hpq ↦ le_iSup₂_of_le pq.1 hpq (le_iSup_of_le pq.2
      (by rw [realSplittingFamily_apply])))
    (iSup₂_le fun a ha ↦ iSup_le fun q ↦ le_iSup₂_of_le (a, q) ha
      (by rw [realSplittingFamily_apply]))

/-- Deligne's bigrading of `mhs.cksRealSplitting` is `mhs.realSplitting`. -/
@[simp]
theorem cksRealSplitting_deligneSplitting (mhs : MixedHodgeStructure hℚ hℂ) (p q : ℤ) :
    mhs.cksRealSplitting.deligneSplitting p q = mhs.realSplitting p q := by
  have hle : ∀ a b : ℤ, mhs.realSplitting a b ≤ mhs.cksRealSplitting.deligneSplitting a b := by
    intro a b
    rw [mhs.cksRealSplitting.deligneSplitting_def a b]
    have hF : mhs.realSplitting a b ≤ mhs.cksRealSplitting.F a := by
      rw [mhs.cksRealSplitting_F_eq_iSup_realSplitting a]
      exact le_iSup₂_of_le a le_rfl (le_iSup_of_le b le_rfl)
    have hW : mhs.realSplitting a b ≤ mhs.cksRealSplitting.WC (a + b) :=
      mhs.realSplitting_le_WC a b
    have hconjF : mhs.realSplitting a b ≤ mhs.cksRealSplitting.conjF b := by
      rw [mhs.cksRealSplitting.conjF_def, ← mhs.map_latticeConj_realSplitting b a]
      refine Submodule.map_mono ?_
      rw [mhs.cksRealSplitting_F_eq_iSup_realSplitting b]
      exact le_iSup₂_of_le b le_rfl (le_iSup_of_le a le_rfl)
    exact le_inf (le_inf hF hW) (le_sup_of_le_left (le_inf hconjF hW))
  refine le_antisymm ?_ (hle p q)
  intro x hx
  have htop : x ∈ mhs.realSplitting p q ⊔
      ⨆ (rs : ℤ × ℤ) (_ : rs ≠ (p, q)), mhs.realSplitting rs.1 rs.2 := by
    have hsup : mhs.realSplitting p q ⊔
        (⨆ (rs : ℤ × ℤ) (_ : rs ≠ (p, q)), mhs.realSplitting rs.1 rs.2) = ⊤ := by
      refine top_unique ?_
      rw [← mhs.iSup_realSplittingFamily_eq_top]
      refine iSup_le fun rs ↦ ?_
      rw [realSplittingFamily_apply]
      by_cases hrs : rs = (p, q)
      · subst hrs; exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le rs hrs le_rfl)
    rw [hsup]
    exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 htop
  have hmono : (⨆ (rs : ℤ × ℤ) (_ : rs ≠ (p, q)), mhs.realSplitting rs.1 rs.2) ≤
      ⨆ (rs : ℤ × ℤ) (_ : rs ≠ (p, q)), mhs.cksRealSplitting.deligneSplittingFamily rs := by
    refine iSup₂_mono fun rs _ ↦ ?_
    rw [deligneSplittingFamily_apply]
    exact hle rs.1 rs.2
  have hv_other : v ∈ ⨆ (rs : ℤ × ℤ) (_ : rs ≠ (p, q)),
      mhs.cksRealSplitting.deligneSplittingFamily rs := hmono hv
  have hv0 : v = 0 := by
    have hvI : v ∈ mhs.cksRealSplitting.deligneSplittingFamily (p, q) := by
      rw [deligneSplittingFamily_apply]
      exact (show v = (u + v) - u by abel) ▸ sub_mem hx (hle p q hu)
    exact (Submodule.mem_bot ℂ).1
      ((mhs.cksRealSplitting.iSupIndep_deligneSplittingFamily (p, q)).le_bot ⟨hvI, hv_other⟩)
  simpa [hv0] using hu

/-- `mhs.cksRealSplitting` is strictly `ℝ`-split: conjugating its `(p, q)` Deligne piece gives its
`(q, p)` Deligne piece on the nose. -/
theorem map_latticeConj_cksRealSplitting_deligneSplitting (mhs : MixedHodgeStructure hℚ hℂ)
    (p q : ℤ) :
    (mhs.cksRealSplitting.deligneSplitting p q).map (latticeConj hℂ) =
      mhs.cksRealSplitting.deligneSplitting q p := by
  rw [cksRealSplitting_deligneSplitting, cksRealSplitting_deligneSplitting,
    mhs.map_latticeConj_realSplitting]

/-- `mhs.cksRealSplitting` and `mhs` induce the same conjugation on every complex weight-graded
piece `Gr^W_k(Vℂ)`. -/
@[simp]
theorem cksRealSplitting_gradedConjugation (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    mhs.cksRealSplitting.gradedConjugation k = mhs.gradedConjugation k := by
  ext q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact (mhs.cksRealSplitting.gradedConjugation_mk k x).trans (mhs.gradedConjugation_mk k x).symm

/-- `mhs.cksRealSplitting` and `mhs` induce the exact same `(p, k - p)` Hodge piece on every
complex weight-graded piece `Gr^W_k(Vℂ)`. -/
@[simp]
theorem cksRealSplitting_complexGradedHodgeStructure_piece (mhs : MixedHodgeStructure hℚ hℂ)
    (k p : ℤ) :
    (mhs.cksRealSplitting.complexGradedHodgeStructure k).piece p =
      (mhs.complexGradedHodgeStructure k).piece p := by
  have hkq : p + (k - p) = k := by omega
  have h1 := mhs.cksRealSplitting.map_deligneSplitting_eq_piece p (k - p)
  have h2 := mhs.map_realSplitting_eq_piece p (k - p)
  rw [cksRealSplitting_deligneSplitting] at h1
  have heq : (mhs.cksRealSplitting.complexGradedHodgeStructure (p + (k - p))).piece p =
      (mhs.complexGradedHodgeStructure (p + (k - p))).piece p := h1.symm.trans h2
  exact hkq ▸ heq

private lemma cast_hodgeStructureOn_piece {W : Type*} [AddCommGroup W] [Module ℂ W] {k : ℤ}
    {ω₁ ω₂ : Conjugation W} (hω : ω₁ = ω₂) (hs : HodgeStructureOn W ω₁ k) (p : ℤ) :
    (hω ▸ hs).piece p = hs.piece p := by
  subst hω; rfl

/-- `mhs.cksRealSplitting` and `mhs` induce the exact same pure Hodge structure on every complex
weight-graded piece `Gr^W_k(Vℂ)` (transported along `cksRealSplitting_gradedConjugation`). -/
theorem cksRealSplitting_complexGradedHodgeStructure (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    mhs.cksRealSplitting_gradedConjugation k ▸ mhs.cksRealSplitting.complexGradedHodgeStructure k =
      mhs.complexGradedHodgeStructure k :=
  HodgeStructureOn.piece_injective (funext fun p ↦
    (cast_hodgeStructureOn_piece _ _ p).trans
      (mhs.cksRealSplitting_complexGradedHodgeStructure_piece k p))

/-- `mhs.cksRealSplitting` and `mhs` induce the exact same rational weight-graded pure Hodge
structure `gradedHodgeStructure k` for every `k : ℤ`. -/
@[simp]
theorem cksRealSplitting_gradedHodgeStructure (mhs : MixedHodgeStructure hℚ hℂ) (k : ℤ) :
    mhs.cksRealSplitting.gradedHodgeStructure k = mhs.gradedHodgeStructure k := by
  refine HodgeStructureOn.piece_injective (funext fun p ↦ ?_)
  have h1 := mhs.cksRealSplitting.map_gradedHodgeStructure_piece k p
  have h2 := mhs.map_gradedHodgeStructure_piece k p
  exact Submodule.map_injective_of_injective
    (gradedComplexEquiv hℚ hℂ mhs.WQ mhs.WQ_monotone k).injective
    (h1.trans ((mhs.cksRealSplitting_complexGradedHodgeStructure_piece k p).trans h2.symm))

/-! #### Tate-twist invariance and twisted `(-1, -1)` endomorphism commutation -/

private lemma deligneProj_tateTwist (mhs : MixedHodgeStructure hℚ hℂ) (m p q : ℤ) :
    (mhs.tateTwist m).deligneProj p q = mhs.deligneProj (p + m) (q + m) := by
  refine mhs.ext_of_deligneSplitting fun r s x hx ↦ ?_
  have hx' : x ∈ (mhs.tateTwist m).deligneSplitting (r - m) (s - m) := by
    simpa [mhs.deligneSplitting_tateTwist, sub_add_cancel] using hx
  by_cases hrs : (r, s) = (p + m, q + m)
  · rcases Prod.mk.inj hrs with ⟨rfl, rfl⟩
    rw [mhs.deligneProj_of_mem hx]
    exact (mhs.tateTwist m).deligneProj_of_mem (by simpa [add_sub_cancel_right] using hx')
  · rw [mhs.deligneProj_of_mem_ne hrs hx]
    refine (mhs.tateTwist m).deligneProj_of_mem_ne ?_ hx'
    intro h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact hrs (Prod.ext (by omega) (by omega))

/-- `swappedConj` is invariant under Tate twists. -/
@[simp]
theorem tateTwist_swappedConj (mhs : MixedHodgeStructure hℚ hℂ) (m : ℤ) :
    (mhs.tateTwist m).swappedConj = mhs.swappedConj := by
  refine mhs.ext_of_deligneSplitting fun r s x hx ↦ ?_
  have hx' : x ∈ (mhs.tateTwist m).deligneSplitting (r - m) (s - m) := by
    simpa [mhs.deligneSplitting_tateTwist, sub_add_cancel] using hx
  rw [(mhs.tateTwist m).swappedConj_of_mem hx', mhs.deligneProj_tateTwist, sub_add_cancel,
    sub_add_cancel, mhs.swappedConj_of_mem hx]

/-- `realSplittingUnipotent` is invariant under Tate twists. -/
@[simp]
theorem tateTwist_realSplittingUnipotent (mhs : MixedHodgeStructure hℚ hℂ) (m : ℤ) :
    (mhs.tateTwist m).realSplittingUnipotent = mhs.realSplittingUnipotent := by
  ext x; simp [tateTwist_swappedConj]

/-- `realSplittingLog` is invariant under Tate twists. -/
@[simp]
theorem tateTwist_realSplittingLog (mhs : MixedHodgeStructure hℚ hℂ) (m : ℤ) :
    (mhs.tateTwist m).realSplittingLog = mhs.realSplittingLog := by
  obtain ⟨K₁, hK₁⟩ := mhs.isNilpotent_realSplittingUnipotent_sub_one
  obtain ⟨K₂, hK₂⟩ := (mhs.tateTwist m).isNilpotent_realSplittingUnipotent_sub_one
  set K := max K₁ K₂ + 1
  have h1 : (mhs.realSplittingUnipotent - 1) ^ K = 0 :=
    pow_eq_zero_of_le (by omega : K₁ ≤ K) hK₁
  have h2 : ((mhs.tateTwist m).realSplittingUnipotent - 1) ^ K = 0 :=
    pow_eq_zero_of_le (by omega : K₂ ≤ K) hK₂
  rw [(mhs.tateTwist m).realSplittingLog_eq_sum h2, mhs.realSplittingLog_eq_sum h1]
  simp only [tateTwist_realSplittingUnipotent]

/-- `cksDelta` is invariant under Tate twists. -/
@[simp]
theorem tateTwist_cksDelta (mhs : MixedHodgeStructure hℚ hℂ) (m : ℤ) :
    (mhs.tateTwist m).cksDelta = mhs.cksDelta := by
  rw [cksDelta_def, cksDelta_def, tateTwist_realSplittingLog]

/-- `realSplittingFlow` is invariant under Tate twists. -/
@[simp]
theorem tateTwist_realSplittingFlow (mhs : MixedHodgeStructure hℚ hℂ) (m : ℤ) (t : ℂ) :
    (mhs.tateTwist m).realSplittingFlow t = mhs.realSplittingFlow t := by
  rw [← (mhs.tateTwist m).exp_smul_realSplittingLog, ← mhs.exp_smul_realSplittingLog,
    tateTwist_realSplittingLog]

/-- `realSplittingMod` is invariant under Tate twists. -/
@[simp]
theorem tateTwist_realSplittingMod (mhs : MixedHodgeStructure hℚ hℂ) (m : ℤ) :
    (mhs.tateTwist m).realSplittingMod = mhs.realSplittingMod := by
  ext x
  rw [realSplittingMod_apply, realSplittingMod_apply, tateTwist_realSplittingFlow]

/-- `realSplitting` shifts indices by `(m, m)` under `tateTwist m`. -/
theorem realSplitting_tateTwist (mhs : MixedHodgeStructure hℚ hℂ) (m p q : ℤ) :
    (mhs.tateTwist m).realSplitting p q = mhs.realSplitting (p + m) (q + m) := by
  rw [realSplitting_def, realSplitting_def, tateTwist_realSplittingMod, deligneSplitting_tateTwist]

/-- Every twisted `(-1, -1)` rational endomorphism `N` commutes with `mhs.swappedConj`. -/
theorem twistedEnd_commutes_swappedConj (mhs : MixedHodgeStructure hℚ hℂ) (N : Module.End ℚ Vℚ)
    (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)) (x : Vℂ) :
    rationalMapToComplex hℚ hℂ hℚ hℂ N (mhs.swappedConj x) =
      mhs.swappedConj (rationalMapToComplex hℚ hℂ hℚ hℂ N x) := by
  simpa only [Hom.toLinearMap_def, twistedEndHom_toRatLinearMap, tateTwist_swappedConj] using
    (mhs.twistedEndHom N hW hF).commutes_swappedConj x

/-- Every twisted `(-1, -1)` rational endomorphism `N` commutes with
`mhs.realSplittingUnipotent`. -/
theorem twistedEnd_commutes_realSplittingUnipotent (mhs : MixedHodgeStructure hℚ hℂ)
    (N : Module.End ℚ Vℚ) (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)) :
    Commute (rationalMapToComplex hℚ hℂ hℚ hℂ N) mhs.realSplittingUnipotent := by
  ext x
  simpa only [_root_.mul_apply_eq_comp, Hom.toLinearMap_def, twistedEndHom_toRatLinearMap,
    tateTwist_realSplittingUnipotent] using
    (mhs.twistedEndHom N hW hF).commutes_realSplittingUnipotent x

/-- Every twisted `(-1, -1)` rational endomorphism `N` commutes with `mhs.realSplittingLog`. -/
theorem twistedEnd_commutes_realSplittingLog (mhs : MixedHodgeStructure hℚ hℂ)
    (N : Module.End ℚ Vℚ) (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)) :
    Commute (rationalMapToComplex hℚ hℂ hℚ hℂ N) mhs.realSplittingLog := by
  ext x
  simpa only [_root_.mul_apply_eq_comp, Hom.toLinearMap_def, twistedEndHom_toRatLinearMap,
    tateTwist_realSplittingLog] using
    (mhs.twistedEndHom N hW hF).commutes_realSplittingLog x

/-- Every twisted `(-1, -1)` rational endomorphism `N` commutes with `mhs.cksDelta`. -/
theorem twistedEnd_commutes_cksDelta (mhs : MixedHodgeStructure hℚ hℂ)
    (N : Module.End ℚ Vℚ) (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)) :
    Commute (rationalMapToComplex hℚ hℂ hℚ hℂ N) mhs.cksDelta :=
  (mhs.twistedEnd_commutes_realSplittingLog N hW hF).smul_right _

/-- Every twisted `(-1, -1)` rational endomorphism `N` commutes with `mhs.realSplittingFlow t`. -/
theorem twistedEnd_commutes_realSplittingFlow (mhs : MixedHodgeStructure hℚ hℂ)
    (N : Module.End ℚ Vℚ) (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)) (t : ℂ) :
    Commute (rationalMapToComplex hℚ hℂ hℚ hℂ N) (mhs.realSplittingFlow t) := by
  ext x
  simpa only [_root_.mul_apply_eq_comp, Hom.toLinearMap_def, twistedEndHom_toRatLinearMap,
    tateTwist_realSplittingFlow] using
    (mhs.twistedEndHom N hW hF).commutes_realSplittingFlow t x

/-- Every twisted `(-1, -1)` rational endomorphism `N` commutes with `mhs.realSplittingMod`. -/
theorem twistedEnd_commutes_realSplittingMod (mhs : MixedHodgeStructure hℚ hℂ)
    (N : Module.End ℚ Vℚ) (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)) (x : Vℂ) :
    rationalMapToComplex hℚ hℂ hℚ hℂ N (mhs.realSplittingMod x) =
      mhs.realSplittingMod (rationalMapToComplex hℚ hℂ hℚ hℂ N x) := by
  simpa only [Hom.toLinearMap_def, twistedEndHom_toRatLinearMap, tateTwist_realSplittingMod] using
    (mhs.twistedEndHom N hW hF).commutes_realSplittingMod x

/-- Every twisted `(-1, -1)` rational endomorphism `N` shifts `mhs.realSplitting p q` into
`mhs.realSplitting (p - 1) (q - 1)`. -/
theorem map_realSplitting_twistedEnd_le (mhs : MixedHodgeStructure hℚ hℂ)
    (N : Module.End ℚ Vℚ) (hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2))
    (hF : ∀ p, (mhs.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤ mhs.F (p - 1)) (p q : ℤ) :
    (mhs.realSplitting p q).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤
      mhs.realSplitting (p - 1) (q - 1) := by
  simpa only [Hom.toLinearMap_def, twistedEndHom_toRatLinearMap, realSplitting_tateTwist,
    sub_eq_add_neg] using (mhs.twistedEndHom N hW hF).map_realSplitting_le p q

end MixedHodgeStructure

/-! ### 2. All-weight `Q_ℂ`-isometry and preservation of polarized limiting structures -/

namespace IsPolarizedLimitingMHS

variable {w₀ : ℤ} {mhs : MixedHodgeStructure hℚ hℂ} {Q : LinearMap.BilinForm ℚ Vℚ}
variable {N : Module.End ℚ Vℚ}

/-- On any polarized limiting mixed Hodge structure (even or odd central weight `w₀`), `swappedConj`
is a conjugate-isometry of `ratBilinFormToComplex hℚ hℂ Q`. -/
theorem ratBilinFormToComplex_swappedConj (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N)
    (x y : Vℂ) :
    ratBilinFormToComplex hℚ hℂ Q (mhs.swappedConj x) (mhs.swappedConj y) =
      starRingEnd ℂ (ratBilinFormToComplex hℚ hℂ Q x y) := by
  set Qℂ := ratBilinFormToComplex hℚ hℂ Q
  have hpiece : ∀ p q r s : ℤ, ∀ u ∈ mhs.deligneSplitting p q, ∀ v ∈ mhs.deligneSplitting r s,
      Qℂ (mhs.swappedConj u) (mhs.swappedConj v) = starRingEnd ℂ (Qℂ u v) := by
    intro p q r s u hu v hv
    set u₀ := mhs.swappedConj u
    set v₀ := mhs.swappedConj v
    have hu₀ : u₀ ∈ mhs.deligneSplitting q p := mhs.swappedConj_mem hu
    have hv₀ : v₀ ∈ mhs.deligneSplitting s r := mhs.swappedConj_mem hv
    by_cases hrs : (r, s) = (w₀ - p, w₀ - q)
    · rcases Prod.mk.inj hrs with ⟨rfl, rfl⟩
      set d₁ := latticeConj hℂ u - u₀
      set d₂ := latticeConj hℂ v - v₀
      have hd₁ : d₁ ∈ mhs.deligneSplittingBelow q p := mhs.latticeConj_sub_swappedConj_mem_below hu
      have hd₂ : d₂ ∈ mhs.deligneSplittingBelow (w₀ - q) (w₀ - p) :=
        mhs.latticeConj_sub_swappedConj_mem_below hv
      have hconj := (ratBilinFormToComplex_latticeConj hℚ hℂ Q u v).symm
      rw [show latticeConj hℂ u = u₀ + d₁ by simp [d₁],
        show latticeConj hℂ v = v₀ + d₂ by simp [d₂]] at hconj
      simp only [map_add, LinearMap.add_apply] at hconj
      have h01 : Qℂ u₀ d₂ = 0 := by
        have hle : mhs.deligneSplittingBelow (w₀ - q) (w₀ - p) ≤ LinearMap.ker (Qℂ u₀) :=
          (mhs.deligneSplittingBelow_le_iff (S := LinearMap.ker (Qℂ u₀))).2 fun c hc d _ z hz ↦
            hL.deligneSplitting_orthogonal_of_ne q p c d
              (fun h ↦ absurd (Prod.mk.inj h).1 (by omega)) hu₀ hz
        exact hle hd₂
      have h10 : Qℂ d₁ v₀ = 0 := by
        have hle : mhs.deligneSplittingBelow q p ≤ LinearMap.ker (LinearMap.flip Qℂ v₀) :=
          (mhs.deligneSplittingBelow_le_iff (S := LinearMap.ker (LinearMap.flip Qℂ v₀))).2
            fun a ha b _ z hz ↦
              hL.deligneSplitting_orthogonal_of_ne a b (w₀ - q) (w₀ - p)
                (fun h ↦ absurd (Prod.mk.inj h).1 (by omega)) hz hv₀
        exact hle hd₁
      have h11 : Qℂ d₁ d₂ = 0 :=
        hL.WC_orthogonal_of_lt (k := q + p - 2) (l := (w₀ - q) + (w₀ - p) - 2) (by omega)
          (mhs.deligneSplittingBelow_le_WC q p hd₁)
          (mhs.deligneSplittingBelow_le_WC (w₀ - q) (w₀ - p) hd₂)
      rw [hconj, h01, h10, h11, add_zero, add_zero, add_zero]
    · rw [hL.deligneSplitting_orthogonal_of_ne p q r s hrs hu hv, map_zero]
      exact hL.deligneSplitting_orthogonal_of_ne q p s r
        (fun h ↦ hrs (Prod.ext (by have := (Prod.mk.inj h).2; omega)
          (by have := (Prod.mk.inj h).1; omega))) hu₀ hv₀
  obtain ⟨s₁, hs₁⟩ := mhs.exists_finset_sum_deligneProj x
  obtain ⟨s₂, hs₂⟩ := mhs.exists_finset_sum_deligneProj y
  rw [← hs₁, ← hs₂]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun pq₂ _ ↦ Finset.sum_congr rfl fun pq₁ _ ↦
    hpiece pq₁.1 pq₁.2 pq₂.1 pq₂.2 _ (mhs.deligneProj_mem _ _ _) _ (mhs.deligneProj_mem _ _ _)

/-- `mhs.realSplittingUnipotent` is an isometry of `ratBilinFormToComplex hℚ hℂ Q`. -/
theorem ratBilinFormToComplex_realSplittingUnipotent
    (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) (x y : Vℂ) :
    ratBilinFormToComplex hℚ hℂ Q (mhs.realSplittingUnipotent x) (mhs.realSplittingUnipotent y) =
      ratBilinFormToComplex hℚ hℂ Q x y := by
  rw [MixedHodgeStructure.realSplittingUnipotent_apply,
    MixedHodgeStructure.realSplittingUnipotent_apply, ratBilinFormToComplex_latticeConj,
    hL.ratBilinFormToComplex_swappedConj, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Every power `mhs.realSplittingUnipotent ^ n` is an isometry of
`ratBilinFormToComplex hℚ hℂ Q`. -/
theorem ratBilinFormToComplex_realSplittingUnipotent_pow
    (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) (n : ℕ) (x y : Vℂ) :
    ratBilinFormToComplex hℚ hℂ Q ((mhs.realSplittingUnipotent ^ n) x)
        ((mhs.realSplittingUnipotent ^ n) y) =
      ratBilinFormToComplex hℚ hℂ Q x y := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      hL.ratBilinFormToComplex_realSplittingUnipotent, ih]

private noncomputable def flowDiscrepancyPoly (mhs : MixedHodgeStructure hℚ hℂ)
    (B : LinearMap.BilinForm ℂ Vℂ) (K : ℕ) (x y : Vℂ) : ℂ[X] :=
  (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
    Polynomial.C (B (((i.factorial : ℂ)⁻¹) • (mhs.realSplittingLog ^ i) x)
      (((j.factorial : ℂ)⁻¹) • (mhs.realSplittingLog ^ j) y)) * Polynomial.X ^ (i + j)) -
    Polynomial.C (B x y)

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (t : ℂ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma eval_flowDiscrepancyPoly (mhs : MixedHodgeStructure hℚ hℂ)
    (B : LinearMap.BilinForm ℂ Vℂ) {K : ℕ} (hK : mhs.realSplittingLog ^ K = 0)
    (x y : Vℂ) (t : ℂ) :
    (flowDiscrepancyPoly mhs B K x y).eval t =
      B (mhs.realSplittingFlow t x) (mhs.realSplittingFlow t y) - B x y := by
  rw [flowDiscrepancyPoly, Polynomial.eval_sub, Polynomial.eval_C,
    mhs.realSplittingFlow_eq_sum hK t]
  congr 1
  simp only [poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pow_add, div_eq_mul_inv]
  ring

private lemma flowDiscrepancyPoly_eq_zero (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N)
    {K : ℕ} (hK : mhs.realSplittingLog ^ K = 0) (x y : Vℂ) :
    flowDiscrepancyPoly mhs (ratBilinFormToComplex hℚ hℂ Q) K x y = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
  rintro _ ⟨n, rfl⟩
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, eval_flowDiscrepancyPoly mhs _ hK,
    mhs.realSplittingFlow_natCast, hL.ratBilinFormToComplex_realSplittingUnipotent_pow, sub_self]

/-- For every `t : ℂ`, `mhs.realSplittingFlow t` is an isometry of
`ratBilinFormToComplex hℚ hℂ Q`. -/
theorem ratBilinFormToComplex_realSplittingFlow
    (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) (t : ℂ) (x y : Vℂ) :
    ratBilinFormToComplex hℚ hℂ Q (mhs.realSplittingFlow t x) (mhs.realSplittingFlow t y) =
      ratBilinFormToComplex hℚ hℂ Q x y := by
  obtain ⟨K, hK⟩ := mhs.isNilpotent_realSplittingLog
  have heval := congrArg (Polynomial.eval t) (hL.flowDiscrepancyPoly_eq_zero hK x y)
  rw [Polynomial.eval_zero, eval_flowDiscrepancyPoly mhs _ hK] at heval
  exact sub_eq_zero.1 heval

/-- Deligne's real-splitting automorphism `mhs.realSplittingMod` (`= exp(i • cksDelta)`) is an
isometry of `ratBilinFormToComplex hℚ hℂ Q`. -/
theorem ratBilinFormToComplex_realSplittingMod
    (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) (x y : Vℂ) :
    ratBilinFormToComplex hℚ hℂ Q (mhs.realSplittingMod x) (mhs.realSplittingMod y) =
      ratBilinFormToComplex hℚ hℂ Q x y := by
  rw [mhs.realSplittingMod_apply, mhs.realSplittingMod_apply]
  exact hL.ratBilinFormToComplex_realSplittingFlow (1 / 2 : ℂ) x y

/-- `mhs.realSplittingLog` is an infinitesimal isometry of `ratBilinFormToComplex hℚ hℂ Q`. -/
theorem isInfinitesimalIsometry_realSplittingLog
    (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) :
    (ratBilinFormToComplex hℚ hℂ Q).IsInfinitesimalIsometry mhs.realSplittingLog := by
  set Qℂ := ratBilinFormToComplex hℚ hℂ Q
  rw [LinearMap.BilinForm.isInfinitesimalIsometry_iff]
  intro x y
  obtain ⟨K₀, hK₀⟩ := mhs.isNilpotent_realSplittingLog
  set K := max K₀ 2
  have hK : mhs.realSplittingLog ^ K = 0 := pow_eq_zero_of_le (le_max_left K₀ 2) hK₀
  have hK2 : 2 ≤ K := le_max_right K₀ 2
  have hc1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) (hL.flowDiscrepancyPoly_eq_zero hK x y)
  simp only [flowDiscrepancyPoly, Polynomial.coeff_zero, Polynomial.coeff_sub,
    Polynomial.coeff_C_succ, sub_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hc1
  rw [← Finset.sum_product'] at hc1
  have hmem10 : ((1, 0) : ℕ × ℕ) ∈ Finset.range K ×ˢ Finset.range K :=
    Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  have hmem01 : ((0, 1) : ℕ × ℕ) ∈ Finset.range K ×ˢ Finset.range K :=
    Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  have hpair : ∑ ij ∈ Finset.range K ×ˢ Finset.range K,
      (if 1 = ij.1 + ij.2 then
        Qℂ ((ij.1.factorial : ℂ)⁻¹ • (mhs.realSplittingLog ^ ij.1) x)
          ((ij.2.factorial : ℂ)⁻¹ • (mhs.realSplittingLog ^ ij.2) y) else 0) =
      Qℂ (mhs.realSplittingLog x) y + Qℂ x (mhs.realSplittingLog y) := by
    rw [← Finset.sum_subset (s₁ := {(1, 0), (0, 1)})
      (fun ij hij ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hij
        rcases hij with rfl | rfl <;> assumption)]
    · rw [Finset.sum_pair (by decide)]
      simp [Module.End.one_eq_id]
    · intro ij _ hij
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hij
      split_ifs with h1
      · exfalso
        rcases ij with ⟨a, b⟩
        dsimp only at h1
        have : (a, b) = (1, 0) ∨ (a, b) = (0, 1) := by
          rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
            first | omega | simp
        rcases this with h | h
        · exact hij.1 h
        · exact hij.2 h
      · rfl
  rwa [hpair] at hc1

/-- `mhs.cksDelta` is an infinitesimal isometry of `ratBilinFormToComplex hℚ hℂ Q`. -/
theorem isInfinitesimalIsometry_cksDelta (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) :
    (ratBilinFormToComplex hℚ hℂ Q).IsInfinitesimalIsometry mhs.cksDelta := by
  rw [MixedHodgeStructure.cksDelta_def]
  exact hL.isInfinitesimalIsometry_realSplittingLog.smul _

/-- On `hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N`, the complexified monodromy operator `N_ℂ`
commutes with `swappedConj`, `realSplittingUnipotent`, `realSplittingLog`, `cksDelta`, and
`realSplittingMod`. -/
theorem monodromy_commutes_cksOperators (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) :
    let Nℂ := rationalMapToComplex hℚ hℂ hℚ hℂ N
    (∀ x, Nℂ (mhs.swappedConj x) = mhs.swappedConj (Nℂ x)) ∧
      Commute Nℂ mhs.realSplittingUnipotent ∧
      Commute Nℂ mhs.realSplittingLog ∧
      Commute Nℂ mhs.cksDelta ∧
      (∀ x, Nℂ (mhs.realSplittingMod x) = mhs.realSplittingMod (Nℂ x)) := by
  have hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2) :=
    hL.WQ_eq ▸ N.map_monodromyWeightFiltration_le w₀
  exact ⟨mhs.twistedEnd_commutes_swappedConj N hW hL.map_F_le,
    mhs.twistedEnd_commutes_realSplittingUnipotent N hW hL.map_F_le,
    mhs.twistedEnd_commutes_realSplittingLog N hW hL.map_F_le,
    mhs.twistedEnd_commutes_cksDelta N hW hL.map_F_le,
    mhs.twistedEnd_commutes_realSplittingMod N hW hL.map_F_le⟩

private lemma isRatPolarization_congr_substructure
    {U : Type*} [AddCommGroup U] [Module ℚ U] {n : ℤ}
    {hs₁ hs₂ : HodgeStructure (isBaseChange_ratTensorMap ℂ U) n} (hhs : hs₁ = hs₂)
    (P₁ : RationalHodgeSubstructure (isBaseChange_ratId U) hs₁)
    (P₂ : RationalHodgeSubstructure (isBaseChange_ratId U) hs₂)
    (hWQ : P₁.WQ = P₂.WQ) (S : LinearMap.BilinForm ℚ U) :
    IsRatPolarization
      (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId U) P₁.WQ)
      (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId U)
        (isBaseChange_ratTensorMap ℂ U) P₁.WQ)
      P₁.hodgeStructure (S.restrict P₁.WQ) ↔
    IsRatPolarization
      (isBaseChange_integralSubmoduleToRational (isBaseChange_ratId U) P₂.WQ)
      (isBaseChange_integralSubmoduleToComplex (isBaseChange_ratId U)
        (isBaseChange_ratTensorMap ℂ U) P₂.WQ)
      P₂.hodgeStructure (S.restrict P₂.WQ) := by
  subst hhs
  have hP : P₁ = P₂ := RationalHodgeSubstructure.ext hWQ
  subst hP
  rfl

/-- **Preservation of polarized limiting mixed Hodge structures under CKS real splitting**: if
`(mhs, Q, N)` is a polarized limiting mixed Hodge structure of central weight `w₀ : ℤ`, then so is
`(mhs.cksRealSplitting, Q, N)`. -/
theorem cksRealSplitting (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N) :
    IsPolarizedLimitingMHS hℚ hℂ w₀ mhs.cksRealSplitting Q N where
  isNilpotent_N := hL.isNilpotent_N
  WQ_eq := hL.WQ_eq
  map_F_le p := by
    have hW : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2) :=
      hL.WQ_eq ▸ N.map_monodromyWeightFiltration_le w₀
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [LinearEquiv.coe_coe, mhs.twistedEnd_commutes_realSplittingMod N hW hL.map_F_le x]
    exact ⟨_, hL.map_F_le p ⟨x, hx, rfl⟩, rfl⟩
  symm_weight := hL.symm_weight
  nondegenerate := hL.nondegenerate
  infinitesimal_isometry := hL.infinitesimal_isometry
  orthogonal_F := by
    rintro p _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hL.ratBilinFormToComplex_realSplittingMod x y).trans (hL.orthogonal_F p x hx y hy)
  primitive_ratPolarization r := by
    dsimp only
    have hprim := hL.primitive_ratPolarization r
    dsimp only at hprim
    have hW_N : ∀ k, (mhs.WQ k).map N ≤ mhs.WQ (k - 2) :=
      hL.WQ_eq ▸ N.map_monodromyWeightFiltration_le w₀
    have hF_cks : ∀ p, (mhs.cksRealSplitting.F p).map (rationalMapToComplex hℚ hℂ hℚ hℂ N) ≤
        mhs.cksRealSplitting.F (p - 1) := by
      intro p
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [LinearEquiv.coe_coe, mhs.twistedEnd_commutes_realSplittingMod N hW_N hL.map_F_le x]
      exact ⟨_, hL.map_F_le p ⟨x, hx, rfl⟩, rfl⟩
    have hWQ1 : (mhs.cksRealSplitting.primitiveRationalSubstructure N hW_N hF_cks w₀ r).WQ =
        N.primitiveGradedPos mhs.cksRealSplitting.WQ hW_N w₀ r :=
      mhs.cksRealSplitting.primitiveRationalSubstructure_WQ N hW_N hF_cks w₀ r
    have hWQ2 : (mhs.primitiveRationalSubstructure N hW_N hL.map_F_le w₀ r).WQ =
        N.primitiveGradedPos mhs.WQ hW_N w₀ r :=
      mhs.primitiveRationalSubstructure_WQ N hW_N hL.map_F_le w₀ r
    exact (isRatPolarization_congr_substructure
      (mhs.cksRealSplitting_gradedHodgeStructure (w₀ + r))
      (mhs.cksRealSplitting.primitiveRationalSubstructure N hW_N hF_cks w₀ r)
      (mhs.primitiveRationalSubstructure N hW_N hL.map_F_le w₀ r)
      (hWQ1.trans hWQ2.symm) _).2 hprim

/-- On any polarized limiting mixed Hodge structure of weight `w₀`, `mhs.realSplitting p q` and
`mhs.realSplitting r s` are `Q_ℂ`-orthogonal whenever `(r, s) ≠ (w₀ - p, w₀ - q)`. -/
theorem realSplitting_orthogonal_of_ne (hL : IsPolarizedLimitingMHS hℚ hℂ w₀ mhs Q N)
    (p q r s : ℤ) (hne : (r, s) ≠ (w₀ - p, w₀ - q))
    {x y : Vℂ} (hx : x ∈ mhs.realSplitting p q) (hy : y ∈ mhs.realSplitting r s) :
    ratBilinFormToComplex hℚ hℂ Q x y = 0 := by
  rw [← mhs.cksRealSplitting_deligneSplitting] at hx hy
  exact hL.cksRealSplitting.deligneSplitting_orthogonal_of_ne p q r s hne hx hy

end IsPolarizedLimitingMHS

/-- Bundled CKS real-split `PolarizedLimitingMHS` attached to
`L : PolarizedLimitingMHS hℚ hℂ w₀`. -/
noncomputable def PolarizedLimitingMHS.cksRealSplitting {w₀ : ℤ}
    (L : PolarizedLimitingMHS hℚ hℂ w₀) : PolarizedLimitingMHS hℚ hℂ w₀ where
  mhs := L.mhs.cksRealSplitting
  Q := L.Q
  N := L.N
  isPolarizedLimitingMHS := L.isPolarizedLimitingMHS.cksRealSplitting

end CksRealSplittingIsometry

end TauCeti.Hodge
