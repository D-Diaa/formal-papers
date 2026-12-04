module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Subsingleton
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete-Series Branching Multiplicity and Archimedean Bessel Multiplicity One

Explicit discrete-series branching multiplicity formula and archimedean Bessel multiplicity-one
theorem of Kobayashi (*Invent. Math.* 131 (1998), Corollary 4.2), Gross--Wallach (*J. Reine
Angew. Math.* 481 (1996), Section 9), and Gan--Gross--Prasad (*Asterisque* 346 (2012), Sections
3 and 15) for $G = U(p, q + 1)$ restricted to $H = U(p, q)$: sign chambers and doubled root
shifts (`chamberSign`, `splitChamber`, `twoRhoCompact`, `twoRhoNoncompactU`,
`twoRhoNoncompactV`), Blattner minimal $K$-types and Harish-Chandra parameters (`BlattnerWeight`,
`HCParam`, `toHCParam`, `IsRegularHC`), signed interlacing (`SignedHCInterlaces`, `UpwardPieri`,
`DownwardPieri`) and equivalence with `TauCeti.Interlaces`, Weyl--Blattner alternating
multiplicity (`blattnerAltMult`, `discreteBranchMult`), spectral polynomial separation and Bessel
functionals (`hcSpectralPoly`, `casimirQuad`, `besselHomSubmodule`), and corank-two branching
(`corankTwoBranchMult`) with multi-dimensional ground and sharpness realizations.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace RepresentationTheory.RealReductive.DiscreteBranchMult

private theorem card_filter_lt_fin {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n ↦ j < i)).card = i.1 := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  suffices Finset.image Fin.val (Finset.univ.filter (fun j : Fin n ↦ j < i)) = Finset.range i.1 by
    rw [this, Finset.card_range]
  ext m
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
  exact ⟨fun ⟨j, hj, hm⟩ ↦ hm ▸ hj, fun hm ↦ ⟨⟨m, lt_trans hm i.2⟩, hm, rfl⟩⟩

private theorem card_filter_le_fin {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n ↦ j ≤ i)).card = i.1 + 1 := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  suffices Finset.image Fin.val (Finset.univ.filter (fun j : Fin n ↦ j ≤ i)) =
      Finset.range (i.1 + 1) by rw [this, Finset.card_range]
  ext m
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
    Nat.lt_succ_iff]
  exact ⟨fun ⟨j, hj, hm⟩ ↦ hm ▸ hj, fun hm ↦ ⟨⟨m, lt_of_le_of_lt hm i.2⟩, hm, rfl⟩⟩

/-! ### 1. Discretely Decomposable Sign Chambers and Doubled Root Shifts -/

/-- Noncompact root sign $s_i(\varepsilon) \in \{+1, -1\}$ at coordinate $i$. -/
def chamberSign {p : ℕ} (ε : Fin p → Bool) (i : Fin p) : ℤ := if ε i then 1 else -1

/-- Positive noncompact root sign at a `true` chamber coordinate. -/
@[scoped simp] theorem chamberSign_true {p : ℕ} (ε : Fin p → Bool) (i : Fin p) (h : ε i = true) :
    chamberSign ε i = 1 := by simp [chamberSign, h]

/-- Negative noncompact root sign at a `false` chamber coordinate. -/
@[scoped simp] theorem chamberSign_false {p : ℕ} (ε : Fin p → Bool) (i : Fin p)
    (h : ε i = false) : chamberSign ε i = -1 := by simp [chamberSign, h]

/-- Every chamber sign squares to $1$ in $\mathbb{Z}$. -/
@[scoped simp] theorem chamberSign_sq {p : ℕ} (ε : Fin p → Bool) (i : Fin p) :
    chamberSign ε i * chamberSign ε i = 1 :=
  Bool.casesOn (motive := fun b ↦ (if b then (1 : ℤ) else -1) * (if b then 1 else -1) = 1)
    (ε i) rfl rfl

/-- Every chamber sign has absolute value $1$. -/
@[scoped simp] theorem abs_chamberSign {p : ℕ} (ε : Fin p → Bool) (i : Fin p) :
    |chamberSign ε i| = 1 :=
  Bool.casesOn (motive := fun b ↦ |(if b then (1 : ℤ) else -1)| = 1) (ε i) rfl rfl

/-- Two chamber coordinates agree if and only if their integer signs agree. -/
theorem chamberSign_eq_iff {p : ℕ} (ε₁ ε₂ : Fin p → Bool) (i₁ i₂ : Fin p) :
    chamberSign ε₁ i₁ = chamberSign ε₂ i₂ ↔ ε₁ i₁ = ε₂ i₂ :=
  Bool.casesOn (motive := fun b₁ ↦ (if b₁ then (1 : ℤ) else -1) = chamberSign ε₂ i₂ ↔ b₁ = ε₂ i₂)
    (ε₁ i₁)
    (Bool.casesOn (motive := fun b₂ ↦ (-1 : ℤ) = (if b₂ then 1 else -1) ↔ false = b₂)
      (ε₂ i₂) (by decide) (by decide))
    (Bool.casesOn (motive := fun b₂ ↦ (1 : ℤ) = (if b₂ then 1 else -1) ↔ true = b₂)
      (ε₂ i₂) (by decide) (by decide))

/-- The holomorphic discrete-series sign chamber ($s_i = +1$ for all $i$). -/
def holoChamber (p : ℕ) : Fin p → Bool := fun _ ↦ true

/-- The antiholomorphic discrete-series sign chamber ($s_i = -1$ for all $i$). -/
def antiHoloChamber (p : ℕ) : Fin p → Bool := fun _ ↦ false

/-- The $k$-th compact-dominant split sign chamber on $\mathrm{Fin}\,p$. -/
def splitChamber (p k : ℕ) : Fin p → Bool := fun i ↦ decide (i.1 < k)

/-- Evaluating `chamberSign` on `holoChamber` yields $+1$ everywhere. -/
@[scoped simp] theorem chamberSign_holo (p : ℕ) (i : Fin p) :
    chamberSign (holoChamber p) i = 1 := rfl

/-- Evaluating `chamberSign` on `antiHoloChamber` yields $-1$ everywhere. -/
@[scoped simp] theorem chamberSign_antiHolo (p : ℕ) (i : Fin p) :
    chamberSign (antiHoloChamber p) i = -1 := rfl

/-- Boundary values `k = 0` and `k = p` of `splitChamber` recover the extreme chambers. -/
@[scoped simp] theorem splitChamber_endpoints (p : ℕ) :
    splitChamber p 0 = antiHoloChamber p ∧ splitChamber p p = holoChamber p :=
  ⟨funext fun i ↦ by simp [splitChamber, antiHoloChamber],
   funext fun i ↦ by simp [splitChamber, holoChamber, i.2]⟩

/-- Cardinality $2^p$ of sign profiles and injectivity of `splitChamber` on $\{0, \dots, p\}$. -/
theorem card_signChambers_and_split_injOn (p : ℕ) :
    Fintype.card (Fin p → Bool) = 2 ^ p ∧
      ∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ p → k₂ ≤ p → splitChamber p k₁ = splitChamber p k₂ → k₁ = k₂ := by
  refine ⟨by simp, fun {k₁ k₂} hk₁ hk₂ h ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have heval := congr_fun h ⟨k₁, lt_of_lt_of_le hlt hk₂⟩
    simp [splitChamber, hlt] at heval
  · have heval := congr_fun h ⟨k₂, lt_of_lt_of_le hlt hk₁⟩
    simp [splitChamber, hlt] at heval

/-- Total noncompact sign sum $S(\varepsilon)$ across $\mathrm{Fin}\,p$. -/
def chamberSignSum {p : ℕ} (ε : Fin p → Bool) : ℤ := ∑ i : Fin p, chamberSign ε i

/-- Sign-sum values on the holomorphic and antiholomorphic chambers. -/
@[scoped simp] theorem chamberSignSum_extremes (p : ℕ) :
    chamberSignSum (holoChamber p) = (p : ℤ) ∧ chamberSignSum (antiHoloChamber p) = -(p : ℤ) :=
  ⟨by simp [chamberSignSum], by simp [chamberSignSum]⟩

/-- Parity congruence $S(\varepsilon) + p \equiv 0 \pmod{2}$ for every sign chamber. -/
theorem chamberSignSum_add_nat_even {p : ℕ} (ε : Fin p → Bool) :
    (chamberSignSum ε + (p : ℤ)) % 2 = 0 := by
  have hterm : ∀ i : Fin p, (chamberSign ε i + 1) % 2 = 0 := fun i ↦
    Bool.casesOn (motive := fun b ↦ ((if b then (1 : ℤ) else -1) + 1) % 2 = 0) (ε i) rfl rfl
  have hrew : chamberSignSum ε + (p : ℤ) = ∑ i : Fin p, (chamberSign ε i + 1) := by
    simp [chamberSignSum, Finset.sum_add_distrib]
  rw [hrew]
  exact Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun i _ ↦ Int.dvd_of_emod_eq_zero (hterm i))

/-- Doubled half-sum $2\rho_c$ of positive compact roots of $U(n)$. -/
def twoRhoCompact (n : ℕ) (i : Fin n) : ℤ := (n : ℤ) - 1 - 2 * (i.1 : ℤ)

/-- Strict decrease of the doubled compact root half-sum $2\rho_c$. -/
theorem strictAnti_twoRhoCompact (n : ℕ) : StrictAnti (twoRhoCompact n) := fun _ _ hij ↦ by
  simp only [twoRhoCompact]
  linarith [Int.ofNat_lt.mpr hij]

/-- Reversal symmetry and tracelessness of the doubled compact root half-sum $2\rho_c$. -/
theorem sum_twoRhoCompact (n : ℕ) : ∑ i : Fin n, twoRhoCompact n i = 0 := by
  have hrev := Equiv.sum_comp Fin.revPerm (twoRhoCompact n)
  have hneg : ∑ i : Fin n, twoRhoCompact n (Fin.revPerm i) = -∑ i : Fin n, twoRhoCompact n i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.revPerm_apply, twoRhoCompact, Fin.val_rev]
    have hi : i.1 + 1 ≤ n := i.2
    omega
  linarith

/-- Positive-sector $U(p)$-coordinates of $2\rho_n(\varepsilon)$ for $U(p, r)$. -/
def twoRhoNoncompactU {p : ℕ} (r : ℕ) (ε : Fin p → Bool) (i : Fin p) : ℤ :=
  (r : ℤ) * chamberSign ε i

/-- Negative-sector $U(r)$-coordinates of $2\rho_n(\varepsilon)$ for $U(p, r)$. -/
def twoRhoNoncompactV {p : ℕ} (r : ℕ) (ε : Fin p → Bool) (_ : Fin r) : ℤ := -chamberSignSum ε

/-- Total trace of $2\rho_n(\varepsilon)$ across $\mathbb{Z}^p \oplus \mathbb{Z}^r$ vanishes. -/
theorem sum_twoRhoNoncompact_eq_zero {p : ℕ} (r : ℕ) (ε : Fin p → Bool) :
    (∑ i : Fin p, twoRhoNoncompactU r ε i) + (∑ j : Fin r, twoRhoNoncompactV r ε j) = 0 := by
  simp only [twoRhoNoncompactU, twoRhoNoncompactV, ← Finset.mul_sum, chamberSignSum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### 2. Blattner Minimal $K$-Types, Harish-Chandra Parameters, and Chamber Reduction -/

/-- Blattner minimal $K$-type weight record on $U(p) \times U(r)$ for $U(p, r)$. -/
structure BlattnerWeight (p r : ℕ) where
  /-- Highest-weight coordinates on the $U(p)$ compact factor. -/
  uWeight : Fin p → ℤ
  /-- Highest-weight coordinates on the $U(r)$ compact factor. -/
  vWeight : Fin r → ℤ
  /-- Discretely decomposable noncompact sign profile on $\mathrm{Fin}\,p$. -/
  chamber : Fin p → Bool

/-- Doubled Harish-Chandra parameter $2\Lambda$ for discrete series of $U(p, r)$. -/
structure HCParam (p r : ℕ) where
  /-- Doubled Harish-Chandra coordinates on the $U(p)$ compact Cartan factor. -/
  uCoord : Fin p → ℤ
  /-- Doubled Harish-Chandra coordinates on the $U(r)$ compact Cartan factor. -/
  vCoord : Fin r → ℤ
  /-- Discretely decomposable noncompact sign profile on $\mathrm{Fin}\,p$. -/
  chamber : Fin p → Bool

/-- Extensionality for `BlattnerWeight`. -/
theorem blattnerWeight_ext {p r : ℕ} {B₁ B₂ : BlattnerWeight p r}
    (hu : B₁.uWeight = B₂.uWeight) (hv : B₁.vWeight = B₂.vWeight) (hc : B₁.chamber = B₂.chamber) :
    B₁ = B₂ := by
  cases B₁
  cases B₂
  simp_all

/-- Extensionality for `HCParam`. -/
theorem hcParam_ext {p r : ℕ} {P₁ P₂ : HCParam p r}
    (hu : P₁.uCoord = P₂.uCoord) (hv : P₁.vCoord = P₂.vCoord) (hc : P₁.chamber = P₂.chamber) :
    P₁ = P₂ := by
  cases P₁
  cases P₂
  simp_all

/-- Decidable equality on `HCParam p r`. -/
instance instDecidableEqHCParam (p r : ℕ) : DecidableEq (HCParam p r) := fun P₁ P₂ ↦
  decidable_of_iff (P₁.uCoord = P₂.uCoord ∧ P₁.vCoord = P₂.vCoord ∧ P₁.chamber = P₂.chamber)
    ⟨fun ⟨hu, hv, hc⟩ ↦ hcParam_ext hu hv hc,
     fun h ↦ ⟨congrArg HCParam.uCoord h, congrArg HCParam.vCoord h, congrArg HCParam.chamber h⟩⟩

/-- Hecht--Schmid / Blattner shift $2\Lambda = 2\mu_{\mathrm{Bl}} + 2\rho_c - 2\rho_n$. -/
def toHCParam {p r : ℕ} (B : BlattnerWeight p r) : HCParam p r where
  uCoord i := 2 * B.uWeight i + twoRhoCompact p i - twoRhoNoncompactU r B.chamber i
  vCoord j := 2 * B.vWeight j + twoRhoCompact r j - twoRhoNoncompactV r B.chamber j
  chamber := B.chamber

/-- Linear inversion recovering twice the minimal $K$-type weights from `toHCParam`. -/
theorem two_mul_weight_eq {p r : ℕ} (B : BlattnerWeight p r) (i : Fin p) (j : Fin r) :
    2 * B.uWeight i =
      (toHCParam B).uCoord i - twoRhoCompact p i + twoRhoNoncompactU r B.chamber i ∧
    2 * B.vWeight j =
      (toHCParam B).vCoord j - twoRhoCompact r j + twoRhoNoncompactV r B.chamber j := by
  simp only [toHCParam]
  exact ⟨by ring, by ring⟩

/-- Injectivity of the Blattner-to-Harish-Chandra map `toHCParam` on $U(p, r)$. -/
theorem toHCParam_injective (p r : ℕ) : Function.Injective (@toHCParam p r) := by
  intro B₁ B₂ h
  have hc : B₁.chamber = B₂.chamber := congrArg HCParam.chamber h
  refine blattnerWeight_ext (funext fun i ↦ ?_) (funext fun j ↦ ?_) hc
  · have hu := congr_fun (congrArg HCParam.uCoord h) i
    simp only [toHCParam, hc] at hu
    linarith
  · have hv := congr_fun (congrArg HCParam.vCoord h) j
    simp only [toHCParam, hc] at hv
    linarith

/-- Opposite parity of $U(p, q + 1)$- and $U(p, q)$-sector Harish-Chandra coordinates. -/
theorem toHCParam_opposite_parity {p q : ℕ} (BG : BlattnerWeight p (q + 1))
    (BH : BlattnerWeight p q) (i i' : Fin p) (j : Fin (q + 1)) (k : Fin q) :
    ((toHCParam BG).uCoord i - (toHCParam BH).uCoord i' + 1) % 2 = 0 ∧
      ((toHCParam BG).vCoord j - (toHCParam BH).vCoord k + 1) % 2 = 0 := by
  have hs₁ : (2 : ℤ) ∣ chamberSign BG.chamber i + 1 := Int.dvd_of_emod_eq_zero
    (Bool.casesOn (motive := fun b ↦ ((if b then (1 : ℤ) else -1) + 1) % 2 = 0)
      (BG.chamber i) rfl rfl)
  have hs₂ : (2 : ℤ) ∣ chamberSign BH.chamber i' + 1 := Int.dvd_of_emod_eq_zero
    (Bool.casesOn (motive := fun b ↦ ((if b then (1 : ℤ) else -1) + 1) % 2 = 0)
      (BH.chamber i') rfl rfl)
  refine ⟨Int.emod_eq_zero_of_dvd ?_, ?_⟩
  · have hrew : (toHCParam BG).uCoord i - (toHCParam BH).uCoord i' + 1 =
        2 * (BG.uWeight i - BH.uWeight i' - (i.1 : ℤ) + (i'.1 : ℤ) + 1) -
          (q : ℤ) * ((chamberSign BG.chamber i + 1) - (chamberSign BH.chamber i' + 1)) -
          (chamberSign BG.chamber i + 1) := by
      simp only [toHCParam, twoRhoCompact, twoRhoNoncompactU, Nat.cast_add, Nat.cast_one]
      ring
    rw [hrew]
    exact dvd_sub (dvd_sub (dvd_mul_right 2 _) (dvd_mul_of_dvd_right (dvd_sub hs₁ hs₂) _)) hs₁
  · simp only [toHCParam, twoRhoCompact, twoRhoNoncompactV, Nat.cast_add, Nat.cast_one]
    have hS₁ := chamberSignSum_add_nat_even BG.chamber
    have hS₂ := chamberSignSum_add_nat_even BH.chamber
    omega

/-- Compact $K$-dominance of a minimal $K$-type record on $U(p) \times U(r)$. -/
def IsDominantBlattner {p r : ℕ} (B : BlattnerWeight p r) : Prop :=
  Antitone B.uWeight ∧ Antitone B.vWeight

/-- Harish-Chandra regularity of $P$ in its discretely decomposable chamber on $U(p, r)$. -/
def IsRegularHC {p r : ℕ} (P : HCParam p r) : Prop :=
  StrictAnti P.uCoord ∧ StrictAnti P.vCoord ∧
    ∀ (i : Fin p) (j : Fin r), 0 < chamberSign P.chamber i * (P.uCoord i - P.vCoord j)

/-- Decidability of `IsRegularHC P`. -/
instance instDecidableIsRegularHC {p r : ℕ} (P : HCParam p r) : Decidable (IsRegularHC P) := by
  unfold IsRegularHC StrictAnti
  infer_instance

/-- Regularity on $U(p, q + 1)$ reduces sign profiles to the $p + 1$ split chambers. -/
theorem exists_splitChamber_of_isRegularHC {p q : ℕ} {P : HCParam p (q + 1)}
    (hP : IsRegularHC P) : ∃ k ≤ p, P.chamber = splitChamber p k := by
  rcases hP with ⟨hu, _, hnc⟩
  have hmono : ∀ i₁ i₂ : Fin p, i₁ ≤ i₂ → P.chamber i₂ = true → P.chamber i₁ = true :=
    fun i₁ i₂ hle hc₂ ↦ (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ hc₂) fun hlt ↦ by
      by_contra hc₁
      have hpos₂ := hnc i₂ 0
      have hpos₁ := hnc i₁ 0
      rw [chamberSign_true P.chamber i₂ hc₂, one_mul] at hpos₂
      rw [chamberSign_false P.chamber i₁ (Bool.eq_false_iff.mpr hc₁), neg_one_mul] at hpos₁
      linarith [hu hlt]
  let S := Finset.univ.filter (fun i : Fin p ↦ P.chamber i = true)
  refine ⟨S.card, le_trans (Finset.card_le_univ S) (by simp), funext fun i ↦ ?_⟩
  simp only [splitChamber]
  by_cases hi : P.chamber i = true
  · rw [hi, eq_comm, decide_eq_true_eq]
    have hle := Finset.card_le_card (s := Finset.univ.filter (fun j : Fin p ↦ j ≤ i)) (t := S)
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        hmono j i (Finset.mem_filter.mp hj).2 hi⟩
    rw [card_filter_le_fin] at hle
    omega
  · rw [Bool.eq_false_iff.mpr hi, eq_comm, decide_eq_false_iff_not, not_lt]
    have hle := Finset.card_le_card (s := S) (t := Finset.univ.filter (fun j : Fin p ↦ j < i))
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge fun hge ↦
        hi (hmono i j hge (Finset.mem_filter.mp hj).2)⟩
    rw [card_filter_lt_fin] at hle
    omega

/-- Regularity criterion for `toHCParam` in `holoChamber` from dominance and chamber gap. -/
theorem isRegularHC_toHCParam_holo {p r : ℕ} {B : BlattnerWeight p r}
    (hdom : IsDominantBlattner B) (hch : B.chamber = holoChamber p)
    (hgap : ∀ (i : Fin p) (j : Fin r), 0 < (toHCParam B).uCoord i - (toHCParam B).vCoord j) :
    IsRegularHC (toHCParam B) := by
  refine ⟨fun _ _ hlt ↦ ?_, fun _ _ hlt ↦ ?_, fun i j ↦ ?_⟩
  · simp only [toHCParam, hch, twoRhoNoncompactU, chamberSign_holo]
    linarith [hdom.1 (le_of_lt hlt), strictAnti_twoRhoCompact p hlt]
  · simp only [toHCParam, twoRhoNoncompactV]
    linarith [hdom.2 (le_of_lt hlt), strictAnti_twoRhoCompact r hlt]
  · have hc : (toHCParam B).chamber = holoChamber p := hch
    rw [hc, chamberSign_holo, one_mul]
    exact hgap i j

private theorem antitone_of_shifted_strictAnti {n : ℕ} (w s : Fin n → ℤ)
    (hs : ∀ i₁ i₂ : Fin n, s i₁ = s i₂)
    (hstrict : StrictAnti (fun i : Fin n ↦ 2 * w i + twoRhoCompact n i - s i)) :
    Antitone w := fun a b hab ↦ by
  have hind : ∀ k, a.1 ≤ k → (hkn : k < n) → w ⟨k, hkn⟩ ≤ w a := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ ↦ le_rfl
    | succ m _ ih =>
      intro hmn
      have hlt := hstrict (show (⟨m, Nat.lt_of_succ_lt hmn⟩ : Fin n) < ⟨m + 1, hmn⟩ from
        Nat.lt_succ_self m)
      simp only [twoRhoCompact, Nat.cast_add, Nat.cast_one,
        hs ⟨m, Nat.lt_of_succ_lt hmn⟩ ⟨m + 1, hmn⟩] at hlt
      exact le_trans (by linarith) (ih (Nat.lt_of_succ_lt hmn))
  exact hind b.1 hab b.2

/-- Regularity of `toHCParam B` in a constant sign chamber implies `IsDominantBlattner B`. -/
theorem isDominantBlattner_of_const {p r : ℕ} {B : BlattnerWeight p r}
    (hconst : ∀ i₁ i₂ : Fin p, B.chamber i₁ = B.chamber i₂)
    (hreg : IsRegularHC (toHCParam B)) : IsDominantBlattner B :=
  ⟨antitone_of_shifted_strictAnti B.uWeight (twoRhoNoncompactU r B.chamber)
    (fun i₁ i₂ ↦ by simp [twoRhoNoncompactU, chamberSign, hconst i₁ i₂]) hreg.1,
   antitone_of_shifted_strictAnti B.vWeight (twoRhoNoncompactV r B.chamber)
    (fun _ _ ↦ rfl) hreg.2.1⟩

/-! ### 3. Signed Harish-Chandra Interlacing and Blattner--Pieri--GT Equivalence -/

/-- Signed Harish-Chandra interlacing on the $U(p)$-sector in chamber $\varepsilon$. -/
def SignedUInterlaces {p : ℕ} (ε : Fin p → Bool) (A A' : Fin p → ℤ) : Prop :=
  (∀ i : Fin p, 0 < chamberSign ε i * (A' i - A i)) ∧
    ∀ i j : Fin p, i < j → ε i = ε j →
      (ε i = true → A' j ≤ A i) ∧ (ε i = false → A j ≤ A' i)

/-- Compact Harish-Chandra interlacing between $\mathrm{Fin}\,(q + 1)$ and $\mathrm{Fin}\,q$. -/
def CompactVWInterlaces {q : ℕ} (B : Fin (q + 1) → ℤ) (C : Fin q → ℤ) : Prop :=
  ∀ k : Fin q, C k < B k.castSucc ∧ B k.succ ≤ C k

/-- Full signed Harish-Chandra interlacing between $U(p, q + 1)$ and $U(p, q)$. -/
def SignedHCInterlaces {p q : ℕ} (P : HCParam p (q + 1)) (Q : HCParam p q) : Prop :=
  P.chamber = Q.chamber ∧
    SignedUInterlaces P.chamber P.uCoord Q.uCoord ∧ CompactVWInterlaces P.vCoord Q.vCoord

/-- Decidability of `SignedUInterlaces`. -/
instance instDecidableSignedUInterlaces {p : ℕ} (ε : Fin p → Bool) (A A' : Fin p → ℤ) :
    Decidable (SignedUInterlaces ε A A') := by
  unfold SignedUInterlaces
  infer_instance

/-- Decidability of `CompactVWInterlaces`. -/
instance instDecidableCompactVWInterlaces {q : ℕ} (B : Fin (q + 1) → ℤ) (C : Fin q → ℤ) :
    Decidable (CompactVWInterlaces B C) := by
  unfold CompactVWInterlaces
  infer_instance

/-- Decidability of `SignedHCInterlaces`. -/
instance instDecidableSignedHCInterlaces {p q : ℕ} (P : HCParam p (q + 1)) (Q : HCParam p q) :
    Decidable (SignedHCInterlaces P Q) := by
  unfold SignedHCInterlaces
  infer_instance

/-- Upward Pieri interlacing governing $V_\alpha \otimes \mathrm{Sym}^\bullet(\mathbb{C}^p)$. -/
def UpwardPieri {p : ℕ} (α α' : Fin p → ℤ) : Prop :=
  (∀ i : Fin p, α i ≤ α' i) ∧ ∀ i j : Fin p, i < j → α' j ≤ α i

/-- Downward Pieri interlacing governing dual symmetric powers on $U(p)$. -/
def DownwardPieri {p : ℕ} (α α' : Fin p → ℤ) : Prop :=
  (∀ i : Fin p, α' i ≤ α i) ∧ ∀ i j : Fin p, i < j → α j ≤ α' i

/-- Equivalence of `CompactVWInterlaces` on Blattner shifts with `TauCeti.Interlaces`. -/
theorem compactVWInterlaces_toHCParam_iff {p q : ℕ} (BG : BlattnerWeight p (q + 1))
    (BH : BlattnerWeight p q) (hch : BG.chamber = BH.chamber) :
    CompactVWInterlaces (toHCParam BG).vCoord (toHCParam BH).vCoord ↔
      TauCeti.Interlaces BG.vWeight BH.vWeight := by
  rw [CompactVWInterlaces, TauCeti.interlaces_iff]
  refine forall_congr' fun k ↦ ?_
  simp only [toHCParam, twoRhoCompact, twoRhoNoncompactV, hch, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_add, Nat.cast_one]
  omega

/-- Equivalence of `SignedUInterlaces` in `holoChamber` with `UpwardPieri`. -/
theorem signedUInterlaces_holo_iff {p q : ℕ} (BG : BlattnerWeight p (q + 1))
    (BH : BlattnerWeight p q) (hG : BG.chamber = holoChamber p) (hH : BH.chamber = holoChamber p)
    (hdomH : Antitone BH.uWeight) :
    SignedUInterlaces (holoChamber p) (toHCParam BG).uCoord (toHCParam BH).uCoord ↔
      UpwardPieri BG.uWeight BH.uWeight := by
  refine ⟨fun ⟨hdiag, hoff⟩ ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩,
    fun ⟨hdiag, hoff⟩ ↦ ⟨fun i ↦ ?_, fun i j hij _ ↦
      ⟨fun _ ↦ ?_, fun hf ↦ False.elim (by simp [holoChamber] at hf)⟩⟩⟩
  · have hi := hdiag i
    simp only [toHCParam, hG, hH, twoRhoNoncompactU, chamberSign_holo, Nat.cast_add,
      Nat.cast_one] at hi
    linarith
  · let s : Fin p := ⟨i.1 + 1, lt_of_le_of_lt hij j.2⟩
    have hstep := (hoff i s (Nat.lt_succ_self i.1) rfl).1 rfl
    simp only [s, toHCParam, hG, hH, twoRhoCompact, twoRhoNoncompactU, chamberSign_holo,
      Nat.cast_add, Nat.cast_one] at hstep
    linarith [hdomH (show s ≤ j from Nat.succ_le_of_lt hij)]
  · simp only [toHCParam, hG, hH, twoRhoNoncompactU, chamberSign_holo, Nat.cast_add, Nat.cast_one]
    linarith [hdiag i]
  · simp only [toHCParam, hG, hH, twoRhoCompact, twoRhoNoncompactU, chamberSign_holo,
      Nat.cast_add, Nat.cast_one]
    linarith [hoff i j hij, Int.ofNat_lt.mpr hij]

/-- Equivalence of `SignedUInterlaces` in `antiHoloChamber` with `DownwardPieri`. -/
theorem signedUInterlaces_antiHolo_iff {p q : ℕ} (BG : BlattnerWeight p (q + 1))
    (BH : BlattnerWeight p q) (hG : BG.chamber = antiHoloChamber p)
    (hH : BH.chamber = antiHoloChamber p)
    (hdomG : Antitone BG.uWeight) :
    SignedUInterlaces (antiHoloChamber p) (toHCParam BG).uCoord (toHCParam BH).uCoord ↔
      DownwardPieri BG.uWeight BH.uWeight := by
  refine ⟨fun ⟨hdiag, hoff⟩ ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩,
    fun ⟨hdiag, hoff⟩ ↦ ⟨fun i ↦ ?_, fun i j hij _ ↦
      ⟨fun ht ↦ False.elim (by simp [antiHoloChamber] at ht), fun _ ↦ ?_⟩⟩⟩
  · have hi := hdiag i
    simp only [toHCParam, hG, hH, twoRhoNoncompactU, chamberSign_antiHolo, Nat.cast_add,
      Nat.cast_one] at hi
    linarith
  · let s : Fin p := ⟨i.1 + 1, lt_of_le_of_lt hij j.2⟩
    have hstep := (hoff i s (Nat.lt_succ_self i.1) rfl).2 rfl
    simp only [s, toHCParam, hG, hH, twoRhoCompact, twoRhoNoncompactU, chamberSign_antiHolo,
      Nat.cast_add, Nat.cast_one] at hstep
    linarith [hdomG (show s ≤ j from Nat.succ_le_of_lt hij)]
  · simp only [toHCParam, hG, hH, twoRhoNoncompactU, chamberSign_antiHolo, Nat.cast_add,
      Nat.cast_one]
    linarith [hdiag i]
  · simp only [toHCParam, hG, hH, twoRhoCompact, twoRhoNoncompactU, chamberSign_antiHolo,
      Nat.cast_add, Nat.cast_one]
    linarith [hoff i j hij, Int.ofNat_lt.mpr hij]

/-- Holomorphic Bargmann--Segal / polynomial-Fock equivalence for `SignedHCInterlaces`. -/
theorem signedHCInterlaces_holo_iff {p q : ℕ} (BG : BlattnerWeight p (q + 1))
    (BH : BlattnerWeight p q) (hG : BG.chamber = holoChamber p) (hH : BH.chamber = holoChamber p)
    (hdomH : Antitone BH.uWeight) :
    SignedHCInterlaces (toHCParam BG) (toHCParam BH) ↔
      UpwardPieri BG.uWeight BH.uWeight ∧ TauCeti.Interlaces BG.vWeight BH.vWeight := by
  have hch : (toHCParam BG).chamber = (toHCParam BH).chamber := by simp [toHCParam, hG, hH]
  have hG' : (toHCParam BG).chamber = holoChamber p := hG
  rw [SignedHCInterlaces, iff_of_true hch trivial, true_and, hG',
    signedUInterlaces_holo_iff BG BH hG hH hdomH,
    compactVWInterlaces_toHCParam_iff BG BH (hG.trans hH.symm)]

/-! ### 4. Weyl--Blattner--Kobayashi Alternating Multiplicity Formula and Multiplicity One -/

/-- Levi--Blattner Kostant partition matrix on the $U(p)$-sector in chamber $\varepsilon$. -/
def leviBlattnerMatrix {p : ℕ} (ε : Fin p → Bool) (A A' : Fin p → ℤ) :
    Matrix (Fin p) (Fin p) ℤ :=
  fun i j ↦ if ε i = ε j ∧ 0 < chamberSign ε i * (A' i - A j) then 1 else 0

/-- Compact Gelfand--Tsetlin--Blattner matrix for $U(q + 1) \downarrow U(q)$. -/
def gtBlattnerMatrix {q : ℕ} (B : Fin (q + 1) → ℤ) (C : Fin q → ℤ) :
    Matrix (Fin (q + 1)) (Fin (q + 1)) ℤ :=
  Fin.lastCases (fun _ ↦ 1) (fun k j ↦ if C k < B j then 1 else 0)

/-- Signed Weyl--Blattner--Kobayashi alternating branching multiplicity in $\mathbb{Z}$. -/
def blattnerAltMult {p q : ℕ} (P : HCParam p (q + 1)) (Q : HCParam p q) : ℤ :=
  if P.chamber = Q.chamber then
    (leviBlattnerMatrix P.chamber P.uCoord Q.uCoord).det *
      (gtBlattnerMatrix P.vCoord Q.vCoord).det
  else 0

/-- Nonnegative integer discrete-series branching multiplicity in $\mathbb{N}$. -/
def discreteBranchMult {p q : ℕ} (P : HCParam p (q + 1)) (Q : HCParam p q) : ℕ :=
  (blattnerAltMult P Q).toNat

/-- Expansion of `blattnerAltMult` as a double alternating sum over $S_p \times S_{q+1}$. -/
theorem blattnerAltMult_eq_weylSum {p q : ℕ} (P : HCParam p (q + 1)) (Q : HCParam p q)
    (hch : P.chamber = Q.chamber) :
    blattnerAltMult P Q =
      ∑ w : Equiv.Perm (Fin p), ∑ τ : Equiv.Perm (Fin (q + 1)),
        (Equiv.Perm.sign w : ℤ) * (Equiv.Perm.sign τ : ℤ) *
          (∏ i : Fin p, leviBlattnerMatrix P.chamber P.uCoord Q.uCoord (w i) i) *
          (∏ j : Fin (q + 1), gtBlattnerMatrix P.vCoord Q.vCoord (τ j) j) := by
  simp only [blattnerAltMult, hch, ↓reduceIte, Matrix.det_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [Units.smul_def, smul_eq_mul]
  ring

private theorem perm_eq_one_of_le_on_pred {n : ℕ} (σ : Equiv.Perm (Fin n)) (pred : Fin n → Bool)
    (hpres : ∀ i : Fin n, pred (σ i) = pred i) (hle : ∀ i : Fin n, pred i = true → σ i ≤ i) :
    ∀ i : Fin n, pred i = true → σ i = i := by
  intro i
  induction hval : i.1 using Nat.strong_induction_on generalizing i with
  | _ _ ih =>
    intro hpi
    rcases eq_or_lt_of_le (hle i hpi) with heq | hlt
    · exact heq
    · exact False.elim (ne_of_lt hlt
        (σ.injective (ih (σ i).1 (hval ▸ hlt) (σ i) rfl ((hpres i).trans hpi))))

private theorem perm_eq_one_of_signed_bounds {p : ℕ} (ε : Fin p → Bool) (σ : Equiv.Perm (Fin p))
    (hpres : ∀ i : Fin p, ε (σ i) = ε i) (htrue : ∀ i : Fin p, ε i = true → σ i ≤ i)
    (hfalse : ∀ i : Fin p, ε i = false → i ≤ σ i) : σ = 1 := by
  ext i
  cases hε : ε i
  · have hpres_inv : ∀ k : Fin p, (!ε (σ.symm k)) = !ε k := fun k ↦ by
      have hk := hpres (σ.symm k)
      rw [σ.apply_symm_apply] at hk
      rw [hk]
    have hle_inv : ∀ k : Fin p, (!ε k) = true → σ.symm k ≤ k := fun k hk ↦ by
      have h1 := hpres (σ.symm k)
      rw [σ.apply_symm_apply] at h1
      have hstep := hfalse (σ.symm k) (h1.symm.trans (by simpa using hk))
      rwa [σ.apply_symm_apply] at hstep
    have happ := congrArg σ (perm_eq_one_of_le_on_pred σ.symm (fun k ↦ !ε k) hpres_inv
      hle_inv i (by simp [hε]))
    rw [σ.apply_symm_apply] at happ
    exact congrArg Fin.val happ.symm
  · exact congrArg Fin.val (perm_eq_one_of_le_on_pred σ ε hpres htrue i hε)

private theorem eq_of_downwardClosed_card_eq {α : Type*} [LinearOrder α] {S D₁ D₂ : Finset α}
    (hsub₁ : D₁ ⊆ S) (hsub₂ : D₂ ⊆ S)
    (hdown₁ : ∀ x y : α, y ∈ D₁ → x ∈ S → x ≤ y → x ∈ D₁)
    (hdown₂ : ∀ x y : α, y ∈ D₂ → x ∈ S → x ≤ y → x ∈ D₂) (hcard : D₁.card = D₂.card) :
    D₁ = D₂ := by
  by_contra hne
  rcases Finset.not_subset.mp (fun h ↦ hne (Finset.eq_of_subset_of_card_le h
    (le_of_eq hcard.symm))) with ⟨x, hx₁, hx₂⟩
  rcases Finset.not_subset.mp (fun h ↦ hne (Finset.eq_of_subset_of_card_le h
    (le_of_eq hcard)).symm) with ⟨y, hy₂, hy₁⟩
  exact (le_total x y).elim (fun hxy ↦ hx₂ (hdown₂ x y hy₂ (hsub₁ hx₁) hxy))
    (fun hyx ↦ hy₁ (hdown₁ y x hx₁ (hsub₂ hy₂) hyx))

private theorem downwardClosed_family_eq_lowerFilter {α : Type*} [LinearOrder α]
    (S : Finset α) (R : α → Finset α) (hsub : ∀ i ∈ S, R i ⊆ S)
    (hpos : ∀ i ∈ S, 1 ≤ (R i).card)
    (hdown : ∀ i ∈ S, ∀ x y : α, y ∈ R i → x ∈ S → x ≤ y → x ∈ R i)
    (hmono : ∀ i₁ ∈ S, ∀ i₂ ∈ S, i₁ ≤ i₂ → (R i₁).card ≤ (R i₂).card)
    (hinj : Set.InjOn R S) {i : α} (hi : i ∈ S) : R i = S.filter (fun j ↦ j ≤ i) := by
  have hcinj : Set.InjOn (fun k ↦ (R k).card) S := fun k₁ hk₁ k₂ hk₂ hc ↦
    hinj hk₁ hk₂ (eq_of_downwardClosed_card_eq (hsub k₁ hk₁) (hsub k₂ hk₂)
      (hdown k₁ hk₁) (hdown k₂ hk₂) hc)
  have hsurj : S.image (fun k ↦ (R k).card) = Finset.Icc 1 S.card :=
    Finset.eq_of_subset_of_card_le
      (fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
        exact Finset.mem_Icc.mpr ⟨hpos j hj, Finset.card_le_card (hsub j hj)⟩)
      (by
        rw [Finset.card_image_of_injOn hcinj, Nat.card_Icc]
        omega)
  have himg : (S.filter (fun j ↦ j ≤ i)).image (fun k ↦ (R k).card) =
      Finset.Icc 1 (R i).card := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨j, ⟨hjS, hji⟩, hmj⟩ ↦ hmj ▸ ⟨hpos j hjS, hmono j hjS i hi hji⟩, fun hm ↦ ?_⟩
    have hmS : m ∈ S.image (fun k ↦ (R k).card) :=
      hsurj ▸ Finset.mem_Icc.mpr ⟨hm.1, le_trans hm.2 (Finset.card_le_card (hsub i hi))⟩
    rcases Finset.mem_image.mp hmS with ⟨j, hjS, hmj⟩
    refine ⟨j, ⟨hjS, le_of_not_gt fun hij ↦ ?_⟩, hmj⟩
    have hgt := lt_of_le_of_ne (hmono i hi j hjS (le_of_lt hij))
      fun hce ↦ ne_of_lt hij (hcinj hi hjS hce)
    omega
  have hc := congrArg Finset.card himg
  rw [Finset.card_image_of_injOn (hcinj.mono (Finset.filter_subset _ S)), Nat.card_Icc] at hc
  exact eq_of_downwardClosed_card_eq (hsub i hi) (Finset.filter_subset _ S) (hdown i hi)
    (fun x y hy hx hxy ↦ Finset.mem_filter.mpr ⟨hx, le_trans hxy (Finset.mem_filter.mp hy).2⟩)
    (hc.trans (Nat.add_sub_cancel _ 1)).symm

private theorem zero_one_matrix_row_nonempty_and_inj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h01 : ∀ i j : Fin n, M i j = 0 ∨ M i j = 1) (hdet : M.det ≠ 0) :
    (∀ i : Fin n, 1 ≤ (Finset.univ.filter (fun j ↦ M i j = 1)).card) ∧
      Function.Injective (fun i ↦ Finset.univ.filter (fun j ↦ M i j = 1)) := by
  refine ⟨fun i ↦ ?_, fun i₁ i₂ hEq ↦ ?_⟩
  · by_contra h0
    have hemp : Finset.univ.filter (fun j ↦ M i j = 1) = ∅ := Finset.card_eq_zero.mp (by omega)
    refine hdet (Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ (h01 i j).resolve_right fun hj1 ↦ ?_)
    exact Finset.notMem_empty j (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩)
  · by_contra hne
    refine hdet (Matrix.det_zero_of_row_eq hne (funext fun j ↦ ?_))
    have hm : ∀ k : Fin n,
        M k j = if j ∈ Finset.univ.filter (fun c ↦ M k c = 1) then 1 else 0 := fun k ↦
      (h01 k j).elim (fun hk0 ↦ by simp [hk0]) (fun hk1 ↦ by simp [hk1])
    rw [hm i₁, hm i₂]
    exact congrArg (fun s : Finset (Fin n) ↦ if j ∈ s then (1 : ℤ) else 0) hEq

private theorem false_sector_interlaces_of_row_inj {p : ℕ} {ε : Fin p → Bool} {A A' : Fin p → ℤ}
    (hA : StrictAnti A) (hA' : StrictAnti A')
    (hpos : ∀ i, 1 ≤ (Finset.univ.filter (fun j ↦ leviBlattnerMatrix ε A A' i j = 1)).card)
    (hinj : Function.Injective (fun i ↦
      Finset.univ.filter (fun j ↦ leviBlattnerMatrix ε A A' i j = 1))) :
    (∀ i : Fin p, ε i = false → A' i < A i) ∧
      ∀ i j : Fin p, i < j → ε i = false → ε j = false → A j ≤ A' i := by
  let R : Fin p → Finset (Fin p) := fun i ↦
    Finset.univ.filter (fun j ↦ leviBlattnerMatrix ε A A' i j = 1)
  let Ineg := Finset.univ.filter (fun i : Fin p ↦ ε i = false)
  have hmemR : ∀ i j : Fin p, j ∈ R i ↔ ε i = ε j ∧ 0 < chamberSign ε i * (A' i - A j) :=
    fun i j ↦ by simp [R, leviBlattnerMatrix]
  have hR_eq : ∀ i ∈ Ineg, R i = Ineg.filter (fun j ↦ j ≤ i) := fun i hi ↦
    downwardClosed_family_eq_lowerFilter Ineg R
      (fun k hk j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        ((hmemR k j).mp hj).1.symm.trans (Finset.mem_filter.mp hk).2⟩)
      (fun k _ ↦ hpos k)
      (fun k hk x y hy hx hxy ↦ by
        have hkf := (Finset.mem_filter.mp hk).2
        have hy' := (hmemR k y).mp hy
        rw [chamberSign_false ε k hkf, neg_one_mul] at hy'
        refine (hmemR k x).mpr ⟨hkf.trans (Finset.mem_filter.mp hx).2.symm, ?_⟩
        rw [chamberSign_false ε k hkf, neg_one_mul]
        linarith [hy'.2, hA.antitone hxy])
      (fun k₁ hk₁ k₂ hk₂ h12 ↦ Finset.card_le_card fun j hj ↦ by
        have hk₁f := (Finset.mem_filter.mp hk₁).2
        have hk₂f := (Finset.mem_filter.mp hk₂).2
        have hj' := (hmemR k₁ j).mp hj
        rw [chamberSign_false ε k₁ hk₁f, neg_one_mul] at hj'
        refine (hmemR k₂ j).mpr ⟨hk₂f.trans (hk₁f.symm.trans hj'.1), ?_⟩
        rw [chamberSign_false ε k₂ hk₂f, neg_one_mul]
        linarith [hj'.2, hA'.antitone h12])
      (fun _ _ _ _ h ↦ hinj h) hi
  refine ⟨fun i hif ↦ ?_, fun i j hij hif hjf ↦ ?_⟩
  · have hi : i ∈ Ineg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hif⟩
    have hm := ((hmemR i i).mp ((hR_eq i hi).symm ▸ Finset.mem_filter.mpr ⟨hi, le_rfl⟩)).2
    rw [chamberSign_false ε i hif, neg_one_mul] at hm
    linarith
  · have hn : j ∉ R i := by
      rw [hR_eq i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hif⟩)]
      exact fun hm ↦ not_le_of_gt hij (Finset.mem_filter.mp hm).2
    rw [hmemR, chamberSign_false ε i hif, neg_one_mul, not_and, not_lt] at hn
    linarith [hn (hif.trans hjf.symm)]

/-- For strictly decreasing tuples $A, A'$ and any sign chamber $\varepsilon$,
`(leviBlattnerMatrix ε A A').det` equals $1$ under `SignedUInterlaces` and $0$ otherwise. -/
theorem det_leviBlattnerMatrix_eq_ite {p : ℕ} (ε : Fin p → Bool) {A A' : Fin p → ℤ}
    (hA : StrictAnti A) (hA' : StrictAnti A') :
    (leviBlattnerMatrix ε A A').det = if SignedUInterlaces ε A A' then 1 else 0 := by
  split_ifs with hInt
  · rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin p))]
    · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
      exact Finset.prod_eq_one fun i _ ↦ by simp [leviBlattnerMatrix, hInt.1 i]
    · intro σ _ hσne
      suffices (∏ i : Fin p, leviBlattnerMatrix ε A A' (σ i) i) = 0 by simp [this]
      by_contra hnz
      have hall : ∀ i : Fin p, ε (σ i) = ε i ∧ 0 < chamberSign ε (σ i) * (A' (σ i) - A i) :=
        fun i ↦ by
          have hi : leviBlattnerMatrix ε A A' (σ i) i ≠ 0 :=
            fun h0 ↦ hnz (Finset.prod_eq_zero (Finset.mem_univ i) h0)
          simpa only [leviBlattnerMatrix, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
            not_not] using hi
      refine hσne (perm_eq_one_of_signed_bounds ε σ (fun i ↦ (hall i).1) (fun i ht ↦ ?_)
        (fun i hf ↦ ?_))
      · by_contra hgt
        have hpos := (hall i).2
        rw [chamberSign_true ε (σ i) ((hall i).1.trans ht), one_mul] at hpos
        linarith [(hInt.2 i (σ i) (lt_of_not_ge hgt) (hall i).1.symm).1 ht]
      · by_contra hgt
        have hpos := (hall i).2
        rw [chamberSign_false ε (σ i) ((hall i).1.trans hf), neg_one_mul] at hpos
        linarith [(hInt.2 (σ i) i (lt_of_not_ge hgt) (hall i).1).2 ((hall i).1.trans hf)]
    · exact fun h1 ↦ False.elim (h1 (Finset.mem_univ 1))
  · by_contra hdet
    apply hInt
    have h01 : ∀ i j : Fin p,
        leviBlattnerMatrix ε A A' i j = 0 ∨ leviBlattnerMatrix ε A A' i j = 1 := fun i j ↦ by
      simp only [leviBlattnerMatrix]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    rcases zero_one_matrix_row_nonempty_and_inj h01 hdet with ⟨hR_pos, hR_inj⟩
    have hneg := false_sector_interlaces_of_row_inj hA hA' hR_pos hR_inj
    let ε' : Fin p → Bool := fun u ↦ !(ε u.rev)
    let B : Fin p → ℤ := fun u ↦ -A u.rev
    let B' : Fin p → ℤ := fun u ↦ -A' u.rev
    have hmat : ∀ u v : Fin p,
        leviBlattnerMatrix ε' B B' u v = leviBlattnerMatrix ε A A' u.rev v.rev := fun u v ↦ by
      simp only [leviBlattnerMatrix, ε', B, B', Bool.not_inj_iff]
      cases h : ε u.rev
      · have hs : chamberSign (fun w : Fin p ↦ !ε w.rev) u = 1 := by simp [chamberSign, h]
        have heq : 1 * (-A' u.rev - -A v.rev) = -1 * (A' u.rev - A v.rev) := by ring
        rw [hs, chamberSign_false ε u.rev h, heq]
      · have hs : chamberSign (fun w : Fin p ↦ !ε w.rev) u = -1 := by simp [chamberSign, h]
        have heq : -1 * (-A' u.rev - -A v.rev) = 1 * (A' u.rev - A v.rev) := by ring
        rw [hs, chamberSign_true ε u.rev h, heq]
    have hpos_dual := false_sector_interlaces_of_row_inj (ε := ε') (A := B) (A' := B')
      (fun _ _ hlt ↦ neg_lt_neg (hA (Fin.rev_lt_rev.mpr hlt)))
      (fun _ _ hlt ↦ neg_lt_neg (hA' (Fin.rev_lt_rev.mpr hlt)))
      (fun u ↦ by
        rcases Finset.card_pos.mp (hR_pos u.rev) with ⟨j, hj⟩
        refine Finset.card_pos.mpr ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [hmat, Fin.rev_rev]
        exact (Finset.mem_filter.mp hj).2)
      (fun u₁ u₂ hEq ↦ Fin.rev_inj.mp (hR_inj (Finset.ext fun j ↦ by
        have hj := Finset.ext_iff.mp hEq j.rev
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hmat, Fin.rev_rev] using hj)))
    refine ⟨fun i ↦ ?_, fun i j hij hεij ↦ ⟨fun hit ↦ ?_, fun hif ↦ hneg.2 i j hij hif
      (hεij.symm.trans hif)⟩⟩
    · cases hci : ε i
      · rw [chamberSign_false ε i hci, neg_one_mul]
        linarith [hneg.1 i hci]
      · rw [chamberSign_true ε i hci, one_mul]
        have hd := hpos_dual.1 i.rev (by simp [ε', hci])
        simp only [B, B', Fin.rev_rev, neg_lt_neg_iff] at hd
        linarith
    · have hjt : ε j = true := hεij.symm.trans hit
      simpa only [B, B', Fin.rev_rev, neg_le_neg_iff] using
        hpos_dual.2 j.rev i.rev (Fin.rev_lt_rev.mpr hij) (by simp [ε', hjt]) (by simp [ε', hit])

/-- Determinant of `gtBlattnerMatrix B C` equals $1$ under `CompactVWInterlaces B C` else $0$. -/
theorem det_gtBlattnerMatrix_eq_ite {q : ℕ} {B : Fin (q + 1) → ℤ} {C : Fin q → ℤ}
    (hB : StrictAnti B) (hC : StrictAnti C) :
    (gtBlattnerMatrix B C).det = if CompactVWInterlaces B C then 1 else 0 := by
  let cMin : ℤ := min (B (Fin.last q))
    (if hq : 0 < q then C ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ else 0) - 1
  let C' : Fin (q + 1) → ℤ := Fin.lastCases cMin C
  have hcMin_lt_B : cMin < B (Fin.last q) := by
    simp only [cMin]
    omega
  have hC' : StrictAnti C' := fun i j hij ↦ Fin.lastCases
    (Fin.lastCases (fun h ↦ False.elim (lt_irrefl _ h)) (fun k _ ↦ by
      have hq : 0 < q := Nat.zero_lt_of_lt k.2
      have hmin : cMin < C ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ := by
        simp only [cMin, hq, ↓reduceDIte]
        omega
      simpa [C'] using lt_of_lt_of_le hmin (hC.antitone (Nat.le_sub_one_of_lt k.2))) i)
    (fun k₂ ↦ Fin.lastCases (fun h ↦ False.elim (not_lt_of_ge (Fin.le_last _) h))
      (fun k₁ hlt ↦ by simpa [C'] using hC (Fin.castSucc_lt_castSucc_iff.mp hlt)) i) j hij
  have hmat : gtBlattnerMatrix B C = leviBlattnerMatrix (antiHoloChamber (q + 1)) B C' := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · have hlt : cMin < B j := lt_of_lt_of_le hcMin_lt_B (hB.antitone (Fin.le_last j))
      simp [gtBlattnerMatrix, leviBlattnerMatrix, antiHoloChamber, C', chamberSign, hlt]
    · simp [gtBlattnerMatrix, leviBlattnerMatrix, antiHoloChamber, C', chamberSign]
  have hiff : SignedUInterlaces (antiHoloChamber (q + 1)) B C' ↔ CompactVWInterlaces B C := by
    refine ⟨fun ⟨hdiag, hoff⟩ k ↦ ⟨?_, by simpa [C'] using
        (hoff k.castSucc k.succ k.castSucc_lt_succ rfl).2 rfl⟩,
      fun hInt ↦ ⟨fun i ↦ ?_, fun i j hij _ ↦
        ⟨fun ht ↦ False.elim (by simp [antiHoloChamber] at ht), fun _ ↦ ?_⟩⟩⟩
    · have hk := hdiag k.castSucc
      simp only [chamberSign_antiHolo, C', Fin.lastCases_castSucc, neg_one_mul] at hk
      linarith
    · refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp only [chamberSign_antiHolo, C', Fin.lastCases_last, neg_one_mul]
        linarith [hcMin_lt_B]
      · simp only [chamberSign_antiHolo, C', Fin.lastCases_castSucc, neg_one_mul]
        linarith [(hInt k).1]
    · refine Fin.lastCases (fun hij ↦ False.elim (not_lt_of_ge (Fin.le_last j) hij))
        (fun k hij ↦ ?_) i hij
      simpa [C'] using le_trans (hB.antitone (Nat.succ_le_of_lt hij)) (hInt k).2
  rw [hmat, det_leviBlattnerMatrix_eq_ite (antiHoloChamber (q + 1)) hB hC']
  by_cases hc : CompactVWInterlaces B C
  · simp [hiff.mpr hc, hc]
  · simp [mt hiff.mp hc, hc]

/-- **Kobayashi / Gross--Wallach Alternating Multiplicity Theorem** on regular $(P, Q)$. -/
theorem blattnerAltMult_eq_ite {p q : ℕ} {P : HCParam p (q + 1)} {Q : HCParam p q}
    (hP : IsRegularHC P) (hQ : IsRegularHC Q) :
    blattnerAltMult P Q = if SignedHCInterlaces P Q then 1 else 0 := by
  unfold blattnerAltMult SignedHCInterlaces
  by_cases hch : P.chamber = Q.chamber
  · simp only [hch, ↓reduceIte, det_leviBlattnerMatrix_eq_ite Q.chamber hP.1 hQ.1,
      det_gtBlattnerMatrix_eq_ite hP.2.1 hQ.2.1, true_and]
    by_cases hu : SignedUInterlaces Q.chamber P.uCoord Q.uCoord
    · by_cases hv : CompactVWInterlaces P.vCoord Q.vCoord
      · simp [hu, hv]
      · simp [hu, hv]
    · simp [hu]
  · simp [hch]

/-- Nonnegativity of `blattnerAltMult P Q` and integer-cast recovery of `discreteBranchMult`. -/
theorem blattnerAltMult_nonneg_and_cast {p q : ℕ} {P : HCParam p (q + 1)} {Q : HCParam p q}
    (hP : IsRegularHC P) (hQ : IsRegularHC Q) :
    0 ≤ blattnerAltMult P Q ∧ (discreteBranchMult P Q : ℤ) = blattnerAltMult P Q := by
  have hnn : 0 ≤ blattnerAltMult P Q := by
    rw [blattnerAltMult_eq_ite hP hQ]
    split_ifs
    · norm_num
    · norm_num
  exact ⟨hnn, Int.toNat_of_nonneg hnn⟩

/-- **Multiplicity-One Bound**: $m(\pi_P, \sigma_Q) \le 1$ and dichotomy $m \in \{0, 1\}$. -/
theorem discreteBranchMult_le_one {p q : ℕ} {P : HCParam p (q + 1)} {Q : HCParam p q}
    (hP : IsRegularHC P) (hQ : IsRegularHC Q) :
    discreteBranchMult P Q ≤ 1 ∧ (discreteBranchMult P Q = 0 ∨ discreteBranchMult P Q = 1) := by
  have hle : discreteBranchMult P Q ≤ 1 := by
    unfold discreteBranchMult
    rw [blattnerAltMult_eq_ite hP hQ]
    split_ifs
    · decide
    · decide
  exact ⟨hle, by omega⟩

/-- **Exact Interlacing Criterion**: `discreteBranchMult P Q = 1` iff `SignedHCInterlaces P Q`. -/
theorem discreteBranchMult_eq_one_iff {p q : ℕ} {P : HCParam p (q + 1)} {Q : HCParam p q}
    (hP : IsRegularHC P) (hQ : IsRegularHC Q) :
    discreteBranchMult P Q = 1 ↔ SignedHCInterlaces P Q := by
  unfold discreteBranchMult
  rw [blattnerAltMult_eq_ite hP hQ]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Vanishing characterization of `discreteBranchMult` on regular parameters. -/
theorem discreteBranchMult_eq_zero_iff {p q : ℕ} {P : HCParam p (q + 1)} {Q : HCParam p q}
    (hP : IsRegularHC P) (hQ : IsRegularHC Q) :
    discreteBranchMult P Q = 0 ↔ ¬ SignedHCInterlaces P Q := by
  rw [← not_iff_not, not_not, ← discreteBranchMult_eq_one_iff hP hQ]
  rcases (discreteBranchMult_le_one hP hQ).2 with h0 | h1
  · simp [h0]
  · simp [h1]

/-! ### 5. Harish-Chandra Center Polynomials, Casimir Separation, and Orthogonality -/

/-- Monic Harish-Chandra spectral polynomial in `Polynomial K` on $U(p, r)$. -/
noncomputable def hcSpectralPoly (K : Type*) [CommRing K] {p r : ℕ}
    (P : HCParam p r) : Polynomial K :=
  (∏ i : Fin p, (Polynomial.X - Polynomial.C (P.uCoord i : K))) *
    (∏ j : Fin r, (Polynomial.X - Polynomial.C (P.vCoord j : K)))

/-- Pointwise evaluation formula for `hcSpectralPoly`. -/
@[scoped simp] theorem eval_hcSpectralPoly (K : Type*) [CommRing K] {p r : ℕ}
    (P : HCParam p r) (t : K) :
    (hcSpectralPoly K P).eval t =
      (∏ i : Fin p, (t - (P.uCoord i : K))) * (∏ j : Fin r, (t - (P.vCoord j : K))) := by
  simp [hcSpectralPoly, Polynomial.eval_mul, Polynomial.eval_prod]

private theorem monic_prod_X_sub_C (K : Type*) [CommRing K] [Nontrivial K] {n : ℕ}
    (f : Fin n → ℤ) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i : K))).Monic ∧
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i : K))).natDegree = n := by
  refine ⟨Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _),
    Finset.sum_congr rfl fun i _ ↦ Polynomial.natDegree_X_sub_C (f i : K)]
  simp

/-- Monicity and degree $p + r$ of `hcSpectralPoly K P` on $U(p, r)$. -/
theorem monic_and_degree_hcSpectralPoly (K : Type*) [CommRing K] [Nontrivial K] {p r : ℕ}
    (P : HCParam p r) :
    (hcSpectralPoly K P).Monic ∧ (hcSpectralPoly K P).natDegree = p + r := by
  rcases monic_prod_X_sub_C K P.uCoord with ⟨hm₁, hd₁⟩
  rcases monic_prod_X_sub_C K P.vCoord with ⟨hm₂, hd₂⟩
  exact ⟨hm₁.mul hm₂, (hm₁.natDegree_mul hm₂).trans (congrArg₂ (· + ·) hd₁ hd₂)⟩

private def hcCoordSet {p r : ℕ} (Q : HCParam p r) : Finset ℤ :=
  Finset.univ.image Q.uCoord ∪ Finset.univ.image Q.vCoord

private theorem mem_hcCoordSet_iff_eval_eq_zero (K : Type*) [Field K] [CharZero K] {p r : ℕ}
    (Q : HCParam p r) (z : ℤ) : z ∈ hcCoordSet Q ↔ (hcSpectralPoly K Q).eval (z : K) = 0 := by
  simp only [hcCoordSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    eval_hcSpectralPoly, mul_eq_zero, Finset.prod_eq_zero_iff, sub_eq_zero, Int.cast_inj]
  exact ⟨fun h ↦ h.imp (fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩) (fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩),
    fun h ↦ h.imp (fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩) (fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩)⟩

private theorem eq_of_mem_finset_card_gt_eq {S : Finset ℤ} {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S)
    (hcard : (S.filter (fun x ↦ a < x)).card = (S.filter (fun x ↦ b < x)).card) : a = b := by
  have hnot_lt : ∀ u v : ℤ, v ∈ S →
      (S.filter (fun x ↦ u < x)).card = (S.filter (fun x ↦ v < x)).card → ¬ u < v := by
    intro u v hv hc huv
    refine ne_of_lt (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        lt_trans huv (Finset.mem_filter.mp hx).2⟩, fun heq ↦ ?_⟩)) hc.symm
    exact lt_irrefl v (Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr ⟨hv, huv⟩)).2
  exact le_antisymm (le_of_not_gt (hnot_lt b a ha hcard.symm))
    (le_of_not_gt (hnot_lt a b hb hcard))

private theorem disjoint_uCoord_vCoord_of_regularHC {p r : ℕ} {Q : HCParam p r}
    (hQ : IsRegularHC Q) (S₁ : Finset (Fin p)) (S₂ : Finset (Fin r)) :
    Disjoint (S₁.image Q.uCoord) (S₂.image Q.vCoord) := by
  rw [Finset.disjoint_left]
  rintro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨j, _, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨k, _, hjk⟩
  have hnc := hQ.2.2 j k
  rw [← hjk, sub_self, mul_zero] at hnc
  exact lt_irrefl 0 hnc

private theorem card_hcCoordSet_gt {p r : ℕ} {Q : HCParam p r} (hQ : IsRegularHC Q) (c : ℤ) :
    ((hcCoordSet Q).filter (fun x ↦ c < x)).card =
      (Finset.univ.filter (fun j : Fin p ↦ c < Q.uCoord j)).card +
        (Finset.univ.filter (fun k : Fin r ↦ c < Q.vCoord k)).card := by
  rw [hcCoordSet, Finset.filter_union, Finset.filter_image, Finset.filter_image,
    Finset.card_union_of_disjoint (disjoint_uCoord_vCoord_of_regularHC hQ _ _),
    Finset.card_image_of_injective _ hQ.1.injective,
    Finset.card_image_of_injective _ hQ.2.1.injective]

private theorem card_gt_uCoord_of_regularHC {p r : ℕ} {Q : HCParam p r}
    (hQ : IsRegularHC Q) (i : Fin p) :
    ((hcCoordSet Q).filter (fun x ↦ Q.uCoord i < x)).card =
      if Q.chamber i = true then i.1 else i.1 + r := by
  have hu : Finset.univ.filter (fun j : Fin p ↦ Q.uCoord i < Q.uCoord j) =
      Finset.univ.filter (fun j : Fin p ↦ j < i) := Finset.ext fun j ↦ by simp [hQ.1.lt_iff_gt]
  rw [card_hcCoordSet_gt hQ, hu, card_filter_lt_fin]
  cases hci : Q.chamber i
  · have hv : Finset.univ.filter (fun k : Fin r ↦ Q.uCoord i < Q.vCoord k) = Finset.univ :=
      Finset.ext fun k ↦ by
        have hnc := hQ.2.2 i k
        rw [chamberSign_false Q.chamber i hci, neg_one_mul] at hnc
        simp [show Q.uCoord i < Q.vCoord k by linarith]
    simp [hv]
  · have hv : Finset.univ.filter (fun k : Fin r ↦ Q.uCoord i < Q.vCoord k) = ∅ :=
      Finset.ext fun k ↦ by
        have hnc := hQ.2.2 i k
        rw [chamberSign_true Q.chamber i hci, one_mul] at hnc
        simp [show ¬ Q.uCoord i < Q.vCoord k by linarith]
    simp [hv]

private theorem card_gt_vCoord_of_regularHC {p r : ℕ} {Q : HCParam p r}
    (hQ : IsRegularHC Q) (k : Fin r) :
    ((hcCoordSet Q).filter (fun x ↦ Q.vCoord k < x)).card =
      (Finset.univ.filter (fun j : Fin p ↦ Q.chamber j = true)).card + k.1 := by
  have hu : Finset.univ.filter (fun j : Fin p ↦ Q.vCoord k < Q.uCoord j) =
      Finset.univ.filter (fun j : Fin p ↦ Q.chamber j = true) := Finset.ext fun j ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases hcj : Q.chamber j
    · have hnc := hQ.2.2 j k
      rw [chamberSign_false Q.chamber j hcj, neg_one_mul] at hnc
      exact iff_of_false (by linarith) (by decide)
    · have hnc := hQ.2.2 j k
      rw [chamberSign_true Q.chamber j hcj, one_mul] at hnc
      exact iff_of_true (by linarith) rfl
  have hv : Finset.univ.filter (fun m : Fin r ↦ Q.vCoord k < Q.vCoord m) =
      Finset.univ.filter (fun m : Fin r ↦ m < k) := Finset.ext fun m ↦ by simp [hQ.2.1.lt_iff_gt]
  rw [card_hcCoordSet_gt hQ, hu, hv, card_filter_lt_fin]

/-- **Harish-Chandra Infinitesimal Character Separation**: over `[Field K] [CharZero K]`, two
regular parameters in the same chamber have identical spectral evaluations iff $Q_1 = Q_2$. -/
theorem hcSpectralPoly_eval_eq_iff (K : Type*) [Field K] [CharZero K] {p r : ℕ}
    {Q₁ Q₂ : HCParam p r} (hQ₁ : IsRegularHC Q₁) (hQ₂ : IsRegularHC Q₂)
    (hch : Q₁.chamber = Q₂.chamber) :
    (∀ t : K, (hcSpectralPoly K Q₁).eval t = (hcSpectralPoly K Q₂).eval t) ↔ Q₁ = Q₂ := by
  refine ⟨fun heval ↦ ?_, fun h _ ↦ h ▸ rfl⟩
  have hS : hcCoordSet Q₁ = hcCoordSet Q₂ := Finset.ext fun z ↦ by
    rw [mem_hcCoordSet_iff_eval_eq_zero K Q₁ z, mem_hcCoordSet_iff_eval_eq_zero K Q₂ z,
      heval (z : K)]
  have hu₁ : ∀ i : Fin p, Q₁.uCoord i ∈ hcCoordSet Q₁ := fun i ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hu₂ : ∀ i : Fin p, Q₂.uCoord i ∈ hcCoordSet Q₂ := fun i ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hv₁ : ∀ k : Fin r, Q₁.vCoord k ∈ hcCoordSet Q₁ := fun k ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hv₂ : ∀ k : Fin r, Q₂.vCoord k ∈ hcCoordSet Q₂ := fun k ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  refine hcParam_ext
    (funext fun i ↦ eq_of_mem_finset_card_gt_eq (hS ▸ hu₁ i) (hu₂ i) ?_)
    (funext fun k ↦ eq_of_mem_finset_card_gt_eq (hS ▸ hv₁ k) (hv₂ k) ?_) hch
  · rw [← hS, card_gt_uCoord_of_regularHC hQ₁ i, hS, card_gt_uCoord_of_regularHC hQ₂ i, hch]
  · rw [← hS, card_gt_vCoord_of_regularHC hQ₁ k, hS, card_gt_vCoord_of_regularHC hQ₂ k, hch]

/-- Polynomial equality form of Harish-Chandra infinitesimal character separation in chamber. -/
theorem hcSpectralPoly_eq_iff (K : Type*) [Field K] [CharZero K] {p r : ℕ}
    {Q₁ Q₂ : HCParam p r} (hQ₁ : IsRegularHC Q₁) (hQ₂ : IsRegularHC Q₂)
    (hch : Q₁.chamber = Q₂.chamber) :
    hcSpectralPoly K Q₁ = hcSpectralPoly K Q₂ ↔ Q₁ = Q₂ :=
  ⟨fun hp ↦ (hcSpectralPoly_eval_eq_iff K hQ₁ hQ₂ hch).mp fun t ↦ by rw [hp], fun h ↦ h ▸ rfl⟩

/-- Normalized integer quadratic Casimir eigenvalue $4\,\Omega(\pi_P)$ on $U(p, r)$. -/
def casimirQuad {p r : ℕ} (P : HCParam p r) : ℤ :=
  (∑ i : Fin p, P.uCoord i ^ 2) + (∑ j : Fin r, P.vCoord j ^ 2) -
    ∑ m : Fin (p + r), twoRhoCompact (p + r) m ^ 2

/-- Compact Weyl-group invariance of `casimirQuad` on $U(p) \times U(r)$. -/
theorem casimirQuad_perm {p r : ℕ} (P : HCParam p r)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin r)) :
    casimirQuad ⟨P.uCoord ∘ σ, P.vCoord ∘ τ, P.chamber⟩ = casimirQuad P := by
  simp only [casimirQuad, Function.comp_apply,
    Equiv.sum_comp σ (fun i ↦ P.uCoord i ^ 2), Equiv.sum_comp τ (fun j ↦ P.vCoord j ^ 2)]

/-! ### 6. Truncated Fock Spectrum and Concrete Bessel `LinearMap` Submodule -/

/-- Finite truncated discrete branching spectrum of $\pi_P|_{U(p, q)}$ up to Fock shift $D$. -/
def truncatedBranchFinset {p q : ℕ} (P : HCParam p (q + 1)) (D : ℕ) : Finset (HCParam p q) :=
  ((Fintype.piFinset fun i : Fin p ↦ Finset.Icc (P.uCoord i - (D : ℤ)) (P.uCoord i + (D : ℤ))) ×ˢ
    (Fintype.piFinset fun k : Fin q ↦ Finset.Ico (P.vCoord k.succ) (P.vCoord k.castSucc))).map
      ⟨fun uw ↦ ⟨uw.1, uw.2, P.chamber⟩,
        fun _ _ h ↦ Prod.ext (congrArg HCParam.uCoord h) (congrArg HCParam.vCoord h)⟩
  |>.filter (fun Q ↦ SignedHCInterlaces P Q ∧ IsRegularHC Q)

/-- Exact membership characterization of `truncatedBranchFinset P D`. -/
theorem mem_truncatedBranchFinset_iff {p q : ℕ} (P : HCParam p (q + 1)) (D : ℕ)
    (Q : HCParam p q) :
    Q ∈ truncatedBranchFinset P D ↔
      SignedHCInterlaces P Q ∧ IsRegularHC Q ∧
        ∀ i : Fin p, |Q.uCoord i - P.uCoord i| ≤ (D : ℤ) := by
  simp only [truncatedBranchFinset, Finset.mem_filter, Finset.mem_map, Finset.mem_product,
    Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_Ico]
  refine ⟨?_, fun ⟨hInt, hReg, hbd⟩ ↦ ⟨⟨⟨Q.uCoord, Q.vCoord⟩, ⟨fun i ↦ ?_,
    fun k ↦ ⟨(hInt.2.2 k).2, (hInt.2.2 k).1⟩⟩, hcParam_ext rfl rfl hInt.1⟩, hInt, hReg⟩⟩
  · rintro ⟨⟨⟨u, w⟩, ⟨hu, _⟩, rfl⟩, hInt, hReg⟩
    refine ⟨hInt, hReg, fun i ↦ ?_⟩
    have hui : P.uCoord i - (D : ℤ) ≤ u i ∧ u i ≤ P.uCoord i + (D : ℤ) := hu i
    change |u i - P.uCoord i| ≤ (D : ℤ)
    exact abs_le.mpr ⟨by linarith [hui.1], by linarith [hui.2]⟩
  · exact ⟨by linarith [(abs_le.mp (hbd i)).1], by linarith [(abs_le.mp (hbd i)).2]⟩

/-- Canonical normal-slice Fock shift cutoff attached to $(P, Q)$. -/
def fockCutoff {p q : ℕ} (P : HCParam p (q + 1)) (Q : HCParam p q) : ℕ :=
  ∑ i : Fin p, (Q.uCoord i - P.uCoord i).natAbs

/-- At `fockCutoff P Q`, regular $Q$ lies in `truncatedBranchFinset` iff it interlaces $P$. -/
theorem mem_branchFinset_fockCutoff_iff {p q : ℕ} (P : HCParam p (q + 1))
    {Q : HCParam p q} (hQ : IsRegularHC Q) :
    Q ∈ truncatedBranchFinset P (fockCutoff P Q) ↔ SignedHCInterlaces P Q := by
  rw [mem_truncatedBranchFinset_iff]
  refine ⟨fun h ↦ h.1, fun hInt ↦ ⟨hInt, hQ, fun i ↦ Int.natCast_natAbs _ ▸ Int.ofNat_le.mpr ?_⟩⟩
  exact Finset.single_le_sum (f := fun j : Fin p ↦ (Q.uCoord j - P.uCoord j).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Linear action of the Harish-Chandra center evaluation operator at $t \in K$ on `↥S → K`. -/
noncomputable def hcSpectralOp (K : Type*) [CommRing K] {p q : ℕ}
    (S : Finset (HCParam p q)) (t : K) : (↥S → K) →ₗ[K] (↥S → K) where
  toFun v x := (hcSpectralPoly K x.1).eval t * v x
  map_add' u v := funext fun x ↦ mul_add _ (u x) (v x)
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    mul_left_comm]

/-- Linear action of the $i$-th asymptotic chamber-sign operator on `↥S → K`. -/
def chamberSignOp (K : Type*) [CommRing K] {p q : ℕ}
    (S : Finset (HCParam p q)) (i : Fin p) : (↥S → K) →ₗ[K] (↥S → K) where
  toFun v x := (chamberSign x.1.chamber i : K) * v x
  map_add' u v := funext fun x ↦ mul_add _ (u x) (v x)
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    mul_left_comm]

/-- Every chamber-sign operator `chamberSignOp K S i` is an involution on `↥S → K`. -/
@[scoped simp] theorem chamberSignOp_apply_self (K : Type*) [CommRing K] {p q : ℕ}
    (S : Finset (HCParam p q)) (i : Fin p) (v : ↥S → K) :
    chamberSignOp K S i (chamberSignOp K S i v) = v := funext fun _ ↦ by
  simp only [chamberSignOp, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc, ← Int.cast_mul,
    chamberSign_sq, Int.cast_one, one_mul]

/-- Canonical symmetric bilinear pairing on `↥S → K`. -/
def fockSpectralPairing (K : Type*) [CommRing K] {p q : ℕ}
    (S : Finset (HCParam p q)) (u v : ↥S → K) : K := ∑ x : ↥S, u x * v x

/-- Symmetry of `hcSpectralOp K S t` with respect to `fockSpectralPairing`. -/
theorem fockSpectralPairing_op_symm (K : Type*) [CommRing K] {p q : ℕ}
    (S : Finset (HCParam p q)) (t : K) (u v : ↥S → K) :
    fockSpectralPairing K S (hcSpectralOp K S t u) v =
      fockSpectralPairing K S u (hcSpectralOp K S t v) :=
  Finset.sum_congr rfl fun _ _ ↦ by simp only [hcSpectralOp, LinearMap.coe_mk, AddHom.coe_mk,
    mul_comm, mul_left_comm]

/-- **Infinitesimal Orthogonality of Distinct Summands** in the same chamber. -/
theorem fockSpectralPairing_eq_zero_of_ne (K : Type*) [Field K] [CharZero K] {p q : ℕ}
    (S : Finset (HCParam p q)) {Q₁ Q₂ : HCParam p q} (hQ₁ : IsRegularHC Q₁)
    (hQ₂ : IsRegularHC Q₂) (hch : Q₁.chamber = Q₂.chamber) (hne : Q₁ ≠ Q₂) {u v : ↥S → K}
    (hu : ∀ t : K, hcSpectralOp K S t u = (hcSpectralPoly K Q₁).eval t • u)
    (hv : ∀ t : K, hcSpectralOp K S t v = (hcSpectralPoly K Q₂).eval t • v) :
    fockSpectralPairing K S u v = 0 := by
  rcases not_forall.mp (fun hall ↦ hne ((hcSpectralPoly_eval_eq_iff K hQ₁ hQ₂ hch).mp hall))
    with ⟨t, ht⟩
  have hsymm := fockSpectralPairing_op_symm K S t u v
  have hsmul_l : fockSpectralPairing K S ((hcSpectralPoly K Q₁).eval t • u) v =
      (hcSpectralPoly K Q₁).eval t * fockSpectralPairing K S u v := by
    simp only [fockSpectralPairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hsmul_r : fockSpectralPairing K S u ((hcSpectralPoly K Q₂).eval t • v) =
      (hcSpectralPoly K Q₂).eval t * fockSpectralPairing K S u v := by
    simp only [fockSpectralPairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  rw [hu t, hv t, hsmul_l, hsmul_r] at hsymm
  have hdiff : ((hcSpectralPoly K Q₁).eval t - (hcSpectralPoly K Q₂).eval t) *
      fockSpectralPairing K S u v = 0 := by linear_combination hsymm
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr ht)

/-- Concrete `Submodule K` of $H$-equivariant archimedean Bessel functionals. -/
noncomputable def besselHomSubmodule (K : Type*) [CommRing K] {p q : ℕ}
    (P : HCParam p (q + 1)) (Q : HCParam p q) :
    Submodule K ((↥(truncatedBranchFinset P (fockCutoff P Q)) → K) →ₗ[K] K) where
  carrier := {Φ |
    (∀ t : K, ∀ v, Φ (hcSpectralOp K (truncatedBranchFinset P (fockCutoff P Q)) t v) =
      (hcSpectralPoly K Q).eval t * Φ v) ∧
    (∀ i : Fin p, ∀ v, Φ (chamberSignOp K (truncatedBranchFinset P (fockCutoff P Q)) i v) =
      (chamberSign Q.chamber i : K) * Φ v)}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' {Φ₁ Φ₂} h₁ h₂ := ⟨fun t v ↦ by simp [h₁.1 t v, h₂.1 t v, mul_add],
    fun i v ↦ by simp [h₁.2 i v, h₂.2 i v, mul_add]⟩
  smul_mem' _ {Φ} h := ⟨fun t v ↦ by simp only [LinearMap.smul_apply, h.1 t v, smul_eq_mul,
      mul_left_comm],
    fun i v ↦ by simp only [LinearMap.smul_apply, h.2 i v, smul_eq_mul, mul_left_comm]⟩

/-- Canonical archimedean Bessel projection functional when `SignedHCInterlaces P Q` holds. -/
def canonicalBesselMap (K : Type*) [CommRing K] {p q : ℕ}
    (P : HCParam p (q + 1)) (Q : HCParam p q)
    (hQ : IsRegularHC Q) (hInt : SignedHCInterlaces P Q) :
    (↥(truncatedBranchFinset P (fockCutoff P Q)) → K) →ₗ[K] K :=
  LinearMap.proj ⟨Q, (mem_branchFinset_fockCutoff_iff P hQ).mpr hInt⟩

/-- Membership and nonvanishing of `canonicalBesselMap` in `besselHomSubmodule K P Q`. -/
theorem canonicalBesselMap_mem_and_ne_zero (K : Type*) [CommRing K] [Nontrivial K] {p q : ℕ}
    (P : HCParam p (q + 1)) {Q : HCParam p q}
    (hQ : IsRegularHC Q) (hInt : SignedHCInterlaces P Q) :
    canonicalBesselMap K P Q hQ hInt ∈ besselHomSubmodule K P Q ∧
      canonicalBesselMap K P Q hQ hInt ≠ 0 := by
  refine ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun h0 ↦ ?_⟩
  have hone : canonicalBesselMap K P Q hQ hInt (fun _ ↦ (1 : K)) = 1 := rfl
  rw [h0, LinearMap.zero_apply] at hone
  exact zero_ne_one hone

private theorem pi_eq_sum_single {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (v : ι → K) : v = ∑ x : ι, v x • (Pi.single x (1 : K) : ι → K) := by
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y]
  · simp [Pi.single_eq_same]
  · exact fun x _ hxy ↦ by simp [Pi.single_eq_of_ne (Ne.symm hxy)]
  · exact fun hy ↦ False.elim (hy (Finset.mem_univ y))

private theorem diag_apply_single {ι K : Type*} [DecidableEq ι] [CommRing K] (d : ι → K) (x : ι) :
    (fun y ↦ d y * (Pi.single x (1 : K) : ι → K) y) = d x • (Pi.single x (1 : K) : ι → K) := by
  funext y
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp [Pi.single_eq_of_ne hyx]

private theorem besselHom_apply_single_eq_zero_of_ne (K : Type*) [Field K] [CharZero K] {p q : ℕ}
    (P : HCParam p (q + 1)) {Q : HCParam p q} (hQ : IsRegularHC Q)
    {Φ : (↥(truncatedBranchFinset P (fockCutoff P Q)) → K) →ₗ[K] K}
    (hΦ : Φ ∈ besselHomSubmodule K P Q)
    (x : ↥(truncatedBranchFinset P (fockCutoff P Q))) (hne : x.1 ≠ Q) :
    Φ (Pi.single x (1 : K) : ↥(truncatedBranchFinset P (fockCutoff P Q)) → K) = 0 := by
  let e : ↥(truncatedBranchFinset P (fockCutoff P Q)) → K := Pi.single x (1 : K)
  have hx_reg := ((mem_truncatedBranchFinset_iff P (fockCutoff P Q) x.1).mp x.2).2.1
  by_cases hch : x.1.chamber = Q.chamber
  · rcases not_forall.mp (fun hall ↦ hne ((hcSpectralPoly_eval_eq_iff K hx_reg hQ hch).mp hall))
      with ⟨t, ht⟩
    have heq := hΦ.1 t e
    change Φ (fun y ↦ (hcSpectralPoly K y.1).eval t * e y) = _ at heq
    rw [diag_apply_single, map_smul, smul_eq_mul] at heq
    exact (mul_eq_zero.mp (show ((hcSpectralPoly K x.1).eval t - (hcSpectralPoly K Q).eval t) *
      Φ e = 0 by linear_combination heq)).resolve_left (sub_ne_zero.mpr ht)
  · rcases not_forall.mp (fun hall ↦ hch (funext hall)) with ⟨i, hi⟩
    have heq := hΦ.2 i e
    change Φ (fun y ↦ (chamberSign y.1.chamber i : K) * e y) = _ at heq
    rw [diag_apply_single, map_smul, smul_eq_mul] at heq
    have hsneK : (chamberSign x.1.chamber i : K) ≠ (chamberSign Q.chamber i : K) :=
      fun hs ↦ hi ((chamberSign_eq_iff x.1.chamber Q.chamber i i).mp (Int.cast_injective hs))
    have hdiff : ((chamberSign x.1.chamber i : K) - (chamberSign Q.chamber i : K)) * Φ e = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hsneK)

/-- **Uniqueness up to Scalar of the Bessel Functional** under `SignedHCInterlaces`. -/
theorem besselHomSubmodule_eq_span (K : Type*) [Field K] [CharZero K] {p q : ℕ}
    (P : HCParam p (q + 1)) {Q : HCParam p q}
    (hQ : IsRegularHC Q) (hInt : SignedHCInterlaces P Q) :
    besselHomSubmodule K P Q = K ∙ canonicalBesselMap K P Q hQ hInt := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (canonicalBesselMap_mem_and_ne_zero K P hQ hInt).1)
  intro Φ hΦ
  let xQ : ↥(truncatedBranchFinset P (fockCutoff P Q)) :=
    ⟨Q, (mem_branchFinset_fockCutoff_iff P hQ).mpr hInt⟩
  let eQ : ↥(truncatedBranchFinset P (fockCutoff P Q)) → K := Pi.single xQ (1 : K)
  rw [Submodule.mem_span_singleton]
  refine ⟨Φ eQ, LinearMap.ext fun v ↦ ?_⟩
  conv_rhs => rw [pi_eq_sum_single v]
  rw [map_sum, Finset.sum_eq_single xQ]
  · rw [map_smul, smul_eq_mul, LinearMap.smul_apply, smul_eq_mul]
    change Φ eQ * v xQ = v xQ * Φ eQ
    ring
  · exact fun x _ hxne ↦ by rw [map_smul, besselHom_apply_single_eq_zero_of_ne K P hQ hΦ x
      (Subtype.coe_ne_coe.mpr hxne), smul_zero]
  · exact fun hxQ ↦ False.elim (hxQ (Finset.mem_univ xQ))

/-- **Vanishing of Bessel Functionals outside Interlacing** over `[Field K] [CharZero K]`. -/
theorem besselHomSubmodule_eq_bot (K : Type*) [Field K] [CharZero K] {p q : ℕ}
    (P : HCParam p (q + 1)) {Q : HCParam p q} (hQ : IsRegularHC Q)
    (hnot : ¬ SignedHCInterlaces P Q) : besselHomSubmodule K P Q = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun Φ hΦ ↦ LinearMap.ext fun v ↦ ?_
  rw [pi_eq_sum_single v, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hne : x.1 ≠ Q := fun heq ↦ by
    have hmem : x.1 ∈ truncatedBranchFinset P (fockCutoff P Q) := x.2
    rw [heq] at hmem
    exact hnot ((mem_branchFinset_fockCutoff_iff P hQ).mp hmem)
  rw [map_smul, besselHom_apply_single_eq_zero_of_ne K P hQ hΦ x hne, smul_zero]

/-- **Archimedean Bessel Multiplicity-One Dimension Theorem** over `[Field K] [CharZero K]`. -/
theorem finrank_besselHom_eq_mult (K : Type*) [Field K] [CharZero K] {p q : ℕ}
    {P : HCParam p (q + 1)} {Q : HCParam p q} (hP : IsRegularHC P) (hQ : IsRegularHC Q) :
    Module.finrank K (besselHomSubmodule K P Q) = discreteBranchMult P Q := by
  by_cases hInt : SignedHCInterlaces P Q
  · rw [(discreteBranchMult_eq_one_iff hP hQ).mpr hInt, besselHomSubmodule_eq_span K P hQ hInt,
      finrank_span_singleton (canonicalBesselMap_mem_and_ne_zero K P hQ hInt).2]
  · rw [(discreteBranchMult_eq_zero_iff hP hQ).mpr hInt, besselHomSubmodule_eq_bot K P hQ hInt,
      finrank_bot]

/-- Exact interlacing criterion for `Module.finrank K (besselHomSubmodule K P Q) = 1`. -/
theorem finrank_besselHom_eq_one_iff (K : Type*) [Field K] [CharZero K] {p q : ℕ}
    {P : HCParam p (q + 1)} {Q : HCParam p q} (hP : IsRegularHC P) (hQ : IsRegularHC Q) :
    Module.finrank K (besselHomSubmodule K P Q) = 1 ↔ SignedHCInterlaces P Q := by
  rw [finrank_besselHom_eq_mult K hP hQ, discreteBranchMult_eq_one_iff hP hQ]

/-! ### 7. Corank-Two Iterated Branching on Unitary Groups -/

/-- Normal-slice Fock bound for corank-two restriction $U(p, q + 2) \downarrow U(p, q)$. -/
def corankTwoCutoff {p q : ℕ} (P : HCParam p (q + 2)) (Q : HCParam p q) : ℕ :=
  ∑ i : Fin p, (Q.uCoord i - P.uCoord i).natAbs

/-- Corank-two discrete-series branching multiplicity for $U(p, q + 2) \downarrow U(p, q)$. -/
def corankTwoBranchMult {p q : ℕ} (P : HCParam p (q + 2)) (Q : HCParam p q) : ℕ :=
  ∑ R ∈ truncatedBranchFinset P (corankTwoCutoff P Q),
    discreteBranchMult P R * discreteBranchMult R Q

/-- Regular intermediate $U(p, q + 1)$ parameters interlacing $(P, Q)$ lie below cutoff. -/
theorem mem_truncatedBranchFinset_corankTwo {p q : ℕ} (P : HCParam p (q + 2)) (Q : HCParam p q)
    {R : HCParam p (q + 1)} (hR : IsRegularHC R) (hPR : SignedHCInterlaces P R)
    (hRQ : SignedHCInterlaces R Q) : R ∈ truncatedBranchFinset P (corankTwoCutoff P Q) := by
  refine (mem_truncatedBranchFinset_iff P _ R).mpr ⟨hPR, hR, fun i ↦ ?_⟩
  have h1 := hPR.2.1.1 i
  have h2 := hRQ.2.1.1 i
  rw [← hPR.1] at h2
  have habs : |R.uCoord i - P.uCoord i| ≤ |Q.uCoord i - P.uCoord i| := by
    cases hci : P.chamber i
    · rw [chamberSign_false P.chamber i hci, neg_one_mul] at h1 h2
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
    · rw [chamberSign_true P.chamber i hci, one_mul] at h1 h2
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
  exact le_trans habs (Int.natCast_natAbs _ ▸ Int.ofNat_le.mpr
    (Finset.single_le_sum (f := fun j : Fin p ↦ (Q.uCoord j - P.uCoord j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)))

/-- Two distinct regular intermediate $U(p, q + 1)$ discrete series force $2 \le m^{(2)}$. -/
theorem two_le_corankTwoBranchMult {p q : ℕ} {P : HCParam p (q + 2)} {Q : HCParam p q}
    {R₁ R₂ : HCParam p (q + 1)} (hP : IsRegularHC P) (hQ : IsRegularHC Q)
    (hR₁ : IsRegularHC R₁) (hR₂ : IsRegularHC R₂) (hne : R₁ ≠ R₂)
    (hPR₁ : SignedHCInterlaces P R₁) (hR₁Q : SignedHCInterlaces R₁ Q)
    (hPR₂ : SignedHCInterlaces P R₂) (hR₂Q : SignedHCInterlaces R₂ Q) :
    2 ≤ corankTwoBranchMult P Q := by
  have hsub : ({R₁, R₂} : Finset (HCParam p (q + 1))) ⊆
      truncatedBranchFinset P (corankTwoCutoff P Q) := fun R hR ↦
    (Finset.mem_insert.mp hR).elim
      (fun h ↦ h ▸ mem_truncatedBranchFinset_corankTwo P Q hR₁ hPR₁ hR₁Q)
      (fun h ↦ Finset.mem_singleton.mp h ▸ mem_truncatedBranchFinset_corankTwo P Q hR₂ hPR₂ hR₂Q)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun R ↦ discreteBranchMult P R * discreteBranchMult R Q)
    hsub (fun _ _ _ ↦ Nat.zero_le _)
  rwa [Finset.sum_pair hne, (discreteBranchMult_eq_one_iff hP hR₁).mpr hPR₁,
    (discreteBranchMult_eq_one_iff hR₁ hQ).mpr hR₁Q,
    (discreteBranchMult_eq_one_iff hP hR₂).mpr hPR₂,
    (discreteBranchMult_eq_one_iff hR₂ hQ).mpr hR₂Q] at hle

/-! ### 8. Multi-Dimensional Ground Realizations and Sharpness Counterexamples -/

/-- Closed holomorphic Blattner minimal $K_G$-type record on $G = U(2, 3)$. -/
def holoBlattner23 : BlattnerWeight 2 3 := ⟨![9, 7], ![2, 1, 0], holoChamber 2⟩

/-- Closed antiholomorphic Blattner minimal $K_G$-type record on $G = U(2, 3)$. -/
def antiBlattner23 : BlattnerWeight 2 3 := ⟨![-7, -9], ![0, -1, -2], antiHoloChamber 2⟩

/-- Closed holomorphic Blattner minimal $K_H$-type record on $H = U(2, 2)$. -/
def holoBlattner22 : BlattnerWeight 2 2 := ⟨![10, 8], ![2, 1], holoChamber 2⟩

/-- Closed antiholomorphic Blattner minimal $K_H$-type record on $H = U(2, 2)$. -/
def antiBlattner22 : BlattnerWeight 2 2 := ⟨![-8, -10], ![0, -1], antiHoloChamber 2⟩

/-- Closed holomorphic Harish-Chandra source parameter on $G = U(2, 3)$. -/
def holoSource23 : HCParam 2 3 := toHCParam holoBlattner23

/-- Closed antiholomorphic Harish-Chandra source parameter on $G = U(2, 3)$. -/
def antiSource23 : HCParam 2 3 := toHCParam antiBlattner23

/-- Closed holomorphic Harish-Chandra target parameter on $H = U(2, 2)$. -/
def holoTarget22 : HCParam 2 2 := toHCParam holoBlattner22

/-- Closed antiholomorphic Harish-Chandra target parameter on $H = U(2, 2)$. -/
def antiTarget22 : HCParam 2 2 := toHCParam antiBlattner22

/-- Closed mixed split-chamber source parameter on $G = U(3, 3)$ in `splitChamber 3 1`. -/
def splitSource33 : HCParam 3 3 := ⟨![12, -8, -12], ![5, 1, -3], splitChamber 3 1⟩

/-- Closed mixed split-chamber target parameter on $H = U(3, 2)$ in `splitChamber 3 1`. -/
def splitTarget32 : HCParam 3 2 := ⟨![15, -9, -15], ![3, -1], splitChamber 3 1⟩

/-- Closed non-interlacing regular holomorphic target parameter on $H = U(2, 2)$. -/
def nonInterlaceTarget22 : HCParam 2 2 := toHCParam ⟨![12, 10], ![2, 1], holoChamber 2⟩

/-- Closed holomorphic source parameter on $U(2, 4)$ for corank-two branching. -/
def corankTwoSource24 : HCParam 2 4 := toHCParam ⟨![10, 8], ![2, 1, 0, -1], holoChamber 2⟩

/-- Closed holomorphic target parameter on $U(2, 2)$ for corank-two branching. -/
def corankTwoTarget22 : HCParam 2 2 := toHCParam ⟨![10, 8], ![2, 0], holoChamber 2⟩

/-- First regular intermediate parameter on $U(2, 3)$ with middle $U(3)$-coordinate $4$. -/
def corankTwoMidOne23 : HCParam 2 3 := toHCParam ⟨![10, 8], ![2, 1, 0], holoChamber 2⟩

/-- Second regular intermediate parameter on $U(2, 3)$ with middle $U(3)$-coordinate $2$. -/
def corankTwoMidTwo23 : HCParam 2 3 := toHCParam ⟨![10, 8], ![2, 0, 0], holoChamber 2⟩

/-- Regularity of the four ground Harish-Chandra parameters on $U(2, 3)$ and $U(2, 2)$. -/
theorem isRegularHC_ground22 :
    IsRegularHC holoSource23 ∧ IsRegularHC antiSource23 ∧
      IsRegularHC holoTarget22 ∧ IsRegularHC antiTarget22 := by decide

/-- Compact dominance of the four ground Blattner minimal $K$-type records. -/
theorem isDominantBlattner_ground22 :
    IsDominantBlattner holoBlattner23 ∧ IsDominantBlattner antiBlattner23 ∧
      IsDominantBlattner holoBlattner22 ∧ IsDominantBlattner antiBlattner22 :=
  ⟨isDominantBlattner_of_const (fun _ _ ↦ rfl) isRegularHC_ground22.1,
   isDominantBlattner_of_const (fun _ _ ↦ rfl) isRegularHC_ground22.2.1,
   isDominantBlattner_of_const (fun _ _ ↦ rfl) isRegularHC_ground22.2.2.1,
   isDominantBlattner_of_const (fun _ _ ↦ rfl) isRegularHC_ground22.2.2.2⟩

/-- Signed Harish-Chandra interlacing of the ground holomorphic and antiholomorphic pairs. -/
theorem signedHCInterlaces_ground22 :
    SignedHCInterlaces holoSource23 holoTarget22 ∧
      SignedHCInterlaces antiSource23 antiTarget22 := by decide

/-- Upward and downward Pieri interlacing of the ground minimal $K$-type weights on $U(2)$. -/
theorem pieri_ground22 :
    UpwardPieri holoBlattner23.uWeight holoBlattner22.uWeight ∧
      DownwardPieri antiBlattner23.uWeight antiBlattner22.uWeight :=
  ⟨(signedUInterlaces_holo_iff holoBlattner23 holoBlattner22 rfl rfl
      isDominantBlattner_ground22.2.2.1.1).mp signedHCInterlaces_ground22.1.2.1,
   (signedUInterlaces_antiHolo_iff antiBlattner23 antiBlattner22 rfl rfl
      isDominantBlattner_ground22.2.1.1).mp signedHCInterlaces_ground22.2.2.1⟩

/-- Multiplicity one and complex Bessel dimension one for `(holoSource23, holoTarget22)`. -/
theorem discreteBranchMult_holo22_eq_one :
    discreteBranchMult holoSource23 holoTarget22 = 1 ∧
      Module.finrank ℂ (besselHomSubmodule ℂ holoSource23 holoTarget22) = 1 := by
  have hm := (discreteBranchMult_eq_one_iff isRegularHC_ground22.1 isRegularHC_ground22.2.2.1).mpr
    signedHCInterlaces_ground22.1
  exact ⟨hm, (finrank_besselHom_eq_mult ℂ isRegularHC_ground22.1
    isRegularHC_ground22.2.2.1).trans hm⟩

/-- Multiplicity one and Bessel dimension one in `splitChamber 3 1` on $U(3, 3)$ and $U(3, 2)$. -/
theorem discreteBranchMult_split32_eq_one :
    IsRegularHC splitSource33 ∧ IsRegularHC splitTarget32 ∧
      discreteBranchMult splitSource33 splitTarget32 = 1 ∧
      Module.finrank ℂ (besselHomSubmodule ℂ splitSource33 splitTarget32) = 1 := by
  have hP : IsRegularHC splitSource33 := by decide
  have hQ : IsRegularHC splitTarget32 := by decide
  have hm := (discreteBranchMult_eq_one_iff hP hQ).mpr (by decide)
  exact ⟨hP, hQ, hm, (finrank_besselHom_eq_mult ℂ hP hQ).trans hm⟩

/-- Quadratic Casimir evaluations and strict eigenvalue separation on ground representations. -/
theorem casimirQuad_ground_separation :
    casimirQuad holoSource23 = 396 ∧
      casimirQuad holoTarget22 = 568 ∧
      casimirQuad holoTarget22 < casimirQuad nonInterlaceTarget22 := by decide

/-- **Sharpness Counterexample (i) (Non-Interlacing Regular Holomorphic Pair)**: nontrivial Weyl
sign cancellation ($1 - 1 = 0$) yields `discreteBranchMult = 0` and `besselHomSubmodule ℂ = ⊥`. -/
theorem sharpness_nonInterlace_holo22 :
    IsRegularHC nonInterlaceTarget22 ∧
      leviBlattnerMatrix holoSource23.chamber
        holoSource23.uCoord nonInterlaceTarget22.uCoord 0 1 = 1 ∧
      discreteBranchMult holoSource23 nonInterlaceTarget22 = 0 ∧
      besselHomSubmodule ℂ holoSource23 nonInterlaceTarget22 = ⊥ := by
  have hQ : IsRegularHC nonInterlaceTarget22 := by decide
  have hnot : ¬ SignedHCInterlaces holoSource23 nonInterlaceTarget22 := by decide
  exact ⟨hQ, by decide, (discreteBranchMult_eq_zero_iff isRegularHC_ground22.1 hQ).mpr hnot,
    besselHomSubmodule_eq_bot ℂ holoSource23 hQ hnot⟩

/-- **Sharpness Counterexample (ii) (Corank-Two Multiplicity Failure)**: both intermediate
discrete series `corankTwoMidOne23` and `corankTwoMidTwo23` occur with multiplicity $1$, forcing
$2 \le \mathrm{corankTwoBranchMult}$. -/
theorem sharpness_corankTwo_mult_ge_two :
    discreteBranchMult corankTwoSource24 corankTwoMidOne23 = 1 ∧
      discreteBranchMult corankTwoSource24 corankTwoMidTwo23 = 1 ∧
      2 ≤ corankTwoBranchMult corankTwoSource24 corankTwoTarget22 :=
  ⟨(discreteBranchMult_eq_one_iff (by decide) (by decide)).mpr (by decide),
   (discreteBranchMult_eq_one_iff (by decide) (by decide)).mpr (by decide),
   two_le_corankTwoBranchMult (R₁ := corankTwoMidOne23) (R₂ := corankTwoMidTwo23)
     (by decide) (by decide) (by decide) (by decide) (by decide)
     (by decide) (by decide) (by decide) (by decide)⟩

/-- **Sharpness Counterexample (iii) (Incompatible Discretely Decomposable Chambers)**:
chamber mismatch between `holoChamber 2` and `antiHoloChamber 2` forces `discreteBranchMult = 0`
and `besselHomSubmodule ℂ = ⊥`. -/
theorem sharpness_chamberMismatch_22 :
    discreteBranchMult holoSource23 antiTarget22 = 0 ∧
      besselHomSubmodule ℂ holoSource23 antiTarget22 = ⊥ ∧
      Module.finrank ℂ (besselHomSubmodule ℂ holoSource23 antiTarget22) = 0 := by
  have hnot : ¬ SignedHCInterlaces holoSource23 antiTarget22 := by decide
  have hm := (discreteBranchMult_eq_zero_iff isRegularHC_ground22.1
    isRegularHC_ground22.2.2.2).mpr hnot
  exact ⟨hm, besselHomSubmodule_eq_bot ℂ holoSource23 isRegularHC_ground22.2.2.2 hnot,
    (finrank_besselHom_eq_mult ℂ isRegularHC_ground22.1 isRegularHC_ground22.2.2.2).trans hm⟩

end RepresentationTheory.RealReductive.DiscreteBranchMult
