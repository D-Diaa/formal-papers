module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Knapp–Stein–Zuckerman Elementary Abelian R-Groups and Commutant Splitting for U(p, q)

This module develops the algebraic and harmonic-analytic structure of Knapp–Stein–Zuckerman
elementary abelian two-group R-groups, commutant convolution algebras, Fourier-character
isomorphisms, primitive central orthogonal idempotents, and archimedean Langlands component
matching for real indefinite unitary groups `U(p, q)` (Knapp–Stein 1971 and 1980,
Knapp–Zuckerman 1982 Theorem 13.4, and Knapp 1986 Chapter XIV Theorem 14.93).

## Mathematical overview

1. **Cuspidal Levi parameters and Plancherel root dichotomy on `U(p, q)`**:
   `CuspidalLevi k d` records the core Harish-Chandra weights, discrete characters `m_j ∈ ℤ`, and
   continuous parameters `ν_j ∈ ℚ`, with `shortRootFactor`, `longRootFactor`, `plancherelFactor`,
   `IsGoodRoot`, `IsActiveRoot`, and direct-sum splitting `stabilizer_decomp` (`goodProj`,
   `activeProj`).
2. **Elementary abelian two-group `Fin c → ZMod 2` and sign character orthogonality**:
   Over `Fin c → ZMod 2` (`rgroup_card_eq_two_pow`, `rgroup_card_pos`, `rgroup_add_self`),
   `rgroupGen`, `signPairing`, and `signChar` satisfy `signChar_add_right`, `signPairing_nondeg`,
   `sum_signChar_eq`, `signChar_orthog`, `signChar_dual_orthog`, and `signChar_injective`.
3. **Commutant convolution algebra, Fourier isomorphism, and primitive idempotents**:
   Convolution `commutantConv` with unit `commutantDelta c 0` satisfies `fourierEval_conv` and
   `fourierEquiv` (`fourierInv`) over `[Field K] [CharZero K]`. The idempotents `primIdem c chi`
   satisfy `primIdem_conv_self`, `primIdem_conv_ne`, `sum_primIdem_eq_delta`,
   `linearIndependent_primIdem`, `span_primIdem_eq_top`, `primIdemBasis`, and
   `eq_primIdem_of_isPrimIdem` (`IsPrimIdem`).
4. **Archimedean Langlands component groups, Vogan fibers, and unique Bessel selection**:
   For `LanglandsParam c d r`, `leviCompEmbed`, `vogan_comp_card_eq`, `rgroupQuotMap`, and
   `rgroupSectMap` form a split exact sequence preserving `innerFormSign` on `diagCenterElem`, with
   unique Bessel selection `existsUnique_besselMember`.
5. **Multi-rank rational realizations (`c = 0, 1, 2, 3`) and sharpness counterexamples**:
   Ground parameters `leviGeneric`, `leviGood`, `leviRankOne`, `leviRankTwo`, `leviRankThree`,
   matrix intertwiners `u22MatRep` and `u22ProjMat`, characteristic-two `charTwo_two_pow_zero` and
   `modTwoAug`, and non-commuting `reflSignMat` and `reflSwapMat` in `M_2(ℚ)`.
-/

@[expose] public section

open scoped BigOperators

namespace RepresentationTheory.RealReductive.UnitaryRgroupSplit

/-! ### 1. Cuspidal Levi Parameters and Plancherel Root Dichotomy on `U(p, q)` -/

/-- Inducing parameters for a cuspidal parabolic subgroup `P = M A N` of `U(p, q)` with `k`
split `GL_1(ℂ)` hyperbolic planes and an elliptic core of compact rank `d`. -/
structure CuspidalLevi (k d : ℕ) where
  /-- Positive Hermitian signature `p` of the ambient unitary group `U(p, q)`. -/
  sigPos : ℕ
  /-- Negative Hermitian signature `q` of the ambient unitary group `U(p, q)`. -/
  sigNeg : ℕ
  /-- Shifted integer Harish-Chandra weights of the discrete series core on `U(p - k, q - k)`. -/
  coreWeight : Fin d → ℤ
  /-- Discrete angular characters `m_j ∈ ℤ` on the `k` split `GL_1(ℂ)` Levi factors. -/
  discChar : Fin k → ℤ
  /-- Rational continuous real parameters `ν_j ∈ ℚ` on the `k` split `GL_1(ℂ)` Levi factors. -/
  contParam : Fin k → ℚ

/-- Total Hermitian rank `N = p + q` of the ambient real unitary group `U(p, q)`. -/
def totalRank {k d : ℕ} (L : CuspidalLevi k d) : ℕ := L.sigPos + L.sigNeg

/-- Structural signature and regular-core condition for a cuspidal Levi subgroup of `U(p, q)`:
`k ≤ p`, `k ≤ q`, core rank `d = (p - k) + (q - k)`, and pairwise distinct core weights. -/
def IsCuspidalLevi {k d : ℕ} (L : CuspidalLevi k d) : Prop :=
  k ≤ L.sigPos ∧ k ≤ L.sigNeg ∧ d = (L.sigPos - k) + (L.sigNeg - k) ∧
    Function.Injective L.coreWeight

/-- Harish-Chandra parity alignment `ℓ_r ≡ p + q - 1 (mod 2)` on all elliptic core weights. -/
def IsCoreAligned {k d : ℕ} (L : CuspidalLevi k d) : Prop :=
  ∀ r : Fin d, (L.coreWeight r + (totalRank L : ℤ)) % 2 ≠ 0

/-- Pairwise distinctness of the discrete `GL_1(ℂ)` angular characters `m_j`. -/
def IsDistinctChar {k d : ℕ} (L : CuspidalLevi k d) : Prop := Function.Injective L.discChar

/-- Ambient rank recovery `(p - k) + (q - k) + 2k = p + q` for any cuspidal Levi parameter. -/
theorem cuspidalLevi_rank_sum {k d : ℕ} {L : CuspidalLevi k d} (hL : IsCuspidalLevi L) :
    d + 2 * k = totalRank L := by
  rcases hL with ⟨hkp, hkq, hd, _⟩
  unfold totalRank
  omega

/-- Algebraic short-root Plancherel factor `∏_r ((m_j - ℓ_r)^2 + ν_j^2)` along plane `j`. -/
def shortRootFactor {k d : ℕ} (L : CuspidalLevi k d) (j : Fin k) : ℚ :=
  ∏ r : Fin d, (((L.discChar j - L.coreWeight r : ℤ) : ℚ) ^ 2 + (L.contParam j) ^ 2)

/-- Algebraic long-root parity Plancherel factor along plane `j`, vanishing at `ν_j = 0`
precisely when `m_j ≡ p + q (mod 2)` and equal to `1 + ν_j^2` when `m_j ≡ p + q - 1 (mod 2)`. -/
def longRootFactor {k d : ℕ} (L : CuspidalLevi k d) (j : Fin k) : ℚ :=
  if (L.discChar j + (totalRank L : ℤ)) % 2 = 0 then
    (L.contParam j) ^ 2
  else
    1 + (L.contParam j) ^ 2

/-- Combined rank-one algebraic Plancherel factor along the `j`-th reduced real root `2 e_j`. -/
def plancherelFactor {k d : ℕ} (L : CuspidalLevi k d) (j : Fin k) : ℚ :=
  shortRootFactor L j * longRootFactor L j

/-- Nonnegativity of `shortRootFactor`, `longRootFactor`, and `plancherelFactor`. -/
theorem plancherelFactor_nonneg {k d : ℕ} (L : CuspidalLevi k d) (j : Fin k) :
    0 ≤ shortRootFactor L j ∧ 0 ≤ longRootFactor L j ∧ 0 ≤ plancherelFactor L j := by
  have hs : 0 ≤ shortRootFactor L j := Finset.prod_nonneg fun _ _ => by positivity
  have hl : 0 ≤ longRootFactor L j := by
    unfold longRootFactor
    split_ifs
    · positivity
    · positivity
  exact ⟨hs, hl, mul_nonneg hs hl⟩

/-- Strict positivity of `plancherelFactor` whenever the continuous parameter `ν_j` is nonzero. -/
theorem plancherelFactor_pos_of_cont_ne {k d : ℕ} (L : CuspidalLevi k d) (j : Fin k)
    (hnu : L.contParam j ≠ 0) : 0 < plancherelFactor L j := by
  have hnu_sq : 0 < (L.contParam j) ^ 2 := sq_pos_of_ne_zero hnu
  have hshort : 0 < shortRootFactor L j := by
    refine Finset.prod_pos fun r _ => ?_
    have hsq : 0 ≤ (((L.discChar j - L.coreWeight r : ℤ) : ℚ) ^ 2) := sq_nonneg _
    linarith
  have hlong : 0 < longRootFactor L j := by
    unfold longRootFactor
    split_ifs
    · exact hnu_sq
    · linarith
  exact mul_pos hshort hlong

private theorem shortRootFactor_zero_iff {k d : ℕ} (L : CuspidalLevi k d) (j : Fin k)
    (hnu : L.contParam j = 0) :
    shortRootFactor L j = 0 ↔ ∃ r : Fin d, L.discChar j = L.coreWeight r := by
  unfold shortRootFactor
  rw [hnu, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨r, _, hr⟩
    have hsq : (((L.discChar j - L.coreWeight r : ℤ) : ℚ) ^ 2) = 0 := by linarith
    have hint : L.discChar j - L.coreWeight r = 0 := by exact_mod_cast sq_eq_zero_iff.mp hsq
    exact ⟨r, by omega⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, Finset.mem_univ r, ?_⟩
    rw [hr]
    norm_num

/-- Exact vanishing locus of `plancherelFactor`: `ν_j = 0` together with either ambient-parity
alignment `m_j + N ≡ 0 (mod 2)` or collision `m_j = ℓ_r` with an elliptic core weight. -/
theorem plancherelFactor_zero_iff {k d : ℕ} (L : CuspidalLevi k d) (j : Fin k) :
    plancherelFactor L j = 0 ↔
      L.contParam j = 0 ∧
        ((L.discChar j + (totalRank L : ℤ)) % 2 = 0 ∨
          ∃ r : Fin d, L.discChar j = L.coreWeight r) := by
  constructor
  · intro hzero
    by_contra hnot
    by_cases hnu : L.contParam j = 0
    · push Not at hnot
      obtain ⟨hpar, hcore⟩ := hnot hnu
      have hshort_ne : shortRootFactor L j ≠ 0 := by
        intro hs
        obtain ⟨r, hr⟩ := (shortRootFactor_zero_iff L j hnu).mp hs
        exact hcore r hr
      have hlong_ne : longRootFactor L j ≠ 0 := by
        unfold longRootFactor
        simp only [hpar, hnu, ↓reduceIte]
        norm_num
      exact mul_ne_zero hshort_ne hlong_ne hzero
    · exact (ne_of_gt (plancherelFactor_pos_of_cont_ne L j hnu)) hzero
  · rintro ⟨hnu, hpar | hcore⟩
    · unfold plancherelFactor longRootFactor
      simp only [hpar, hnu, ↓reduceIte]
      ring
    · unfold plancherelFactor
      rw [(shortRootFactor_zero_iff L j hnu).mpr hcore, zero_mul]

/-- Knapp–Stein good-root condition `α_j ∈ Δ'_σ`: `ν_j = 0` and `plancherelFactor L j = 0`. -/
def IsGoodRoot {k d : ℕ} (L : CuspidalLevi k d) (j : Fin k) : Prop :=
  L.contParam j = 0 ∧ plancherelFactor L j = 0

/-- Active Knapp–Stein R-group root condition `α_j ∈ Δ(σ, ν) \ Δ'_σ`: `ν_j = 0` and
`plancherelFactor L j ≠ 0`, yielding a non-scalar involutive intertwiner. -/
def IsActiveRoot {k d : ℕ} (L : CuspidalLevi k d) (j : Fin k) : Prop :=
  L.contParam j = 0 ∧ plancherelFactor L j ≠ 0

/-- Arithmetic characterization of active R-group roots: `ν_j = 0`, parity obstruction
`m_j + N ≡ 1 (mod 2)`, and avoidance `m_j ≠ ℓ_r` of every discrete core Harish-Chandra weight. -/
theorem isActiveRoot_iff_parity {k d : ℕ} (L : CuspidalLevi k d) (j : Fin k) :
    IsActiveRoot L j ↔
      L.contParam j = 0 ∧ (L.discChar j + (totalRank L : ℤ)) % 2 ≠ 0 ∧
        ∀ r : Fin d, L.discChar j ≠ L.coreWeight r := by
  unfold IsActiveRoot
  constructor
  · rintro ⟨hnu, hne⟩
    refine ⟨hnu, fun hp => hne ((plancherelFactor_zero_iff L j).mpr ⟨hnu, Or.inl hp⟩), ?_⟩
    exact fun r hr => hne ((plancherelFactor_zero_iff L j).mpr ⟨hnu, Or.inr ⟨r, hr⟩⟩)
  · rintro ⟨hnu, hpar, hcore⟩
    refine ⟨hnu, fun hz => ?_⟩
    obtain ⟨_, hbad | ⟨r, hr⟩⟩ := (plancherelFactor_zero_iff L j).mp hz
    · exact hpar hbad
    · exact hcore r hr

/-- Exhaustive and mutually exclusive dichotomy between good roots and active R-group roots on
every stabilizing sign reflection (`ν_j = 0`). -/
theorem stabilizer_root_dichotomy {k d : ℕ} (L : CuspidalLevi k d) (j : Fin k)
    (hnu : L.contParam j = 0) :
    (IsGoodRoot L j ∨ IsActiveRoot L j) ∧ ¬ (IsGoodRoot L j ∧ IsActiveRoot L j) := by
  refine ⟨?_, fun ⟨⟨_, hz⟩, ⟨_, hnz⟩⟩ => hnz hz⟩
  by_cases hz : plancherelFactor L j = 0
  · exact Or.inl ⟨hnu, hz⟩
  · exact Or.inr ⟨hnu, hz⟩

/-- Decidable finite set of active R-group plane indices in `Fin k`. -/
def activeRootSet {k d : ℕ} (L : CuspidalLevi k d) : Finset (Fin k) :=
  Finset.univ.filter fun j => decide (L.contParam j = 0) && decide (plancherelFactor L j ≠ 0)

/-- Membership in `activeRootSet` coincides with `IsActiveRoot`. -/
@[scoped simp]
theorem mem_activeRootSet_iff {k d : ℕ} (L : CuspidalLevi k d) (j : Fin k) :
    j ∈ activeRootSet L ↔ IsActiveRoot L j := by
  simp [activeRootSet, IsActiveRoot]

/-- Rank `c` of the elementary abelian R-group `R_σ ≃ (ℤ/2ℤ)^c`: number of distinct discrete
characters among active roots in `activeRootSet L`. -/
def rgroupRank {k d : ℕ} (L : CuspidalLevi k d) : ℕ := ((activeRootSet L).image L.discChar).card

/-- When discrete characters are distinct, `rgroupRank L` equals `(activeRootSet L).card`. -/
theorem rgroupRank_eq_card_active {k d : ℕ} {L : CuspidalLevi k d} (hd : IsDistinctChar L) :
    rgroupRank L = (activeRootSet L).card :=
  Finset.card_image_of_injective (activeRootSet L) hd

/-- Sign-reflection stabilizer condition `w ∈ W_sign(σ, ν)` inside `Fin k → ZMod 2`. -/
def IsStabElem {k d : ℕ} (L : CuspidalLevi k d) (w : Fin k → ZMod 2) : Prop :=
  ∀ j : Fin k, w j ≠ 0 → L.contParam j = 0

/-- Membership in the normal good-root reflection subgroup `W'_{σ, ν} ◁ W(σ, ν)`. -/
def IsGoodElem {k d : ℕ} (L : CuspidalLevi k d) (w : Fin k → ZMod 2) : Prop :=
  ∀ j : Fin k, w j ≠ 0 → IsGoodRoot L j

/-- Membership in the complementary active R-group subgroup `R_{σ, ν} ≤ W(σ, ν)`. -/
def IsRgroupElem {k d : ℕ} (L : CuspidalLevi k d) (w : Fin k → ZMod 2) : Prop :=
  ∀ j : Fin k, w j ≠ 0 → IsActiveRoot L j

/-- Coordinate projection of `Fin k → ZMod 2` onto Knapp–Stein good roots `Δ'_σ`. -/
def goodProj {k d : ℕ} (L : CuspidalLevi k d) (w : Fin k → ZMod 2) : Fin k → ZMod 2 :=
  fun j => if decide (L.contParam j = 0 ∧ plancherelFactor L j = 0) then w j else 0

/-- Coordinate projection of `Fin k → ZMod 2` onto active R-group roots `activeRootSet L`. -/
def activeProj {k d : ℕ} (L : CuspidalLevi k d) (w : Fin k → ZMod 2) : Fin k → ZMod 2 :=
  fun j => if j ∈ activeRootSet L then w j else 0

/-- Knapp–Stein direct-sum decomposition `W(σ, ν) = W'_{σ, ν} ⊕ R_{σ, ν}` in `Fin k → ZMod 2`. -/
theorem stabilizer_decomp {k d : ℕ} (L : CuspidalLevi k d) {w : Fin k → ZMod 2}
    (hw : IsStabElem L w) :
    w = goodProj L w + activeProj L w ∧
      IsGoodElem L (goodProj L w) ∧ IsRgroupElem L (activeProj L w) := by
  refine ⟨?_, ?_, ?_⟩
  · ext j
    simp only [Pi.add_apply, goodProj, activeProj]
    by_cases hzj : w j = 0
    · simp [hzj]
    · have hnu : L.contParam j = 0 := hw j hzj
      by_cases hp : plancherelFactor L j = 0
      · have hnotmem : j ∉ activeRootSet L :=
          fun hm => ((mem_activeRootSet_iff L j).mp hm).2 hp
        simp [hnu, hp, hnotmem]
      · simp [hnu, hp, (mem_activeRootSet_iff L j).mpr ⟨hnu, hp⟩]
  · intro j hj
    unfold goodProj at hj
    split_ifs at hj with hdec
    · unfold IsGoodRoot
      exact of_decide_eq_true hdec
    · exact False.elim (hj rfl)
  · intro j hj
    unfold activeProj at hj
    split_ifs at hj with hmem
    · exact (mem_activeRootSet_iff L j).mp hmem
    · exact False.elim (hj rfl)

/-- Trivial intersection `W'_{σ, ν} ∩ R_{σ, ν} = {0}` of the good-root and R-group subgroups. -/
theorem good_inter_rgroup_trivial {k d : ℕ} (L : CuspidalLevi k d) {w : Fin k → ZMod 2}
    (hg : IsGoodElem L w) (hr : IsRgroupElem L w) : w = 0 := by
  ext j
  by_contra hne
  exact (hr j hne).2 (hg j hne).2

/-! ### 2. Elementary Abelian `2`-Group `Fin c → ZMod 2` and Sign Character Orthogonality -/

private theorem zmod_two_dichotomy (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Exact cardinality `2 ^ c` of the elementary abelian R-group `Fin c → ZMod 2`. -/
theorem rgroup_card_eq_two_pow (c : ℕ) : Fintype.card (Fin c → ZMod 2) = 2 ^ c := by
  rw [Fintype.card_fun, ZMod.card 2, Fintype.card_fin]

/-- Nonemptiness `1 ≤ 2 ^ c` of `Fin c → ZMod 2` for every rank `c : ℕ`. -/
theorem rgroup_card_pos (c : ℕ) : 1 ≤ Fintype.card (Fin c → ZMod 2) := by
  rw [rgroup_card_eq_two_pow]
  exact Nat.one_le_two_pow

/-- Exponent-two identity `g + g = 0` on `Fin c → ZMod 2`. -/
@[scoped simp]
theorem rgroup_add_self (c : ℕ) (g : Fin c → ZMod 2) : g + g = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod_two_dichotomy (g i) with h0 | h1
  · rw [h0]
    rfl
  · rw [h1]
    decide

private theorem rgroup_sub_eq_add (c : ℕ) (g h : Fin c → ZMod 2) : g - h = g + h := by
  rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (rgroup_add_self c h)]

/-- Standard `i`-th generator `e_i : Fin c → ZMod 2` taking value `1` at `i` and `0` elsewhere. -/
def rgroupGen (c : ℕ) (i : Fin c) : Fin c → ZMod 2 := Pi.single i 1

/-- Coordinate expansion of any element of `Fin c → ZMod 2` in the generator basis `rgroupGen`. -/
theorem rgroup_sum_gen (c : ℕ) (g : Fin c → ZMod 2) :
    (∑ i : Fin c, g i • rgroupGen c i) = g := by
  ext j
  rw [Finset.sum_apply]
  simp [rgroupGen, Pi.single_apply]

/-- Symmetric `ZMod 2`-valued bilinear pairing `⟨χ, g⟩ = ∑_i χ_i g_i` on `Fin c → ZMod 2`. -/
def signPairing (c : ℕ) (chi g : Fin c → ZMod 2) : ZMod 2 := ∑ i : Fin c, chi i * g i

private theorem signPairing_gen_right (c : ℕ) (chi : Fin c → ZMod 2) (i : Fin c) :
    signPairing c chi (rgroupGen c i) = chi i := by
  simp [signPairing, rgroupGen, Pi.single_apply]

/-- Symmetry and biadditivity of the `ZMod 2` pairing `signPairing`. -/
theorem signPairing_bilin (c : ℕ) (chi1 chi2 g h : Fin c → ZMod 2) :
    signPairing c chi1 g = signPairing c g chi1 ∧
      signPairing c chi1 (g + h) = signPairing c chi1 g + signPairing c chi1 h ∧
      signPairing c (chi1 + chi2) g = signPairing c chi1 g + signPairing c chi2 g := by
  have hcomm : ∀ x y : Fin c → ZMod 2, signPairing c x y = signPairing c y x :=
    fun x y => Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)
  have hright : ∀ x y z : Fin c → ZMod 2,
      signPairing c x (y + z) = signPairing c x y + signPairing c x z := by
    intro x y z
    unfold signPairing
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_add]
  refine ⟨hcomm chi1 g, hright chi1 g h, ?_⟩
  rw [hcomm (chi1 + chi2) g, hright g chi1 chi2, hcomm g chi1, hcomm g chi2]

/-- Nondegeneracy of `signPairing`: equal pairings against all `g` force `χ_1 = χ_2`. -/
theorem signPairing_nondeg (c : ℕ) {chi1 chi2 : Fin c → ZMod 2}
    (h : ∀ g : Fin c → ZMod 2, signPairing c chi1 g = signPairing c chi2 g) : chi1 = chi2 := by
  ext i
  rw [← signPairing_gen_right c chi1 i, ← signPairing_gen_right c chi2 i]
  exact h (rgroupGen c i)

private theorem zmod_two_sign_add {K : Type*} [Ring K] (x y : ZMod 2) :
    (-1 : K) ^ (x + y).val = (-1 : K) ^ x.val * (-1 : K) ^ y.val := by
  rcases zmod_two_dichotomy x with rfl | rfl
  · rcases zmod_two_dichotomy y with rfl | rfl
    · simp
    · simp
  · rcases zmod_two_dichotomy y with rfl | rfl
    · simp
    · have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
      have h1 : (1 : ZMod 2).val = 1 := by decide
      rw [h11, h1]
      simp

private theorem zmod_two_sum_sign {K : Type*} [CommRing K] {α : Type*} (s : Finset α)
    (f : α → ZMod 2) : (-1 : K) ^ (∑ a ∈ s, f a).val = ∏ a ∈ s, (-1 : K) ^ (f a).val := by
  classical
  refine Finset.induction_on s (by simp) fun a t hat ih => ?_
  rw [Finset.sum_insert hat, zmod_two_sign_add, Finset.prod_insert hat, ih]

/-- Sign character `ε_χ(g) = (-1)^{⟨χ, g⟩.val} ∈ K` of `Fin c → ZMod 2`. -/
def signChar {K : Type*} [Ring K] (c : ℕ) (chi g : Fin c → ZMod 2) : K :=
  (-1 : K) ^ (signPairing c chi g).val

private theorem signChar_zero_right {K : Type*} [Ring K] (c : ℕ) (chi : Fin c → ZMod 2) :
    signChar (K := K) c chi 0 = 1 := by simp [signChar, signPairing]

/-- Pontryagin symmetry `ε_χ(g) = ε_g(χ)` of `signChar`. -/
theorem signChar_symm {K : Type*} [Ring K] (c : ℕ) (chi g : Fin c → ZMod 2) :
    signChar (K := K) c chi g = signChar (K := K) c g chi := by
  unfold signChar
  rw [(signPairing_bilin c chi 0 g 0).1]

/-- Exact group character multiplicativity `ε_χ(g + h) = ε_χ(g) ε_χ(h)`. -/
theorem signChar_add_right {K : Type*} [Ring K] (c : ℕ) (chi g h : Fin c → ZMod 2) :
    signChar (K := K) c chi (g + h) = signChar (K := K) c chi g * signChar (K := K) c chi h := by
  unfold signChar
  rw [(signPairing_bilin c chi 0 g h).2.1]
  exact zmod_two_sign_add (signPairing c chi g) (signPairing c chi h)

/-- Dual character multiplicativity `ε_{χ_1 + χ_2}(g) = ε_{χ_1}(g) ε_{χ_2}(g)`. -/
theorem signChar_add_left {K : Type*} [Ring K] (c : ℕ) (chi1 chi2 g : Fin c → ZMod 2) :
    signChar (K := K) c (chi1 + chi2) g =
      signChar (K := K) c chi1 g * signChar (K := K) c chi2 g := by
  unfold signChar
  rw [(signPairing_bilin c chi1 chi2 g 0).2.2]
  exact zmod_two_sign_add (signPairing c chi1 g) (signPairing c chi2 g)

/-- Involutive square `ε_χ(g) * ε_χ(g) = 1` and unit invertibility `IsUnit (ε_χ(g))`. -/
theorem signChar_mul_self_isUnit {K : Type*} [CommRing K] (c : ℕ) (chi g : Fin c → ZMod 2) :
    signChar (K := K) c chi g * signChar (K := K) c chi g = 1 ∧
      IsUnit (signChar (K := K) c chi g) := by
  have hsq : signChar (K := K) c chi g * signChar (K := K) c chi g = 1 := by
    rw [← signChar_add_right, rgroup_add_self, signChar_zero_right]
  exact ⟨hsq, ⟨⟨signChar c chi g, signChar c chi g, hsq, hsq⟩, rfl⟩⟩

private theorem zmod_two_coord_sum {K : Type*} [CommRing K] (x : ZMod 2) :
    (∑ y : ZMod 2, (-1 : K) ^ (x * y).val) = if x = 0 then 2 else 0 := by
  rcases zmod_two_dichotomy x with rfl | rfl
  · simp only [↓reduceIte, zero_mul, ZMod.val_zero, pow_zero]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card 2]
    norm_num
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h1val : (1 : ZMod 2).val = 1 := by decide
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    simp only [h10, ↓reduceIte, one_mul]
    rw [huniv, Finset.sum_pair h01, ZMod.val_zero, h1val]
    ring

/-- Character summation formula `∑_g ε_χ(g) = 2^c` if `χ = 0` and `0` otherwise. -/
theorem sum_signChar_eq {K : Type*} [CommRing K] (c : ℕ) (chi : Fin c → ZMod 2) :
    (∑ g : Fin c → ZMod 2, signChar (K := K) c chi g) = if chi = 0 then (2 : K) ^ c else 0 := by
  have hfact :
      (∑ g : Fin c → ZMod 2, signChar (K := K) c chi g) =
        ∏ i : Fin c, ∑ y : ZMod 2, (-1 : K) ^ (chi i * y).val := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun g _ => zmod_two_sum_sign Finset.univ fun i => chi i * g i
  rw [hfact]
  by_cases hchi : chi = 0
  · subst hchi
    simp only [↓reduceIte, Pi.zero_apply, zmod_two_coord_sum]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hchi, ↓reduceIte]
    have hex : ∃ i : Fin c, chi i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hchi (funext hall)
    rcases hex with ⟨i0, hi0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [zmod_two_coord_sum, hi0])

/-- Exact character orthogonality `∑_g ε_{χ_1}(g) ε_{χ_2}(g) = 2^c δ_{χ_1, χ_2}` in `K`. -/
theorem signChar_orthog {K : Type*} [CommRing K] (c : ℕ) (chi1 chi2 : Fin c → ZMod 2) :
    (∑ g : Fin c → ZMod 2, signChar (K := K) c chi1 g * signChar (K := K) c chi2 g) =
      if chi1 = chi2 then (2 : K) ^ c else 0 := by
  have hmerge :
      (∑ g : Fin c → ZMod 2, signChar (K := K) c chi1 g * signChar (K := K) c chi2 g) =
        ∑ g : Fin c → ZMod 2, signChar (K := K) c (chi1 + chi2) g :=
    Finset.sum_congr rfl fun g _ => (signChar_add_left c chi1 chi2 g).symm
  rw [hmerge, sum_signChar_eq]
  have heq : (chi1 + chi2 = 0) ↔ (chi1 = chi2) := by rw [← rgroup_sub_eq_add, sub_eq_zero]
  by_cases h : chi1 = chi2
  · subst h
    simp
  · simp [h, mt heq.mp h]

/-- Dual character orthogonality `∑_χ ε_χ(g_1) ε_χ(g_2) = 2^c δ_{g_1, g_2}` in `K`. -/
theorem signChar_dual_orthog {K : Type*} [CommRing K] (c : ℕ) (g1 g2 : Fin c → ZMod 2) :
    (∑ chi : Fin c → ZMod 2, signChar (K := K) c chi g1 * signChar (K := K) c chi g2) =
      if g1 = g2 then (2 : K) ^ c else 0 := by
  have hsymm :
      (∑ chi : Fin c → ZMod 2, signChar (K := K) c chi g1 * signChar (K := K) c chi g2) =
        ∑ chi : Fin c → ZMod 2, signChar (K := K) c g1 chi * signChar (K := K) c g2 chi := by
    refine Finset.sum_congr rfl fun chi _ => ?_
    rw [signChar_symm c chi g1, signChar_symm c chi g2]
  rw [hsymm]
  exact signChar_orthog c g1 g2

private theorem two_pow_ne_zero {K : Type*} [Field K] [CharZero K] (c : ℕ) : ((2 : K) ^ c) ≠ 0 :=
  pow_ne_zero c two_ne_zero

/-- Injectivity of `χ ↦ ε_χ` over any field `K` of characteristic zero (`|Irr(R_σ)| = 2^c`). -/
theorem signChar_injective {K : Type*} [Field K] [CharZero K] (c : ℕ) :
    Function.Injective (signChar (K := K) c) := by
  intro chi1 chi2 hfun
  by_contra hne
  have horth := signChar_orthog (K := K) c chi1 chi2
  simp only [hne, ↓reduceIte] at horth
  have hself :
      (∑ g : Fin c → ZMod 2, signChar (K := K) c chi1 g * signChar (K := K) c chi2 g) =
        (2 : K) ^ c := by
    rw [hfun, signChar_orthog]
    simp
  exact two_pow_ne_zero (K := K) c (hself.symm.trans horth)

/-! ### 3. Commutant Convolution Algebra, Fourier Isomorphism, and Primitive Idempotents -/

/-- Convolution product `(f_1 ⋆ f_2)(g) = ∑_h f_1(h) f_2(g - h)` on `(Fin c → ZMod 2) → K`. -/
def commutantConv {K : Type*} [CommRing K] (c : ℕ)
    (f1 f2 : (Fin c → ZMod 2) → K) : (Fin c → ZMod 2) → K :=
  fun g => ∑ h : Fin c → ZMod 2, f1 h * f2 (g - h)

/-- Delta basis indicator `δ_g : (Fin c → ZMod 2) → K` supported at `g`, with identity `δ_0`. -/
def commutantDelta {K : Type*} [CommRing K] (c : ℕ)
    (g : Fin c → ZMod 2) : (Fin c → ZMod 2) → K :=
  fun x => if x = g then 1 else 0

private theorem commutantDelta_self {K : Type*} [CommRing K] (c : ℕ) (g : Fin c → ZMod 2) :
    commutantDelta (K := K) c g g = 1 := by simp [commutantDelta]

private theorem commutantDelta_ne {K : Type*} [CommRing K] (c : ℕ) {g x : Fin c → ZMod 2}
    (hx : x ≠ g) : commutantDelta (K := K) c g x = 0 := by simp [commutantDelta, hx]

/-- Commutativity `f_1 ⋆ f_2 = f_2 ⋆ f_1` of the R-group commutant convolution algebra. -/
theorem commutantConv_comm {K : Type*} [CommRing K] (c : ℕ)
    (f1 f2 : (Fin c → ZMod 2) → K) : commutantConv c f1 f2 = commutantConv c f2 f1 := by
  ext g
  unfold commutantConv
  rw [← (Equiv.subLeft g).sum_comp (fun h => f2 h * f1 (g - h))]
  refine Finset.sum_congr rfl fun h _ => ?_
  dsimp [Equiv.subLeft]
  rw [sub_sub_self, mul_comm]

/-- Left identity `δ_0 ⋆ f = f` for `commutantConv`. -/
@[scoped simp]
theorem commutantConv_delta_zero_left {K : Type*} [CommRing K] (c : ℕ)
    (f : (Fin c → ZMod 2) → K) : commutantConv c (commutantDelta c 0) f = f := by
  ext g
  simp [commutantConv, commutantDelta]

/-- Group-ring multiplication law `δ_{g_1} ⋆ δ_{g_2} = δ_{g_1 + g_2}` on basis intertwiners. -/
theorem commutantConv_delta_delta {K : Type*} [CommRing K] (c : ℕ) (g1 g2 : Fin c → ZMod 2) :
    commutantConv (K := K) c (commutantDelta c g1) (commutantDelta c g2) =
      commutantDelta c (g1 + g2) := by
  ext x
  unfold commutantConv commutantDelta
  rw [Finset.sum_eq_single g1]
  · simp only [↓reduceIte, one_mul, rgroup_sub_eq_add]
    have heq : (x + g1 = g2) ↔ (x = g1 + g2) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · calc
          x = (x + g1) + g1 := by rw [add_assoc, rgroup_add_self, add_zero]
          _ = g1 + g2 := by rw [h, add_comm]
      · rw [h, add_comm g1 g2, add_assoc, rgroup_add_self, add_zero]
    by_cases hx : x = g1 + g2
    · subst hx
      have hxg : (g1 + g2) + g1 = g2 := by rw [add_comm g1 g2, add_assoc, rgroup_add_self, add_zero]
      simp [hxg]
    · simp [hx, mt heq.mp hx]
  · exact fun h _ hne => by simp [hne]
  · exact fun habs => False.elim (habs (Finset.mem_univ g1))

/-- Associativity `(f_1 ⋆ f_2) ⋆ f_3 = f_1 ⋆ (f_2 ⋆ f_3)` of `commutantConv`. -/
theorem commutantConv_assoc {K : Type*} [CommRing K] (c : ℕ)
    (f1 f2 f3 : (Fin c → ZMod 2) → K) :
    commutantConv c (commutantConv c f1 f2) f3 =
      commutantConv c f1 (commutantConv c f2 f3) := by
  ext g
  unfold commutantConv
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun k => f1 a * f2 (k - a) * f3 (g - k))]
  refine Finset.sum_congr rfl fun b _ => ?_
  change f1 a * f2 (b + a - a) * f3 (g - (b + a)) = f1 a * (f2 b * f3 (g - a - b))
  have hgab : g - (b + a) = g - a - b := by abel
  rw [add_sub_cancel_right, hgab, mul_assoc]

/-- Bilinearity of `commutantConv` in the left argument and expansion in the delta basis. -/
theorem commutantConv_linear_decomp {K : Type*} [CommRing K] (c : ℕ) (a : K)
    (f1 f2 f3 : (Fin c → ZMod 2) → K) :
    commutantConv c (f1 + f2) f3 = commutantConv c f1 f3 + commutantConv c f2 f3 ∧
      commutantConv c (a • f1) f3 = a • commutantConv c f1 f3 ∧
      (∑ g : Fin c → ZMod 2, f1 g • commutantDelta (K := K) c g) = f1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext g
    simp [commutantConv, add_mul, Finset.sum_add_distrib]
  · ext g
    simp [commutantConv, Pi.smul_apply, mul_assoc, Finset.mul_sum]
  · ext x
    rw [Finset.sum_apply]
    simp [commutantDelta]

/-- Fourier-character transform `ℱ(f)(χ) = ∑_g f(g) ε_χ(g)` on `(Fin c → ZMod 2) → K`. -/
def fourierEval {K : Type*} [CommRing K] (c : ℕ)
    (f : (Fin c → ZMod 2) → K) : (Fin c → ZMod 2) → K :=
  fun chi => ∑ g : Fin c → ZMod 2, f g * signChar (K := K) c chi g

/-- `K`-linear map bundling the Fourier-character transform `fourierEval`. -/
def fourierLinear {K : Type*} [CommRing K] (c : ℕ) :
    ((Fin c → ZMod 2) → K) →ₗ[K] ((Fin c → ZMod 2) → K) where
  toFun := fourierEval c
  map_add' f1 f2 := by
    ext chi
    simp [fourierEval, add_mul, Finset.sum_add_distrib]
  map_smul' a f := by
    ext chi
    simp [fourierEval, Pi.smul_apply, mul_assoc, Finset.mul_sum]

private theorem fourierLinear_apply {K : Type*} [CommRing K] (c : ℕ)
    (f : (Fin c → ZMod 2) → K) : fourierLinear c f = fourierEval c f := rfl

/-- Fourier transform of `δ_0` and `δ_g` via `fourierLinear` and `fourierEval`. -/
theorem fourierEval_delta {K : Type*} [CommRing K] (c : ℕ) (g : Fin c → ZMod 2) :
    fourierLinear (K := K) c (commutantDelta c 0) = 1 ∧
      fourierEval (K := K) c (commutantDelta c g) = fun chi => signChar (K := K) c chi g := by
  refine ⟨?_, ?_⟩
  · ext chi
    simp [fourierLinear_apply, fourierEval, commutantDelta, signChar_zero_right]
  · ext chi
    simp [fourierEval, commutantDelta]

/-- Convolution-to-pointwise-multiplication theorem `ℱ(f_1 ⋆ f_2) = ℱ(f_1) * ℱ(f_2)`. -/
theorem fourierEval_conv {K : Type*} [CommRing K] (c : ℕ) (f1 f2 : (Fin c → ZMod 2) → K) :
    fourierEval c (commutantConv c f1 f2) = fourierEval c f1 * fourierEval c f2 := by
  ext chi
  simp only [Pi.mul_apply, fourierEval, commutantConv]
  calc
    (∑ g : Fin c → ZMod 2, (∑ h : Fin c → ZMod 2, f1 h * f2 (g - h)) *
        signChar (K := K) c chi g) =
        ∑ h : Fin c → ZMod 2, ∑ g : Fin c → ZMod 2,
          f1 h * f2 (g - h) * signChar (K := K) c chi g := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ h : Fin c → ZMod 2,
          (f1 h * signChar (K := K) c chi h) *
            ∑ k : Fin c → ZMod 2, f2 k * signChar (K := K) c chi k := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight h)
        (fun g => f1 h * f2 (g - h) * signChar (K := K) c chi g)]
      refine Finset.sum_congr rfl fun k _ => ?_
      change f1 h * f2 (k + h - h) * signChar (K := K) c chi (k + h) =
        f1 h * signChar (K := K) c chi h * (f2 k * signChar (K := K) c chi k)
      rw [add_sub_cancel_right, add_comm k h, signChar_add_right]
      ring
    _ = (∑ h : Fin c → ZMod 2, f1 h * signChar (K := K) c chi h) *
          ∑ k : Fin c → ZMod 2, f2 k * signChar (K := K) c chi k := by rw [← Finset.sum_mul]

/-- Inverse Fourier-character transform `ℱ⁻¹(f̂)(g) = (2^c)⁻¹ ∑_χ f̂(χ) ε_χ(g)` over a field `K`
of characteristic zero. -/
def fourierInv {K : Type*} [Field K] [CharZero K] (c : ℕ)
    (hatf : (Fin c → ZMod 2) → K) : (Fin c → ZMod 2) → K :=
  fun g => ((Units.mk0 ((2 : K) ^ c) (pow_ne_zero c two_ne_zero))⁻¹ : K) *
    ∑ chi : Fin c → ZMod 2, hatf chi * signChar (K := K) c chi g

private theorem fourierInv_eq_smul_eval {K : Type*} [Field K] [CharZero K] (c : ℕ)
    (hatf : (Fin c → ZMod 2) → K) : fourierInv c hatf = ((2 : K) ^ c)⁻¹ • fourierEval c hatf := by
  ext g
  simp only [fourierInv, Units.val_mk0, Pi.smul_apply, smul_eq_mul,
    fourierEval]
  congr 1
  exact Finset.sum_congr rfl fun chi _ => by rw [signChar_symm c chi g]

/-- Exact Fourier inversion `ℱ⁻¹(ℱ(f)) = f` over `[Field K] [CharZero K]`. -/
@[scoped simp]
theorem fourierInv_fourierEval {K : Type*} [Field K] [CharZero K] (c : ℕ)
    (f : (Fin c → ZMod 2) → K) : fourierInv c (fourierEval c f) = f := by
  ext g
  unfold fourierInv fourierEval
  simp only [Units.val_mk0]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner :
      (∑ h : Fin c → ZMod 2,
          ∑ chi : Fin c → ZMod 2, f h * signChar (K := K) c chi h * signChar (K := K) c chi g) =
        (2 : K) ^ c * f g := by
    have hpull :
        (∑ h : Fin c → ZMod 2,
            ∑ chi : Fin c → ZMod 2, f h * signChar (K := K) c chi h * signChar (K := K) c chi g) =
          ∑ h : Fin c → ZMod 2, f h *
            ∑ chi : Fin c → ZMod 2, signChar (K := K) c chi h * signChar (K := K) c chi g := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull]
    simp_rw [signChar_dual_orthog]
    rw [Finset.sum_eq_single g]
    · simp [mul_comm]
    · exact fun h _ hne => by simp [hne]
    · exact fun habs => False.elim (habs (Finset.mem_univ g))
  rw [hinner, inv_mul_cancel_left₀ (two_pow_ne_zero (K := K) c)]

/-- Dual Fourier inversion `ℱ(ℱ⁻¹(f̂)) = f̂` over `[Field K] [CharZero K]`. -/
@[scoped simp]
theorem fourierEval_fourierInv {K : Type*} [Field K] [CharZero K] (c : ℕ)
    (hatf : (Fin c → ZMod 2) → K) : fourierEval c (fourierInv c hatf) = hatf := by
  rw [fourierInv_eq_smul_eval, ← fourierLinear_apply, map_smul, fourierLinear_apply,
    ← fourierInv_eq_smul_eval, fourierInv_fourierEval]

/-- `K`-linear Fourier equivalence `(G_R(c) → K) ≃ₗ[K] (G_R(c) → K)` intertwining group
convolution `commutantConv` with pointwise multiplication over `[Field K] [CharZero K]`. -/
def fourierEquiv {K : Type*} [Field K] [CharZero K] (c : ℕ) :
    ((Fin c → ZMod 2) → K) ≃ₗ[K] ((Fin c → ZMod 2) → K) where
  toLinearMap := fourierLinear c
  invFun := fourierInv c
  left_inv := fourierInv_fourierEval c
  right_inv := fourierEval_fourierInv c

/-- `fourierEquiv` intertwines `(G_R(c) → K, ⋆, δ_0)` with pointwise `(G_R(c) → K, *, 1)`. -/
theorem fourierEquiv_alg_hom {K : Type*} [Field K] [CharZero K] (c : ℕ)
    (f1 f2 : (Fin c → ZMod 2) → K) :
    fourierEquiv c (commutantConv c f1 f2) = fourierEquiv c f1 * fourierEquiv c f2 ∧
      fourierEquiv (K := K) c (commutantDelta c 0) = 1 :=
  ⟨fourierEval_conv c f1 f2, (fourierEval_delta c 0).1⟩

/-- Semisimple reducedness of `K[R_σ]` in characteristic zero: `f ⋆ f = 0 ↔ f = 0`. -/
theorem commutantConv_self_eq_zero_iff {K : Type*} [Field K] [CharZero K] (c : ℕ)
    (f : (Fin c → ZMod 2) → K) : commutantConv c f f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    have hhat : fourierEval c (commutantConv c f f) = 0 := by
      rw [h0]
      ext chi
      simp [fourierEval]
    rw [fourierEval_conv] at hhat
    have hfhat : fourierEval c f = 0 :=
      funext fun chi => mul_self_eq_zero.mp (congr_fun hhat chi)
    rw [← fourierInv_fourierEval c f, hfhat]
    ext g
    simp [fourierInv]
  · intro hf
    rw [hf]
    ext g
    simp [commutantConv]

/-- Primitive central idempotent `e_χ(g) = (2^c)⁻¹ ε_χ(g)` over `[Field K] [CharZero K]`. -/
def primIdem {K : Type*} [Field K] [CharZero K] (c : ℕ)
    (chi : Fin c → ZMod 2) : (Fin c → ZMod 2) → K :=
  fun g => ((Units.mk0 ((2 : K) ^ c) (pow_ne_zero c two_ne_zero))⁻¹ : K) *
    signChar (K := K) c chi g

/-- Exact Fourier spectrum `ℱ(e_χ) = δ_χ` of the primitive idempotent `primIdem c χ`. -/
@[scoped simp]
theorem fourierEval_primIdem {K : Type*} [Field K] [CharZero K] (c : ℕ) (chi : Fin c → ZMod 2) :
    fourierEval c (primIdem (K := K) c chi) = commutantDelta c chi := by
  have heq : primIdem (K := K) c chi = fourierInv c (commutantDelta c chi) := by
    ext g
    simp [primIdem, fourierInv, commutantDelta]
  rw [heq, fourierEval_fourierInv]

/-- Idempotence `e_χ ⋆ e_χ = e_χ` in `(Fin c → ZMod 2) → K`. -/
theorem primIdem_conv_self {K : Type*} [Field K] [CharZero K] (c : ℕ) (chi : Fin c → ZMod 2) :
    commutantConv c (primIdem (K := K) c chi) (primIdem (K := K) c chi) =
      primIdem (K := K) c chi := by
  apply (fourierEquiv (K := K) c).injective
  change fourierEval c (commutantConv c (primIdem c chi) (primIdem c chi)) =
    fourierEval c (primIdem c chi)
  rw [fourierEval_conv, fourierEval_primIdem]
  ext psi
  by_cases h : psi = chi
  · subst h
    simp [commutantDelta]
  · simp [commutantDelta, h]

/-- Pairwise orthogonality `e_{χ_1} ⋆ e_{χ_2} = 0` for distinct characters `χ_1 ≠ χ_2`. -/
theorem primIdem_conv_ne {K : Type*} [Field K] [CharZero K] (c : ℕ)
    {chi1 chi2 : Fin c → ZMod 2} (hne : chi1 ≠ chi2) :
    commutantConv c (primIdem (K := K) c chi1) (primIdem (K := K) c chi2) = 0 := by
  apply (fourierEquiv (K := K) c).injective
  change fourierEval c (commutantConv c (primIdem c chi1) (primIdem c chi2)) = fourierEval c 0
  rw [fourierEval_conv, fourierEval_primIdem, fourierEval_primIdem]
  ext psi
  simp only [Pi.mul_apply, commutantDelta]
  by_cases h1 : psi = chi1
  · subst h1
    simp [hne, fourierEval]
  · simp [h1, fourierEval]

/-- Resolution of the identity `∑_χ e_χ = δ_0` across all `2^c` characters of `R_σ`. -/
theorem sum_primIdem_eq_delta {K : Type*} [Field K] [CharZero K] (c : ℕ) :
    (∑ chi : Fin c → ZMod 2, primIdem (K := K) c chi) = commutantDelta (K := K) c 0 := by
  apply (fourierEquiv (K := K) c).injective
  change fourierLinear c (∑ chi, primIdem c chi) = fourierLinear c (commutantDelta c 0)
  rw [(fourierEval_delta (K := K) c 0).1, map_sum]
  ext psi
  rw [Finset.sum_apply, Pi.one_apply]
  simp [fourierLinear_apply, fourierEval_primIdem, commutantDelta]

/-- Every primitive idempotent `e_χ` is nonzero (`e_χ(0) = (2^c)⁻¹ ≠ 0` and `e_χ ≠ 0`). -/
theorem primIdem_ne_zero {K : Type*} [Field K] [CharZero K] (c : ℕ) (chi : Fin c → ZMod 2) :
    primIdem (K := K) c chi 0 ≠ 0 ∧ primIdem (K := K) c chi ≠ 0 := by
  have h0 : primIdem (K := K) c chi 0 ≠ 0 := by
    unfold primIdem
    simp only [Units.val_mk0, signChar_zero_right, mul_one]
    exact inv_ne_zero (two_pow_ne_zero (K := K) c)
  exact ⟨h0, fun he => h0 (congr_fun he 0)⟩

/-- Eigencharacter intertwiner action `δ_g ⋆ e_χ = ε_χ(g) • e_χ`. -/
theorem delta_conv_primIdem {K : Type*} [Field K] [CharZero K] (c : ℕ) (g chi : Fin c → ZMod 2) :
    commutantConv c (commutantDelta c g) (primIdem (K := K) c chi) =
      signChar (K := K) c chi g • primIdem (K := K) c chi := by
  apply (fourierEquiv (K := K) c).injective
  change fourierEval c (commutantConv c (commutantDelta c g) (primIdem c chi)) =
    fourierLinear c (signChar c chi g • primIdem c chi)
  rw [fourierEval_conv, (fourierEval_delta c g).2, fourierEval_primIdem, map_smul,
    fourierLinear_apply, fourierEval_primIdem]
  ext psi
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, commutantDelta]
  by_cases h : psi = chi
  · subst h
    simp
  · simp [h]

/-- Spectral expansion `f = ∑_χ ℱ(f)(χ) • e_χ` in the primitive idempotent basis. -/
theorem decomp_sum_primIdem {K : Type*} [Field K] [CharZero K] (c : ℕ)
    (f : (Fin c → ZMod 2) → K) :
    (∑ chi : Fin c → ZMod 2, fourierEval c f chi • primIdem (K := K) c chi) = f := by
  apply (fourierEquiv (K := K) c).injective
  change fourierLinear c (∑ chi, fourierEval c f chi • primIdem c chi) = fourierEval c f
  rw [map_sum]
  ext psi
  rw [Finset.sum_apply]
  simp [map_smul, fourierLinear_apply, fourierEval_primIdem, commutantDelta]

/-- `K`-linear independence of the `2^c` primitive idempotents `{e_χ}_{χ ∈ G_R(c)}`. -/
theorem linearIndependent_primIdem {K : Type*} [Field K] [CharZero K] (c : ℕ) :
    LinearIndependent K (primIdem (K := K) c) := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum chi
  have hfour : fourierLinear (K := K) c (∑ psi : Fin c → ZMod 2, coeff psi • primIdem c psi) = 0 :=
    by rw [hsum, map_zero]
  rw [map_sum] at hfour
  have heval := congr_fun hfour chi
  rw [Finset.sum_apply, Pi.zero_apply] at heval
  simpa [map_smul, fourierLinear_apply, fourierEval_primIdem, commutantDelta] using heval

/-- The `2^c` primitive idempotents `{e_χ}` span the entire commutant algebra `(G_R(c) → K)`. -/
theorem span_primIdem_eq_top {K : Type*} [Field K] [CharZero K] (c : ℕ) :
    Submodule.span K (Set.range (primIdem (K := K) c)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [← decomp_sum_primIdem c f]
  exact Submodule.sum_mem _ fun chi _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨chi, rfl⟩)

/-- Canonical `K`-basis of `(Fin c → ZMod 2) → K` formed by `primIdem c`. -/
noncomputable def primIdemBasis {K : Type*} [Field K] [CharZero K] (c : ℕ) :
    Module.Basis (Fin c → ZMod 2) K ((Fin c → ZMod 2) → K) :=
  Module.Basis.mk (linearIndependent_primIdem c) (le_of_eq (span_primIdem_eq_top c).symm)

/-- Coordinate extraction in `primIdemBasis` coincides with `fourierEval`. -/
theorem primIdemBasis_repr {K : Type*} [Field K] [CharZero K] (c : ℕ)
    (f : (Fin c → ZMod 2) → K) (chi : Fin c → ZMod 2) :
    (primIdemBasis (K := K) c).repr f chi = fourierEval c f chi := by
  have hexp :
      (∑ psi : Fin c → ZMod 2, fourierEval c f psi • primIdemBasis (K := K) c psi) = f := by
    simpa [primIdemBasis] using decomp_sum_primIdem c f
  have hrepr := congr_arg (fun x => (primIdemBasis (K := K) c).repr x chi) hexp
  simpa [map_sum, Finsupp.single_apply] using hrepr.symm

/-- Schur multiplicity-one primitive idempotent predicate in `(Fin c → ZMod 2) → K`: nonzero,
idempotent (`e ⋆ e = e`), and generating a one-dimensional principal ideal. -/
def IsPrimIdem {K : Type*} [CommRing K] (c : ℕ) (e : (Fin c → ZMod 2) → K) : Prop :=
  e ≠ 0 ∧ commutantConv c e e = e ∧
    ∀ f : (Fin c → ZMod 2) → K, ∃ a : K, commutantConv c f e = a • e

/-- Every `primIdem c χ` is a Schur multiplicity-one primitive idempotent. -/
theorem isPrimIdem_primIdem {K : Type*} [Field K] [CharZero K] (c : ℕ) (chi : Fin c → ZMod 2) :
    IsPrimIdem c (primIdem (K := K) c chi) := by
  refine ⟨(primIdem_ne_zero c chi).2, primIdem_conv_self c chi,
    fun f => ⟨fourierEval c f chi, ?_⟩⟩
  apply (fourierEquiv (K := K) c).injective
  change fourierEval c (commutantConv c f (primIdem c chi)) =
    fourierLinear c (fourierEval c f chi • primIdem c chi)
  rw [fourierEval_conv, fourierEval_primIdem, map_smul, fourierLinear_apply, fourierEval_primIdem]
  ext psi
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, commutantDelta]
  by_cases h : psi = chi
  · subst h
    simp
  · simp [h]

/-- Complete classification of Schur multiplicity-one primitive idempotents in `K[R_σ]`: every
`e` satisfying `IsPrimIdem c e` equals `primIdem c χ` for a unique character `χ ∈ G_R(c)`. -/
theorem eq_primIdem_of_isPrimIdem {K : Type*} [Field K] [CharZero K] (c : ℕ)
    {e : (Fin c → ZMod 2) → K} (he : IsPrimIdem c e) :
    ∃! chi : Fin c → ZMod 2, e = primIdem (K := K) c chi := by
  rcases he with ⟨hne, hidem, hmin⟩
  have hex : ∃ chi : Fin c → ZMod 2, fourierEval c e chi ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [← fourierInv_fourierEval c e]
    ext g
    simp [fourierInv, hall]
  rcases hex with ⟨chi0, hchi0⟩
  have hsq : fourierEval c e chi0 * fourierEval c e chi0 = fourierEval c e chi0 := by
    have h := congr_fun (fourierEval_conv c e e) chi0
    rw [hidem] at h
    exact h.symm
  have hone : fourierEval c e chi0 = 1 := mul_left_cancel₀ hchi0 (hsq.trans (mul_one _).symm)
  obtain ⟨a, ha⟩ := hmin (primIdem (K := K) c chi0)
  have hfour_a :
      fourierEval c (commutantConv c (primIdem (K := K) c chi0) e) = a • fourierEval c e := by
    rw [ha, ← fourierLinear_apply, map_smul, fourierLinear_apply]
  have ha_eq_one : a = 1 := by
    have h0 := congr_fun hfour_a chi0
    rw [fourierEval_conv, Pi.mul_apply, fourierEval_primIdem, commutantDelta_self,
      Pi.smul_apply, smul_eq_mul, hone, one_mul, mul_one] at h0
    exact h0.symm
  have he_eq : e = primIdem (K := K) c chi0 := by
    apply (fourierEquiv (K := K) c).injective
    change fourierEval c e = fourierEval c (primIdem c chi0)
    ext psi
    rw [fourierEval_primIdem]
    by_cases hpsi : psi = chi0
    · subst hpsi
      rw [commutantDelta_self, hone]
    · have hp := congr_fun hfour_a psi
      rw [fourierEval_conv, Pi.mul_apply, fourierEval_primIdem, commutantDelta_ne c hpsi,
        zero_mul, ha_eq_one, one_smul] at hp
      rw [commutantDelta_ne c hpsi]
      exact hp.symm
  refine ⟨chi0, he_eq, fun psi hpsi_eq => ?_⟩
  have hinj : fourierEval c (primIdem (K := K) c psi) chi0 =
      fourierEval c (primIdem (K := K) c chi0) chi0 := by rw [← hpsi_eq, he_eq]
  rw [fourierEval_primIdem, fourierEval_primIdem, commutantDelta_self] at hinj
  by_contra hne_psi
  rw [commutantDelta_ne c (Ne.symm hne_psi)] at hinj
  exact zero_ne_one hinj

/-- Irreducibility of unitary induction at `c = 0`: the unique primitive idempotent is `δ_0`. -/
theorem primIdem_eq_delta_of_zero {K : Type*} [Field K] [CharZero K] {c : ℕ} (hc : c = 0)
    (chi : Fin c → ZMod 2) : primIdem (K := K) c chi = commutantDelta (K := K) c 0 := by
  have hcard : Fintype.card (Fin c → ZMod 2) = 1 := by rw [rgroup_card_eq_two_pow, hc, pow_zero]
  have hsub : Subsingleton (Fin c → ZMod 2) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hsum := sum_primIdem_eq_delta (K := K) c
  rw [Fintype.sum_subsingleton _ chi] at hsum
  exact hsum

/-! ### 4. Archimedean Langlands Component Groups, Vogan Fibers, and Bessel Selection -/

/-- Archimedean conjugate-self-dual tempered Langlands parameter decomposition for `U(p, q)` into
`d` distinct elliptic core characters, `c` distinct split orthogonal `O_2(ℂ)` self-dual blocks,
and `r` non-self-dual hyperbolic character pairs. -/
structure LanglandsParam (c d r : ℕ) where
  /-- Ambient Hermitian rank `N = d + 2c + 2r` of `U(p, q)`. -/
  ambRank : ℕ
  /-- Distinct discrete elliptic core character indices contributing `O_1(ℂ)^d`. -/
  coreBlock : Fin d → ℤ
  /-- Distinct split self-dual induced character indices contributing `O_2(ℂ)^c`. -/
  splitBlock : Fin c → ℤ
  /-- Nonzero continuous shift parameters on the `r` hyperbolic `GL_1(ℂ)` pairs. -/
  pairShift : Fin r → ℚ

/-- Multiplicity-one distinctness and rank compatibility for `LanglandsParam c d r`. -/
def IsTemperedParam {c d r : ℕ} (P : LanglandsParam c d r) : Prop :=
  P.ambRank = d + 2 * c + 2 * r ∧ Function.Injective P.coreBlock ∧
    Function.Injective P.splitBlock ∧ ∀ (j : Fin c) (i : Fin d), P.splitBlock j ≠ P.coreBlock i

/-- Nonvanishing continuous shift condition on all `r` non-self-dual hyperbolic pairs. -/
def IsRegularShift {c d r : ℕ} (P : LanglandsParam c d r) : Prop := ∀ s : Fin r, P.pairShift s ≠ 0

/-- Canonical embedding `π_0(C_{φ_M}) →+ π_0(C_φ)` of the Levi core component group. -/
def leviCompEmbed (c d : ℕ) : (Fin d → ZMod 2) →+ ((Fin d → ZMod 2) × (Fin c → ZMod 2)) where
  toFun x := (x, 0)
  map_zero' := rfl
  map_add' _ _ := by simp

/-- Relative Knapp–Stein–Langlands quotient homomorphism `π_0(C_φ) →+ R_σ^∧ = (Fin c → ZMod 2)`. -/
def rgroupQuotMap (c d : ℕ) : ((Fin d → ZMod 2) × (Fin c → ZMod 2)) →+ (Fin c → ZMod 2) where
  toFun eta := eta.2
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Canonical splitting section `R_σ^∧ →+ π_0(C_φ)` of `rgroupQuotMap`. -/
def rgroupSectMap (c d : ℕ) : (Fin c → ZMod 2) →+ ((Fin d → ZMod 2) × (Fin c → ZMod 2)) where
  toFun y := (0, y)
  map_zero' := rfl
  map_add' _ _ := by simp

/-- Right-splitting identity `rgroupQuotMap ∘ rgroupSectMap = id`. -/
@[scoped simp]
theorem rgroupQuotMap_comp_sect (c d : ℕ) (y : Fin c → ZMod 2) :
    rgroupQuotMap c d (rgroupSectMap c d y) = y := rfl

/-- Exactness of `0 → π_0(C_{φ_M}) → π_0(C_φ) → R_σ^∧ → 0` at the middle term. -/
theorem exact_vogan_rgroup_seq (c d : ℕ) (eta : (Fin d → ZMod 2) × (Fin c → ZMod 2)) :
    rgroupQuotMap c d eta = 0 ↔ ∃ x : Fin d → ZMod 2, leviCompEmbed c d x = eta := by
  rcases eta with ⟨x, y⟩
  simp only [rgroupQuotMap, leviCompEmbed, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq]
  exact ⟨fun hy => ⟨x, rfl, hy.symm⟩, fun ⟨_, _, hy⟩ => hy.symm⟩

/-- Exact cardinality `2 ^ (d + c)` of the full Vogan centralizer component group. -/
theorem vogan_comp_card_eq (c d : ℕ) :
    Fintype.card ((Fin d → ZMod 2) × (Fin c → ZMod 2)) = 2 ^ (d + c) := by
  rw [Fintype.card_prod, rgroup_card_eq_two_pow, rgroup_card_eq_two_pow, pow_add]

/-- Image `(1, 0)` of `-I_N ∈ Z(GL_N(ℂ))` in `π_0(C_φ)` (`-I_2 ∈ SO_2(ℂ)` on split blocks). -/
def diagCenterElem (c d : ℕ) : (Fin d → ZMod 2) × (Fin c → ZMod 2) := (fun _ => 1, 0)

/-- Pure inner-form signature character `⟨η_core, 1⟩ ∈ ZMod 2` on `diagCenterElem`. -/
def innerFormSign (c d : ℕ) (eta : (Fin d → ZMod 2) × (Fin c → ZMod 2)) : ZMod 2 :=
  signPairing d eta.1 (fun _ => 1)

/-- Triviality of `diagCenterElem` in `R_σ^∧` and invariance of `innerFormSign` under `R_σ^∧`. -/
theorem innerFormSign_sect_invariant (c d : ℕ) (eta0 : Fin d → ZMod 2) (chi : Fin c → ZMod 2) :
    rgroupQuotMap c d (diagCenterElem c d) = 0 ∧
      innerFormSign c d (leviCompEmbed c d eta0 + rgroupSectMap c d chi) =
        signPairing d eta0 (fun _ => 1) :=
  ⟨rfl, by simp [innerFormSign, leviCompEmbed, rgroupSectMap]⟩

/-- Bijection from `Irr(R_σ)` onto the Vogan packet fiber over `η_0` twisted by `twist`. -/
def voganFiberMap (c d : ℕ) (eta0 : Fin d → ZMod 2) (twist : Fin c → ZMod 2) :
    (Fin c → ZMod 2) ≃ { eta : (Fin d → ZMod 2) × (Fin c → ZMod 2) // eta.1 = eta0 } where
  toFun chi := ⟨(eta0, chi + twist), rfl⟩
  invFun p := p.1.2 + twist
  left_inv chi := by simp [add_assoc]
  right_inv p := by
    rcases p with ⟨⟨x, y⟩, hx⟩
    dsimp at hx
    subst hx
    simp [add_assoc]

/-- Fiber coordinate readout and exact `2 ^ c` cardinality of the Vogan packet fiber over `η_0`. -/
theorem voganFiber_card_and_snd (c d : ℕ) (eta0 : Fin d → ZMod 2) (twist chi : Fin c → ZMod 2) :
    ((voganFiberMap c d eta0 twist chi).1).2 = chi + twist ∧
      Fintype.card { eta : (Fin d → ZMod 2) × (Fin c → ZMod 2) // eta.1 = eta0 } = 2 ^ c := by
  refine ⟨rfl, ?_⟩
  rw [← Fintype.card_congr (voganFiberMap c d eta0 0), rgroup_card_eq_two_pow]

/-- Local Bessel/Whittaker genericity condition inside the `2^c`-element Vogan packet fiber. -/
def IsBesselMember (c d : ℕ) (eta0 : Fin d → ZMod 2) (twist chi : Fin c → ZMod 2) : Prop :=
  ((voganFiberMap c d eta0 twist chi).1).2 = 0

/-- Unique local Bessel-model selection inside the `2^c`-element induced tempered packet. -/
theorem existsUnique_besselMember (c d : ℕ) (eta0 : Fin d → ZMod 2) (twist : Fin c → ZMod 2) :
    IsBesselMember c d eta0 twist twist ∧
      ∃! chi : Fin c → ZMod 2, IsBesselMember c d eta0 twist chi := by
  have hself : IsBesselMember c d eta0 twist twist := rgroup_add_self c twist
  refine ⟨hself, twist, hself, fun chi hchi => ?_⟩
  unfold IsBesselMember voganFiberMap at hchi
  dsimp at hchi
  calc
    chi = (chi + twist) + twist := by rw [add_assoc, rgroup_add_self, add_zero]
    _ = twist := by rw [hchi, zero_add]

/-- Primitive commutant idempotent `besselIdem c twist` selecting the Bessel-generic constituent. -/
def besselIdem {K : Type*} [Field K] [CharZero K] (c : ℕ)
    (twist : Fin c → ZMod 2) : (Fin c → ZMod 2) → K := primIdem c twist

/-- Multiplicity-one primitivity and Fourier normalization of `besselIdem`. -/
theorem isPrimIdem_besselIdem {K : Type*} [Field K] [CharZero K] (c : ℕ)
    (twist : Fin c → ZMod 2) :
    IsPrimIdem c (besselIdem (K := K) c twist) ∧
      fourierEval c (besselIdem (K := K) c twist) twist = 1 :=
  ⟨isPrimIdem_primIdem c twist, by rw [besselIdem, fourierEval_primIdem, commutantDelta_self]⟩

/-! ### 5. Multi-Rank Rational Realizations and Sharpness Counterexamples -/

/-- Closed generic cuspidal Levi parameter on `U(4, 2)` (`k = 2, d = 2`) with `ν = (1, 2) ≠ 0`. -/
def leviGeneric : CuspidalLevi 2 2 :=
  { sigPos := 4, sigNeg := 2, coreWeight := ![1, 3], discChar := ![5, 7], contParam := ![1, 2] }

/-- Closed good-root cuspidal Levi parameter on `U(4, 2)` at `ν = (0, 0)` (`rgroupRank = 0`). -/
def leviGood : CuspidalLevi 2 2 :=
  { sigPos := 4, sigNeg := 2, coreWeight := ![1, 3], discChar := ![2, 1], contParam := ![0, 0] }

/-- Closed rank-one R-group cuspidal Levi parameter on `U(4, 2)` (`c = 1`, `2^1 = 2` summands). -/
def leviRankOne : CuspidalLevi 2 2 :=
  { sigPos := 4, sigNeg := 2, coreWeight := ![1, 3], discChar := ![5, 7], contParam := ![0, 1] }

/-- Closed rank-two R-group cuspidal Levi parameter on `U(4, 2)` (`c = 2`, `2^2 = 4` summands). -/
def leviRankTwo : CuspidalLevi 2 2 :=
  { sigPos := 4, sigNeg := 2, coreWeight := ![1, 3], discChar := ![5, 7], contParam := ![0, 0] }

/-- Closed rank-three R-group cuspidal Levi parameter on `U(5, 3)` (`c = 3`, `2^3 = 8` summands). -/
def leviRankThree : CuspidalLevi 3 2 :=
  { sigPos := 5, sigNeg := 3, coreWeight := ![-3, -1], discChar := ![1, 3, 5],
    contParam := ![0, 0, 0] }

/-- Explicit field readout across `leviRankTwo` and `leviGeneric`. -/
theorem leviRankTwo_fields :
    CuspidalLevi.sigPos leviRankTwo = 4 ∧ CuspidalLevi.sigNeg leviRankTwo = 2 ∧
      CuspidalLevi.coreWeight leviRankTwo 0 = 1 ∧ CuspidalLevi.contParam leviGeneric 0 = 1 := by
  decide

/-- Well-formedness, core parity alignment, and character distinctness of `leviRankTwo` and
`leviRankThree`. -/
theorem isCuspidalLevi_rankTwo :
    IsCuspidalLevi leviRankTwo ∧ IsCoreAligned leviRankTwo ∧
      IsDistinctChar leviRankTwo ∧ IsDistinctChar leviRankThree :=
  ⟨⟨by decide, by decide, by decide, StrictMono.injective (by decide)⟩,
    show ∀ r : Fin 2, _ by decide,
    StrictMono.injective (by decide), StrictMono.injective (by decide)⟩

/-- Sharpness at nonzero continuous parameters (`ν ≠ 0`): `plancherelFactor ≠ 0` on both planes
of `leviGeneric`, yet `ν_j ≠ 0` forces `activeRootSet = ∅` and `rgroupRank = 0`. -/
theorem leviGeneric_sharpness :
    plancherelFactor leviGeneric 0 ≠ 0 ∧ plancherelFactor leviGeneric 1 ≠ 0 ∧
      rgroupRank leviGeneric = 0 := by
  have hemp : activeRootSet leviGeneric = ∅ := by
    ext j
    simp only [mem_activeRootSet_iff, IsActiveRoot, Finset.notMem_empty, iff_false, not_and]
    intro hnu
    fin_cases j
    · exact absurd hnu (by norm_num [leviGeneric])
    · exact absurd hnu (by norm_num [leviGeneric])
  refine ⟨ne_of_gt (plancherelFactor_pos_of_cont_ne leviGeneric 0 (by norm_num [leviGeneric])),
    ne_of_gt (plancherelFactor_pos_of_cont_ne leviGeneric 1 (by norm_num [leviGeneric])), ?_⟩
  simp [rgroupRank, hemp]

/-- Sharpness at `ν = 0` under good-root collapse (`α_j ∈ Δ'_σ`): both planes of `leviGood`
satisfy `IsGoodRoot`, forcing `rgroupRank leviGood = 0` and irreducible unitary induction. -/
theorem leviGood_sharpness :
    IsGoodRoot leviGood 0 ∧ IsGoodRoot leviGood 1 ∧ rgroupRank leviGood = 0 := by
  have hg0 : IsGoodRoot leviGood 0 :=
    ⟨rfl, (plancherelFactor_zero_iff leviGood 0).mpr ⟨rfl, Or.inl (by decide)⟩⟩
  have hg1 : IsGoodRoot leviGood 1 :=
    ⟨rfl, (plancherelFactor_zero_iff leviGood 1).mpr ⟨rfl, Or.inr ⟨0, rfl⟩⟩⟩
  have hemp : activeRootSet leviGood = ∅ := by
    ext j
    simp only [mem_activeRootSet_iff, Finset.notMem_empty, iff_false]
    fin_cases j
    · exact fun ha => ha.2 hg0.2
    · exact fun ha => ha.2 hg1.2
  exact ⟨hg0, hg1, by simp [rgroupRank, hemp]⟩

/-- Both planes of `leviRankTwo` are active R-group roots, and `rgroupGen 2 0` stabilizes it. -/
theorem isActiveRoot_rankTwo :
    IsActiveRoot leviRankTwo 0 ∧ IsActiveRoot leviRankTwo 1 ∧
      IsStabElem leviRankTwo (rgroupGen 2 0) := by
  have ha0 : IsActiveRoot leviRankTwo 0 :=
    (isActiveRoot_iff_parity leviRankTwo 0).mpr ⟨rfl, by decide, by decide⟩
  have ha1 : IsActiveRoot leviRankTwo 1 :=
    (isActiveRoot_iff_parity leviRankTwo 1).mpr ⟨rfl, by decide, by decide⟩
  refine ⟨ha0, ha1, fun j _ => ?_⟩
  fin_cases j
  · rfl
  · rfl

/-- Multi-rank active R-group realization (`c = 1, 2, 3`) across `leviRankOne`, `leviRankTwo`,
and `leviRankThree`. -/
theorem leviSplit_ranks :
    rgroupRank leviRankOne = 1 ∧ rgroupRank leviRankTwo = 2 ∧ rgroupRank leviRankThree = 3 := by
  have hset1 : activeRootSet leviRankOne = {0} := by
    ext j
    rw [mem_activeRootSet_iff, isActiveRoot_iff_parity, Finset.mem_singleton]
    fin_cases j
    · exact ⟨fun _ => rfl, fun _ => ⟨rfl, by decide, by decide⟩⟩
    · exact ⟨fun ⟨hnu, _, _⟩ => False.elim (absurd hnu (by norm_num [leviRankOne])),
        fun h10 => False.elim (absurd h10 (by decide))⟩
  have hset2 : activeRootSet leviRankTwo = Finset.univ := by
    ext j
    simp only [mem_activeRootSet_iff, Finset.mem_univ, iff_true]
    fin_cases j
    · exact isActiveRoot_rankTwo.1
    · exact isActiveRoot_rankTwo.2.1
  have hset3 : activeRootSet leviRankThree = Finset.univ := by
    ext j
    simp only [mem_activeRootSet_iff, isActiveRoot_iff_parity, Finset.mem_univ, iff_true]
    fin_cases j
    · exact ⟨rfl, by decide, by decide⟩
    · exact ⟨rfl, by decide, by decide⟩
    · exact ⟨rfl, by decide, by decide⟩
  have hd1 : IsDistinctChar leviRankOne := StrictMono.injective (by decide)
  rw [rgroupRank_eq_card_active hd1, rgroupRank_eq_card_active isCuspidalLevi_rankTwo.2.2.1,
    rgroupRank_eq_card_active isCuspidalLevi_rankTwo.2.2.2, hset1, hset2, hset3]
  decide

/-- Closed tempered Langlands parameter with `c = 2` split self-dual blocks (`ambRank = 10`). -/
def paramRankTwo : LanglandsParam 2 2 2 :=
  { ambRank := 10, coreBlock := ![1, 3], splitBlock := ![5, 7], pairShift := ![1, 2] }

/-- Closed tempered Langlands parameter with `c = 3` split self-dual blocks (`ambRank = 12`). -/
def paramRankThree : LanglandsParam 3 2 2 :=
  { ambRank := 12, coreBlock := ![-3, -1], splitBlock := ![1, 3, 5], pairShift := ![1, 3] }

/-- Explicit field readout for `paramRankTwo` and `paramRankThree`. -/
theorem paramRankTwo_fields :
    LanglandsParam.ambRank paramRankTwo = 10 ∧ LanglandsParam.coreBlock paramRankTwo 0 = 1 ∧
      LanglandsParam.splitBlock paramRankTwo 0 = 5 ∧
      LanglandsParam.pairShift paramRankThree 1 = 3 := by
  norm_num [paramRankTwo, paramRankThree]

/-- Admissibility and regular shift verification for `paramRankTwo`. -/
theorem isTemperedParam_rankTwo :
    IsTemperedParam paramRankTwo ∧ IsRegularShift paramRankTwo := by
  refine ⟨⟨rfl, StrictMono.injective (by decide), StrictMono.injective (by decide), by decide⟩, ?_⟩
  intro s
  fin_cases s
  · norm_num [paramRankTwo]
  · norm_num [paramRankTwo]

/-- Trivial character `(0, 0)` of the rank-two R-group `Fin 2 → ZMod 2`. -/
def charTwoTriv : Fin 2 → ZMod 2 := ![0, 0]

/-- Joint parity character `(1, 1)` of the rank-two R-group `Fin 2 → ZMod 2`. -/
def charTwoPar : Fin 2 → ZMod 2 := ![1, 1]

/-- Closed `1 / 4` and `-1 / 4` evaluations of `primIdem` and Bessel selection at `c = 2`. -/
theorem primIdem_two_eval_quarter :
    primIdem (K := ℚ) 2 charTwoTriv 0 = 1 / 4 ∧
      primIdem (K := ℚ) 2 charTwoPar (rgroupGen 2 0) = -1 / 4 ∧
      primIdem (K := ℚ) 2 charTwoPar charTwoPar = 1 / 4 ∧
      IsBesselMember 2 2 charTwoTriv charTwoPar charTwoPar := by
  refine ⟨?_, ?_, ?_, rgroup_add_self 2 charTwoPar⟩
  · unfold primIdem
    simp only [Units.val_mk0, signChar_zero_right]
    norm_num
  · unfold primIdem signChar
    simp only [Units.val_mk0, signPairing_gen_right]
    have h1 : (1 : ZMod 2).val = 1 := by decide
    change ((2 : ℚ) ^ 2)⁻¹ * (-1 : ℚ) ^ (1 : ZMod 2).val = -1 / 4
    rw [h1]
    norm_num
  · unfold primIdem signChar signPairing charTwoPar
    simp only [Units.val_mk0, Fin.sum_univ_two]
    have h0 : ((1 : ZMod 2) * 1 + 1 * 1).val = 0 := by decide
    change ((2 : ℚ) ^ 2)⁻¹ * (-1 : ℚ) ^ ((1 : ZMod 2) * 1 + 1 * 1).val = 1 / 4
    rw [h0]
    norm_num

/-- Bijection from `Fin 4` onto `Fin 2 → ZMod 2` indexing the four eigenspaces of `U(2, 2)`. -/
def u22CoordMap : Fin 4 ≃ (Fin 2 → ZMod 2) where
  toFun k := ![if k.1 < 2 then 0 else 1, if k.1 % 2 = 0 then 0 else 1]
  invFun chi := ⟨2 * (chi 0).val + (chi 1).val, by
    have h0 : (chi 0).val < 2 := ZMod.val_lt (chi 0)
    have h1 : (chi 1).val < 2 := ZMod.val_lt (chi 1)
    omega⟩
  left_inv := by decide
  right_inv := by decide

/-- Concrete `4 × 4` diagonal rational matrix representation of `R_σ = (Fin 2 → ZMod 2)`. -/
def u22MatRep (g : Fin 2 → ZMod 2) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.diagonal fun k => signChar (K := ℚ) 2 (u22CoordMap k) g

/-- Concrete `4 × 4` rational spectral projector `∑_g e_χ(g) • u22MatRep(g)` for `U(2, 2)`. -/
def u22ProjMat (chi : Fin 2 → ZMod 2) : Matrix (Fin 4) (Fin 4) ℚ :=
  ∑ g : Fin 2 → ZMod 2, primIdem (K := ℚ) 2 chi g • u22MatRep g

/-- Orthogonal involutive intertwiner predicate `M^2 = I` and `Mᵀ M = I` on `M_n(ℚ)`. -/
def IsOrthogInvolut {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  M * M = 1 ∧ M.transpose * M = 1

/-- `u22MatRep` is an orthogonal involutive group homomorphism `(Fin 2 → ZMod 2) → O_4(ℚ)`. -/
theorem u22MatRep_hom_orthog (g h : Fin 2 → ZMod 2) :
    u22MatRep (g + h) = u22MatRep g * u22MatRep h ∧ IsOrthogInvolut (u22MatRep g) := by
  have hsq : u22MatRep g * u22MatRep g = 1 := by
    unfold u22MatRep
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext k
    exact (signChar_mul_self_isUnit 2 (u22CoordMap k) g).1
  refine ⟨?_, hsq, ?_⟩
  · unfold u22MatRep
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext k
    exact signChar_add_right 2 (u22CoordMap k) g h
  · have htr : (u22MatRep g).transpose = u22MatRep g := Matrix.diagonal_transpose _
    rw [htr, hsq]

/-- Explicit diagonal identification `u22ProjMat χ = Matrix.diagonal (δ_{u22CoordMap⁻¹(χ)})`,
giving trace `1` (multiplicity-one constituent) and resolution `∑_χ u22ProjMat χ = I_4`. -/
theorem u22ProjMat_diag_trace (chi : Fin 2 → ZMod 2) :
    u22ProjMat chi = Matrix.diagonal (fun k => if u22CoordMap k = chi then 1 else 0) ∧
      Matrix.trace (u22ProjMat chi) = 1 ∧ (∑ psi : Fin 2 → ZMod 2, u22ProjMat psi) = 1 := by
  have hdiag : u22ProjMat chi =
      Matrix.diagonal (fun k => if u22CoordMap k = chi then 1 else 0) := by
    ext i j
    unfold u22ProjMat u22MatRep
    rw [Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, primIdem,
        Units.val_mk0]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [signChar_orthog 2 chi (u22CoordMap i)]
      by_cases hc : u22CoordMap i = chi
      · rw [hc]
        simp
      · have hne : chi ≠ u22CoordMap i := fun h => hc h.symm
        simp [hc, hne]
    · simp [Matrix.diagonal_apply_ne _ hij]
  refine ⟨hdiag, ?_, ?_⟩
  · rw [hdiag, Matrix.trace_diagonal,
      Equiv.sum_comp u22CoordMap (fun x => if x = chi then (1 : ℚ) else 0)]
    simp
  · unfold u22ProjMat
    rw [Finset.sum_comm]
    have hpull :
        (∑ x : Fin 2 → ZMod 2, ∑ y : Fin 2 → ZMod 2, primIdem (K := ℚ) 2 y x • u22MatRep x) =
          ∑ x : Fin 2 → ZMod 2, (∑ y : Fin 2 → ZMod 2, primIdem (K := ℚ) 2 y x) • u22MatRep x :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_smul.symm
    rw [hpull]
    have hdelta := sum_primIdem_eq_delta (K := ℚ) 2
    rw [Finset.sum_eq_single 0]
    · have h0 : (∑ y : Fin 2 → ZMod 2, primIdem (K := ℚ) 2 y 0) = 1 := by
        rw [← Finset.sum_apply, hdelta, commutantDelta_self]
      rw [h0, one_smul]
      unfold u22MatRep
      rw [← Matrix.diagonal_one]
      congr 1
    · intro g _ hne
      have hg : (∑ y : Fin 2 → ZMod 2, primIdem (K := ℚ) 2 y g) = 0 := by
        rw [← Finset.sum_apply, hdelta, commutantDelta_ne 2 hne]
      rw [hg, zero_smul]
    · exact fun habs => False.elim (habs (Finset.mem_univ 0))

/-- Trivial character `(0, 0, 0)` of the rank-three R-group `Fin 3 → ZMod 2` (`U(3, 3)`). -/
def charThreeTriv : Fin 3 → ZMod 2 := ![0, 0, 0]

/-- Total parity character `(1, 1, 1)` of the rank-three R-group `Fin 3 → ZMod 2` (`U(3, 3)`). -/
def charThreePar : Fin 3 → ZMod 2 := ![1, 1, 1]

/-- Closed rational `1 / 8` and `-1 / 8` idempotent evaluations and orthogonality at `c = 3`. -/
theorem primIdem_three_eval_eighth :
    primIdem (K := ℚ) 3 charThreeTriv 0 = 1 / 8 ∧
      primIdem (K := ℚ) 3 charThreePar (rgroupGen 3 0) = -1 / 8 ∧
      commutantConv 3 (primIdem (K := ℚ) 3 charThreeTriv)
        (primIdem (K := ℚ) 3 charThreePar) = 0 := by
  refine ⟨?_, ?_, primIdem_conv_ne 3 (by decide)⟩
  · unfold primIdem
    simp only [Units.val_mk0, signChar_zero_right]
    norm_num
  · unfold primIdem signChar
    simp only [Units.val_mk0, signPairing_gen_right]
    have h1 : (1 : ZMod 2).val = 1 := by decide
    change ((2 : ℚ) ^ 3)⁻¹ * (-1 : ℚ) ^ (1 : ZMod 2).val = -1 / 8
    rw [h1]
    norm_num

/-- Sharpness counterexample 1 (Characteristic `2`): `(2 : ZMod 2) ^ c = 0` for every `c ≥ 1`. -/
theorem charTwo_two_pow_zero {c : ℕ} (hc : 1 ≤ c) : ((2 : ZMod 2) ^ c) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_pow (Nat.one_le_iff_ne_zero.mp hc)]

/-- Uniform augmentation element `u(g) = 1` in `(Fin c → ZMod 2) → ZMod 2`. -/
def modTwoAug (c : ℕ) : (Fin c → ZMod 2) → ZMod 2 := fun _ => 1

/-- Characteristic-`2` Maschke failure: for `c ≥ 1`, `modTwoAug c` evaluates to `1` at `0` yet
satisfies `modTwoAug c ⋆ modTwoAug c = 0`, refuting semisimplicity when `char(K) = 2`. -/
theorem modTwoAug_nilpotent {c : ℕ} (hc : 1 ≤ c) :
    modTwoAug c 0 = 1 ∧ commutantConv c (modTwoAug c) (modTwoAug c) = 0 := by
  refine ⟨rfl, ?_⟩
  ext g
  unfold commutantConv modTwoAug
  simp only [mul_one, Finset.sum_const, Finset.card_univ, rgroup_card_eq_two_pow, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_one, Pi.zero_apply]
  exact charTwo_two_pow_zero hc

/-- Diagonal reflection intertwiner `diag(1, -1) ∈ O_2(ℚ)` on a duplicated self-dual block. -/
def reflSignMat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![1, -1]

/-- Permutation swap intertwiner `[[0, 1], [1, 0]] ∈ O_2(ℚ)` exchanging two identical blocks. -/
def reflSwapMat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => if i = j then 0 else 1

/-- Sharpness counterexample 3 (Repeated identical self-dual blocks): both `reflSignMat` and
`reflSwapMat` are orthogonal involutions in `O_2(ℚ) ⊂ M_2(ℚ)`, yet fail to commute
(`reflSignMat * reflSwapMat ≠ reflSwapMat * reflSignMat`). -/
theorem repeated_block_noncomm :
    IsOrthogInvolut reflSignMat ∧ IsOrthogInvolut reflSwapMat ∧
      reflSignMat * reflSwapMat ≠ reflSwapMat * reflSignMat := by
  have hsign : reflSignMat * reflSignMat = 1 := by
    ext i j
    by_cases h : i = j
    · subst h
      fin_cases i
      · simp [reflSignMat]
      · simp [reflSignMat]
    · simp [reflSignMat, h]
  have hswap : reflSwapMat * reflSwapMat = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, reflSwapMat, Matrix.of_apply]
    fin_cases i
    · fin_cases j
      · norm_num
      · norm_num
    · fin_cases j
      · norm_num
      · norm_num
  have hswap_tr : reflSwapMat.transpose = reflSwapMat := by
    ext i j
    simp [reflSwapMat, eq_comm]
  refine ⟨⟨hsign, by rw [reflSignMat, Matrix.diagonal_transpose, ← reflSignMat, hsign]⟩,
    ⟨hswap, by rw [hswap_tr, hswap]⟩, ?_⟩
  intro hcomm
  have h01 := congr_fun (congr_fun hcomm 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, reflSignMat, reflSwapMat,
    Matrix.of_apply, Matrix.diagonal_apply] at h01
  norm_num at h01

end RepresentationTheory.RealReductive.UnitaryRgroupSplit
