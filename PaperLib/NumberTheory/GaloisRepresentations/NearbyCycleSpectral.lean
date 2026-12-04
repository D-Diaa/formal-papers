module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rapoport-Zink Nearby Cycle Spectral Sequence and Monodromy-Weight Purity

This module develops the algebraic and weight-theoretic structure of the Rapoport-Zink weight
spectral sequence for strictly semistable unitary Shimura varieties at Iwahori-ramified split
places, following M. Rapoport and Th. Zink (1982), M. Harris and R. Taylor (2001), and
R. Taylor and T. Yoshida (2007).

## Main declarations

- **Iwahori-semistable place parameters and Deligne pure strata**: `IwahoriPlace`,
  `iwahoriAdmissible`, `shimuraDim`, `stratumDim`, `qwUnit`, `stratumIndex`, `summandDeg`,
  `summandTwist`, `rzRange`, `pureWeight`, `weilSqNorm`, `summandWeight`,
  `summandWeight_eq`, `summandWeight_indep_k`, `weilSqNorm_summand_indep_k`,
  `abs_r_le_of_rzRange`, `cohom_deg_q_bounds_of_rzRange`.
- **Bigraded Rapoport-Zink cochain steps and subquotient purity**: `CochainStep`,
  `cochainCond`, `frobEquivStep`, `spectralStepCond`, `kerSubmod`, `imInKer`, `frobOnKer`,
  `inducedFrobE2`, `rangeEquivIm`, `aeval_inducedFrobE2_eq_zero`,
  `finrank_spectralE2_add_range`, `finrank_spectralE2_balance`, `finrank_spectralE2_eq_iff`.
- **Monodromy operator, Frobenius twist commutation, and Hard-Lefschetz symmetry**:
  `monoShiftR`, `monoShiftK`, `MonodromyPair`, `twistRel`, `shiftedEnd`, `frob_comp_mono_pow`,
  `qw_pow_ne_one`, `mono_pow_zero_of_span_eigen`, `GradedLefschetz`, `lefschetzTwist`,
  `primKernel`, `iterMono_bijective`, `lefschetzEquiv`, `eigen_iff_across_iterMono`,
  `filtration_coincides_of_graded`.
- **Concrete examples and sharpness counterexamples**: `elemMat`,
  `rankThreePlace`, `rankFourPlace`, `stepThreeOne`, `stepThreeTwo`, `monoFourOne`,
  `monoFourTwo`, `gradThree`, `unshiftedWeight`, `degenGrad`,
  `sharpness_mismatched_twist`, `sharpness_degenerate_lefschetz`, `sharpness_nondegenerate_d1`.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.NearbyCycleSpectral

section SemistableStrata

/-- Arithmetic parameters at a split place of a CM field where a unitary Shimura variety of
rank `n` has strictly semistable Iwahori reduction over a residue field of size `qw`. -/
structure IwahoriPlace where
  /-- Unitary group rank `n ≥ 2`. -/
  n : ℕ
  /-- Residue field cardinality `q_w ≥ 2` at the split place `w`. -/
  qw : ℕ
  /-- Rational prime `ℓ` of the coefficient field with `ℓ ∤ q_w`. -/
  ell : ℕ

/-- Arithmetic admissibility conditions for an Iwahori-semistable unitary Shimura place: unitary
rank at least `2`, residue cardinality at least `2`, prime `ℓ`, and `gcd(q_w, ℓ) = 1`. -/
def iwahoriAdmissible (p : IwahoriPlace) : Prop :=
  2 ≤ p.n ∧ 2 ≤ p.qw ∧ Nat.Prime p.ell ∧ Nat.Coprime p.qw p.ell

/-- Relative dimension `d = n - 1` of the unitary Shimura variety of rank `n ≥ 1`. -/
def shimuraDim (p : IwahoriPlace) (_hn : 1 ≤ p.n) : ℕ := p.n - 1

/-- Dimension `n - m` of a closed `m`-fold intersection stratum `Y^{(m)}` for `m ≤ n`. -/
def stratumDim (p : IwahoriPlace) (m : ℕ) (_hm : m ≤ p.n) : ℕ := p.n - m

/-- Invertible residue cardinality `q_w ∈ Kˣ` in a characteristic-zero field `K` (`1 ≤ q_w`). -/
def qwUnit (K : Type*) [Field K] [CharZero K] (qw : ℕ) (hq : 1 ≤ qw) : Kˣ :=
  Units.mk0 (qw : K) (Nat.cast_ne_zero.mpr (by omega))

/-- Multiplicity index `m(r, k) = r + 2k + 1` of the closed stratum `Y^{(r + 2k + 1)}` in
`E_1^{-r, q + r}`. -/
def stratumIndex (r k : ℤ) : ℤ := r + 2 * k + 1

/-- Cohomological degree `i(q, r, k) = q - r - 2k` of the `(r, k)`-summand of `E_1^{-r, q + r}`. -/
def summandDeg (q r k : ℤ) : ℤ := q - r - 2 * k

/-- Tate twist parameter `t(r, k) = r + k` (`K(-r - k)`) in `E_1^{-r, q + r}`. -/
def summandTwist (r k : ℤ) : ℤ := r + k

/-- Non-emptiness index range for a Rapoport-Zink summand on a rank-`n` semistable fiber:
`k ≥ max(0, -r)` and `1 ≤ r + 2k + 1 ≤ n`. -/
def rzRange (n : ℕ) (r k : ℤ) : Prop :=
  max 0 (-r) ≤ k ∧ 1 ≤ stratumIndex r k ∧ stratumIndex r k ≤ (n : ℤ)

/-- Pure Deligne Weil-II Frobenius weight `w = i + 2t` of `H^i(Y^{(m)}, K(-t))`. -/
def pureWeight (i t : ℤ) : ℤ := i + 2 * t

/-- Algebraic Frobenius weight factor `q_w^{i + 2t} ∈ K` corresponding to the squared Archimedean
norm of geometric Frobenius eigenvalues on pure cohomology `H^i(Y^{(m)}, K(-t))`. -/
def weilSqNorm (K : Type*) [Field K] [CharZero K] (qw : ℕ) (hq : 1 ≤ qw) (i t : ℤ) : K :=
  ((qwUnit K qw hq ^ pureWeight i t : Kˣ) : K)

/-- Total Frobenius weight of the `(r, k)`-summand
`H^{q - r - 2k}(Y^{(r + 2k + 1)}, K(-r - k))` at spectral bidegree `(-r, q + r)`. -/
def summandWeight (q r k : ℤ) : ℤ :=
  pureWeight (summandDeg q r k) (summandTwist r k)

/-- An admissible Iwahori place has unitary rank at least `1`. -/
theorem rank_one_le_of_admissible {p : IwahoriPlace} (hp : iwahoriAdmissible p) : 1 ≤ p.n := by
  have hn : 2 ≤ p.n := hp.1
  omega

/-- An admissible Iwahori place has residue cardinality at least `1`. -/
theorem qw_one_le_of_admissible {p : IwahoriPlace} (hp : iwahoriAdmissible p) : 1 ≤ p.qw := by
  have hq : 2 ≤ p.qw := hp.2.1
  omega

/-- At an admissible Iwahori place, the coefficient prime `ℓ` does not divide `q_w` (`w ∤ ℓ`). -/
theorem not_ell_dvd_qw_of_admissible {p : IwahoriPlace} (hp : iwahoriAdmissible p) :
    ¬ (p.ell ∣ p.qw) := by
  intro hdvd
  have hg : p.ell ∣ Nat.gcd p.qw p.ell := Nat.dvd_gcd hdvd (dvd_refl p.ell)
  rw [hp.2.2.2] at hg
  exact hp.2.2.1.not_dvd_one hg

/-- At an admissible Iwahori place, every power `q_w^m` remains coprime to `ℓ`. -/
theorem coprime_qw_pow_of_admissible {p : IwahoriPlace} (hp : iwahoriAdmissible p) (m : ℕ) :
    Nat.Coprime (p.qw ^ m) p.ell :=
  hp.2.2.2.pow_left m

/-- Evaluation of `shimuraDim` as `p.n - 1` when `1 ≤ p.n`. -/
@[scoped simp] theorem shimuraDim_eq (p : IwahoriPlace) (hn : 1 ≤ p.n) :
    shimuraDim p hn = p.n - 1 := rfl

/-- Exact additive recovery `d + 1 = n` of the unitary rank from `shimuraDim`. -/
theorem shimuraDim_add_one (p : IwahoriPlace) (hn : 1 ≤ p.n) : shimuraDim p hn + 1 = p.n := by
  simp only [shimuraDim_eq]
  omega

/-- An admissible Iwahori unitary Shimura variety has positive dimension `d ≥ 1`. -/
theorem shimuraDim_pos_of_admissible {p : IwahoriPlace} (hp : iwahoriAdmissible p) :
    1 ≤ shimuraDim p (rank_one_le_of_admissible hp) := by
  have hn : 2 ≤ p.n := hp.1
  simp only [shimuraDim_eq]
  omega

/-- Evaluation of `stratumDim` as `p.n - m` when `m ≤ p.n`. -/
@[scoped simp] theorem stratumDim_eq (p : IwahoriPlace) (m : ℕ) (hm : m ≤ p.n) :
    stratumDim p m hm = p.n - m := rfl

/-- Exact codimension law `dim Y^{(m)} + m = n` for `m ≤ n`. -/
theorem stratumDim_add_self (p : IwahoriPlace) (m : ℕ) (hm : m ≤ p.n) :
    stratumDim p m hm + m = p.n := by
  simp only [stratumDim_eq]
  omega

/-- Each irreducible component stratum `Y^{(1)}` (`m = 1`) has dimension equal to `shimuraDim`. -/
theorem stratumDim_one_eq_shimuraDim (p : IwahoriPlace) (hn : 1 ≤ p.n) :
    stratumDim p 1 hn = shimuraDim p hn := rfl

/-- The deepest `n`-fold intersection stratum `Y^{(n)}` is `0`-dimensional. -/
@[scoped simp] theorem stratumDim_self_eq_zero (p : IwahoriPlace) :
    stratumDim p p.n (le_refl p.n) = 0 := by simp only [stratumDim_eq, Nat.sub_self]

/-- Stratum dimension decreases strictly with intersection multiplicity `m₁ < m₂ ≤ n`. -/
theorem stratumDim_strict_anti (p : IwahoriPlace) {m₁ m₂ : ℕ} (h12 : m₁ < m₂) (hm₂ : m₂ ≤ p.n) :
    stratumDim p m₂ hm₂ < stratumDim p m₁ (le_of_lt (lt_of_lt_of_le h12 hm₂)) := by
  simp only [stratumDim_eq]
  omega

/-- Underlying field element of `qwUnit K qw hq` equals `(qw : K)`. -/
@[scoped simp] theorem val_qwUnit (K : Type*) [Field K] [CharZero K] (qw : ℕ) (hq : 1 ≤ qw) :
    ((qwUnit K qw hq : Kˣ) : K) = (qw : K) := rfl

/-- At an admissible Iwahori place, `(p.qw : K) ≠ 0` in any characteristic-zero field `K`. -/
theorem qw_ne_zero_of_admissible (K : Type*) [Field K] [CharZero K] {p : IwahoriPlace}
    (hp : iwahoriAdmissible p) : (p.qw : K) ≠ 0 := by
  have hq : 2 ≤ p.qw := hp.2.1
  exact Nat.cast_ne_zero.mpr (by omega)

/-- Cohomological degree and stratum multiplicity sum to `q + 1` independently of `(r, k)`. -/
@[scoped simp] theorem summandDeg_add_stratumIndex (q r k : ℤ) :
    summandDeg q r k + stratumIndex r k = q + 1 := by
  simp only [summandDeg, stratumIndex]
  ring

/-- The Rapoport-Zink lower summation bound `max(0, -r) ≤ k` guarantees `1 ≤ r + 2k + 1`. -/
theorem stratumIndex_pos_of_max_le {r k : ℤ} (hk : max 0 (-r) ≤ k) :
    1 ≤ stratumIndex r k := by
  have h0 : 0 ≤ k := le_trans (le_max_left 0 (-r)) hk
  have hr : -r ≤ k := le_trans (le_max_right 0 (-r)) hk
  simp only [stratumIndex]
  omega

/-- For any nonempty Rapoport-Zink summand on a rank-`n` semistable fiber, `0 ≤ k ≤ n - 1`. -/
theorem nonneg_and_upper_k_of_rzRange {n : ℕ} {r k : ℤ} (h : rzRange n r k) :
    0 ≤ k ∧ k ≤ (n : ℤ) - 1 := by
  have h0 : 0 ≤ k := le_trans (le_max_left 0 (-r)) h.1
  have hr : -r ≤ k := le_trans (le_max_right 0 (-r)) h.1
  have hup : r + 2 * k + 1 ≤ (n : ℤ) := h.2.2
  exact ⟨h0, by omega⟩

/-- For any nonempty Rapoport-Zink summand on a rank-`n` semistable fiber, `|r| ≤ n - 1`. -/
theorem abs_r_le_of_rzRange {n : ℕ} {r k : ℤ} (h : rzRange n r k) :
    |r| ≤ (n : ℤ) - 1 := by
  have h0 : 0 ≤ k := le_trans (le_max_left 0 (-r)) h.1
  have hr : -r ≤ k := le_trans (le_max_right 0 (-r)) h.1
  have hup : r + 2 * k + 1 ≤ (n : ℤ) := h.2.2
  rw [abs_le]
  omega

/-- On an `IwahoriPlace` with `1 ≤ p.n`, every nonempty summand satisfies `|r| ≤ shimuraDim`. -/
theorem abs_r_le_shimuraDim (p : IwahoriPlace) (hn : 1 ≤ p.n) {r k : ℤ} (h : rzRange p.n r k) :
    |r| ≤ (shimuraDim p hn : ℤ) := by
  have habs : |r| ≤ (p.n : ℤ) - 1 := abs_r_le_of_rzRange h
  have hd : shimuraDim p hn + 1 = p.n := shimuraDim_add_one p hn
  omega

/-- When `H^{q - r - 2k}(Y^{(r + 2k + 1)})` lies in the smooth proper Poincaré range
`0 ≤ i ≤ 2(n - m)` of a nonempty stratum, the nearby-cycle degree satisfies `0 ≤ q ≤ 2(n - 1)`. -/
theorem cohom_deg_q_bounds_of_rzRange {n : ℕ} {q r k : ℤ} (h : rzRange n r k)
    (hdegLow : 0 ≤ summandDeg q r k)
    (hdegHigh : summandDeg q r k ≤ 2 * ((n : ℤ) - stratumIndex r k)) :
    0 ≤ q ∧ q ≤ 2 * ((n : ℤ) - 1) := by
  have hmLow : 1 ≤ stratumIndex r k := h.2.1
  have hmHigh : stratumIndex r k ≤ (n : ℤ) := h.2.2
  simp only [summandDeg, stratumIndex] at hdegLow hdegHigh hmLow hmHigh
  omega

/-- Shifting the Tate twist by `s` shifts `pureWeight` by `2s`. -/
theorem pureWeight_tate_shift (i t s : ℤ) :
    pureWeight i (t + s) = pureWeight i t + 2 * s := by
  simp only [pureWeight]
  ring

/-- The Frobenius weight factor `q_w^{i + 2t}` is nonzero in `K`. -/
theorem weilSqNorm_ne_zero (K : Type*) [Field K] [CharZero K] (qw : ℕ) (hq : 1 ≤ qw) (i t : ℤ) :
    weilSqNorm K qw hq i t ≠ 0 :=
  Units.ne_zero (qwUnit K qw hq ^ pureWeight i t)

/-- Multiplicative Tate-shift law for the Frobenius weight factor `q_w^{i + 2t}`. -/
theorem weilSqNorm_tate_shift (K : Type*) [Field K] [CharZero K] (qw : ℕ) (hq : 1 ≤ qw)
    (i t s : ℤ) :
    weilSqNorm K qw hq i (t + s) =
      weilSqNorm K qw hq i t * ((qwUnit K qw hq ^ (2 * s) : Kˣ) : K) := by
  simp only [weilSqNorm, pureWeight_tate_shift]
  rw [zpow_add, Units.val_mul]

/-- **Rapoport-Zink Summand Weight Purity**: the Frobenius weight of
`H^{q - r - 2k}(Y^{(r + 2k + 1)}, K(-r - k))` equals `q + r`, strictly independent of `k`. -/
@[scoped simp]
theorem summandWeight_eq (q r k : ℤ) : summandWeight q r k = q + r := by
  simp only [summandWeight, pureWeight, summandDeg, summandTwist]
  ring

/-- Any two `k`-summands `k₁, k₂` in `E_1^{-r, q + r}` have identical Frobenius weight `q + r`. -/
theorem summandWeight_indep_k (q r k₁ k₂ : ℤ) :
    summandWeight q r k₁ = summandWeight q r k₂ := by
  rw [summandWeight_eq, summandWeight_eq]

/-- Frobenius weight factor of any `(r, k)`-summand of `E_1^{-r, q + r}` equals `q_w^{q + r}`. -/
theorem weilSqNorm_summand_eq (K : Type*) [Field K] [CharZero K] (qw : ℕ) (hq : 1 ≤ qw)
    (q r k : ℤ) :
    weilSqNorm K qw hq (summandDeg q r k) (summandTwist r k) =
      ((qwUnit K qw hq ^ (q + r) : Kˣ) : K) := by
  simp only [weilSqNorm]
  have hw : pureWeight (summandDeg q r k) (summandTwist r k) = q + r := summandWeight_eq q r k
  rw [hw]

/-- Frobenius weight factor of `H^{q - r - 2k}(Y^{(r + 2k + 1)}, K(-r - k))` is independent of
`k`. -/
theorem weilSqNorm_summand_indep_k (K : Type*) [Field K] [CharZero K] (qw : ℕ) (hq : 1 ≤ qw)
    (q r k₁ k₂ : ℤ) :
    weilSqNorm K qw hq (summandDeg q r k₁) (summandTwist r k₁) =
      weilSqNorm K qw hq (summandDeg q r k₂) (summandTwist r k₂) := by
  rw [weilSqNorm_summand_eq, weilSqNorm_summand_eq]

end SemistableStrata

section SpectralPage

/-- A Frobenius-equipped cochain step `U →[dIn] V →[dOut] W` modeling a consecutive segment
`E_1^{-r-1, q+r} → E_1^{-r, q+r} → E_1^{-r+1, q+r}` of the Rapoport-Zink `E_1` page over `K`. -/
structure CochainStep (K U V W : Type*) [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] where
  /-- Incoming spectral differential `d_1 : E_1^{-r-1, q+r} → E_1^{-r, q+r}`. -/
  dIn : U →ₗ[K] V
  /-- Outgoing spectral differential `d_1 : E_1^{-r, q+r} → E_1^{-r+1, q+r}`. -/
  dOut : V →ₗ[K] W
  /-- Frobenius endomorphism on the source term `U = E_1^{-r-1, q+r}`. -/
  frobU : U →ₗ[K] U
  /-- Frobenius endomorphism on the middle term `V = E_1^{-r, q+r}`. -/
  frobV : V →ₗ[K] V
  /-- Frobenius endomorphism on the target term `W = E_1^{-r+1, q+r}`. -/
  frobW : W →ₗ[K] W

section StepAPI

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Cochain condition `dOut ∘ dIn = 0` (`d_1^2 = 0`) on a `CochainStep`. -/
def cochainCond (C : CochainStep K U V W) : Prop := C.dOut.comp C.dIn = 0

/-- Frobenius equivariance of both incoming and outgoing `d_1` differentials. -/
def frobEquivStep (C : CochainStep K U V W) : Prop :=
  C.dIn.comp C.frobU = C.frobV.comp C.dIn ∧ C.dOut.comp C.frobV = C.frobW.comp C.dOut

/-- Combined cochain and Frobenius-equivariance conditions for a Rapoport-Zink `E_1` step. -/
def spectralStepCond (C : CochainStep K U V W) : Prop :=
  cochainCond C ∧ frobEquivStep C

/-- Cocycle submodule `ker(dOut) ≤ V` at the middle term of `C`. -/
def kerSubmod (C : CochainStep K U V W) : Submodule K V := LinearMap.ker C.dOut

/-- Coboundary submodule `im(dIn) ∩ ker(dOut)` pulled back into `ker(dOut)` via subtype
inclusion, forming the denominator of `kerSubmod C ⧸ imInKer C`. -/
def imInKer (C : CochainStep K U V W) : Submodule K (kerSubmod C) :=
  (LinearMap.range C.dIn).comap (kerSubmod C).subtype

/-- Equivalence between `range(dIn) ≤ ker(dOut)` and `cochainCond C` (`dOut ∘ dIn = 0`). -/
theorem range_le_ker_iff_cochainCond (C : CochainStep K U V W) :
    LinearMap.range C.dIn ≤ LinearMap.ker C.dOut ↔ cochainCond C :=
  LinearMap.range_le_ker_iff

/-- Membership in `kerSubmod C` is `C.dOut x = 0`. -/
@[scoped simp] theorem mem_kerSubmod_iff (C : CochainStep K U V W) (x : V) :
    x ∈ kerSubmod C ↔ C.dOut x = 0 := LinearMap.mem_ker

/-- Membership of `z : kerSubmod C` in `imInKer C` is `(z : V) ∈ range(dIn)`. -/
@[scoped simp] theorem mem_imInKer_iff (C : CochainStep K U V W) (z : kerSubmod C) :
    z ∈ imInKer C ↔ (z : V) ∈ LinearMap.range C.dIn := Iff.rfl

/-- Under `frobEquivStep C`, the cocycle submodule `kerSubmod C` is invariant under `frobV`. -/
theorem kerSubmod_invariant (C : CochainStep K U V W) (hF : frobEquivStep C) :
    ∀ x ∈ kerSubmod C, C.frobV x ∈ kerSubmod C := by
  intro x hx
  rw [mem_kerSubmod_iff] at hx ⊢
  have hcomm : C.dOut (C.frobV x) = C.frobW (C.dOut x) := LinearMap.congr_fun hF.2 x
  rw [hcomm, hx, map_zero]

/-- Restriction of `C.frobV` to the cocycle submodule `kerSubmod C`. -/
def frobOnKer (C : CochainStep K U V W) (hF : frobEquivStep C) :
    kerSubmod C →ₗ[K] kerSubmod C := C.frobV.restrict (kerSubmod_invariant C hF)

/-- Underlying vector of `frobOnKer C hF x` in `V` equals `C.frobV x`. -/
@[scoped simp] theorem coe_frobOnKer_apply (C : CochainStep K U V W) (hF : frobEquivStep C)
    (x : kerSubmod C) : ((frobOnKer C hF x : kerSubmod C) : V) = C.frobV (x : V) := rfl

/-- Under `frobEquivStep C`, the coboundary submodule `imInKer C` is preserved by `frobOnKer`. -/
theorem imInKer_le_comap_frobOnKer (C : CochainStep K U V W) (hF : frobEquivStep C) :
    imInKer C ≤ (imInKer C).comap (frobOnKer C hF) := by
  intro z hz
  rw [Submodule.mem_comap, mem_imInKer_iff, coe_frobOnKer_apply]
  rw [mem_imInKer_iff, LinearMap.mem_range] at hz
  rcases hz with ⟨u, hu⟩
  have hcomm : C.dIn (C.frobU u) = C.frobV (C.dIn u) := LinearMap.congr_fun hF.1 u
  rw [← hu, ← hcomm]
  exact LinearMap.mem_range_self C.dIn (C.frobU u)

/-- Induced Frobenius endomorphism descending to the subquotient `E_2` module
`kerSubmod C ⧸ imInKer C`. -/
def inducedFrobE2 (C : CochainStep K U V W) (hF : frobEquivStep C) :
    ((kerSubmod C) ⧸ (imInKer C)) →ₗ[K] ((kerSubmod C) ⧸ (imInKer C)) :=
  Submodule.mapQ (imInKer C) (imInKer C) (frobOnKer C hF) (imInKer_le_comap_frobOnKer C hF)

/-- Evaluation of `inducedFrobE2` on a cohomology class `[x]` in `kerSubmod C ⧸ imInKer C`. -/
@[scoped simp]
theorem inducedFrobE2_mk (C : CochainStep K U V W) (hF : frobEquivStep C) (x : kerSubmod C) :
    inducedFrobE2 C hF (Submodule.Quotient.mk x) = Submodule.Quotient.mk (frobOnKer C hF x) := rfl

/-- Iterates `(frobOnKer C hF)^m` commute with coercion into the ambient module `V`. -/
theorem coe_frobOnKer_pow (C : CochainStep K U V W) (hF : frobEquivStep C)
    (m : ℕ) (x : kerSubmod C) :
    ((((frobOnKer C hF) ^ m) x : kerSubmod C) : V) = ((C.frobV ^ m) (x : V)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, coe_frobOnKer_apply, ih]

/-- Iterates `(inducedFrobE2 C hF)^m` act on `[x]` via `(frobOnKer C hF)^m x`. -/
theorem inducedFrobE2_pow_mk (C : CochainStep K U V W) (hF : frobEquivStep C)
    (m : ℕ) (x : kerSubmod C) :
    (((inducedFrobE2 C hF) ^ m) (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk (((frobOnKer C hF) ^ m) x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, inducedFrobE2_mk]

/-- Polynomial evaluation `P(frobOnKer)` commutes with subtype inclusion `kerSubmod C → V`. -/
theorem aeval_frobOnKer_coe (C : CochainStep K U V W) (hF : frobEquivStep C)
    (P : Polynomial K) (x : kerSubmod C) :
    (((Polynomial.aeval (frobOnKer C hF) P) x : kerSubmod C) : V) =
      (Polynomial.aeval C.frobV P) (x : V) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, hp, hq]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, coe_frobOnKer_pow]

/-- Polynomial evaluation `P(inducedFrobE2)` acts on `[x]` via `P(frobOnKer) x`. -/
theorem aeval_inducedFrobE2_mk (C : CochainStep K U V W) (hF : frobEquivStep C)
    (P : Polynomial K) (x : kerSubmod C) :
    (Polynomial.aeval (inducedFrobE2 C hF) P) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((Polynomial.aeval (frobOnKer C hF) P) x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq,
      Submodule.Quotient.mk_add]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      LinearMap.smul_apply, LinearMap.smul_apply, inducedFrobE2_pow_mk,
      Submodule.Quotient.mk_smul]

/-- **Weil-II Purity Inheritance on `E_2`**: every polynomial `P ∈ K[T]` annihilating `frobV` on
`E_1^{-r, q+r}` also annihilates `inducedFrobE2` on `E_2^{-r, q+r} = kerSubmod C ⧸ imInKer C`. -/
theorem aeval_inducedFrobE2_eq_zero (C : CochainStep K U V W) (hF : frobEquivStep C)
    (P : Polynomial K) (hP : Polynomial.aeval C.frobV P = 0) :
    Polynomial.aeval (inducedFrobE2 C hF) P = 0 := by
  ext ⟨x, hx⟩
  change (Polynomial.aeval (inducedFrobE2 C hF) P) (Submodule.Quotient.mk ⟨x, hx⟩) = 0
  rw [aeval_inducedFrobE2_mk, Submodule.Quotient.mk_eq_zero]
  have hzero : ((Polynomial.aeval (frobOnKer C hF) P) ⟨x, hx⟩ : kerSubmod C) = 0 := by
    apply Subtype.ext
    rw [aeval_frobOnKer_coe, hP, LinearMap.zero_apply, Submodule.coe_zero]
  rw [hzero]
  exact Submodule.zero_mem (imInKer C)

/-- Any cocycle eigenvector `C.frobV x = μ • x` (`x : kerSubmod C`) descends to an eigenvector of
`inducedFrobE2` with the same eigenvalue `μ` in `E_2`. -/
theorem inducedFrobE2_eigen_mk (C : CochainStep K U V W) (hF : frobEquivStep C)
    (x : kerSubmod C) (μ : K) (heig : C.frobV (x : V) = μ • (x : V)) :
    inducedFrobE2 C hF (Submodule.Quotient.mk x) = μ • Submodule.Quotient.mk x := by
  rw [inducedFrobE2_mk, ← Submodule.Quotient.mk_smul]
  congr 1
  apply Subtype.ext
  rw [coe_frobOnKer_apply, Submodule.coe_smul, heig]

/-- Under `cochainCond C`, `imInKer C` is canonically linearly isomorphic to `range C.dIn`. -/
def rangeEquivIm (C : CochainStep K U V W) (hC : cochainCond C) :
    LinearMap.range C.dIn ≃ₗ[K] imInKer C where
  toFun y := ⟨⟨y.1, (range_le_ker_iff_cochainCond C).mpr hC y.2⟩, y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨z.1.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Under `cochainCond C`, `finrank(imInKer C) = finrank(range dIn)`. -/
theorem finrank_imInKer_eq_range (C : CochainStep K U V W) (hC : cochainCond C) :
    Module.finrank K (imInKer C) = Module.finrank K (LinearMap.range C.dIn) :=
  (rangeEquivIm C hC).symm.finrank_eq

/-- **Exact Subquotient Dimension Formula**: for a finite-dimensional cochain step satisfying
`dOut ∘ dIn = 0`, `finrank E_2 + finrank(range dIn) = finrank(ker dOut)`. -/
theorem finrank_spectralE2_add_range [FiniteDimensional K V]
    (C : CochainStep K U V W) (hC : cochainCond C) :
    Module.finrank K ((kerSubmod C) ⧸ (imInKer C)) + Module.finrank K (LinearMap.range C.dIn) =
      Module.finrank K (LinearMap.ker C.dOut) := by
  rw [← finrank_imInKer_eq_range C hC]
  exact Submodule.finrank_quotient_add_finrank (imInKer C)

/-- **Middle-Term Rank-Nullity Balance**:
`finrank E_2 + finrank(range dIn) + finrank(range dOut) = finrank V`. -/
theorem finrank_spectralE2_balance [FiniteDimensional K V]
    (C : CochainStep K U V W) (hC : cochainCond C) :
    Module.finrank K ((kerSubmod C) ⧸ (imInKer C)) + Module.finrank K (LinearMap.range C.dIn) +
      Module.finrank K (LinearMap.range C.dOut) = Module.finrank K V := by
  have hquot := finrank_spectralE2_add_range C hC
  have hrn := LinearMap.finrank_range_add_finrank_ker C.dOut
  omega

/-- **Euler-Poincaré Cochain Step Identity**:
`finrank E_2 + finrank U + finrank(range dOut) = finrank V + finrank(ker dIn)`. -/
theorem finrank_spectralE2_euler [FiniteDimensional K U] [FiniteDimensional K V]
    (C : CochainStep K U V W) (hC : cochainCond C) :
    Module.finrank K ((kerSubmod C) ⧸ (imInKer C)) + Module.finrank K U +
      Module.finrank K (LinearMap.range C.dOut) =
      Module.finrank K V + Module.finrank K (LinearMap.ker C.dIn) := by
  have hbal := finrank_spectralE2_balance C hC
  have hu := LinearMap.finrank_range_add_finrank_ker C.dIn
  omega

/-- The subquotient `E_2` has dimension at most `finrank V` (`finrank E_1`). -/
theorem finrank_spectralE2_le_middle [FiniteDimensional K V]
    (C : CochainStep K U V W) (hC : cochainCond C) :
    Module.finrank K ((kerSubmod C) ⧸ (imInKer C)) ≤ Module.finrank K V := by
  have hbal := finrank_spectralE2_balance C hC
  omega

/-- Nonvanishing incoming differential `dIn ≠ 0` forces `finrank E_2 < finrank V`. -/
theorem finrank_spectralE2_lt_of_dIn [FiniteDimensional K V]
    (C : CochainStep K U V W) (hC : cochainCond C) (hd : C.dIn ≠ 0) :
    Module.finrank K ((kerSubmod C) ⧸ (imInKer C)) < Module.finrank K V := by
  have hbal := finrank_spectralE2_balance C hC
  have hex : ∃ u : U, C.dIn u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hd (LinearMap.ext hall)
  rcases hex with ⟨u, hu⟩
  have hne : (⟨C.dIn u, LinearMap.mem_range_self C.dIn u⟩ : LinearMap.range C.dIn) ≠ 0 :=
    fun h0 ↦ hu (congrArg Subtype.val h0)
  have : Nontrivial (LinearMap.range C.dIn) := ⟨⟨_, 0, hne⟩⟩
  have hpos : 0 < Module.finrank K (LinearMap.range C.dIn) := Module.finrank_pos
  omega

/-- Nonvanishing outgoing differential `dOut ≠ 0` also forces `finrank E_2 < finrank V`. -/
theorem finrank_spectralE2_lt_of_dOut [FiniteDimensional K V]
    (C : CochainStep K U V W) (hC : cochainCond C) (hd : C.dOut ≠ 0) :
    Module.finrank K ((kerSubmod C) ⧸ (imInKer C)) < Module.finrank K V := by
  have hbal := finrank_spectralE2_balance C hC
  have hex : ∃ v : V, C.dOut v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hd (LinearMap.ext hall)
  rcases hex with ⟨v, hv⟩
  have hne : (⟨C.dOut v, LinearMap.mem_range_self C.dOut v⟩ : LinearMap.range C.dOut) ≠ 0 :=
    fun h0 ↦ hv (congrArg Subtype.val h0)
  have : Nontrivial (LinearMap.range C.dOut) := ⟨⟨_, 0, hne⟩⟩
  have hpos : 0 < Module.finrank K (LinearMap.range C.dOut) := Module.finrank_pos
  omega

/-- **Local `E_1`-Degeneration Criterion**: `finrank E_2 = finrank V` holds if and only if both
incoming and outgoing differentials vanish (`dIn = 0 ∧ dOut = 0`). -/
theorem finrank_spectralE2_eq_iff [FiniteDimensional K V]
    (C : CochainStep K U V W) (hC : cochainCond C) :
    Module.finrank K ((kerSubmod C) ⧸ (imInKer C)) = Module.finrank K V ↔
      C.dIn = 0 ∧ C.dOut = 0 := by
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · by_contra hdIn
      have hlt := finrank_spectralE2_lt_of_dIn C hC hdIn
      omega
    · by_contra hdOut
      have hlt := finrank_spectralE2_lt_of_dOut C hC hdOut
      omega
  · rintro ⟨hdIn, hdOut⟩
    have hbal := finrank_spectralE2_balance C hC
    have hrIn : LinearMap.range C.dIn = ⊥ := by rw [hdIn, LinearMap.range_zero]
    have hrOut : LinearMap.range C.dOut = ⊥ := by rw [hdOut, LinearMap.range_zero]
    rw [hrIn, hrOut, finrank_bot, finrank_bot] at hbal
    omega

end StepAPI

end SpectralPage

section MonodromyWeight

/-- Monodromy filtration-index shift `r ↦ r - 2` for `N : E_1^{-r, q+r} → E_1^{-r+2, q+r-2}(-1)`. -/
def monoShiftR (r : ℤ) : ℤ := r - 2

/-- Companion summation-index shift `k ↦ k + 1` matching `r ↦ r - 2` under `N`. -/
def monoShiftK (k : ℤ) : ℤ := k + 1

/-- Shifting `(r, k) ↦ (r - 2, k + 1)` preserves `stratumIndex r k = r + 2k + 1`. -/
@[scoped simp]
theorem stratumIndex_monoShift (r k : ℤ) :
    stratumIndex (monoShiftR r) (monoShiftK k) = stratumIndex r k := by
  simp only [stratumIndex, monoShiftR, monoShiftK]
  ring

/-- Shifting `(r, k) ↦ (r - 2, k + 1)` preserves `summandDeg q r k = q - r - 2k`. -/
@[scoped simp]
theorem summandDeg_monoShift (q r k : ℤ) :
    summandDeg q (monoShiftR r) (monoShiftK k) = summandDeg q r k := by
  simp only [summandDeg, monoShiftR, monoShiftK]
  ring

/-- Shifting `(r, k) ↦ (r - 2, k + 1)` lowers `summandTwist` by `1`. -/
@[scoped simp] theorem summandTwist_monoShift (r k : ℤ) :
    summandTwist (monoShiftR r) (monoShiftK k) = summandTwist r k - 1 := by
  simp only [summandTwist, monoShiftR, monoShiftK]
  ring

/-- Before applying the external `(-1)` Tate twist, the target summand has weight `q + r - 2`. -/
theorem summandWeight_monoShift (q r k : ℤ) :
    summandWeight q (monoShiftR r) (monoShiftK k) = summandWeight q r k - 2 := by
  simp only [summandWeight_eq, monoShiftR]
  ring

/-- Incorporating the external `(-1)` Tate twist (`+ 1` on `t`) restores exact weight `q + r`. -/
theorem pureWeight_monoShift_compensated (q r k : ℤ) :
    pureWeight (summandDeg q (monoShiftR r) (monoShiftK k))
      (summandTwist (monoShiftR r) (monoShiftK k) + 1) = summandWeight q r k := by
  rw [summandDeg_monoShift, summandTwist_monoShift, sub_add_cancel]
  rfl

/-- Whenever `2 ≤ r`, every summand in `rzRange n r k` maps into `rzRange n (r - 2) (k + 1)`. -/
theorem rzRange_monoShift_of_two_le {n : ℕ} {r k : ℤ} (h : rzRange n r k) (hr : 2 ≤ r) :
    rzRange n (monoShiftR r) (monoShiftK k) := by
  have h0 : 0 ≤ k := le_trans (le_max_left 0 (-r)) h.1
  have hmax : max 0 (-monoShiftR r) ≤ monoShiftK k := by
    simp only [monoShiftR, monoShiftK]
    exact max_le (by omega) (by omega)
  refine ⟨hmax, ?_, ?_⟩
  · rw [stratumIndex_monoShift]
    exact h.2.1
  · rw [stratumIndex_monoShift]
    exact h.2.2

/-- In characteristic zero, `2 ≤ q_w` and `1 ≤ m` imply `(q_w : K)^m ≠ 1`. -/
theorem qw_pow_ne_one (K : Type*) [Field K] [CharZero K] {qw m : ℕ}
    (hq : 2 ≤ qw) (hm : 1 ≤ m) : (qw : K) ^ m ≠ 1 := by
  have hpow : 2 ≤ qw ^ m :=
    ((pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) hm)).trans
      (Nat.pow_le_pow_left hq m)
  have hnat : qw ^ m ≠ 1 := by omega
  intro hcast
  rw [← Nat.cast_pow, ← Nat.cast_one] at hcast
  exact hnat (Nat.cast_injective hcast)

/-- In characteristic zero, for `2 ≤ q_w` and `μ ≠ 0`, `m ↦ q_w^m * μ` is injective. -/
theorem qw_pow_mul_injective (K : Type*) [Field K] [CharZero K] {qw : ℕ} {μ : K}
    (hq : 2 ≤ qw) (hμ : μ ≠ 0) :
    Function.Injective (fun m : ℕ ↦ (qw : K) ^ m * μ) := by
  intro a b hab
  dsimp only at hab
  have hmul : (qw : K) ^ a = (qw : K) ^ b := mul_right_cancel₀ hμ hab
  have hq0 : (qw : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [add_assoc, pow_add] at hmul
    have hone : (1 : K) = (qw : K) ^ (d + 1) := by
      apply mul_left_cancel₀ (pow_ne_zero a hq0)
      rw [mul_one]
      exact hmul
    exact absurd hone.symm (qw_pow_ne_one K hq (by omega))
  · rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    rw [add_assoc, pow_add] at hmul
    have hone : (qw : K) ^ (d + 1) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero b hq0)
      rw [mul_one]
      exact hmul
    exact absurd hone (qw_pow_ne_one K hq (by omega))

/-- A linear Weil-Deligne Frobenius-monodromy pair `(F, N, q_w)` on a `K`-vector space `V`,
where `frob` represents arithmetic Frobenius (`‖Frob_w‖ = q_w`) and `mono` represents `N`. -/
structure MonodromyPair (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- Arithmetic Frobenius operator `F : V →ₗ[K] V`. -/
  frob : V →ₗ[K] V
  /-- Monodromy endomorphism `N : V →ₗ[K] V`. -/
  mono : V →ₗ[K] V
  /-- Residue field cardinality `q_w` at the split place `w`. -/
  qw : ℕ

section PairAPI

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Weil-Deligne commutation law `2 ≤ q_w` and `F ∘ N = q_w • (N ∘ F)`. -/
def twistRel (M : MonodromyPair K V) : Prop :=
  2 ≤ M.qw ∧ M.frob.comp M.mono = (M.qw : K) • (M.mono.comp M.frob)

/-- Shifted endomorphism `f - algebraMap K (End K V) μ` for generalized eigenspace analysis. -/
def shiftedEnd (f : V →ₗ[K] V) (μ : K) : V →ₗ[K] V := f - algebraMap K (Module.End K V) μ

/-- Pointwise evaluation of `shiftedEnd f μ` on `v : V` equals `f v - μ • v`. -/
@[scoped simp] theorem shiftedEnd_apply (f : V →ₗ[K] V) (μ : K) (v : V) :
    shiftedEnd f μ v = f v - μ • v := by
  simp only [shiftedEnd, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, one_apply_eq_self]

/-- Iterated Frobenius-monodromy commutation law `F ∘ N^m = q_w^m • (N^m ∘ F)` for all `m : ℕ`. -/
theorem frob_comp_mono_pow (M : MonodromyPair K V) (hT : twistRel M) (m : ℕ) :
    M.frob.comp (M.mono ^ m) = (M.qw : K) ^ m • ((M.mono ^ m).comp M.frob) := by
  induction m with
  | zero =>
    ext v
    simp only [pow_zero, Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp, one_smul]
  | succ m ih =>
    ext v
    have hstep : M.frob (M.mono v) = (M.qw : K) • M.mono (M.frob v) := LinearMap.congr_fun hT.2 v
    have hih : M.frob ((M.mono ^ m) (M.mono v)) =
        (M.qw : K) ^ m • (M.mono ^ m) (M.frob (M.mono v)) := LinearMap.congr_fun ih (M.mono v)
    change M.frob (((M.mono ^ m) * M.mono) v) =
      (M.qw : K) ^ (m + 1) • (((M.mono ^ m) * M.mono) (M.frob v))
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hih, hstep, map_smul, smul_smul, pow_succ]

/-- Eigenvalue scaling under `N`: if `F v = μ • v`, then `F (N v) = (q_w * μ) • (N v)`. -/
theorem frob_mono_eigen_scale (M : MonodromyPair K V) (hT : twistRel M) {v : V} {μ : K}
    (hv : M.frob v = μ • v) : M.frob (M.mono v) = ((M.qw : K) * μ) • M.mono v := by
  have hcomm : M.frob (M.mono v) = (M.qw : K) • M.mono (M.frob v) := LinearMap.congr_fun hT.2 v
  rw [hcomm, hv, map_smul, smul_smul]

/-- Iterated eigenvalue scaling: `F v = μ • v` implies `F (N^m v) = (q_w^m * μ) • (N^m v)`. -/
theorem frob_mono_pow_eigen_scale (M : MonodromyPair K V) (hT : twistRel M) (m : ℕ)
    {v : V} {μ : K} (hv : M.frob v = μ • v) :
    M.frob ((M.mono ^ m) v) = ((M.qw : K) ^ m * μ) • ((M.mono ^ m) v) := by
  have hcomm : M.frob ((M.mono ^ m) v) = (M.qw : K) ^ m • (M.mono ^ m) (M.frob v) :=
    LinearMap.congr_fun (frob_comp_mono_pow M hT m) v
  rw [hcomm, hv, map_smul, smul_smul]

/-- Intertwining relation `(F - q_w μ) ∘ N = q_w • (N ∘ (F - μ))` on `shiftedEnd`. -/
theorem shiftedEnd_comp_mono (M : MonodromyPair K V) (hT : twistRel M) (μ : K) :
    (shiftedEnd M.frob ((M.qw : K) * μ)).comp M.mono =
      (M.qw : K) • (M.mono.comp (shiftedEnd M.frob μ)) := by
  ext v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, shiftedEnd_apply]
  have hcomm : M.frob (M.mono v) = (M.qw : K) • M.mono (M.frob v) := LinearMap.congr_fun hT.2 v
  rw [hcomm, map_sub, map_smul, smul_sub, smul_smul]

/-- Iterated generalized-eigenspace intertwining `(F - q_w μ)^k (N v) = q_w^k • N ((F - μ)^k v)`. -/
theorem shiftedEnd_pow_mono_apply (M : MonodromyPair K V) (hT : twistRel M)
    (μ : K) (k : ℕ) (v : V) :
    ((shiftedEnd M.frob ((M.qw : K) * μ)) ^ k) (M.mono v) =
      (M.qw : K) ^ k • M.mono (((shiftedEnd M.frob μ) ^ k) v) := by
  induction k generalizing v with
  | zero => simp only [pow_zero, one_apply_eq_self, one_smul]
  | succ k ih =>
    rw [pow_succ' (shiftedEnd M.frob ((M.qw : K) * μ)) k,
      pow_succ' (shiftedEnd M.frob μ) k, mul_apply_eq_comp, mul_apply_eq_comp, ih, map_smul]
    have hstep := LinearMap.congr_fun (shiftedEnd_comp_mono M hT μ)
      (((shiftedEnd M.frob μ) ^ k) v)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hstep
    rw [hstep, smul_smul, pow_succ]

/-- Generalized `F`-eigenvectors of eigenvalue `μ` map under `N` to eigenvalue `q_w * μ`. -/
theorem gen_eigen_mono_shift (M : MonodromyPair K V) (hT : twistRel M) {μ : K} {k : ℕ} {v : V}
    (hv : ((shiftedEnd M.frob μ) ^ k) v = 0) :
    ((shiftedEnd M.frob ((M.qw : K) * μ)) ^ k) (M.mono v) = 0 := by
  rw [shiftedEnd_pow_mono_apply M hT μ k v, hv, map_zero, smul_zero]

/-- **Finite Frobenius Spectrum Nilpotency on Eigenvectors**: if every nonzero `F`-eigenvector in
`V` has its eigenvalue in `S : Finset K`, then `(N ^ S.card) v = 0` on every `μ ≠ 0` eigenvector. -/
theorem mono_pow_eq_zero_of_eigen_finset [CharZero K]
    (M : MonodromyPair K V) (hT : twistRel M) (S : Finset K)
    (hspec : ∀ w : V, ∀ ν : K, w ≠ 0 → M.frob w = ν • w → ν ∈ S)
    {v : V} {μ : K} (hμ : μ ≠ 0) (hv : M.frob v = μ • v) :
    (M.mono ^ S.card) v = 0 := by
  classical
  by_contra hne
  let f : Fin (S.card + 1) → K := fun j ↦ (M.qw : K) ^ j.1 * μ
  have hinj : Function.Injective f := fun i j hij ↦
    Fin.ext (qw_pow_mul_injective K hT.1 hμ hij)
  have hsub : Finset.image f Finset.univ ⊆ S := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨j, _, rfl⟩
    have hjne : (M.mono ^ j.1) v ≠ 0 := by
      intro hj0
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp j.2)
      apply hne
      rw [hd, add_comm, pow_add, mul_apply_eq_comp, hj0, map_zero]
    exact hspec ((M.mono ^ j.1) v) (f j) hjne (frob_mono_pow_eigen_scale M hT j.1 hv)
  have hcard1 : (Finset.image f Finset.univ).card ≤ S.card := Finset.card_le_card hsub
  have hcard2 : (Finset.image f Finset.univ).card = S.card + 1 := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Global Monodromy Nilpotency (`N ^ S.card = 0`)**: if `V` is spanned by Frobenius
eigenvectors with nonzero eigenvalues in `S : Finset K` and every nonzero `F`-eigenvector has
eigenvalue in `S`, then `M.mono ^ S.card = 0`. -/
theorem mono_pow_zero_of_span_eigen [CharZero K]
    (M : MonodromyPair K V) (hT : twistRel M) (S : Finset K) (hneZero : ∀ μ ∈ S, μ ≠ 0)
    (hspec : ∀ w : V, ∀ ν : K, w ≠ 0 → M.frob w = ν • w → ν ∈ S)
    (hspan : Submodule.span K { v : V | ∃ μ ∈ S, M.frob v = μ • v } = ⊤) :
    M.mono ^ S.card = 0 := by
  ext x
  rw [LinearMap.zero_apply]
  have hx : x ∈ (⊤ : Submodule K V) := Submodule.mem_top
  rw [← hspan] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨μ, hμS, hy⟩
    exact mono_pow_eq_zero_of_eigen_finset M hT S hspec (hneZero μ hμS) hy
  · exact map_zero (M.mono ^ S.card)
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro c a _ ha
    rw [map_smul, ha, smul_zero]

end PairAPI

/-- Symmetric weight-graded Jacobson-Morozov / Hard-Lefschetz configuration modeling
`(Gr^M_r, Gr^M_{-r}, Gr^M_{-r-2})` equipped with `iterMono` (`N^r`) and `stepMono` (`N`). -/
structure GradedLefschetz (K P Q R : Type*) [Field K]
    [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    [AddCommGroup R] [Module K R] where
  /-- Non-negative monodromy filtration step `r ≥ 0`. -/
  r : ℕ
  /-- Ambient nearby-cycle cohomology degree `q`. -/
  q : ℤ
  /-- Split residue cardinality `q_w`. -/
  qw : ℕ
  /-- Iterated monodromy operator `N^r : Gr^M_r → Gr^M_{-r}`. -/
  iterMono : P →ₗ[K] Q
  /-- Subsequent monodromy step `N : Gr^M_{-r} → Gr^M_{-r-2}`. -/
  stepMono : Q →ₗ[K] R
  /-- Arithmetic Frobenius endomorphism on `P = Gr^M_r`. -/
  frobPos : P →ₗ[K] P
  /-- Arithmetic Frobenius endomorphism on `Q = Gr^M_{-r}`. -/
  frobNeg : Q →ₗ[K] Q
  /-- Arithmetic Frobenius endomorphism on `R = Gr^M_{-r-2}`. -/
  frobNext : R →ₗ[K] R

section LefschetzAPI

variable {K P Q R : Type*} [Field K]
  [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
  [AddCommGroup R] [Module K R]

/-- Weil-Deligne Frobenius twist relations across `iterMono` (`q_w^r`) and `stepMono` (`q_w`). -/
def lefschetzTwist (G : GradedLefschetz K P Q R) : Prop :=
  2 ≤ G.qw ∧
    G.frobNeg.comp G.iterMono = (G.qw : K) ^ G.r • (G.iterMono.comp G.frobPos) ∧
    G.frobNext.comp G.stepMono = (G.qw : K) • (G.stepMono.comp G.frobNeg)

/-- Primitive kernel `P_r = ker(N^{r+1} : Gr^M_r → Gr^M_{-r-2})` inside `P = Gr^M_r`. -/
def primKernel (G : GradedLefschetz K P Q R) : Submodule K P :=
  LinearMap.ker (G.stepMono.comp G.iterMono)

/-- **Hard-Lefschetz Bijectivity**: when `ker(N^r | Gr^M_r) = ⊥` and
`finrank Gr^M_r = finrank Gr^M_{-r}`, `iterMono` is bijective. -/
theorem iterMono_bijective [FiniteDimensional K P] [FiniteDimensional K Q]
    (G : GradedLefschetz K P Q R) (hKer : LinearMap.ker G.iterMono = ⊥)
    (hDim : Module.finrank K P = Module.finrank K Q) : Function.Bijective G.iterMono := by
  have hinj : Function.Injective G.iterMono := LinearMap.ker_eq_bot.mp hKer
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hinj⟩

/-- Linear isomorphism `Gr^M_r ≃ₗ[K] Gr^M_{-r}` induced by Hard-Lefschetz bijectivity of `N^r`. -/
noncomputable def lefschetzEquiv [FiniteDimensional K P] [FiniteDimensional K Q]
    (G : GradedLefschetz K P Q R) (hKer : LinearMap.ker G.iterMono = ⊥)
    (hDim : Module.finrank K P = Module.finrank K Q) : P ≃ₗ[K] Q :=
  LinearEquiv.ofBijective G.iterMono (iterMono_bijective G hKer hDim)

/-- Application of `lefschetzEquiv` agrees with `G.iterMono`. -/
@[scoped simp] theorem lefschetzEquiv_apply [FiniteDimensional K P] [FiniteDimensional K Q]
    (G : GradedLefschetz K P Q R) (hKer : LinearMap.ker G.iterMono = ⊥)
    (hDim : Module.finrank K P = Module.finrank K Q) (x : P) :
    lefschetzEquiv G hKer hDim x = G.iterMono x := rfl

/-- In characteristic zero, `primKernel G = ker(N^{r+1})` is preserved by `frobPos`. -/
theorem primKernel_frob_invariant [CharZero K]
    (G : GradedLefschetz K P Q R) (hL : lefschetzTwist G) :
    ∀ x ∈ primKernel G, G.frobPos x ∈ primKernel G := by
  have hqw : 2 ≤ G.qw := hL.1
  intro x hx
  rw [primKernel, LinearMap.mem_ker, LinearMap.comp_apply] at hx ⊢
  have h1 : G.frobNeg (G.iterMono x) = (G.qw : K) ^ G.r • G.iterMono (G.frobPos x) :=
    LinearMap.congr_fun hL.2.1 x
  have h2 : G.frobNext (G.stepMono (G.iterMono x)) =
      (G.qw : K) • G.stepMono (G.frobNeg (G.iterMono x)) :=
    LinearMap.congr_fun hL.2.2 (G.iterMono x)
  rw [hx, map_zero, h1, map_smul, smul_smul] at h2
  have hbase : (G.qw : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (smul_eq_zero.mp h2.symm).resolve_left (mul_ne_zero hbase (pow_ne_zero G.r hbase))

/-- Under Hard-Lefschetz bijectivity, `finrank(primKernel G) = finrank(ker stepMono)`. -/
theorem finrank_primKernel_eq_ker_step [FiniteDimensional K P] [FiniteDimensional K Q]
    (G : GradedLefschetz K P Q R) (hKer : LinearMap.ker G.iterMono = ⊥)
    (hDim : Module.finrank K P = Module.finrank K Q) :
    Module.finrank K (primKernel G) = Module.finrank K (LinearMap.ker G.stepMono) := by
  let e := lefschetzEquiv G hKer hDim
  let φ : primKernel G ≃ₗ[K] LinearMap.ker G.stepMono :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul e c x.1)
      invFun := fun y ↦ ⟨e.symm y.1, by
        rw [primKernel, LinearMap.mem_ker, LinearMap.comp_apply]
        have he : G.iterMono (e.symm y.1) = y.1 := e.apply_symm_apply y.1
        rw [he]
        exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  exact φ.finrank_eq

/-- **Exact Eigenvalue Symmetry across `N^r`**: when `ker(N^r) = ⊥` and `lefschetzTwist G` holds
in characteristic zero, `G.frobPos v = μ • v ↔ G.frobNeg (N^r v) = (q_w^r * μ) • (N^r v)`. -/
theorem eigen_iff_across_iterMono [CharZero K] (G : GradedLefschetz K P Q R) (hL : lefschetzTwist G)
    (hKer : LinearMap.ker G.iterMono = ⊥) (v : P) (μ : K) :
    G.frobPos v = μ • v ↔ G.frobNeg (G.iterMono v) = ((G.qw : K) ^ G.r * μ) • G.iterMono v := by
  have hqw : 2 ≤ G.qw := hL.1
  have hcomm : G.frobNeg (G.iterMono v) = (G.qw : K) ^ G.r • G.iterMono (G.frobPos v) :=
    LinearMap.congr_fun hL.2.1 v
  have hinj : Function.Injective G.iterMono := LinearMap.ker_eq_bot.mp hKer
  have hq0 : (G.qw : K) ^ G.r ≠ 0 := pow_ne_zero G.r (Nat.cast_ne_zero.mpr (by omega))
  refine ⟨fun hv ↦ by rw [hcomm, hv, map_smul, smul_smul], fun hw ↦ ?_⟩
  rw [hcomm, mul_smul, ← map_smul G.iterMono μ v] at hw
  exact hinj ((smul_right_inj hq0).mp hw)

/-- Generalized-eigenspace purity transfer across `lefschetzEquiv`: if `(frobPos - μ)^k = 0` on
`Gr^M_r`, then `(frobNeg - q_w^r * μ)^k = 0` on `Gr^M_{-r}`. -/
theorem aeval_neg_of_pos_lefschetz [FiniteDimensional K P] [FiniteDimensional K Q]
    (G : GradedLefschetz K P Q R) (hL : lefschetzTwist G)
    (hKer : LinearMap.ker G.iterMono = ⊥) (hDim : Module.finrank K P = Module.finrank K Q)
    (μ : K) (k : ℕ) (hpos : (shiftedEnd G.frobPos μ) ^ k = 0) :
    (shiftedEnd G.frobNeg ((G.qw : K) ^ G.r * μ)) ^ k = 0 := by
  have hinter : ∀ m : ℕ, ∀ x : P,
      ((shiftedEnd G.frobNeg ((G.qw : K) ^ G.r * μ)) ^ m) (G.iterMono x) =
        ((G.qw : K) ^ G.r) ^ m • G.iterMono (((shiftedEnd G.frobPos μ) ^ m) x) := by
    intro m
    induction m with
    | zero =>
      intro x
      simp only [pow_zero, one_apply_eq_self, one_smul]
    | succ m ih =>
      intro x
      rw [pow_succ' (shiftedEnd G.frobNeg ((G.qw : K) ^ G.r * μ)) m,
        pow_succ' (shiftedEnd G.frobPos μ) m, mul_apply_eq_comp, mul_apply_eq_comp, ih x,
        map_smul]
      set z := ((shiftedEnd G.frobPos μ) ^ m) x
      have hcomm : G.frobNeg (G.iterMono z) = (G.qw : K) ^ G.r • G.iterMono (G.frobPos z) :=
        LinearMap.congr_fun hL.2.1 z
      simp only [shiftedEnd_apply]
      rw [hcomm, map_sub, map_smul, smul_sub, smul_smul, smul_smul, pow_succ, smul_sub, smul_smul]
      rw [← mul_assoc]
  have hsurj : Function.Surjective G.iterMono := (iterMono_bijective G hKer hDim).2
  ext y
  rcases hsurj y with ⟨x, rfl⟩
  rw [LinearMap.zero_apply, hinter k x, hpos, LinearMap.zero_apply, map_zero, smul_zero]

end LefschetzAPI

private theorem finrank_comap_subtype_of_le {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {A B : Submodule K V} (hab : A ≤ B) :
    Module.finrank K (A.comap B.subtype) = Module.finrank K A := by
  let e : A ≃ₗ[K] A.comap B.subtype :=
    { toFun := fun a ↦ ⟨⟨a.1, hab a.2⟩, a.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun b ↦ ⟨b.1.1, b.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e.symm.finrank_eq

/-- **Taylor-Yoshida Monodromy-Weight Filtration Coincidence Criterion**: if two ascending
filtrations `M` and `W` on a finite-dimensional `K`-vector space `V` vanish at `r₀` and `q + r₀`,
satisfy `M_r ≤ W_{q + r}`, and have equal graded dimensions at every step `r ∈ ℤ`, then
`M_r = W_{q + r}` for all `r ∈ ℤ`. -/
theorem filtration_coincides_of_graded {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (M W : ℤ → Submodule K V) (q r₀ : ℤ)
    (hM : Monotone M) (hW : Monotone W)
    (hM0 : M r₀ = ⊥) (hW0 : W (q + r₀) = ⊥)
    (hle : ∀ r : ℤ, M r ≤ W (q + r))
    (hgr : ∀ r : ℤ,
      Module.finrank K (M r ⧸ (M (r - 1)).comap (M r).subtype) =
        Module.finrank K (W (q + r) ⧸ (W (q + (r - 1))).comap (W (q + r)).subtype)) :
    ∀ r : ℤ, M r = W (q + r) := by
  have hlow : ∀ r : ℤ, r ≤ r₀ → M r = W (q + r) := by
    intro r hr
    have hm_bot : M r = ⊥ := le_bot_iff.mp (hM0 ▸ hM hr)
    have hw_bot : W (q + r) = ⊥ := le_bot_iff.mp (hW0 ▸ hW (by omega))
    rw [hm_bot, hw_bot]
  have hind : ∀ k : ℕ, M (r₀ + (k : ℤ)) = W (q + (r₀ + (k : ℤ))) := by
    intro k
    induction k with
    | zero => exact hlow (r₀ + 0) (by omega)
    | succ k ih =>
      set s : ℤ := r₀ + ((k + 1 : ℕ) : ℤ)
      have hs_sub : s - 1 = r₀ + (k : ℤ) := by
        simp only [s, Nat.cast_add, Nat.cast_one]
        ring
      have hM_step := Submodule.finrank_quotient_add_finrank ((M (s - 1)).comap (M s).subtype)
      rw [finrank_comap_subtype_of_le (hM (by omega : s - 1 ≤ s))] at hM_step
      have hW_step := Submodule.finrank_quotient_add_finrank
        ((W (q + (s - 1))).comap (W (q + s)).subtype)
      rw [finrank_comap_subtype_of_le (hW (by omega : q + (s - 1) ≤ q + s))] at hW_step
      have hprev : Module.finrank K (M (s - 1)) = Module.finrank K (W (q + (s - 1))) := by
        rw [hs_sub, ih]
      have hgr_s := hgr s
      exact Submodule.eq_of_le_of_finrank_eq (hle s) (by omega)
  intro r
  rcases le_or_gt r r₀ with hr | hr
  · exact hlow r hr
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r - r₀)
    have hr_eq : r = r₀ + (k : ℤ) := by omega
    rw [hr_eq]
    exact hind k

end MonodromyWeight

section GroundAndSharpness

/-- Elementary matrix unit `E_{i, j} : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)` mapping `v` to the vector
supported at coordinate `i` with entry `v j`. -/
def elemMat {n : ℕ} (i j : Fin n) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
  (LinearMap.single ℚ (fun _ : Fin n ↦ ℚ) i).comp (LinearMap.proj j)

/-- Pointwise evaluation of `elemMat i j v` at coordinate `k`. -/
@[scoped simp]
theorem elemMat_apply {n : ℕ} (i j k : Fin n) (v : Fin n → ℚ) :
    elemMat i j v k = if k = i then v j else 0 := by
  simp only [elemMat, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
  by_cases h : k = i
  · subst h
    simp only [Pi.single_eq_same, ↓reduceIte]
  · simp only [Pi.single_eq_of_ne h, h, ↓reduceIte]

/-- Elementary matrix multiplication rule `E_{i, j} ∘ E_{k, l} = δ_{j, k} E_{i, l}`. -/
@[scoped simp] theorem elemMat_comp {n : ℕ} (i j k l : Fin n) :
    (elemMat i j).comp (elemMat k l) = if j = k then elemMat i l else 0 := by
  ext v m
  by_cases hjk : j = k
  · subst hjk
    simp only [LinearMap.comp_apply, elemMat_apply, ↓reduceIte]
  · simp only [LinearMap.comp_apply, elemMat_apply, hjk, ↓reduceIte, LinearMap.zero_apply,
      Pi.zero_apply, ite_self]

/-- Iwahori-semistable place of unitary rank `3`, residue cardinality `5`, and prime `3`. -/
def rankThreePlace : IwahoriPlace := { n := 3, qw := 5, ell := 3 }

/-- Iwahori-semistable place of unitary rank `4`, residue cardinality `7`, and prime `5`. -/
def rankFourPlace : IwahoriPlace := { n := 4, qw := 7, ell := 5 }

/-- Exact field evaluation of `rankThreePlace`. -/
@[scoped simp] theorem rankThreePlace_fields :
    rankThreePlace.n = 3 ∧ rankThreePlace.qw = 5 ∧ rankThreePlace.ell = 3 := ⟨rfl, rfl, rfl⟩

/-- Exact field evaluation of `rankFourPlace`. -/
@[scoped simp] theorem rankFourPlace_fields :
    rankFourPlace.n = 4 ∧ rankFourPlace.qw = 7 ∧ rankFourPlace.ell = 5 := ⟨rfl, rfl, rfl⟩

/-- `rankThreePlace` satisfies all arithmetic admissibility conditions. -/
theorem iwahoriAdmissible_rankThree : iwahoriAdmissible rankThreePlace :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- `rankFourPlace` satisfies all arithmetic admissibility conditions. -/
theorem iwahoriAdmissible_rankFour : iwahoriAdmissible rankFourPlace :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Evaluation of `shimuraDim` and `stratumDim` on `rankThreePlace` and `rankFourPlace`. -/
theorem groundPlace_dims :
    shimuraDim rankThreePlace (by decide) = 2 ∧ stratumDim rankThreePlace 2 (by decide) = 1 ∧
      shimuraDim rankFourPlace (by decide) = 3 ∧ stratumDim rankFourPlace 2 (by decide) = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Standalone `rzRange` witness at `(n, r, k) = (3, 2, 0)`. -/
theorem rzRange_rankThree : rzRange rankThreePlace.n 2 0 := ⟨by decide, by decide, by decide⟩

/-- Explicit evaluation of `summandWeight`, `weilSqNorm`, and monodromy shifts over `ℚ`. -/
theorem rankThree_rzRange_weights :
    rzRange rankThreePlace.n (monoShiftR 2) (monoShiftK 0) ∧ summandWeight 2 2 0 = 4 ∧
      weilSqNorm ℚ rankThreePlace.qw (by decide) (summandDeg 2 2 0) (summandTwist 2 0) = 625 := by
  refine ⟨rzRange_monoShift_of_two_le rzRange_rankThree (by decide), by decide, ?_⟩
  norm_num [weilSqNorm, qwUnit, rankThreePlace, pureWeight, summandDeg, summandTwist]

/-- The two sample `IwahoriPlace` instances are distinct. -/
theorem rankThreePlace_ne_rankFourPlace : rankThreePlace ≠ rankFourPlace := by
  intro h
  have hn : rankThreePlace.n = rankFourPlace.n := congrArg IwahoriPlace.n h
  norm_num [rankThreePlace, rankFourPlace] at hn

/-- First concrete `CochainStep` on `Fin 3 → ℚ` (`q_w = 5`), with non-diagonal Jordan
Frobenius operators and nonzero differentials satisfying `dOut ∘ dIn = 0`. -/
def stepThreeOne : CochainStep ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) (Fin 3 → ℚ) where
  dIn := elemMat 0 1
  dOut := elemMat 2 1
  frobU := (5 : ℚ) • (elemMat 0 0 + elemMat 1 1 + elemMat 2 2) + elemMat 0 2
  frobV := (5 : ℚ) • (elemMat 0 0 + elemMat 1 1 + elemMat 2 2) + elemMat 0 2
  frobW := (5 : ℚ) • (elemMat 0 0 + elemMat 1 1 + elemMat 2 2) + elemMat 0 1

/-- Second distinct concrete `CochainStep` on `Fin 3 → ℚ` (`q_w = 7`). -/
def stepThreeTwo : CochainStep ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) (Fin 3 → ℚ) where
  dIn := elemMat 2 0
  dOut := elemMat 0 1
  frobU := (7 : ℚ) • (elemMat 0 0 + elemMat 1 1 + elemMat 2 2) + elemMat 1 2
  frobV := (7 : ℚ) • (elemMat 0 0 + elemMat 1 1 + elemMat 2 2) + elemMat 2 1
  frobW := (7 : ℚ) • (elemMat 0 0 + elemMat 1 1 + elemMat 2 2) + elemMat 1 2

/-- Differential and Frobenius field evaluations (`dIn`, `dOut`, `frobU`) on `stepThreeOne`. -/
theorem stepThreeOne_diff_eval :
    stepThreeOne.dIn (fun i ↦ (i.1 + 1 : ℚ)) 0 = 2 ∧
      stepThreeOne.dOut (fun i ↦ (i.1 + 1 : ℚ)) 2 = 2 ∧
      stepThreeOne.frobU (fun _ ↦ 1) 0 = 6 :=
  ⟨by norm_num [stepThreeOne], by norm_num [stepThreeOne], by norm_num [stepThreeOne]⟩

/-- Remaining Frobenius field evaluations (`frobV`, `frobW`) on `stepThreeOne`. -/
theorem stepThreeOne_frob_eval :
    stepThreeOne.frobV (fun _ ↦ 1) 0 = 6 ∧ stepThreeOne.frobW (fun _ ↦ 1) 0 = 6 :=
  ⟨by norm_num [stepThreeOne], by norm_num [stepThreeOne]⟩

/-- Differential and Frobenius field evaluations (`dIn`, `dOut`, `frobU`) on `stepThreeTwo`. -/
theorem stepThreeTwo_diff_eval :
    stepThreeTwo.dIn (fun i ↦ (i.1 + 1 : ℚ)) 2 = 1 ∧
      stepThreeTwo.dOut (fun i ↦ (i.1 + 1 : ℚ)) 0 = 2 ∧
      stepThreeTwo.frobU (fun _ ↦ 1) 1 = 8 :=
  ⟨by norm_num [stepThreeTwo], by norm_num [stepThreeTwo], by norm_num [stepThreeTwo]⟩

/-- Remaining Frobenius field evaluations (`frobV`, `frobW`) on `stepThreeTwo`. -/
theorem stepThreeTwo_frob_eval :
    stepThreeTwo.frobV (fun _ ↦ 1) 2 = 8 ∧ stepThreeTwo.frobW (fun _ ↦ 1) 1 = 8 :=
  ⟨by norm_num [stepThreeTwo], by norm_num [stepThreeTwo]⟩

/-- `stepThreeOne` satisfies `cochainCond` (`dOut ∘ dIn = 0`). -/
theorem cochainCond_stepThreeOne : cochainCond stepThreeOne := by simp [cochainCond, stepThreeOne]

/-- `stepThreeOne` satisfies `frobEquivStep`. -/
theorem frobEquivStep_stepThreeOne : frobEquivStep stepThreeOne := by
  refine ⟨?_, ?_⟩
  · simp [stepThreeOne, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul,
      LinearMap.smul_comp]
  · simp [stepThreeOne, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul,
      LinearMap.smul_comp]

/-- `stepThreeOne` satisfies `spectralStepCond`. -/
theorem spectralStepCond_stepThreeOne : spectralStepCond stepThreeOne :=
  ⟨cochainCond_stepThreeOne, frobEquivStep_stepThreeOne⟩

/-- `stepThreeTwo` satisfies both `cochainCond` and `frobEquivStep`. -/
theorem spectralStepCond_stepThreeTwo : spectralStepCond stepThreeTwo := by
  refine ⟨by simp [cochainCond, stepThreeTwo], ?_, ?_⟩
  · simp [stepThreeTwo, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul,
      LinearMap.smul_comp]
  · simp [stepThreeTwo, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul,
      LinearMap.smul_comp]

/-- Concrete evaluation of `rangeEquivIm` on `stepThreeOne`. -/
theorem rangeEquivIm_stepThreeOne :
    ((rangeEquivIm stepThreeOne cochainCond_stepThreeOne
      ⟨stepThreeOne.dIn (fun _ ↦ 1), LinearMap.mem_range_self _ _⟩).1 : Fin 3 → ℚ) 0 = 1 := by
  change stepThreeOne.dIn (fun _ ↦ 1) 0 = 1
  norm_num [stepThreeOne]

/-- Ground witness on `stepThreeOne` exercising `kerSubmod`, `imInKer`, `frobOnKer`,
`inducedFrobE2`, and `rangeEquivIm`. -/
theorem stepThreeOne_e2_eval :
    ∃ z : kerSubmod stepThreeOne,
      z ∈ imInKer stepThreeOne ∧
        (frobOnKer stepThreeOne spectralStepCond_stepThreeOne.2 z).1 0 = 5 ∧
        inducedFrobE2 stepThreeOne spectralStepCond_stepThreeOne.2
          (Submodule.Quotient.mk z) = 0 := by
  have hy : stepThreeOne.dIn (fun _ ↦ 1) ∈ LinearMap.range stepThreeOne.dIn :=
    LinearMap.mem_range_self stepThreeOne.dIn (fun _ ↦ 1)
  let z := (rangeEquivIm stepThreeOne spectralStepCond_stepThreeOne.1 ⟨_, hy⟩).1
  have him : z ∈ imInKer stepThreeOne :=
    (rangeEquivIm stepThreeOne spectralStepCond_stepThreeOne.1 ⟨_, hy⟩).2
  refine ⟨z, him, ?_, ?_⟩
  · rw [coe_frobOnKer_apply]
    change (stepThreeOne.frobV (stepThreeOne.dIn (fun _ ↦ 1))) 0 = 5
    norm_num [stepThreeOne]
  · rw [inducedFrobE2_mk, Submodule.Quotient.mk_eq_zero]
    exact imInKer_le_comap_frobOnKer stepThreeOne spectralStepCond_stepThreeOne.2 him

/-- The two ground `CochainStep` producers on `Fin 3 → ℚ` are distinct. -/
theorem stepThreeOne_ne_stepThreeTwo : stepThreeOne ≠ stepThreeTwo := by
  intro h
  have hd : stepThreeOne.dIn (fun _ ↦ 1) 0 = stepThreeTwo.dIn (fun _ ↦ 1) 0 := by rw [h]
  norm_num [stepThreeOne, stepThreeTwo] at hd

/-- First closed ground `MonodromyPair` on `Fin 4 → ℚ` (`n = 4, q_w = 7`), with regular
nilpotent `mono` (`N^3 ≠ 0`, `N^4 = 0`) and Frobenius eigenvalues `(1, 7, 49, 343)`. -/
def monoFourOne : MonodromyPair ℚ (Fin 4 → ℚ) where
  frob := elemMat 0 0 + (7 : ℚ) • elemMat 1 1 + (49 : ℚ) • elemMat 2 2 + (343 : ℚ) • elemMat 3 3
  mono := elemMat 1 0 + elemMat 2 1 + elemMat 3 2
  qw := 7

/-- Second distinct closed ground `MonodromyPair` on `Fin 4 → ℚ` (`q_w = 5`), featuring a
non-diagonal Jordan Frobenius operator and nilpotent monodromy. -/
def monoFourTwo : MonodromyPair ℚ (Fin 4 → ℚ) where
  frob := elemMat 0 0 + elemMat 0 1 + elemMat 1 1 +
    (5 : ℚ) • (elemMat 2 2 + elemMat 2 3 + elemMat 3 3)
  mono := elemMat 2 0 + elemMat 3 1
  qw := 5

/-- Field evaluation of `monoFourOne` (`qw`, `frob`, `mono`). -/
theorem monoFourOne_eval :
    monoFourOne.qw = 7 ∧
      monoFourOne.frob (fun _ ↦ 1) 3 = 343 ∧
      monoFourOne.mono (fun _ ↦ 1) 3 = 1 :=
  ⟨rfl, by norm_num [monoFourOne], by norm_num [monoFourOne]⟩

/-- Field evaluation of `monoFourTwo` (`qw`, `frob`, `mono`). -/
theorem monoFourTwo_eval :
    monoFourTwo.qw = 5 ∧
      monoFourTwo.frob (fun _ ↦ 1) 0 = 2 ∧
      monoFourTwo.mono (fun _ ↦ 1) 2 = 1 :=
  ⟨rfl, by norm_num [monoFourTwo], by norm_num [monoFourTwo]⟩

/-- Both ground `MonodromyPair` producers on `Fin 4 → ℚ` satisfy `twistRel`. -/
theorem twistRel_monoFour_both : twistRel monoFourOne ∧ twistRel monoFourTwo := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · simp [monoFourOne, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul,
      LinearMap.smul_comp, smul_add, smul_smul]
    norm_num
  · simp [monoFourTwo, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul,
      LinearMap.smul_comp, smul_add]
    abel

/-- Exact nilpotency index (`N^3 ≠ 0`, `N^4 = 0`) and `shiftedEnd` evaluation on `monoFourOne`. -/
theorem monoFourOne_nilpotent :
    monoFourOne.mono ^ 3 ≠ 0 ∧ monoFourOne.mono ^ 4 = 0 ∧
      shiftedEnd monoFourOne.frob 1 (elemMat 0 0 (fun _ ↦ 1)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h3
    have hv : ((monoFourOne.mono ^ 3) (fun _ ↦ 1)) 3 = 0 :=
      congrFun (LinearMap.congr_fun h3 _) 3
    have hcalc : ((monoFourOne.mono ^ 3) (fun _ ↦ 1)) 3 = 1 := by
      change (monoFourOne.mono (monoFourOne.mono (monoFourOne.mono (fun _ ↦ 1)))) 3 = 1
      norm_num [monoFourOne]
    linarith
  · change monoFourOne.mono.comp
      (monoFourOne.mono.comp (monoFourOne.mono.comp monoFourOne.mono)) = 0
    simp [monoFourOne, LinearMap.add_comp, LinearMap.comp_add]
  · rw [shiftedEnd_apply, one_smul, sub_eq_zero, ← LinearMap.comp_apply]
    simp [monoFourOne, LinearMap.add_comp, LinearMap.smul_comp]

/-- The two ground `MonodromyPair` producers on `Fin 4 → ℚ` are distinct. -/
theorem monoFourOne_ne_monoFourTwo : monoFourOne ≠ monoFourTwo := by
  intro h
  have hq : monoFourOne.qw = monoFourTwo.qw := congrArg MonodromyPair.qw h
  norm_num [monoFourOne, monoFourTwo] at hq

/-- Closed ground `GradedLefschetz` on `Fin 3 → ℚ` (`r = 1, q = 2, q_w = 5`), with invertible
upper-unitriangular shear `iterMono` and non-diagonal Frobenius operators. -/
def gradThree : GradedLefschetz ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) (Fin 3 → ℚ) where
  r := 1
  q := 2
  qw := 5
  iterMono := elemMat 0 0 + elemMat 0 1 + elemMat 1 1 + elemMat 1 2 + elemMat 2 2
  stepMono := elemMat 2 1
  frobPos := elemMat 0 0 + elemMat 0 2 + elemMat 1 1 + elemMat 2 2
  frobNeg := (5 : ℚ) • (elemMat 0 0 + elemMat 0 2 + elemMat 1 1 + elemMat 2 2)
  frobNext := (25 : ℚ) • (elemMat 0 0 + elemMat 1 1 + elemMat 2 2) + elemMat 0 1

/-- Degenerate `GradedLefschetz` counterexample on `Fin 3 → ℚ` (`q_w = 7`) whose `iterMono` has
`iterMono^2 = 0` and `iterMono ≠ 0` while preserving Frobenius equivariance. -/
def degenGrad : GradedLefschetz ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) (Fin 3 → ℚ) where
  r := 1
  q := 2
  qw := 7
  iterMono := elemMat 2 0
  stepMono := 0
  frobPos := elemMat 0 0 + (7 : ℚ) • elemMat 1 1 + (7 : ℚ) • elemMat 2 2
  frobNeg := elemMat 0 0 + (7 : ℚ) • elemMat 1 1 + (7 : ℚ) • elemMat 2 2
  frobNext := elemMat 0 0 + (7 : ℚ) • elemMat 1 1 + (49 : ℚ) • elemMat 2 2

/-- Scalar and operator field evaluations (`r`, `q`, `qw`, `frobNext`) on `gradThree`. -/
theorem gradThree_params :
    gradThree.r = 1 ∧ gradThree.q = 2 ∧ gradThree.qw = 5 ∧ gradThree.frobNext (fun _ ↦ 1) 0 = 26 :=
  ⟨rfl, rfl, rfl, by norm_num [gradThree]⟩

/-- Monodromy and Frobenius field evaluations (`iterMono`, `stepMono`, `frobPos`, `frobNeg`) on
`gradThree`. -/
theorem gradThree_ops :
    gradThree.iterMono (fun _ ↦ 1) 0 = 2 ∧
      gradThree.stepMono (fun _ ↦ 1) 2 = 1 ∧
      gradThree.frobPos (fun _ ↦ 1) 0 = 2 ∧
      gradThree.frobNeg (fun _ ↦ 1) 0 = 10 :=
  ⟨by norm_num [gradThree], by norm_num [gradThree],
    by norm_num [gradThree], by norm_num [gradThree]⟩

/-- Scalar and operator field evaluations on `degenGrad` (`r`, `q`, `qw`, `frobNext`). -/
theorem degenGrad_params :
    degenGrad.r = 1 ∧ degenGrad.q = 2 ∧ degenGrad.qw = 7 ∧ degenGrad.frobNext (fun _ ↦ 1) 2 = 49 :=
  ⟨rfl, rfl, rfl, by norm_num [degenGrad]⟩

/-- Monodromy and Frobenius field evaluations (`iterMono`, `stepMono`, `frobPos`, `frobNeg`) on
`degenGrad`. -/
theorem degenGrad_ops :
    degenGrad.iterMono (fun _ ↦ 1) 2 = 1 ∧
      degenGrad.stepMono (fun _ ↦ 1) 0 = 0 ∧
      degenGrad.frobPos (fun _ ↦ 1) 1 = 7 ∧
      degenGrad.frobNeg (fun _ ↦ 1) 2 = 7 :=
  ⟨by norm_num [degenGrad], by norm_num [degenGrad],
    by norm_num [degenGrad], by norm_num [degenGrad]⟩

/-- `gradThree` satisfies `lefschetzTwist`. -/
theorem lefschetzTwist_gradThree : lefschetzTwist gradThree := by
  refine ⟨by decide, ?_, ?_⟩
  · simp [gradThree, LinearMap.comp_add, LinearMap.add_comp, LinearMap.smul_comp, smul_add]
    abel
  · simp [gradThree, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul,
      LinearMap.smul_comp, smul_add, smul_smul]
    norm_num

/-- `gradThree` satisfies `ker iterMono = ⊥` and nontrivial `primKernel` membership. -/
theorem gradThree_lefschetz :
    lefschetzTwist gradThree ∧ LinearMap.ker gradThree.iterMono = ⊥ ∧
      elemMat 0 0 (fun _ ↦ 1) ∈ primKernel gradThree := by
  have hker : LinearMap.ker gradThree.iterMono = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 : gradThree.iterMono x 0 = 0 := congrFun hx 0
    have h1 : gradThree.iterMono x 1 = 0 := congrFun hx 1
    have h2 : gradThree.iterMono x 2 = 0 := congrFun hx 2
    simp only [gradThree, LinearMap.add_apply] at h0 h1 h2
    norm_num at h0 h1 h2
    ext i
    fin_cases i
    · change x 0 = 0
      linarith
    · change x 1 = 0
      linarith
    · change x 2 = 0
      linarith
  refine ⟨lefschetzTwist_gradThree, hker, ?_⟩
  rw [primKernel, LinearMap.mem_ker, LinearMap.comp_apply]
  ext i
  fin_cases i
  · norm_num [gradThree]
  · norm_num [gradThree]
  · norm_num [gradThree]

/-- Concrete evaluation of `lefschetzEquiv` on `gradThree`. -/
theorem gradThree_equiv_eval :
    lefschetzEquiv gradThree gradThree_lefschetz.2.1 rfl (fun _ ↦ 1) 0 = 2 := by
  rw [lefschetzEquiv_apply]
  norm_num [gradThree]

/-- The two ground `GradedLefschetz` producers on `Fin 3 → ℚ` (`gradThree` and `degenGrad`)
are distinct. -/
theorem gradThree_ne_degenGrad : gradThree ≠ degenGrad := by
  intro h
  have hq : gradThree.qw = degenGrad.qw := congrArg GradedLefschetz.qw h
  norm_num [gradThree, degenGrad] at hq

/-- Uncompensated Frobenius weight `pureWeight (summandDeg q r k) r` omitting the `-k` twist. -/
def unshiftedWeight (q r k : ℤ) : ℤ := pureWeight (summandDeg q r k) r

/-- Omitting the `-k` Tate twist yields `q + r - 2k`, varying linearly with `k`. -/
@[scoped simp] theorem unshiftedWeight_eq (q r k : ℤ) : unshiftedWeight q r k = q + r - 2 * k := by
  simp only [unshiftedWeight, pureWeight, summandDeg]
  ring

/-- **Sharpness Counterexample 1 (Mismatched Tate Twist Breaks Weight Constancy)**: on `n = 3` at
`(q, r) = (2, 0)`, both `k = 0` and `k = 1` lie in `rzRange 3 0 k` with `summandWeight = 2`,
whereas `unshiftedWeight` drops from `2` to `0`. -/
theorem sharpness_mismatched_twist :
    rzRange 3 0 0 ∧ rzRange 3 0 1 ∧
      summandWeight 2 0 0 = summandWeight 2 0 1 ∧ unshiftedWeight 2 0 0 ≠ unshiftedWeight 2 0 1 :=
  ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, by decide⟩

/-- **Sharpness Counterexample 2 (Degenerate Nilpotent Operator Fails Hard-Lefschetz Bijectivity)**:
`degenGrad` satisfies `lefschetzTwist`, `iterMono^2 = 0`, and `iterMono ≠ 0` on `Fin 3 → ℚ`,
yet `iterMono` is not bijective because `ker(iterMono) ≠ ⊥`. -/
theorem sharpness_degenerate_lefschetz :
    lefschetzTwist degenGrad ∧ degenGrad.iterMono ^ 2 = 0 ∧
      degenGrad.iterMono ≠ 0 ∧ ¬ Function.Bijective degenGrad.iterMono := by
  refine ⟨⟨by decide, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [degenGrad, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul,
      LinearMap.smul_comp]
  · simp [degenGrad]
  · change degenGrad.iterMono.comp degenGrad.iterMono = 0
    simp [degenGrad]
  · intro h0
    have hv : degenGrad.iterMono (fun _ ↦ 1) 2 = 0 := congrFun (LinearMap.congr_fun h0 _) 2
    norm_num [degenGrad] at hv
  · intro hbij
    have heq : degenGrad.iterMono (elemMat 1 1 (fun _ ↦ 1)) = degenGrad.iterMono 0 := by
      rw [map_zero, ← LinearMap.comp_apply]
      simp [degenGrad]
    have h1 : elemMat 1 1 (fun _ : Fin 3 ↦ (1 : ℚ)) 1 = (0 : Fin 3 → ℚ) 1 :=
      congrFun (hbij.1 heq) 1
    norm_num at h1

/-- **Sharpness Counterexample 3 (Non-Degeneration at `E_1` when `d_1 ≠ 0`)**: `stepThreeOne` is a
Frobenius-equivariant cochain step (`dOut ∘ dIn = 0`) with `dIn ≠ 0`, nontrivial coboundaries
`imInKer ≠ ⊥`, and strict cocycle subspace `kerSubmod < ⊤` (`E_2` is a strict subquotient). -/
theorem sharpness_nondegenerate_d1 :
    spectralStepCond stepThreeOne ∧ stepThreeOne.dIn ≠ 0 ∧
      imInKer stepThreeOne ≠ ⊥ ∧ kerSubmod stepThreeOne < ⊤ := by
  have hne : stepThreeOne.dIn ≠ 0 := fun h0 ↦ by
    have hv : stepThreeOne.dIn (fun _ ↦ 1) 0 = 0 := congrFun (LinearMap.congr_fun h0 _) 0
    norm_num [stepThreeOne] at hv
  have him : imInKer stepThreeOne ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    rcases stepThreeOne_e2_eval with ⟨z, hz, hfz, _⟩
    refine ⟨z, hz, fun hz0 ↦ ?_⟩
    rw [hz0, map_zero] at hfz
    norm_num at hfz
  have hlt : kerSubmod stepThreeOne < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hmem : (fun _ : Fin 3 ↦ (1 : ℚ)) ∈ kerSubmod stepThreeOne := htop ▸ Submodule.mem_top
    have h2 : stepThreeOne.dOut (fun _ ↦ 1) 2 = 0 := congrFun (mem_kerSubmod_iff _ _ |>.mp hmem) 2
    norm_num [stepThreeOne] at h2
  exact ⟨spectralStepCond_stepThreeOne, hne, him, hlt⟩

end GroundAndSharpness

end NumberTheory.GaloisRepresentations.NearbyCycleSpectral
