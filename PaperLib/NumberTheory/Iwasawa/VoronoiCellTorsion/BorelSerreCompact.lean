module

public import PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
public import PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.EquivariantSmithBound
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Borel–Serre Equivariant Cell Torsion, Soulé Chern Transfer, and Multi-Prime Log-Torsion Sums

Following A. Borel and J.-P. Serre (*Corners and arithmetic groups*, Comment. Math. Helv. **48**
(1973), 436–491, §§9–11), C. Soulé (*$K$-théorie des anneaux d'entiers de corps de nombres et
cohomologie étale*, Invent. Math. **55** (1979), 251–295, Theorem 1), and C. Soulé (*Perfect forms
and the Vandiver conjecture*, Duke Math. J. **97** (1999), 205–230, §§1–3), this module assembles
the Voronoi perfect-form cone (`PerfectFormCone`) and the Gabber–Soulé Hadamard boundary torsion
bound (`EquivariantSmithBound`) with Soulé's `i!`-prime-to-$\ell$ Chern transfer to establish
uniform number-field Voronoi envelopes and convergent multi-prime logarithmic torsion bounds.

## Mathematical Overview

1. **Number-Field Discriminant Envelope `nfCellBound`**:
   For any number field $F$, real constant $C_0$, degree exponent $B_0 \in \mathbb{N}$, and rank
   parameter $N \in \mathbb{N}$, we define the exact Borel–Serre / Voronoi cell-complex envelope
   $$\mathrm{nfCellBound}(F, C_0, B_0, N) =
     \exp\bigl(C_0 ([F : \mathbb{Q}] \cdot N)^{B_0} \log(2 |D_F|)\bigr),$$
   proving $|D_F| \ge 1$, $\log(2 |D_F|) \ge \log 2 > 0$, monotonicity in $(C_0, B_0, N)$, and
   multiplicative and additive absorption laws for combining cell-orbit counts, stabilizer torsion,
   and Hadamard boundary column norms into a single exponential envelope.
2. **Equivariant Voronoi–Borel–Serre Cell Torsion**:
   Pairing a Voronoi positive-definite cell form $Q \in M_N(\mathbb{R})$ with a column-bounded
   cellular boundary operator $D \in M_{B \times A}(\mathbb{Z})$ in `VoronoiCell N A B`
   (`IsAdmissibleCell`), we bound the combined equivariant log-torsion
   $\log |\mathrm{Aut}_{\mathbb{Z}}(Q)| + \log |\mathrm{tors}(\mathrm{coker}\,D)|$ by
   $N^2 \log 3 + B \log M$ and absorb it into `nfCellBound` when cell counts and log-norms obey
   Voronoi polynomial bounds, while establishing coprimality of Minkowski's stabilizer bound to
   all primes $\ell > N + 1$.
3. **Soulé's `i!`-Prime-to-$\ell$ Chern Transfer (`2 ≤ i`, `i < ℓ`)**:
   Whenever an additive homomorphism $\mathrm{ch} : K \to+ H$ onto an $\ell$-primary torsion group
   $H$ (`IsPrimePrimary H ℓ`) has cokernel annihilated by $i!$ (`IsSouleChern i ch`) with
   $2 \le i < \ell$, coprimality $\gcd(i!, \ell) = 1$ forces surjectivity of $\mathrm{ch}$, and for
   finite $K$ restricts to a surjection `primeTors K ℓ ↠ H`, yielding
   $\log |H| \le \log |\mathrm{primeTors}(K, \ell)|$. We also construct a counterexample at
   $\ell = i = 3$ (`modThreeNine : ZMod 3 →+ ZMod 9`) showing failure when $\ell \le i$.
4. **Convergent Multi-Prime Log-Torsion Sums (`∑ r ∈ L, log |tors_r| ≤ log |tors|`)**:
   Summation across distinct primes $r \in L$ (`L : Finset Nat.Primes`) injects the product of
   $r$-primary torsion subgroups into `Submodule.torsion ℤ M`, proving the convergent bound
   $\sum_{r \in L} \log |\mathrm{primeTors}(M, r)| \le \log |\mathrm{tors}_{\mathbb{Z}}(M)|$.
   Splitting any finite prime set $L$ at the Soulé threshold $i$ (`r ≤ i` vs `i < r`) yields an
   $L$-independent `nfCellBound` upper bound, contrasted against divergence of uncoupled prime sums
   $\sum_{r \in L} \log r$.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.BorelSerreCompact

open Finset Function Matrix Module Submodule
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.EquivariantSmithBound
open scoped nonZeroDivisors

/-! ### 1. Number-Field Voronoi–Borel–Serre Envelope and Absorption Laws -/

/-- Logarithmic discriminant factor $\log(2 |D_F|)$ of a number field $F$. -/
@[expose]
noncomputable def discrLog (F : Type*) [Field F] [NumberField F] : ℝ :=
  Real.log (2 * ((NumberField.discr F).natAbs : ℝ))

/-- Polynomial-in-rank exponent $C_0 ([F : \mathbb{Q}] \cdot N)^{B_0} \log(2 |D_F|)$ governing
Voronoi / Borel–Serre arithmetic cell counts over a number field $F$. -/
@[expose]
noncomputable def voronoiExp (F : Type*) [Field F] [NumberField F]
    (C₀ : ℝ) (B₀ N : ℕ) : ℝ :=
  C₀ * ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ B₀ * discrLog F

/-- Number-field Voronoi–Borel–Serre cell-complex envelope
$\exp\bigl(C_0 ([F : \mathbb{Q}] \cdot N)^{B_0} \log(2 |D_F|)\bigr)$. -/
@[expose]
noncomputable def nfCellBound (F : Type*) [Field F] [NumberField F]
    (C₀ : ℝ) (B₀ N : ℕ) : ℝ :=
  Real.exp (voronoiExp F C₀ B₀ N)

@[scoped simp]
theorem nfCellBound_eq (F : Type*) [Field F] [NumberField F] (C₀ : ℝ) (B₀ N : ℕ) :
    nfCellBound F C₀ B₀ N =
      Real.exp (C₀ * ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ B₀ *
        Real.log (2 * ((NumberField.discr F).natAbs : ℝ))) :=
  rfl

private theorem one_le_natAbs_discr (F : Type*) [Field F] [NumberField F] :
    1 ≤ (NumberField.discr F).natAbs :=
  Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)

theorem log_two_le_discrLog (F : Type*) [Field F] [NumberField F] :
    Real.log 2 ≤ discrLog F := by
  rw [discrLog]
  have h1 : (1 : ℝ) ≤ ((NumberField.discr F).natAbs : ℝ) := by
    exact_mod_cast one_le_natAbs_discr F
  exact Real.log_le_log (by norm_num) (by linarith)

theorem discrLog_pos (F : Type*) [Field F] [NumberField F] :
    0 < discrLog F :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_two_le_discrLog F)

@[scoped simp]
theorem discrLog_rat : discrLog ℚ = Real.log 2 := by
  simp [discrLog]

private theorem one_le_finrank_nf (F : Type*) [Field F] [NumberField F] :
    1 ≤ Module.finrank ℚ F :=
  Module.finrank_pos

theorem voronoiExp_nonneg (F : Type*) [Field F] [NumberField F]
    {C₀ : ℝ} (hC : 0 ≤ C₀) (B₀ N : ℕ) :
    0 ≤ voronoiExp F C₀ B₀ N := by
  unfold voronoiExp
  have hd : 0 ≤ discrLog F := (discrLog_pos F).le
  positivity

theorem one_le_nfCellBound (F : Type*) [Field F] [NumberField F]
    {C₀ : ℝ} (hC : 0 ≤ C₀) (B₀ N : ℕ) :
    1 ≤ nfCellBound F C₀ B₀ N :=
  Real.one_le_exp (voronoiExp_nonneg F hC B₀ N)

theorem nfCellBound_pos (F : Type*) [Field F] [NumberField F] (C₀ : ℝ) (B₀ N : ℕ) :
    0 < nfCellBound F C₀ B₀ N :=
  Real.exp_pos _

theorem nfCellBound_rat (C₀ : ℝ) (B₀ N : ℕ) :
    nfCellBound ℚ C₀ B₀ N = Real.exp (C₀ * (N : ℝ) ^ B₀ * Real.log 2) := by
  simp [nfCellBound, voronoiExp]

theorem voronoiExp_mono (F : Type*) [Field F] [NumberField F]
    {C₁ C₂ : ℝ} {B₁ B₂ N₁ N₂ : ℕ}
    (hC₀ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (hB : B₁ ≤ B₂) (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) :
    voronoiExp F C₁ B₁ N₁ ≤ voronoiExp F C₂ B₂ N₂ := by
  unfold voronoiExp
  have hd : 0 ≤ discrLog F := (discrLog_pos F).le
  have hdeg : 1 ≤ Module.finrank ℚ F * N₁ := Nat.mul_pos (one_le_finrank_nf F) hN₁
  have hbase1 : (1 : ℝ) ≤ ((Module.finrank ℚ F * N₁ : ℕ) : ℝ) := by exact_mod_cast hdeg
  have hbase_le : ((Module.finrank ℚ F * N₁ : ℕ) : ℝ) ≤ ((Module.finrank ℚ F * N₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left _ hN
  have hpow1 : ((Module.finrank ℚ F * N₁ : ℕ) : ℝ) ^ B₁ ≤
      ((Module.finrank ℚ F * N₁ : ℕ) : ℝ) ^ B₂ :=
    pow_le_pow_right₀ hbase1 hB
  have hpow2 : ((Module.finrank ℚ F * N₁ : ℕ) : ℝ) ^ B₂ ≤
      ((Module.finrank ℚ F * N₂ : ℕ) : ℝ) ^ B₂ :=
    pow_le_pow_left₀ (by positivity) hbase_le B₂
  have hpow : ((Module.finrank ℚ F * N₁ : ℕ) : ℝ) ^ B₁ ≤
      ((Module.finrank ℚ F * N₂ : ℕ) : ℝ) ^ B₂ := hpow1.trans hpow2
  have hmul : C₁ * ((Module.finrank ℚ F * N₁ : ℕ) : ℝ) ^ B₁ ≤
      C₂ * ((Module.finrank ℚ F * N₂ : ℕ) : ℝ) ^ B₂ :=
    mul_le_mul hC hpow (by positivity) (hC₀.trans hC)
  exact mul_le_mul_of_nonneg_right hmul hd

theorem nfCellBound_mono (F : Type*) [Field F] [NumberField F]
    {C₁ C₂ : ℝ} {B₁ B₂ N₁ N₂ : ℕ}
    (hC₀ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (hB : B₁ ≤ B₂) (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) :
    nfCellBound F C₁ B₁ N₁ ≤ nfCellBound F C₂ B₂ N₂ :=
  Real.exp_le_exp.mpr (voronoiExp_mono F hC₀ hC hB hN₁ hN)

/-- Multiplicative envelope absorption: the product of two `nfCellBound` envelopes in rank $N \ge 1$
is bounded by `nfCellBound F (C₀ + C₁) (max B₀ B₁) N`. -/
theorem nfCellBound_mul_le (F : Type*) [Field F] [NumberField F]
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (B₀ B₁ : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    nfCellBound F C₀ B₀ N * nfCellBound F C₁ B₁ N ≤
      nfCellBound F (C₀ + C₁) (max B₀ B₁) N := by
  unfold nfCellBound
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h0 := voronoiExp_mono F hC₀ le_rfl (le_max_left B₀ B₁) hN le_rfl
  have h1 := voronoiExp_mono F hC₁ le_rfl (le_max_right B₀ B₁) hN le_rfl
  have hsum : voronoiExp F C₀ (max B₀ B₁) N + voronoiExp F C₁ (max B₀ B₁) N =
      voronoiExp F (C₀ + C₁) (max B₀ B₁) N := by
    unfold voronoiExp
    ring
  linarith

/-- Additive envelope absorption: the sum of two `nfCellBound` envelopes in rank $N \ge 1$ is
bounded by `nfCellBound F (C₀ + C₁ + 1) (max B₀ B₁) N`. -/
theorem nfCellBound_add_le (F : Type*) [Field F] [NumberField F]
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (B₀ B₁ : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    nfCellBound F C₀ B₀ N + nfCellBound F C₁ B₁ N ≤
      nfCellBound F (C₀ + C₁ + 1) (max B₀ B₁) N := by
  let Bm := max B₀ B₁
  have h0 : nfCellBound F C₀ B₀ N ≤ nfCellBound F (C₀ + C₁) Bm N :=
    nfCellBound_mono F hC₀ (by linarith) (le_max_left B₀ B₁) hN le_rfl
  have h1 : nfCellBound F C₁ B₁ N ≤ nfCellBound F (C₀ + C₁) Bm N :=
    nfCellBound_mono F hC₁ (by linarith) (le_max_right B₀ B₁) hN le_rfl
  have hlog2 : Real.log 2 ≤ voronoiExp F 1 Bm N := by
    have hdeg : 1 ≤ Module.finrank ℚ F * N := Nat.mul_pos (one_le_finrank_nf F) hN
    have hpow : (1 : ℝ) ≤ ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ Bm :=
      one_le_pow₀ (by exact_mod_cast hdeg)
    have hd := log_two_le_discrLog F
    have hd_pos := (discrLog_pos F).le
    unfold voronoiExp
    nlinarith
  have htwo : 2 * nfCellBound F (C₀ + C₁) Bm N ≤ nfCellBound F (C₀ + C₁ + 1) Bm N := by
    unfold nfCellBound
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hadd : voronoiExp F 1 Bm N + voronoiExp F (C₀ + C₁) Bm N =
        voronoiExp F (C₀ + C₁ + 1) Bm N := by
      unfold voronoiExp
      ring
    linarith
  linarith

/-- Polynomial rank-multiplicity absorption: multiplying `nfCellBound F C₀ B₀ N` by
$(N : \mathbb{R})$ ($N \ge 1$) is absorbed into `nfCellBound F (C₀ + 2) (B₀ + 1) N`. -/
theorem nat_mul_nfCellBound_le (F : Type*) [Field F] [NumberField F]
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (B₀ : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * nfCellBound F C₀ B₀ N ≤ nfCellBound F (C₀ + 2) (B₀ + 1) N := by
  have hN_le_exp : (N : ℝ) ≤ Real.exp (voronoiExp F 2 1 N) := by
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 : ℝ) / 2) := by
        linarith [Real.add_one_le_exp (-(1 : ℝ) / 2)]
      have hprod : Real.exp ((1 : ℝ) / 2) * Real.exp (-(1 : ℝ) / 2) = 1 := by
        rw [← Real.exp_add]
        norm_num
      have hexp_half : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
        nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp_half
    have hdeg : N ≤ Module.finrank ℚ F * N :=
      Nat.le_mul_of_pos_left N (one_le_finrank_nf F)
    have hdegR : (N : ℝ) ≤ ((Module.finrank ℚ F * N : ℕ) : ℝ) := by exact_mod_cast hdeg
    have hd : (1 : ℝ) / 2 ≤ discrLog F := hlog2.trans (log_two_le_discrLog F)
    have hlin : (N : ℝ) ≤ voronoiExp F 2 1 N := by
      unfold voronoiExp
      rw [pow_one]
      nlinarith
    have hexpN : (N : ℝ) ≤ Real.exp (N : ℝ) := by
      linarith [Real.add_one_le_exp (N : ℝ)]
    exact hexpN.trans (Real.exp_le_exp.mpr hlin)
  calc (N : ℝ) * nfCellBound F C₀ B₀ N
      ≤ nfCellBound F 2 1 N * nfCellBound F C₀ B₀ N :=
        mul_le_mul_of_nonneg_right hN_le_exp (nfCellBound_pos F C₀ B₀ N).le
    _ ≤ nfCellBound F (2 + C₀) (max 1 B₀) N :=
        nfCellBound_mul_le F (by norm_num) hC₀ 1 B₀ hN
    _ ≤ nfCellBound F (C₀ + 2) (B₀ + 1) N :=
        nfCellBound_mono F (by linarith) (by linarith) (by omega) hN le_rfl

/-! ### 2. Equivariant Voronoi–Borel–Serre Cell Carrier and Torsion Envelope -/

/-- Pure-data equivariant Voronoi–Borel–Serre cell carrier pairing an $N \times N$ quadratic form
`cellForm`, a $B \times A$ integer cellular boundary matrix `cellBdry`, and a column-norm cap
`normCap`. -/
structure VoronoiCell (N A B : ℕ) where
  /-- Positive-definite cone matrix attached to the Voronoi cell. -/
  cellForm : Matrix (Fin N) (Fin N) ℝ
  /-- Integer cellular boundary operator $d_k : \mathbb{Z}^A \to \mathbb{Z}^B$. -/
  cellBdry : Matrix (Fin B) (Fin A) ℤ
  /-- Upper bound on the Euclidean $\ell^2$-norms of columns of `cellBdry`. -/
  normCap : ℝ

@[scoped ext]
theorem VoronoiCell.ext {N A B : ℕ} {C₁ C₂ : VoronoiCell N A B}
    (hQ : C₁.cellForm = C₂.cellForm) (hD : C₁.cellBdry = C₂.cellBdry)
    (hM : C₁.normCap = C₂.normCap) :
    C₁ = C₂ := by
  cases C₁
  cases C₂
  congr

/-- Admissibility predicate on `C : VoronoiCell N A B`: `cellForm` lies in the open
positive-definite cone and `cellBdry` has column $\ell^2$-norms bounded by `normCap ≥ 1`. -/
@[expose]
def IsAdmissibleCell {N A B : ℕ} (C : VoronoiCell N A B) : Prop :=
  C.cellForm.PosDef ∧ 1 ≤ C.normCap ∧ IsColBounded C.cellBdry C.normCap

/-- Order $|\mathrm{Aut}_{\mathbb{Z}}(Q)|$ of the integral stabilizer of the Voronoi cell form. -/
@[expose]
noncomputable def stabCard {N A B : ℕ} (C : VoronoiCell N A B) : ℕ :=
  Nat.card (intStabilizer C.cellForm)

/-- Combined equivariant log-torsion functional $\log |\mathrm{Aut}_{\mathbb{Z}}(Q)| +
\log |\mathrm{tors}(\mathrm{coker}\,D)|$ of `C : VoronoiCell N A B`. -/
@[expose]
noncomputable def cellTorsBound {N A B : ℕ} (C : VoronoiCell N A B) : ℝ :=
  Real.log (stabCard C : ℝ) + logTorsion C.cellBdry

theorem isAdmissible_iff {N A B : ℕ} (C : VoronoiCell N A B) :
    IsAdmissibleCell C ↔
      C.cellForm.PosDef ∧ 1 ≤ C.normCap ∧ IsColBounded C.cellBdry C.normCap :=
  Iff.rfl

theorem arithMin_cell_pos {N A B : ℕ} (hN : 1 ≤ N) {C : VoronoiCell N A B}
    (hC : IsAdmissibleCell C) :
    0 < arithMin C.cellForm :=
  (arithMin_pos_and_nonempty hN hC.1).1

theorem arithMin_cell_le {N A B : ℕ} (hN : 2 ≤ N) {C : VoronoiCell N A B}
    (hC : IsAdmissibleCell C) :
    arithMin C.cellForm ≤ hermiteConst N * C.cellForm.det ^ ((1 : ℝ) / N) :=
  arithMin_le_hermiteConst_mul hN hC.1

theorem stabCard_pos {N A B : ℕ} {C : VoronoiCell N A B} (hC : IsAdmissibleCell C) :
    1 ≤ stabCard C := by
  have : Finite (intStabilizer C.cellForm) := (finite_intStabilizer hC.1).to_subtype
  have : Nonempty (intStabilizer C.cellForm) := ⟨⟨1, one_mem_intStabilizer C.cellForm⟩⟩
  exact Nat.card_pos

theorem stabCard_le_three_pow {N A B : ℕ} {C : VoronoiCell N A B} (hC : IsAdmissibleCell C) :
    stabCard C ≤ 3 ^ (N * N) :=
  natCard_intStabilizer_le_pow hC.1 Nat.prime_three le_rfl

/-- Large-prime stabilizer torsion-freeness: every prime $\ell > N + 1$ is coprime to Minkowski's
stabilizer order bound `minkowskiBound N`. -/
theorem coprime_minkowski_cell {N ℓ : ℕ} (hℓ : ℓ.Prime) (hgt : N + 1 < ℓ) :
    Nat.Coprime (minkowskiBound N) ℓ :=
  coprime_minkowskiBound_of_gt hℓ hgt

theorem cellTorsBound_nonneg {N A B : ℕ} {C : VoronoiCell N A B} (hC : IsAdmissibleCell C) :
    0 ≤ cellTorsBound C := by
  have h1 : 0 ≤ Real.log (stabCard C : ℝ) :=
    Real.log_nonneg (by exact_mod_cast stabCard_pos hC)
  exact add_nonneg h1 (logTorsion_nonneg C.cellBdry)

/-- **Borel–Serre Equivariant Cell Log-Torsion Bound**: for any admissible cell
`C : VoronoiCell N A B`, its combined stabilizer and boundary log-torsion is bounded by
$N^2 \log 3 + B \log(\mathrm{normCap}(C))$. -/
theorem cellTorsBound_le {N A B : ℕ} {C : VoronoiCell N A B} (hC : IsAdmissibleCell C) :
    cellTorsBound C ≤ ((N * N : ℕ) : ℝ) * Real.log 3 + (B : ℝ) * Real.log C.normCap := by
  have hstab_pos : (0 : ℝ) < (stabCard C : ℝ) := by exact_mod_cast stabCard_pos hC
  have hstab_le : Real.log (stabCard C : ℝ) ≤ ((N * N : ℕ) : ℝ) * Real.log 3 := by
    have hpow : (stabCard C : ℝ) ≤ (3 : ℝ) ^ (N * N) := by
      exact_mod_cast stabCard_le_three_pow hC
    have hlog := Real.log_le_log hstab_pos hpow
    rwa [Real.log_pow] at hlog
  have hbdry_le : logTorsion C.cellBdry ≤ (B : ℝ) * Real.log C.normCap :=
    logTorsion_le_rows hC.2.2 hC.2.1
  unfold cellTorsBound
  linarith

/-- **Number-Field Voronoi Cell-Complex Log-Torsion Envelope**: if an admissible Voronoi cell
over a number field $F$ in rank $N \ge 1$ has $B \le \mathrm{nfCellBound}(F, C_0, B_0, N)$ cell
orbits and column-norm cap $\mathrm{normCap}(C) \le \mathrm{nfCellBound}(F, C_1, B_1, N)$
($C_0, C_1 \ge 0$), then its combined equivariant log-torsion is bounded by
$\mathrm{nfCellBound}(F, C_0 + C_1 + 3, \max(2, \max B_0 B_1), N)$. -/
theorem cellTorsBound_le_nf (F : Type*) [Field F] [NumberField F]
    {N A B : ℕ} (hN : 1 ≤ N) {C : VoronoiCell N A B} (hC : IsAdmissibleCell C)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) {B₀ B₁ : ℕ}
    (hB_cnt : (B : ℝ) ≤ nfCellBound F C₀ B₀ N)
    (hM_bnd : C.normCap ≤ nfCellBound F C₁ B₁ N) :
    cellTorsBound C ≤ nfCellBound F (C₀ + C₁ + 3) (max 2 (max B₀ B₁)) N := by
  have hbase := cellTorsBound_le hC
  have hstab_nf : ((N * N : ℕ) : ℝ) * Real.log 3 ≤ nfCellBound F 2 2 N := by
    have hlog3_le : Real.log 3 ≤ 2 * Real.log 2 := by
      have h2log2 : (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) := by
        rw [Real.log_pow]
        norm_num
      rw [h2log2]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have hd : Real.log 3 ≤ 2 * discrLog F := by
      linarith [log_two_le_discrLog F]
    have hdeg : N ≤ Module.finrank ℚ F * N :=
      Nat.le_mul_of_pos_left N (one_le_finrank_nf F)
    have hsq : ((N * N : ℕ) : ℝ) ≤ ((Module.finrank ℚ F * N : ℕ) : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast Nat.mul_le_mul hdeg hdeg
    have hexp_le : ((N * N : ℕ) : ℝ) * Real.log 3 ≤ voronoiExp F 2 2 N := by
      unfold voronoiExp
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hd_nn : 0 ≤ discrLog F := (discrLog_pos F).le
      nlinarith
    have hlin_exp : voronoiExp F 2 2 N ≤ nfCellBound F 2 2 N := by
      unfold nfCellBound
      linarith [Real.add_one_le_exp (voronoiExp F 2 2 N)]
    exact hexp_le.trans hlin_exp
  have hlogM_le : Real.log C.normCap ≤ nfCellBound F C₁ B₁ N := by
    have hpos : 0 < C.normCap := lt_of_lt_of_le zero_lt_one hC.2.1
    have hlog_exp : Real.log C.normCap ≤ voronoiExp F C₁ B₁ N := by
      have hl := Real.log_le_log hpos hM_bnd
      rwa [nfCellBound, Real.log_exp] at hl
    have hlin_exp : voronoiExp F C₁ B₁ N ≤ nfCellBound F C₁ B₁ N := by
      unfold nfCellBound
      linarith [Real.add_one_le_exp (voronoiExp F C₁ B₁ N)]
    exact hlog_exp.trans hlin_exp
  have hbdry_nf : (B : ℝ) * Real.log C.normCap ≤
      nfCellBound F (C₀ + C₁) (max B₀ B₁) N := by
    have hmul : (B : ℝ) * Real.log C.normCap ≤
        nfCellBound F C₀ B₀ N * nfCellBound F C₁ B₁ N :=
      mul_le_mul hB_cnt hlogM_le (Real.log_nonneg hC.2.1) (nfCellBound_pos F C₀ B₀ N).le
    exact hmul.trans (nfCellBound_mul_le F hC₀ hC₁ B₀ B₁ hN)
  have hsum_nf : nfCellBound F 2 2 N + nfCellBound F (C₀ + C₁) (max B₀ B₁) N ≤
      nfCellBound F (2 + (C₀ + C₁) + 1) (max 2 (max B₀ B₁)) N :=
    nfCellBound_add_le F (by norm_num) (add_nonneg hC₀ hC₁) 2 (max B₀ B₁) hN
  have heq_C : 2 + (C₀ + C₁) + 1 = C₀ + C₁ + 3 := by ring
  rw [heq_C] at hsum_nf
  linarith

/-- Closed general-rank (`2, 2, 2`) ground producer #1 for `VoronoiCell`, pairing `hexForm` with
`upperBidiag 2 2`. -/
@[expose]
def hexBidiagCell : VoronoiCell 2 2 2 where
  cellForm := hexForm
  cellBdry := upperBidiag 2 2
  normCap := 3

/-- Closed general-rank (`3, 3, 3`) ground producer #2 for `VoronoiCell`, pairing `fccCartan` with
`upperBidiag 3 3`. -/
@[expose]
def fccBidiagCell : VoronoiCell 3 3 3 where
  cellForm := fccCartan
  cellBdry := upperBidiag 3 3
  normCap := 4

/-- Closed general-rank (`2, 2, 2`) ground producer #3 for `VoronoiCell`, pairing the singular
boundary form `singQuadForm` with `upperBidiag 3 2` to witness failure of `IsAdmissibleCell`. -/
@[expose]
def singBrokenCell : VoronoiCell 2 2 2 where
  cellForm := singQuadForm
  cellBdry := upperBidiag 3 2
  normCap := 2

/-- Closed `0`-binder positive witness #1 for `IsAdmissibleCell`. -/
theorem isAdmissible_hexCell : IsAdmissibleCell hexBidiagCell :=
  ⟨posDef_hexForm, by norm_num [hexBidiagCell], isColBounded_bidiag⟩

/-- Closed `0`-binder positive witness #2 for `IsAdmissibleCell`. -/
theorem isAdmissible_fccCell : IsAdmissibleCell fccBidiagCell := by
  refine ⟨posDef_fccCartan, by norm_num [fccBidiagCell],
    ⟨by norm_num [fccBidiagCell], fun j ↦ ?_⟩⟩
  change colNorm (upperBidiag 3 3) j ≤ 4
  refine (colNorm_upperBidiag 3 j).trans ?_
  have h4 : (4 : ℝ) = Real.sqrt 16 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  apply Real.sqrt_le_sqrt
  norm_num

/-- Closed `0`-binder negative witness for `IsAdmissibleCell`. -/
theorem not_isAdmissible_sing : ¬ IsAdmissibleCell singBrokenCell := fun h ↦ by
  have hpos : 0 < singQuadForm.det := h.1.det_pos
  linarith [posSemidef_singQuadForm.2]

/-! ### 3. Soulé's `i!`-Prime-to-`ℓ` Étale Chern Transfer (`2 ≤ i`, `i < ℓ`) -/

/-- The $p$-primary torsion subgroup $\{x \in M \mid \exists k \in \mathbb{N},\; p^k x = 0\}$ of an
additive commutative group $M$. -/
@[expose]
def primeTors (M : Type*) [AddCommGroup M] (p : ℕ) : AddSubgroup M where
  carrier := {x : M | ∃ k : ℕ, (p ^ k) • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    rw [nsmul_add, pow_add, mul_nsmul, hk₁, smul_zero, zero_add,
      mul_comm, mul_nsmul, hk₂, smul_zero]
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

/-- Predicate stating that $\ell$ is prime and every element of the additive commutative group $H$
is annihilated by some power $\ell^k$. -/
@[expose]
def IsPrimePrimary (H : Type*) [AddCommGroup H] (ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ ∀ y : H, ∃ k : ℕ, (ℓ ^ k) • y = 0

/-- Soulé's Chern-class cokernel exponent condition at weight $i \ge 2$: for every $y \in H$, the
multiple $i! \cdot y$ lies in the image of $\mathrm{ch} : K \to+ H$ (Soulé 1979, Theorem 1). -/
@[expose]
def IsSouleChern {K H : Type*} [AddCommGroup K] [AddCommGroup H]
    (i : ℕ) (ch : K →+ H) : Prop :=
  2 ≤ i ∧ ∀ y : H, i.factorial • y ∈ ch.range

theorem mem_primeTors_iff {M : Type*} [AddCommGroup M] (p : ℕ) (x : M) :
    x ∈ primeTors M p ↔ ∃ k : ℕ, (p ^ k) • x = 0 :=
  Iff.rfl

theorem isPrimePrimary_iff (H : Type*) [AddCommGroup H] (ℓ : ℕ) :
    IsPrimePrimary H ℓ ↔ ℓ.Prime ∧ ∀ y : H, ∃ k : ℕ, (ℓ ^ k) • y = 0 :=
  Iff.rfl

theorem isSouleChern_iff {K H : Type*} [AddCommGroup K] [AddCommGroup H]
    (i : ℕ) (ch : K →+ H) :
    IsSouleChern i ch ↔ 2 ≤ i ∧ ∀ y : H, i.factorial • y ∈ ch.range :=
  Iff.rfl

theorem coprime_factorial_prime {i ℓ : ℕ} (hiℓ : i < ℓ) (hℓ : ℓ.Prime) :
    Nat.Coprime i.factorial ℓ :=
  (hℓ.coprime_factorial_of_lt hiℓ).symm

/-- **Soulé's `i!`-Prime-to-$\ell$ Chern Surjectivity**: if $H$ is $\ell$-primary torsion,
$\mathrm{ch} : K \to+ H$ satisfies `IsSouleChern i ch`, and $i < \ell$, then $\mathrm{ch}$ is
surjective. -/
theorem surj_of_souleChern {K H : Type*} [AddCommGroup K] [AddCommGroup H]
    {i ℓ : ℕ} {ch : K →+ H} (hH : IsPrimePrimary H ℓ) (hch : IsSouleChern i ch)
    (hiℓ : i < ℓ) :
    Function.Surjective ch := by
  intro y
  obtain ⟨k, hk⟩ := hH.2 y
  obtain ⟨x₀, hx₀⟩ := hch.2 y
  have hcop : Nat.Coprime i.factorial (ℓ ^ k) :=
    (coprime_factorial_prime hiℓ hH.1).pow_right k
  obtain ⟨u, v, huv⟩ := hcop.isCoprime
  refine ⟨u • x₀, ?_⟩
  rw [map_zsmul, hx₀]
  have hy1 : y = (1 : ℤ) • y := (one_smul ℤ y).symm
  conv_rhs => rw [hy1, ← huv]
  rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hk, smul_zero, add_zero]

private theorem exists_eq_pow_of_prime_divisors {ℓ m : ℕ} (hm : 1 ≤ m)
    (hall : ∀ p : ℕ, p.Prime → p ∣ m → p = ℓ) :
    ∃ a : ℕ, m = ℓ ^ a := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · exact ⟨0, by rw [hn1, pow_zero]⟩
    · have hp_prime : n.minFac.Prime := Nat.minFac_prime hn1
      have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hp_eq : n.minFac = ℓ := hall n.minFac hp_prime hp_dvd
      have hℓ_dvd : ℓ ∣ n := hp_eq ▸ hp_dvd
      have hℓ_prime : ℓ.Prime := hp_eq ▸ hp_prime
      let q : ℕ := n / ℓ
      have hq_mul : q * ℓ = n := Nat.div_mul_cancel hℓ_dvd
      have hq_pos : 1 ≤ q := by
        have hpos : 0 < q * ℓ := by
          rw [hq_mul]
          omega
        exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos
      have hq_lt : q < n := Nat.div_lt_self (by omega) hℓ_prime.one_lt
      have hq_all : ∀ p : ℕ, p.Prime → p ∣ q → p = ℓ := fun p hp hdiv ↦
        hall p hp (dvd_trans hdiv ⟨ℓ, by rw [← hq_mul, mul_comm]⟩)
      obtain ⟨a, ha⟩ := ih q hq_lt hq_pos hq_all
      exact ⟨a + 1, by rw [← hq_mul, ha, pow_succ]⟩

/-- **Sylow-Primary Restriction of Soulé's Chern Map**: when $K$ is finite, `IsSouleChern i ch`
onto an $\ell$-primary group $H$ with $i < \ell$ restricts to a surjection from the $\ell$-primary
subgroup `primeTors K ℓ` onto $H$. -/
theorem surj_primeTors_chern {K H : Type*} [AddCommGroup K] [Finite K] [AddCommGroup H]
    {i ℓ : ℕ} {ch : K →+ H} (hH : IsPrimePrimary H ℓ) (hch : IsSouleChern i ch)
    (hiℓ : i < ℓ) :
    Function.Surjective (ch.comp (primeTors K ℓ).subtype) := by
  intro y
  obtain ⟨x₀, hx₀⟩ := surj_of_souleChern hH hch hiℓ y
  obtain ⟨k, hk⟩ := hH.2 y
  let _ : Fintype K := Fintype.ofFinite K
  let m₀ : ℕ := Fintype.card K
  have hm₀_pos : 1 ≤ m₀ := Fintype.card_pos
  have hm₀_zero : m₀ • x₀ = 0 := card_nsmul_eq_zero
  have hdesc : ∀ m : ℕ, 1 ≤ m → ∀ x : K, m • x = 0 → ch x = y →
      ∃ z : primeTors K ℓ, ch z.1 = y := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm1 x hmx hchx
      by_cases hex : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ ℓ
      · obtain ⟨p, hp, hpm, hp_ne⟩ := hex
        let m' : ℕ := m / p
        have hm'_mul : m' * p = m := Nat.div_mul_cancel hpm
        have hm'_pos : 1 ≤ m' := by
          have hpos : 0 < m' * p := by
            rw [hm'_mul]
            omega
          exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos
        have hm'_lt : m' < m := Nat.div_lt_self (by omega) hp.one_lt
        have hcop_nat : Nat.Coprime p (ℓ ^ k) :=
          (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
            hp_ne ((Nat.prime_dvd_prime_iff_eq hp hH.1).mp hdvd)).pow_right k
        obtain ⟨u, v, huv⟩ := hcop_nat.isCoprime
        let x' : K := (u * (p : ℤ)) • x
        have hmx' : m' • x' = 0 := by
          rw [← natCast_zsmul]
          change (m' : ℤ) • ((u * (p : ℤ)) • x) = 0
          rw [smul_smul]
          have hmulZ : (m' : ℤ) * (u * (p : ℤ)) = u * (m : ℤ) := by
            have hmZ : (m' : ℤ) * (p : ℤ) = (m : ℤ) := by exact_mod_cast hm'_mul
            calc (m' : ℤ) * (u * (p : ℤ))
                = u * ((m' : ℤ) * (p : ℤ)) := by ring
              _ = u * (m : ℤ) := by rw [hmZ]
          rw [hmulZ, mul_smul, natCast_zsmul, hmx, smul_zero]
        have hchx' : ch x' = y := by
          change ch ((u * (p : ℤ)) • x) = y
          rw [map_zsmul, hchx]
          have hy1 : y = (1 : ℤ) • y := (one_smul ℤ y).symm
          conv_rhs => rw [hy1, ← huv]
          rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hk, smul_zero, add_zero]
        exact ih m' hm'_lt hm'_pos x' hmx' hchx'
      · have hall : ∀ p : ℕ, p.Prime → p ∣ m → p = ℓ := by
          intro p hp hpm
          by_contra hne
          exact hex ⟨p, hp, hpm, hne⟩
        obtain ⟨a, ha⟩ := exists_eq_pow_of_prime_divisors hm1 hall
        exact ⟨⟨x, ⟨a, ha ▸ hmx⟩⟩, hchx⟩
  exact hdesc m₀ hm₀_pos x₀ hm₀_zero hx₀

theorem finite_of_souleChern {K H : Type*} [AddCommGroup K] [Finite K] [AddCommGroup H]
    {i ℓ : ℕ} {ch : K →+ H} (hH : IsPrimePrimary H ℓ) (hch : IsSouleChern i ch)
    (hiℓ : i < ℓ) :
    Finite H :=
  Finite.of_surjective ch (surj_of_souleChern hH hch hiℓ)

theorem card_le_primeTors_chern {K H : Type*} [AddCommGroup K] [Finite K] [AddCommGroup H]
    {i ℓ : ℕ} {ch : K →+ H} (hH : IsPrimePrimary H ℓ) (hch : IsSouleChern i ch)
    (hiℓ : i < ℓ) :
    Nat.card H ≤ Nat.card (primeTors K ℓ) :=
  Nat.card_le_card_of_surjective _ (surj_primeTors_chern hH hch hiℓ)

theorem log_le_primeTors_chern {K H : Type*} [AddCommGroup K] [Finite K] [AddCommGroup H]
    {i ℓ : ℕ} {ch : K →+ H} (hH : IsPrimePrimary H ℓ) (hch : IsSouleChern i ch)
    (hiℓ : i < ℓ) :
    Real.log (Nat.card H : ℝ) ≤ Real.log (Nat.card (primeTors K ℓ) : ℝ) := by
  have : Finite H := finite_of_souleChern hH hch hiℓ
  have hpos : (0 : ℝ) < (Nat.card H : ℝ) := by exact_mod_cast Nat.card_pos
  exact Real.log_le_log hpos (by exact_mod_cast card_le_primeTors_chern hH hch hiℓ)

/-- Mixed-characteristic first-factor projection $\mathbb{Z}/5\mathbb{Z} \times
\mathbb{Z}/3\mathbb{Z} \to+ \mathbb{Z}/5\mathbb{Z}$. -/
@[expose]
def projFiveThree : (ZMod 5 × ZMod 3) →+ ZMod 5 :=
  AddMonoidHom.fst (ZMod 5) (ZMod 3)

/-- Subgroup inclusion $\mathbb{Z}/3\mathbb{Z} \hookrightarrow \mathbb{Z}/9\mathbb{Z}$ sending
$x \mapsto 3 x \pmod 9$, witnessing small-prime failure when $\ell = i = 3$. -/
@[expose]
def modThreeNine : ZMod 3 →+ ZMod 9 where
  toFun x := ((3 * x.val : ℕ) : ZMod 9)
  map_zero' := by decide
  map_add' := by
    intro a b
    revert a b
    decide

/-- Closed `0`-binder positive witness for `IsPrimePrimary`. -/
theorem isPrimePrimary_zmod5 : IsPrimePrimary (ZMod 5) 5 := by
  refine ⟨by decide, fun y ↦ ⟨1, ?_⟩⟩
  revert y
  decide

/-- Closed `0`-binder negative witness for `IsPrimePrimary`. -/
theorem not_isPrimePrimary_zmod6 : ¬ IsPrimePrimary (ZMod 6) 5 := by
  rintro ⟨_, h⟩
  obtain ⟨k, hk⟩ := h (1 : ZMod 6)
  have hpow : ∀ n : ℕ, ((5 ^ n : ℕ) • (1 : ZMod 6)) = 1 ∨
      ((5 ^ n : ℕ) • (1 : ZMod 6)) = 5 := by
    intro n
    induction n with
    | zero =>
        left
        decide
    | succ n ih =>
        rw [pow_succ, mul_nsmul]
        rcases ih with h1 | h5
        · right
          rw [h1]
          decide
        · left
          rw [h5]
          decide
  rcases hpow k with h1 | h5
  · rw [hk] at h1
    exact absurd h1 (by decide)
  · rw [hk] at h5
    exact absurd h5 (by decide)

/-- Closed `0`-binder positive witness #1 for `IsSouleChern` at $i = 2 < 5 = \ell$. -/
theorem isSouleChern_proj : IsSouleChern 2 projFiveThree :=
  ⟨by omega, fun y ↦ ⟨((2 : ℕ).factorial • y, 0), rfl⟩⟩

/-- Closed `0`-binder positive witness #2 for `IsSouleChern` at $i = 3 = \ell$. -/
theorem isSouleChern_modThree : IsSouleChern 3 modThreeNine := by
  refine ⟨by omega, fun y ↦ ?_⟩
  revert y
  decide

/-- Closed `0`-binder negative witness for `IsSouleChern`. -/
theorem not_isSouleChern_two : ¬ IsSouleChern 2 modThreeNine := by
  rintro ⟨_, h⟩
  obtain ⟨x, hx⟩ := h (1 : ZMod 9)
  revert x hx
  decide

/-- Small-prime counterexample ($\ell = i = 3$): `ZMod 9` is $3$-primary and `modThreeNine`
satisfies `IsSouleChern 3 modThreeNine`, yet `modThreeNine` is not surjective because $3 \le 3$. -/
theorem not_surj_small_prime :
    IsPrimePrimary (ZMod 9) 3 ∧ IsSouleChern 3 modThreeNine ∧
      ¬ Function.Surjective modThreeNine := by
  refine ⟨⟨by decide, fun y ↦ ⟨2, ?_⟩⟩, isSouleChern_modThree, fun hsurj ↦ ?_⟩
  · revert y
    decide
  · obtain ⟨x, hx⟩ := hsurj (1 : ZMod 9)
    revert x hx
    decide

/-! ### 4. Convergent Multi-Prime Log-Torsion Sum Bounds and Full Soulé Assembly -/

theorem primeTors_le_torsion (M : Type*) [AddCommGroup M] (r : Nat.Primes) :
    primeTors M r.1 ≤ (Submodule.torsion ℤ M).toAddSubgroup := by
  rintro x ⟨k, hk⟩
  have hr_pos : 1 ≤ r.1 ^ k := Nat.one_le_pow k r.1 r.2.pos
  have hne : ((r.1 ^ k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (by omega : r.1 ^ k ≠ 0)
  refine ⟨⟨((r.1 ^ k : ℕ) : ℤ), mem_nonZeroDivisors_of_ne_zero hne⟩, ?_⟩
  change ((r.1 ^ k : ℕ) : ℤ) • x = 0
  rwa [natCast_zsmul]

/-- Summation homomorphism $\prod_{r \in L} M[r^\infty] \to+ M_{\mathrm{tors}}$ across any finite
set of primes `L : Finset Nat.Primes`. -/
@[expose]
def primeSumMap (M : Type*) [AddCommGroup M] (L : Finset Nat.Primes) :
    (∀ r : L, primeTors M r.1) →+ Submodule.torsion ℤ M where
  toFun f :=
    ⟨∑ r : L, (f r).1,
      (Submodule.torsion ℤ M).sum_mem fun r _ ↦ primeTors_le_torsion M r.1 (f r).2⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' f g := by
    apply Subtype.ext
    change (∑ r : L, ((f r).1 + (g r).1)) = (∑ r : L, (f r).1) + ∑ r : L, (g r).1
    exact Finset.sum_add_distrib

/-- **Pairwise-Coprime Primary-Torsion Independence**: for every additive commutative group $M$ and
every finite prime set `L : Finset Nat.Primes`, `primeSumMap M L` is injective. -/
theorem inj_primeSumMap (M : Type*) [AddCommGroup M] (L : Finset Nat.Primes) :
    Function.Injective (primeSumMap M L) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hsum0 : (∑ r : L, (f r).1) = 0 := congrArg Subtype.val hf
  funext r₀
  apply Subtype.ext
  change (f r₀).1 = 0
  obtain ⟨k₀, hk₀⟩ := (mem_primeTors_iff (r₀.1 : ℕ) (f r₀).1).mp (f r₀).2
  have hex_k : ∀ r : L, ∃ k : ℕ, ((r.1 : ℕ) ^ k) • (f r).1 = 0 :=
    fun r ↦ (mem_primeTors_iff (r.1 : ℕ) (f r).1).mp (f r).2
  choose k_of hk_of using hex_k
  let S : Finset L := Finset.univ.erase r₀
  let Q : ℕ := ∏ r ∈ S, (r.1 : ℕ) ^ k_of r
  have hsplit : (f r₀).1 + ∑ r ∈ S, (f r).1 = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun r : L ↦ (f r).1) (Finset.mem_univ r₀)]
    exact hsum0
  have hQ_other : Q • ∑ r ∈ S, (f r).1 = 0 := by
    rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hdvd : (r.1 : ℕ) ^ k_of r ∣ Q :=
      Finset.dvd_prod_of_mem (fun s : L ↦ (s.1 : ℕ) ^ k_of s) hr
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, mul_nsmul, hk_of r, smul_zero]
  have hQ_r₀ : Q • (f r₀).1 = 0 := by
    have h0 : Q • ((f r₀).1 + ∑ r ∈ S, (f r).1) = 0 := by
      rw [hsplit, smul_zero]
    rw [nsmul_add, hQ_other, add_zero] at h0
    exact h0
  have hcop : Nat.Coprime ((r₀.1 : ℕ) ^ k₀) Q := by
    refine Nat.Coprime.prod_right fun r hr ↦ ?_
    have hne_sub : r ≠ r₀ := (Finset.mem_erase.mp hr).1
    have hne_nat : (r.1 : ℕ) ≠ (r₀.1 : ℕ) := fun heq ↦
      hne_sub (Subtype.ext (Subtype.ext heq))
    exact ((r₀.1.2.coprime_iff_not_dvd.mpr fun hdvd ↦
      hne_nat ((Nat.prime_dvd_prime_iff_eq r₀.1.2 r.1.2).mp hdvd).symm).pow_left k₀).pow_right _
  obtain ⟨u, v, huv⟩ := hcop.isCoprime
  calc (f r₀).1
      = (1 : ℤ) • (f r₀).1 := (one_smul ℤ _).symm
    _ = (u * (((r₀.1 : ℕ) ^ k₀ : ℕ) : ℤ) + v * (Q : ℤ)) • (f r₀).1 := by rw [huv]
    _ = u • ((((r₀.1 : ℕ) ^ k₀ : ℕ) : ℤ) • (f r₀).1) + v • ((Q : ℤ) • (f r₀).1) := by
        rw [add_smul, mul_smul, mul_smul]
    _ = 0 := by
        rw [natCast_zsmul, natCast_zsmul, hk₀, hQ_r₀, smul_zero, smul_zero, add_zero]

theorem finite_primeTors (M : Type*) [AddCommGroup M] [Finite (Submodule.torsion ℤ M)]
    (r : Nat.Primes) :
    Finite (primeTors M r.1) := by
  let incl : primeTors M r.1 → Submodule.torsion ℤ M :=
    fun x ↦ ⟨x.1, primeTors_le_torsion M r x.2⟩
  have hinj : Function.Injective incl := by
    intro a b h
    have hval : (incl a).1 = (incl b).1 := congrArg Subtype.val h
    exact Subtype.ext hval
  exact Finite.of_injective incl hinj

/-- Multiplicative primary-torsion product inequality $\prod_{r \in L} |M[r^\infty]| \le
|M_{\mathrm{tors}}|$ for every finite-torsion additive commutative group $M$. -/
theorem prod_card_primeTors_le (M : Type*) [AddCommGroup M] [Finite (Submodule.torsion ℤ M)]
    (L : Finset Nat.Primes) :
    (∏ r ∈ L, Nat.card (primeTors M r.1)) ≤ Nat.card (Submodule.torsion ℤ M) := by
  classical
  have hle := Nat.card_le_card_of_injective (primeSumMap M L) (inj_primeSumMap M L)
  have hpi : Nat.card (∀ r : L, primeTors M r.1) = ∏ r ∈ L, Nat.card (primeTors M r.1) := by
    rw [Nat.card_pi]
    exact Finset.prod_coe_sort L fun r ↦ Nat.card (primeTors M r.1)
  rwa [hpi] at hle

/-- **Convergent Multi-Prime Log-Torsion Sum Bound**: for every additive commutative group $M$ with
finite torsion submodule and every finite set of primes `L : Finset Nat.Primes`,
$$\sum_{r \in L} \log |M[r^\infty]| \le \log |M_{\mathrm{tors}}|.$$ -/
theorem sum_log_primeTors_le (M : Type*) [AddCommGroup M] [Finite (Submodule.torsion ℤ M)]
    (L : Finset Nat.Primes) :
    (∑ r ∈ L, Real.log (Nat.card (primeTors M r.1) : ℝ)) ≤
      Real.log (Nat.card (Submodule.torsion ℤ M) : ℝ) := by
  have hcard_pos : ∀ r : Nat.Primes, 1 ≤ Nat.card (primeTors M r.1) := by
    intro r
    have : Finite (primeTors M r.1) := finite_primeTors M r
    exact Nat.card_pos
  have hne : ∀ r ∈ L, (Nat.card (primeTors M r.1) : ℝ) ≠ 0 := by
    intro r _
    have hr := hcard_pos r
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.log_prod hne]
  have hprod_pos : (0 : ℝ) < ∏ r ∈ L, (Nat.card (primeTors M r.1) : ℝ) :=
    Finset.prod_pos fun r _ ↦ by exact_mod_cast hcard_pos r
  exact Real.log_le_log hprod_pos (by exact_mod_cast prod_card_primeTors_le M L)

/-- The number of primes $r \in L$ below the Soulé threshold ($r \le i$) is at most $i$,
independently of the finite prime set $L$. -/
theorem card_small_primes_le (L : Finset Nat.Primes) (i : ℕ) :
    (L.filter fun r : Nat.Primes ↦ r.1 ≤ i).card ≤ i := by
  classical
  let L_sm := L.filter fun r : Nat.Primes ↦ r.1 ≤ i
  have hsub : L_sm.image Subtype.val ⊆ Finset.Icc 1 i := by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
    have hr_le : r.1 ≤ i := (Finset.mem_filter.mp hr).2
    have hr_ge : 1 ≤ r.1 := r.2.pos
    exact Finset.mem_Icc.mpr ⟨hr_ge, hr_le⟩
  have hcard_img : (L_sm.image Subtype.val).card = L_sm.card :=
    Finset.card_image_of_injective L_sm Subtype.val_injective
  calc L_sm.card
      = (L_sm.image Subtype.val).card := hcard_img.symm
    _ ≤ (Finset.Icc 1 i).card := Finset.card_le_card hsub
    _ ≤ i := by simp

/-- **Threshold-Split Multi-Prime Soulé Torsion Bound**: given a finite group $K$, prime-indexed
groups $H(r)$ (`IsPrimePrimary (H r) r.1`), Soulé Chern maps `ch r : K →+ H r` for all large primes
$r > i$, and a bound $B_{\mathrm{sm}} \ge 0$ on $\log |H(r)|$ for small primes $r \le i$, every
finite set of primes `L : Finset Nat.Primes` satisfies
$$\sum_{r \in L} \log |H(r)| \le i \cdot B_{\mathrm{sm}} + \log |K|.$$ -/
theorem sum_log_soule_le {K : Type*} [AddCommGroup K] [Finite K]
    (H : Nat.Primes → Type*) [∀ r, AddCommGroup (H r)]
    {i : ℕ} {B_sm : ℝ} (hB_sm : 0 ≤ B_sm)
    (hPrim : ∀ r : Nat.Primes, IsPrimePrimary (H r) r.1)
    (hSmall : ∀ r : Nat.Primes, r.1 ≤ i → Real.log (Nat.card (H r) : ℝ) ≤ B_sm)
    (hLarge : ∀ r : Nat.Primes, i < r.1 → ∃ ch : K →+ H r, IsSouleChern i ch)
    (L : Finset Nat.Primes) :
    (∑ r ∈ L, Real.log (Nat.card (H r) : ℝ)) ≤
      (i : ℝ) * B_sm + Real.log (Nat.card K : ℝ) := by
  classical
  have hsplit : (∑ r ∈ L, Real.log (Nat.card (H r) : ℝ)) =
      (∑ r ∈ L.filter (fun r : Nat.Primes ↦ r.1 ≤ i), Real.log (Nat.card (H r) : ℝ)) +
      (∑ r ∈ L.filter (fun r : Nat.Primes ↦ ¬ r.1 ≤ i), Real.log (Nat.card (H r) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not L (fun r : Nat.Primes ↦ r.1 ≤ i) _).symm
  have hsm_le : (∑ r ∈ L.filter (fun r : Nat.Primes ↦ r.1 ≤ i),
      Real.log (Nat.card (H r) : ℝ)) ≤ (i : ℝ) * B_sm := by
    calc (∑ r ∈ L.filter (fun r : Nat.Primes ↦ r.1 ≤ i), Real.log (Nat.card (H r) : ℝ))
        ≤ ∑ _ ∈ L.filter (fun r : Nat.Primes ↦ r.1 ≤ i), B_sm :=
          Finset.sum_le_sum fun r hr ↦ hSmall r (Finset.mem_filter.mp hr).2
      _ = ((L.filter (fun r : Nat.Primes ↦ r.1 ≤ i)).card : ℝ) * B_sm := by simp
      _ ≤ (i : ℝ) * B_sm :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_small_primes_le L i) hB_sm
  have hlg_le : (∑ r ∈ L.filter (fun r : Nat.Primes ↦ ¬ r.1 ≤ i),
      Real.log (Nat.card (H r) : ℝ)) ≤ Real.log (Nat.card K : ℝ) := by
    have hstep1 : (∑ r ∈ L.filter (fun r : Nat.Primes ↦ ¬ r.1 ≤ i),
        Real.log (Nat.card (H r) : ℝ)) ≤
        ∑ r ∈ L.filter (fun r : Nat.Primes ↦ ¬ r.1 ≤ i),
          Real.log (Nat.card (primeTors K r.1) : ℝ) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hi_lt : i < r.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hr).2
      obtain ⟨ch, hch⟩ := hLarge r hi_lt
      exact log_le_primeTors_chern (hPrim r) hch hi_lt
    have hstep2 : (∑ r ∈ L.filter (fun r : Nat.Primes ↦ ¬ r.1 ≤ i),
        Real.log (Nat.card (primeTors K r.1) : ℝ)) ≤
        Real.log (Nat.card (Submodule.torsion ℤ K) : ℝ) :=
      sum_log_primeTors_le K _
    have htors_le : Real.log (Nat.card (Submodule.torsion ℤ K) : ℝ) ≤
        Real.log (Nat.card K : ℝ) := by
      have ht_pos : (0 : ℝ) < (Nat.card (Submodule.torsion ℤ K) : ℝ) := by
        exact_mod_cast Nat.card_pos
      have hcard_le : Nat.card (Submodule.torsion ℤ K) ≤ Nat.card K :=
        Nat.card_le_card_of_injective (Submodule.torsion ℤ K).subtype Subtype.val_injective
      exact Real.log_le_log ht_pos (by exact_mod_cast hcard_le)
    exact hstep1.trans (hstep2.trans htors_le)
  linarith

/-- **Uniform Number-Field Soulé–Voronoi Multi-Prime Envelope**: assembling `sum_log_soule_le`
with `nfCellBound` bounds on small-prime cohomology ($r \le i$) and on global $K$-group torsion
yields an $L$-independent `nfCellBound` upper bound over every number field $F$ ($i \ge 2$). -/
theorem sum_log_soule_le_nf (F : Type*) [Field F] [NumberField F]
    {K : Type*} [AddCommGroup K] [Finite K]
    (H : Nat.Primes → Type*) [∀ r, AddCommGroup (H r)]
    {i : ℕ} (hi : 2 ≤ i)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) {B₀ B₁ : ℕ}
    (hPrim : ∀ r : Nat.Primes, IsPrimePrimary (H r) r.1)
    (hSmall : ∀ r : Nat.Primes, r.1 ≤ i →
      Real.log (Nat.card (H r) : ℝ) ≤ nfCellBound F C₀ B₀ i)
    (hLarge : ∀ r : Nat.Primes, i < r.1 → ∃ ch : K →+ H r, IsSouleChern i ch)
    (hK_bnd : Real.log (Nat.card K : ℝ) ≤ nfCellBound F C₁ B₁ i)
    (L : Finset Nat.Primes) :
    (∑ r ∈ L, Real.log (Nat.card (H r) : ℝ)) ≤
      nfCellBound F (C₀ + C₁ + 3) (max (B₀ + 1) B₁) i := by
  have hi1 : 1 ≤ i := by omega
  have hbase := sum_log_soule_le H (nfCellBound_pos F C₀ B₀ i).le hPrim hSmall hLarge L
  have hsm_abs : (i : ℝ) * nfCellBound F C₀ B₀ i ≤ nfCellBound F (C₀ + 2) (B₀ + 1) i :=
    nat_mul_nfCellBound_le F hC₀ B₀ hi1
  have hsum_abs : nfCellBound F (C₀ + 2) (B₀ + 1) i + nfCellBound F C₁ B₁ i ≤
      nfCellBound F ((C₀ + 2) + C₁ + 1) (max (B₀ + 1) B₁) i :=
    nfCellBound_add_le F (by linarith) hC₁ (B₀ + 1) B₁ hi1
  have heq : (C₀ + 2) + C₁ + 1 = C₀ + C₁ + 3 := by ring
  rw [heq] at hsum_abs
  linarith

/-- **End-to-End Voronoi–Hadamard–Soulé Multi-Prime Cokernel Assembly**: when the global torsion
source $K = \mathrm{tors}_{\mathbb{Z}}(\mathrm{coker}\,D)$ comes from an integer cellular boundary
operator $D \in M_{B \times A}(\mathbb{Z})$ with $B \le \mathrm{nfCellBound}(F, C_1, B_1, i)$
and `IsColBounded D M_cap` ($1 \le M_{\mathrm{cap}} \le \mathrm{nfCellBound}(F, C_2, B_2, i)$), the
multi-prime sum $\sum_{r \in L} \log |H(r)|$ is uniformly bounded by a single `nfCellBound`
envelope independent of $L$. -/
theorem sum_log_coker_le_nf (F : Type*) [Field F] [NumberField F]
    {B A : ℕ} (D : Matrix (Fin B) (Fin A) ℤ) {M_cap : ℝ}
    (hBnd : IsColBounded D M_cap) (hM1 : 1 ≤ M_cap)
    (H : Nat.Primes → Type*) [∀ r, AddCommGroup (H r)]
    {i : ℕ} (hi : 2 ≤ i)
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {B₀ B₁ B₂ : ℕ}
    (hB_cnt : (B : ℝ) ≤ nfCellBound F C₁ B₁ i)
    (hM_nf : M_cap ≤ nfCellBound F C₂ B₂ i)
    (hPrim : ∀ r : Nat.Primes, IsPrimePrimary (H r) r.1)
    (hSmall : ∀ r : Nat.Primes, r.1 ≤ i →
      Real.log (Nat.card (H r) : ℝ) ≤ nfCellBound F C₀ B₀ i)
    (hLarge : ∀ r : Nat.Primes, i < r.1 →
      ∃ ch : Submodule.torsion ℤ ((Fin B → ℤ) ⧸ bdryRange D) →+ H r, IsSouleChern i ch)
    (L : Finset Nat.Primes) :
    (∑ r ∈ L, Real.log (Nat.card (H r) : ℝ)) ≤
      nfCellBound F (C₀ + C₁ + C₂ + 3) (max (B₀ + 1) (max B₁ B₂)) i := by
  have : Finite (Submodule.torsion ℤ ((Fin B → ℤ) ⧸ bdryRange D)) := finite_cokerTorsion D
  have hi1 : 1 ≤ i := by omega
  have hlogM_le : Real.log M_cap ≤ nfCellBound F C₂ B₂ i := by
    have hpos : 0 < M_cap := lt_of_lt_of_le zero_lt_one hM1
    have hl := Real.log_le_log hpos hM_nf
    rw [nfCellBound, Real.log_exp] at hl
    have hlin : voronoiExp F C₂ B₂ i ≤ nfCellBound F C₂ B₂ i := by
      unfold nfCellBound
      linarith [Real.add_one_le_exp (voronoiExp F C₂ B₂ i)]
    exact hl.trans hlin
  have hK_bnd : Real.log (Nat.card (Submodule.torsion ℤ ((Fin B → ℤ) ⧸ bdryRange D)) : ℝ) ≤
      nfCellBound F (C₁ + C₂) (max B₁ B₂) i := by
    change logTorsion D ≤ nfCellBound F (C₁ + C₂) (max B₁ B₂) i
    calc logTorsion D
        ≤ (B : ℝ) * Real.log M_cap := logTorsion_le_rows hBnd hM1
      _ ≤ nfCellBound F C₁ B₁ i * nfCellBound F C₂ B₂ i :=
          mul_le_mul hB_cnt hlogM_le (Real.log_nonneg hM1) (nfCellBound_pos F C₁ B₁ i).le
      _ ≤ nfCellBound F (C₁ + C₂) (max B₁ B₂) i :=
          nfCellBound_mul_le F hC₁ hC₂ B₁ B₂ hi1
  have hmain := sum_log_soule_le_nf F H hi hC₀ (add_nonneg hC₁ hC₂) hPrim hSmall hLarge hK_bnd L
  have heq : C₀ + (C₁ + C₂) + 3 = C₀ + C₁ + C₂ + 3 := by ring
  rwa [heq] at hmain

/-- **Uncoupled Multi-Prime Divergence Counterexample**: without coupling the $\ell$-primary groups
to a single finitely generated torsion module via Soulé's Chern transfer, even a single cyclic
prime-order factor $\mathbb{Z}/r\mathbb{Z}$ per prime produces unbounded logarithmic sums
$\sum_{r \in L} \log r$ over `L : Finset Nat.Primes`. -/
theorem unbounded_sum_log_primes (B : ℝ) :
    ∃ L : Finset Nat.Primes, B < ∑ r ∈ L, Real.log (r.1 : ℝ) := by
  classical
  have hex_card : ∀ k : ℕ, ∃ L : Finset Nat.Primes, L.card = k := by
    intro k
    induction k with
    | zero => exact ⟨∅, rfl⟩
    | succ k ih =>
      obtain ⟨L, hL⟩ := ih
      let topN : ℕ := L.sup Subtype.val + 1
      obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes topN
      let rp : Nat.Primes := ⟨p, hp⟩
      have hnot : rp ∉ L := by
        intro hmem
        have hle : p ≤ L.sup Subtype.val := Finset.le_sup (f := Subtype.val) hmem
        omega
      exact ⟨insert rp L, by rw [Finset.card_insert_of_notMem hnot, hL]⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let k : ℕ := ⌈max 0 B / Real.log 2⌉₊ + 1
  obtain ⟨L, hL⟩ := hex_card k
  refine ⟨L, ?_⟩
  have hsum_ge : (k : ℝ) * Real.log 2 ≤ ∑ r ∈ L, Real.log (r.1 : ℝ) := by
    calc (k : ℝ) * Real.log 2
        = ∑ _ ∈ L, Real.log 2 := by simp [hL]
      _ ≤ ∑ r ∈ L, Real.log (r.1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hr2 : (2 : ℝ) ≤ (r.1 : ℝ) := by exact_mod_cast r.2.two_le
          exact Real.log_le_log (by norm_num) hr2
  have hk_gt : max 0 B < (k : ℝ) * Real.log 2 := by
    have hceil : max 0 B / Real.log 2 ≤ (⌈max 0 B / Real.log 2⌉₊ : ℝ) :=
      Nat.le_ceil _
    have hlt_k : max 0 B / Real.log 2 < (k : ℝ) := by
      dsimp [k]
      push_cast
      linarith
    exact (div_lt_iff₀ hlog2_pos).mp hlt_k
  exact lt_of_le_of_lt (le_max_right 0 B) (lt_of_lt_of_le hk_gt hsum_ge)

end PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.BorelSerreCompact

end
