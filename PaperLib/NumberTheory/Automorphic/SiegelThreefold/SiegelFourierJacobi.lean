/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelJacobiBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelJacobiForm
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelJacobiOps
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourier--Jacobi Expansions of Genus-2 Siegel Modular Forms and Maass Lifts

Formalizes the Fourier--Jacobi decomposition of formal genus-$2$ Siegel modular forms
$F(\tau, z, \tau') = \sum_{m \ge 0} \phi_m(\tau, z) q'^m$, the Siegel $\Phi$-operator
cuspidality characterization, Klingen Eisenstein leading terms, mod-$\ell$ Fourier--Jacobi
primitivity propagation, transpose swap symmetry $(n, r, m) \leftrightarrow (m, r, n)$, and the
explicit Maass--Saito--Kurokawa lift injection $J_{k, 1} \hookrightarrow R\llbracket \Lambda_2^+
\rrbracket$, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Fourier--Jacobi decomposition and Cauchy product**: constructs `fjExpCoeff F m : JacFormExp
   m R` and inverse assembly `fjExpAssemble`, proves exact bijection on supported families,
   proves the Fourier--Jacobi Cauchy product formula $\phi_m(F \cdot G) = \sum_{m_1 + m_2 = m}
   \phi_{m_1}(F) \cdot_{\mathrm{Jac}} \phi_{m_2}(G)$, proves base-change equivariance, and shows
   that $\mathrm{SL}_2(\mathbb{Z})$-invariance forces theta-decomposition invariance of every
   $\phi_m(F)$ while $\mathrm{GL}_2(\mathbb{Z})$ weight-$k$ invariance forces weight-$k$ parity.
2. **Siegel $\Phi$-operator characterization and Klingen leading term**: characterizes
   `SiegelQExp.IsCuspidal F` unconditionally as $\phi_0(F) = 0$ and every $\phi_m(F)$ being a
   Jacobi cusp form, proves rank-$\le 1$ $\mathrm{SL}_2(\mathbb{Z})$-reduction to Klingen boundary
   matrices $\mathrm{diag}(d, 0)$, deduces the sharp $\mathrm{SL}_2(\mathbb{Z})$ criterion
   `F.IsCuspidal ↔ Φ₁(F) = 0 ↔ φ₀(F) = 0`, and characterizes Klingen Eisenstein lifts by
   $\phi_0 = f$.
3. **Mod-$\ell$ Fourier--Jacobi primitivity propagation**: proves mod-$I$ primitivity of $F$ is
   equivalent to existence of a mod-$I$ primitive slice $\phi_m(F)$, propagates boundary
   primitivity of $f = \Phi_1(F)$ to $F$, proves congruence obstruction between Klingen lifts and
   cusp forms, and specializes to `ZMod ℓ` for primes $\ell$.
4. **Swap symmetry $(n, r, m) \leftrightarrow (m, r, n)$ and Maass lift injection**: constructs
   the involutive ring automorphism `fjExpSwap`, proves full $\mathrm{SL}_2(\mathbb{Z})$
   generation by shear and inversion via Euclidean descent, constructs the explicit Maass lift
   `fjExpMaassLift` / `fjExpMaassLiftEis`, and proves exact $V_m$-slices, injectivity on
   $J_{k, 1}$, swap symmetry, full $\mathrm{SL}_2(\mathbb{Z})$-invariance, cuspidality
   preservation, the Maass Spezialschar relation, and mod-$I$ primitivity propagation.
5. **Ground realizations and sharpness suite**: verifies Igusa's cusp form $\chi_{10} =
   \mathcal{M}_{10}(\phi_{10, 1})$ and the Siegel Eisenstein series $E_4^{(2)} = 240 \cdot
   \mathcal{M}_4^{\mathrm{Eis}}(E_{4, 1})$, together with four sharpness counterexamples.

## Main definitions

* `fjExpCoeff`, `fjExpAssemble`, `fjExpCoeffLin`, `FjExpIsGL2WeightInvariant`: Fourier--Jacobi
  decomposition and $\mathrm{GL}_2(\mathbb{Z})$ weight-$k$ invariance.
* `fjExpOfElliptic`, `FjExpIsKlingenLift`, `fjExpKlingenSeries`: Klingen boundary slice $\phi_0$.
* `FjExpIsModPrimitive`, `JacFormIsModPrimitive`: mod-$I$ primitivity predicates.
* `fjExpSwapMat`, `fjExpSwap`, `fjExpMaassLiftWithConst`, `fjExpMaassLift`, `fjExpMaassLiftEis`:
  swap automorphism and explicit Maass--Saito--Kurokawa lifts.

## Main results

* `fjExp_assemble_coeff`, `fjExp_coeff_assemble`, `fjExp_coeff_mul`,
  `fjExp_isThetaInvariant_of_isSL2Invariant`.
* `fjExp_isCuspidal_iff_fj`, `fjExp_rankLeOne_sl2_reduce`,
  `fjExp_isCuspidal_iff_phi0_zero_of_isSL2Invariant`, `fjExp_sub_isCuspidal_of_klingenLift`.
* `fjExp_modPrimitive_iff_exists_fj`, `fjExp_klingen_congruence_obstruction`.
* `fjExp_isSL2Invariant_of_generators`, `fjExp_maassLift_injective`, `fjExp_maassLift_swap`,
  `fjExp_maassLift_isSL2Invariant`, `fjExp_maassLift_isCuspidal`, `fjExp_maassLift_maassRelation`.
* `fjExp_ground_igusa_chi10`, `fjExp_ground_eisenstein_e4`, and `fjExp_sharpness_*`.

## References

* M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Progress in Mathematics **55**,
  Birkhäuser, Boston, 1985, Chapter II (§6, Theorem 6.2).
* H. Klingen, *Zum Darstellungssatz für Siegelsche Modulformen*, Math. Z. **102** (1967), 30--43.
* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren Math. Wiss. **254**, Springer, 1983.
-/

public section

noncomputable section

open scoped BigOperators
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Fourier--Jacobi Decomposition $F(\tau, z, \tau') = \sum_{m \ge 0} \phi_m q'^m$ -/

section FourierJacobiDecomp

variable {R S : Type*}

/-- $m$-th Fourier--Jacobi slice $\phi_m(F) \in \mathrm{JacFormExp}\ m\ R$ of a formal genus-$2$
Siegel $q$-expansion $F \in R\llbracket \Lambda_2^+ \rrbracket$. -/
@[expose]
def fjExpCoeff [CommRing R] (F : SiegelQExp R) (m : ℕ) : JacFormExp m R :=
  ⟨fun n r ↦ F.fourierJacobiCoeff m n r⟩

/-- Coefficient evaluation of `fjExpCoeff F m` on the discriminant cone $4 m n - r^2 \ge 0$. -/
theorem fjExp_coeff_of_nonneg [CommRing R] (F : SiegelQExp R) {m n : ℕ} {r : ℤ}
    (h : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)) :
    (fjExpCoeff F m).coeff n r = F.coeff (HalfIntSym2Pos.mk n r m h) := by
  change (if h' : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ) then
    F.coeff (HalfIntSym2Pos.mk n r m h') else 0) = _
  rw [dite_eq_left h]

/-- Coefficient evaluation of `fjExpCoeff F T.m` at any matrix $T \in \Lambda_2^+$. -/
theorem fjExp_coeff_matrix [CommRing R] (F : SiegelQExp R) (T : HalfIntSym2Pos) :
    (fjExpCoeff F T.m).coeff T.n T.r = F.coeff T := by
  rw [fjExp_coeff_of_nonneg F T.r_sq_le]
  congr 1

/-- Every Fourier--Jacobi slice `fjExpCoeff F m` is supported on $4 m n - r^2 \ge 0$. -/
theorem fjExp_coeff_supported [CommRing R] (F : SiegelQExp R) (m : ℕ) :
    JacFormSupported m (fjExpCoeff F m) := by
  intro n r hneg
  have hnot : ¬ r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ) := by
    rw [jacForm_disc_eq] at hneg; linarith
  change (if h' : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ) then
    F.coeff (HalfIntSym2Pos.mk n r m h') else 0) = 0
  rw [dite_eq_right hnot]

/-- Assemble a family $(\phi_m)_{m \ge 0}$ of index-$m$ Jacobi expansions into a formal genus-$2$
Siegel $q$-expansion $\sum_{m \ge 0} \phi_m q'^m$. -/
@[expose]
def fjExpAssemble (φ : ∀ m : ℕ, JacFormExp m R) : SiegelQExp R :=
  ⟨fun T ↦ (φ T.m).coeff T.n T.r⟩

/-- Coefficient evaluation of `fjExpAssemble`. -/
@[simp]
theorem fjExp_coeff_assemble_mat (φ : ∀ m : ℕ, JacFormExp m R) (T : HalfIntSym2Pos) :
    (fjExpAssemble φ).coeff T = (φ T.m).coeff T.n T.r := rfl

/-- Exact reconstruction: assembling the Fourier--Jacobi slices of $F$ recovers $F$. -/
theorem fjExp_assemble_coeff [CommRing R] (F : SiegelQExp R) :
    fjExpAssemble (fjExpCoeff F) = F := by
  ext T; exact fjExp_coeff_matrix F T

/-- Exact left inverse: extracting the $m$-th slice of `fjExpAssemble φ` recovers $\phi_m$
whenever every $\phi_m$ is supported on $4 m n - r^2 \ge 0$. -/
theorem fjExp_coeff_assemble [CommRing R] {φ : ∀ m : ℕ, JacFormExp m R}
    (hφ : ∀ m : ℕ, JacFormSupported m (φ m)) (m : ℕ) :
    fjExpCoeff (fjExpAssemble φ) m = φ m := by
  ext n r
  by_cases h : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)
  · rw [fjExp_coeff_of_nonneg _ h]; rfl
  · have hneg : jacFormDisc m n r < 0 := by rw [jacForm_disc_eq]; linarith
    rw [fjExp_coeff_supported _ m n r hneg, hφ m n r hneg]

/-- $R$-linear Fourier--Jacobi extraction map $\mathrm{SiegelQExp}\ R \to_R \mathrm{JacFormExp}\
m\ R$. -/
@[expose]
def fjExpCoeffLin [CommRing R] (m : ℕ) : SiegelQExp R →ₗ[R] JacFormExp m R where
  toFun F := fjExpCoeff F m
  map_add' F G := by
    ext n r
    by_cases h : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)
    · simp only [jacForm_coeff_add, fjExp_coeff_of_nonneg _ h, SiegelQExp.coeff_add]
    · have hneg : jacFormDisc m n r < 0 := by rw [jacForm_disc_eq]; linarith
      simp only [jacForm_coeff_add, fjExp_coeff_supported _ m n r hneg, add_zero]
  map_smul' c F := by
    ext n r
    by_cases h : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)
    · simp only [RingHom.id_apply, jacForm_coeff_smul, fjExp_coeff_of_nonneg _ h,
        SiegelQExp.coeff_smul, smul_eq_mul]
    · have hneg : jacFormDisc m n r < 0 := by rw [jacForm_disc_eq]; linarith
      simp only [RingHom.id_apply, jacForm_coeff_smul, fjExp_coeff_supported _ m n r hneg,
        smul_zero]

/-- Base change commutes with Fourier--Jacobi extraction. -/
theorem fjExp_coeff_map [CommRing R] [CommRing S] (f : R →+* S) (F : SiegelQExp R) (m : ℕ) :
    fjExpCoeff (SiegelQExp.map f F) m = jacFormMap f (fjExpCoeff F m) := by
  ext n r
  by_cases h : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)
  · simp only [jacForm_coeff_map, fjExp_coeff_of_nonneg _ h, SiegelQExp.coeff_map]
  · have hneg : jacFormDisc m n r < 0 := by rw [jacForm_disc_eq]; linarith
    simp only [jacForm_coeff_map, fjExp_coeff_supported _ m n r hneg, map_zero]

/-- **Fourier--Jacobi Cauchy Product Law**: the $m$-th Fourier--Jacobi coefficient of $F \cdot G$
equals $\sum_{m_1 + m_2 = m} \phi_{m_1}(F) \cdot_{\mathrm{Jac}} \phi_{m_2}(G)$ on every $(n, r)$. -/
theorem fjExp_coeff_mul [CommRing R] (F G : SiegelQExp R) (m n : ℕ) (r : ℤ) :
    (fjExpCoeff (F * G) m).coeff n r =
      ∑ m₁ ∈ Finset.range (m + 1),
        (jacFormMul (fjExpCoeff F m₁) (fjExpCoeff G (m - m₁))).coeff n r := by
  by_cases h : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)
  · rw [fjExp_coeff_of_nonneg _ h, SiegelQExp.coeff_mul]
    simp only [jacForm_coeff_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p ↦ ⟨p.1.m, (p.1.n, p.1.r)⟩)
      (fun x ↦
        if hx : x.1 ≤ m ∧ x.2.1 ≤ n ∧
            x.2.2 ^ 2 ≤ 4 * (x.2.1 : ℤ) * (x.1 : ℤ) ∧
            (r - x.2.2) ^ 2 ≤ 4 * ((n - x.2.1 : ℕ) : ℤ) * ((m - x.1 : ℕ) : ℤ) then
          (HalfIntSym2Pos.mk x.2.1 x.2.2 x.1 hx.2.2.1,
            HalfIntSym2Pos.mk (n - x.2.1) (r - x.2.2) (m - x.1) hx.2.2.2)
        else (0, 0))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [HalfIntSym2Pos.mem_antidiagonal] at hp
      have hn : p.1.n + p.2.n = n := congrArg HalfIntSym2Pos.n hp
      have hr : p.1.r + p.2.r = r := congrArg HalfIntSym2Pos.r hp
      have hm : p.1.m + p.2.m = m := congrArg HalfIntSym2Pos.m hp
      rw [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, jacForm_mem_mulBox_iff]
      dsimp only
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [jacForm_disc_eq]; linarith [p.1.r_sq_le]
      · rw [jacForm_disc_eq, show n - p.1.n = p.2.n by omega, show m - p.1.m = p.2.m by omega,
          show r - p.1.r = p.2.r by linarith]
        linarith [p.2.r_sq_le]
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, jacForm_mem_mulBox_iff] at hx
      have h1 : x.2.2 ^ 2 ≤ 4 * (x.2.1 : ℤ) * (x.1 : ℤ) := by
        have := hx.2.2.1; rw [jacForm_disc_eq] at this; linarith
      have h2 : (r - x.2.2) ^ 2 ≤ 4 * ((n - x.2.1 : ℕ) : ℤ) * ((m - x.1 : ℕ) : ℤ) := by
        have := hx.2.2.2; rw [jacForm_disc_eq] at this; linarith
      have hcond : x.1 ≤ m ∧ x.2.1 ≤ n ∧ x.2.2 ^ 2 ≤ 4 * (x.2.1 : ℤ) * (x.1 : ℤ) ∧
          (r - x.2.2) ^ 2 ≤ 4 * ((n - x.2.1 : ℕ) : ℤ) * ((m - x.1 : ℕ) : ℤ) :=
        ⟨hx.1, hx.2.1, h1, h2⟩
      rw [dite_eq_left hcond, HalfIntSym2Pos.mem_antidiagonal]
      ext
      · exact Nat.add_sub_of_le hx.2.1
      · change x.2.2 + (r - x.2.2) = r; ring
      · exact Nat.add_sub_of_le hx.1
    · intro p hp
      rw [HalfIntSym2Pos.mem_antidiagonal] at hp
      have hn : p.1.n + p.2.n = n := congrArg HalfIntSym2Pos.n hp
      have hr : p.1.r + p.2.r = r := congrArg HalfIntSym2Pos.r hp
      have hm : p.1.m + p.2.m = m := congrArg HalfIntSym2Pos.m hp
      have hcond : p.1.m ≤ m ∧ p.1.n ≤ n ∧
          p.1.r ^ 2 ≤ 4 * (p.1.n : ℤ) * (p.1.m : ℤ) ∧
          (r - p.1.r) ^ 2 ≤ 4 * ((n - p.1.n : ℕ) : ℤ) * ((m - p.1.m : ℕ) : ℤ) := by
        refine ⟨by omega, by omega, p.1.r_sq_le, ?_⟩
        rw [show n - p.1.n = p.2.n by omega, show m - p.1.m = p.2.m by omega,
          show r - p.1.r = p.2.r by linarith]
        exact p.2.r_sq_le
      rw [dite_eq_left hcond]
      apply Prod.ext
      · ext <;> rfl
      · ext
        · exact show n - p.1.n = p.2.n by omega
        · exact show r - p.1.r = p.2.r by linarith
        · exact show m - p.1.m = p.2.m by omega
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, jacForm_mem_mulBox_iff] at hx
      have h1 : x.2.2 ^ 2 ≤ 4 * (x.2.1 : ℤ) * (x.1 : ℤ) := by
        have := hx.2.2.1; rw [jacForm_disc_eq] at this; linarith
      have h2 : (r - x.2.2) ^ 2 ≤ 4 * ((n - x.2.1 : ℕ) : ℤ) * ((m - x.1 : ℕ) : ℤ) := by
        have := hx.2.2.2; rw [jacForm_disc_eq] at this; linarith
      have hcond : x.1 ≤ m ∧ x.2.1 ≤ n ∧ x.2.2 ^ 2 ≤ 4 * (x.2.1 : ℤ) * (x.1 : ℤ) ∧
          (r - x.2.2) ^ 2 ≤ 4 * ((n - x.2.1 : ℕ) : ℤ) * ((m - x.1 : ℕ) : ℤ) :=
        ⟨hx.1, hx.2.1, h1, h2⟩
      rw [dite_eq_left hcond]; rfl
    · intro p hp
      rw [HalfIntSym2Pos.mem_antidiagonal] at hp
      have hn : p.1.n + p.2.n = n := congrArg HalfIntSym2Pos.n hp
      have hr : p.1.r + p.2.r = r := congrArg HalfIntSym2Pos.r hp
      have hm : p.1.m + p.2.m = m := congrArg HalfIntSym2Pos.m hp
      rw [show n - p.1.n = p.2.n by omega, show m - p.1.m = p.2.m by omega,
        show r - p.1.r = p.2.r by linarith, fjExp_coeff_matrix, fjExp_coeff_matrix]
  · have hneg : jacFormDisc m n r < 0 := by rw [jacForm_disc_eq]; linarith
    rw [fjExp_coeff_supported _ m n r hneg]
    symm
    refine Finset.sum_eq_zero fun m₁ hm₁ ↦ ?_
    have hm1_le : m₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
    have hsum : m₁ + (m - m₁) = m := Nat.add_sub_of_le hm1_le
    have hneg' : jacFormDisc (m₁ + (m - m₁)) n r < 0 := by rwa [hsum]
    exact jacForm_mul_supported (fjExpCoeff F m₁) (fjExpCoeff G (m - m₁)) n r hneg'

/-- $\mathrm{SL}_2(\mathbb{Z})$-invariance of $F$ implies theta-decomposition invariance of every
Fourier--Jacobi slice $\phi_m(F)$ ($m > 0$). -/
theorem fjExp_isThetaInvariant_of_isSL2Invariant [CommRing R] {F : SiegelQExp R}
    (hSL2 : F.IsSL2Invariant) {m : ℕ} (hm : 0 < m) :
    JacFormIsThetaInvariant m (fjExpCoeff F m) := by
  rw [jacForm_isThetaInvariant_iff_shear hm]
  intro n r lam hnn
  have hle : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ) := by rw [jacForm_disc_eq] at hnn; linarith
  have hsh_nn : 0 ≤ jacFormDisc m (jacFormShearN m lam n r) (r + 2 * lam * (m : ℤ)) := by
    rw [jacForm_disc_shear lam hnn]; exact hnn
  have hle' : (r + 2 * lam * (m : ℤ)) ^ 2 ≤
      4 * (jacFormShearN m lam n r : ℤ) * (m : ℤ) := by
    rw [jacForm_disc_eq] at hsh_nn; linarith
  let T : HalfIntSym2Pos := HalfIntSym2Pos.mk n r m hle
  have hmat : matAct 1 0 lam 1 T =
      HalfIntSym2Pos.mk (jacFormShearN m lam n r) (r + 2 * lam * (m : ℤ)) m hle' := by
    ext
    · apply Int.natCast_inj.mp
      rw [matAct_n_cast]
      simp only [T, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
      rw [jacForm_shearN_cast lam hnn]; ring
    · simp only [matAct_r, T, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
      ring
    · apply Int.natCast_inj.mp
      rw [matAct_m_cast]
      simp only [T, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m]
      ring
  rw [fjExp_coeff_of_nonneg F hle', fjExp_coeff_of_nonneg F hle, ← hmat]
  exact hSL2 1 0 lam 1 (by norm_num) T

/-- Full $\mathrm{GL}_2(\mathbb{Z})$ weight-$k$ invariance predicate on `SiegelQExp R`:
$a(u^{\mathsf{T}} T u; F) = (\det u)^k a(T; F)$ for all $u \in \mathrm{GL}_2(\mathbb{Z})$. -/
@[expose]
def FjExpIsGL2WeightInvariant [CommRing R] (k : ℕ) (F : SiegelQExp R) : Prop :=
  ∀ (a b c d : ℤ), (a * d - b * c = 1 ∨ a * d - b * c = -1) → ∀ T : HalfIntSym2Pos,
    F.coeff (matAct a b c d T) = ((a * d - b * c : ℤ) : R) ^ k * F.coeff T

/-- $\mathrm{GL}_2(\mathbb{Z})$ weight-$k$ invariance implies $\mathrm{SL}_2(\mathbb{Z})$-invariance
and weight-$k$ reflection parity on every Fourier--Jacobi slice $\phi_m(F)$. -/
theorem fjExp_isSL2Invariant_of_gl2 [CommRing R] {k : ℕ} {F : SiegelQExp R}
    (hGL2 : FjExpIsGL2WeightInvariant k F) : F.IsSL2Invariant := by
  intro a b c d hdet T
  have h := hGL2 a b c d (Or.inl hdet) T
  rw [hdet] at h; simpa using h

theorem fjExp_hasWeightParity_of_gl2 [CommRing R] {k : ℕ} {F : SiegelQExp R}
    (hGL2 : FjExpIsGL2WeightInvariant k F) (m : ℕ) :
    JacFormHasWeightParity k m (fjExpCoeff F m) := by
  intro n r
  by_cases h : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)
  · have hneg : (-r) ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ) := by simpa using h
    let T : HalfIntSym2Pos := HalfIntSym2Pos.mk n r m h
    have hmat : matAct 1 0 0 (-1) T = HalfIntSym2Pos.mk n (-r) m hneg := by
      ext
      · apply Int.natCast_inj.mp; rw [matAct_n_cast]; simp [T]
      · simp [T]
      · apply Int.natCast_inj.mp; rw [matAct_m_cast]; simp [T]
    rw [fjExp_coeff_of_nonneg F hneg, fjExp_coeff_of_nonneg F h, ← hmat]
    have h1 := hGL2 1 0 0 (-1) (Or.inr (by norm_num)) T
    simpa using h1
  · have hneg : jacFormDisc m n r < 0 := by rw [jacForm_disc_eq]; linarith
    have hneg' : jacFormDisc m n (-r) < 0 := by rwa [jacForm_disc_neg]
    rw [fjExp_coeff_supported F m n (-r) hneg', fjExp_coeff_supported F m n r hneg, mul_zero]

end FourierJacobiDecomp

/-! ### 2. Siegel $\Phi$-Operator Characterization and Klingen Leading Term $\phi_0 = f$ -/

section SiegelPhiAndKlingen

variable {R : Type*}

/-- Embed an elliptic $q$-expansion $f \in R\llbracket q \rrbracket$ as an index-$0$ Jacobi
expansion supported on $r = 0$. -/
@[expose]
def fjExpOfElliptic [CommRing R] (f : PowerSeries R) : JacFormExp 0 R :=
  ⟨fun n r ↦ if r = 0 then PowerSeries.coeff n f else 0⟩

/-- `fjExpOfElliptic` is supported on $D(0, n, r) = -r^2 \ge 0$ and injective. -/
theorem fjExp_ofElliptic_supported [CommRing R] (f : PowerSeries R) :
    JacFormSupported 0 (fjExpOfElliptic f) := fun n r hneg ↦ by
  have hr : r ≠ 0 := by
    intro h0; subst h0; rw [jacForm_disc_eq] at hneg; simp at hneg
  simp [fjExpOfElliptic, hr]

theorem fjExp_ofElliptic_injective [CommRing R] :
    Function.Injective (fjExpOfElliptic (R := R)) := by
  intro f g h
  ext n
  have h0 := congrArg (fun φ : JacFormExp 0 R ↦ φ.coeff n 0) h
  simpa [fjExpOfElliptic] using h0

/-- The $0$-th Fourier--Jacobi slice $\phi_0(F)$ coincides with the Klingen boundary image
$\Phi_1(F)$ embedded at index $0$. -/
theorem fjExp_coeff_zero_eq_ofElliptic_phi1 [CommRing R] (F : SiegelQExp R) :
    fjExpCoeff F 0 = fjExpOfElliptic (SiegelQExp.phi1 F) := by
  ext n r
  exact F.fourierJacobiCoeff_zero n r

/-- **Unconditional Siegel $\Phi$-Operator Characterization**: a formal genus-$2$ Siegel
$q$-expansion $F$ is cuspidal if and only if $\phi_0(F) = 0$ and every Fourier--Jacobi slice
$\phi_m(F)$ is a Jacobi cusp form. -/
theorem fjExp_isCuspidal_iff_fj [CommRing R] (F : SiegelQExp R) :
    F.IsCuspidal ↔
      fjExpCoeff F 0 = 0 ∧ ∀ m : ℕ, JacFormIsCusp m (fjExpCoeff F m) := by
  constructor
  · intro hF
    refine ⟨?_, fun m ↦ ⟨fjExp_coeff_supported F m, fun n r hd ↦ ?_⟩⟩
    · rw [fjExp_coeff_zero_eq_ofElliptic_phi1, SiegelQExp.phi1_eq_zero_of_isCuspidal hF]
      ext n r; simp [fjExpOfElliptic]
    · have hle : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ) := by rw [jacForm_disc_eq] at hd; linarith
      rw [fjExp_coeff_of_nonneg F hle]
      apply hF
      rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos]
      intro hpos
      have hc := HalfIntSym2Pos.disc4_cast (HalfIntSym2Pos.mk n r m hle)
      rw [HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m] at hc
      rw [jacForm_disc_eq] at hd
      linarith [Int.natCast_pos.mpr hpos]
  · rintro ⟨_, hcusp⟩ T hnot
    have hdisc0 : jacFormDisc T.m T.n T.r = 0 := by
      rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos] at hnot
      have h0 : T.disc4 = 0 := by omega
      have hc := HalfIntSym2Pos.disc4_cast T
      rw [h0, Nat.cast_zero] at hc
      rw [jacForm_disc_eq]; linarith
    rw [← fjExp_coeff_matrix F T]
    exact (hcusp T.m).2 T.n T.r hdisc0

private lemma fjExp_gcd_sq (a b : ℕ) : Nat.gcd (a ^ 2) (b ^ 2) = (Nat.gcd a b) ^ 2 := by
  by_cases hg : Nat.gcd a b = 0
  · have ha : a = 0 := Nat.gcd_eq_zero_iff.mp hg |>.1
    have hb : b = 0 := Nat.gcd_eq_zero_iff.mp hg |>.2
    simp [ha, hb]
  · have hg_pos : 0 < Nat.gcd a b := Nat.pos_of_ne_zero hg
    have hcop := (Nat.coprime_div_gcd_div_gcd hg_pos).pow 2 2
    have ha : a ^ 2 = (Nat.gcd a b) ^ 2 * (a / Nat.gcd a b) ^ 2 := by
      rw [← mul_pow, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
    have hb : b ^ 2 = (Nat.gcd a b) ^ 2 * (b / Nat.gcd a b) ^ 2 := by
      rw [← mul_pow, Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
    rw [ha, hb, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

private lemma fjExp_mul_eq_sq_of_coprime {a b k : ℕ} (hcop : Nat.Coprime a b)
    (hsq : a * b = k ^ 2) : ∃ u v : ℕ, a = u ^ 2 ∧ b = v ^ 2 := by
  refine ⟨Nat.gcd a k, Nat.gcd b k, ?_, ?_⟩
  · rw [← fjExp_gcd_sq a k, ← hsq, sq, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  · rw [← fjExp_gcd_sq b k, ← hsq, sq, mul_comm a b, Nat.gcd_mul_left,
      hcop.symm.gcd_eq_one, mul_one]

/-- **Rank-$\le 1$ $\mathrm{SL}_2(\mathbb{Z})$-Reduction Lemma**: every degenerate matrix
$T \in \Lambda_2^+ \setminus \Lambda_2^{>0}$ ($4 n m - r^2 = 0$) is $\mathrm{SL}_2(\mathbb{Z})$-
congruent to a Klingen boundary matrix $\mathrm{diag}(d, 0)$. -/
theorem fjExp_rankLeOne_sl2_reduce {T : HalfIntSym2Pos} (hnot : ¬ T.IsPosDef) :
    ∃ (a b c d : ℤ) (k : ℕ), a * d - b * c = 1 ∧
      matAct a b c d T = HalfIntSym2Pos.klingenDiag k := by
  have hdisc0 : 4 * (T.n : ℤ) * (T.m : ℤ) - T.r ^ 2 = 0 := by
    rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos] at hnot
    have h0 : T.disc4 = 0 := by omega
    have hc := HalfIntSym2Pos.disc4_cast T
    rw [h0, Nat.cast_zero] at hc; linarith
  by_cases hm0 : T.m = 0
  · refine ⟨1, 0, 0, 1, T.n, by norm_num, ?_⟩
    rw [matAct_id]; exact HalfIntSym2Pos.eq_klingenDiag_of_m_eq_zero hm0
  · have hm_pos : 0 < T.m := Nat.pos_of_ne_zero hm0
    set g := Nat.gcd T.n T.m
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right T.n hm_pos
    have hgn : g ∣ T.n := Nat.gcd_dvd_left T.n T.m
    have hgm : g ∣ T.m := Nat.gcd_dvd_right T.n T.m
    have hcop : Nat.Coprime (T.n / g) (T.m / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have h2g : (2 * g) ∣ T.r.natAbs := by
      have hsq : T.r.natAbs ^ 2 = (2 * g) ^ 2 * ((T.n / g) * (T.m / g)) := by
        apply Int.natCast_inj.mp
        have h1 : ((T.n / g : ℕ) : ℤ) * (g : ℤ) = (T.n : ℤ) := by
          exact_mod_cast Nat.div_mul_cancel hgn
        have h2 : ((T.m / g : ℕ) : ℤ) * (g : ℤ) = (T.m : ℤ) := by
          exact_mod_cast Nat.div_mul_cancel hgm
        rw [Nat.cast_pow, Int.natAbs_sq]
        push_cast
        calc T.r ^ 2 = 4 * (T.n : ℤ) * (T.m : ℤ) := by linarith
          _ = 4 * (((T.n / g : ℕ) : ℤ) * (g : ℤ)) *
                (((T.m / g : ℕ) : ℤ) * (g : ℤ)) := by rw [h1, h2]
          _ = (2 * (g : ℤ)) ^ 2 * (((T.n / g : ℕ) : ℤ) * ((T.m / g : ℕ) : ℤ)) := by ring
      have hd : (2 * g) ^ 2 ∣ T.r.natAbs ^ 2 := ⟨_, hsq⟩
      exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
    rcases h2g with ⟨k, hk⟩
    have hprod_sq : (T.n / g) * (T.m / g) = k ^ 2 := by
      have h1 : (2 * g) ^ 2 * ((T.n / g) * (T.m / g)) = (2 * g) ^ 2 * k ^ 2 := by
        apply Int.natCast_inj.mp
        have hn' : ((T.n / g : ℕ) : ℤ) * (g : ℤ) = (T.n : ℤ) := by
          exact_mod_cast Nat.div_mul_cancel hgn
        have hm' : ((T.m / g : ℕ) : ℤ) * (g : ℤ) = (T.m : ℤ) := by
          exact_mod_cast Nat.div_mul_cancel hgm
        have hkz : (T.r.natAbs : ℤ) = 2 * (g : ℤ) * (k : ℤ) := by exact_mod_cast hk
        push_cast
        calc (2 * (g : ℤ)) ^ 2 * (((T.n / g : ℕ) : ℤ) * ((T.m / g : ℕ) : ℤ))
            = 4 * (((T.n / g : ℕ) : ℤ) * (g : ℤ)) *
                (((T.m / g : ℕ) : ℤ) * (g : ℤ)) := by ring
          _ = 4 * (T.n : ℤ) * (T.m : ℤ) := by rw [hn', hm']
          _ = T.r ^ 2 := by linarith
          _ = (T.r.natAbs : ℤ) ^ 2 := (Int.natAbs_sq T.r).symm
          _ = (2 * (g : ℤ)) ^ 2 * (k : ℤ) ^ 2 := by rw [hkz]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2 * g)) h1
    obtain ⟨u, v, hu, hv⟩ := fjExp_mul_eq_sq_of_coprime hcop hprod_sq
    have hcop_uv : Nat.Coprime u v := by
      rw [hu, hv] at hcop
      exact (Nat.coprime_pow_right_iff (by decide : 0 < 2) u v).mp
        ((Nat.coprime_pow_left_iff (by decide : 0 < 2) u (v ^ 2)).mp hcop)
    have hbez : (u : ℤ) * Nat.gcdA u v + (v : ℤ) * Nat.gcdB u v = 1 := by
      have h := Nat.gcd_eq_gcd_ab u v
      rw [hcop_uv.gcd_eq_one] at h; exact h.symm
    set p : ℤ := Nat.gcdA u v
    set q : ℤ := Nat.gcdB u v
    have htn : (T.n : ℤ) = (g : ℤ) * (u : ℤ) ^ 2 := by
      have : T.n = g * u ^ 2 := by rw [← hu, Nat.mul_div_cancel' hgn]
      exact_mod_cast this
    have htm : (T.m : ℤ) = (g : ℤ) * (v : ℤ) ^ 2 := by
      have : T.m = g * v ^ 2 := by rw [← hv, Nat.mul_div_cancel' hgm]
      exact_mod_cast this
    have hr_sq : T.r ^ 2 = (2 * (g : ℤ) * (u : ℤ) * (v : ℤ)) ^ 2 := by
      rw [← sub_eq_zero] at hdisc0
      calc T.r ^ 2 = 4 * (T.n : ℤ) * (T.m : ℤ) := by linarith
        _ = 4 * ((g : ℤ) * (u : ℤ) ^ 2) * ((g : ℤ) * (v : ℤ) ^ 2) := by rw [htn, htm]
        _ = (2 * (g : ℤ) * (u : ℤ) * (v : ℤ)) ^ 2 := by ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr_sq with hr_pos | hr_neg
    · refine ⟨p, -(v : ℤ), q, (u : ℤ), g, by rw [← hbez]; ring, ?_⟩
      ext
      · apply Int.natCast_inj.mp
        rw [matAct_n_cast, HalfIntSym2Pos.klingenDiag_n, htn, htm, hr_pos]
        have hsq1 : ((u : ℤ) * p + (v : ℤ) * q) ^ 2 = 1 := by rw [hbez]; ring
        calc p ^ 2 * ((g : ℤ) * (u : ℤ) ^ 2) + p * q * (2 * (g : ℤ) * (u : ℤ) * (v : ℤ)) +
              q ^ 2 * ((g : ℤ) * (v : ℤ) ^ 2)
            = (g : ℤ) * ((u : ℤ) * p + (v : ℤ) * q) ^ 2 := by ring
          _ = (g : ℤ) := by rw [hsq1, mul_one]
      · rw [matAct_r, HalfIntSym2Pos.klingenDiag_r, htn, htm, hr_pos]; ring
      · apply Int.natCast_inj.mp
        rw [matAct_m_cast, HalfIntSym2Pos.klingenDiag_m, htn, htm, hr_pos]; push_cast; ring
    · refine ⟨p, (v : ℤ), -q, (u : ℤ), g, by rw [← hbez]; ring, ?_⟩
      ext
      · apply Int.natCast_inj.mp
        rw [matAct_n_cast, HalfIntSym2Pos.klingenDiag_n, htn, htm, hr_neg]
        have hsq1 : ((u : ℤ) * p + (v : ℤ) * q) ^ 2 = 1 := by rw [hbez]; ring
        calc p ^ 2 * ((g : ℤ) * (u : ℤ) ^ 2) +
              p * (-q) * (-(2 * (g : ℤ) * (u : ℤ) * (v : ℤ))) +
              (-q) ^ 2 * ((g : ℤ) * (v : ℤ) ^ 2)
            = (g : ℤ) * ((u : ℤ) * p + (v : ℤ) * q) ^ 2 := by ring
          _ = (g : ℤ) := by rw [hsq1, mul_one]
      · rw [matAct_r, HalfIntSym2Pos.klingenDiag_r, htn, htm, hr_neg]; ring
      · apply Int.natCast_inj.mp
        rw [matAct_m_cast, HalfIntSym2Pos.klingenDiag_m, htn, htm, hr_neg]; push_cast; ring

/-- **Sharp $\mathrm{SL}_2(\mathbb{Z})$ Siegel $\Phi$-Operator Characterization**: for an
$\mathrm{SL}_2(\mathbb{Z})$-invariant expansion $F$, cuspidality is equivalent to vanishing of
the single Klingen boundary map $\Phi_1(F) = 0$ (equivalently $\phi_0(F) = 0$). -/
theorem fjExp_isCuspidal_iff_phi0_zero_of_isSL2Invariant [CommRing R] {F : SiegelQExp R}
    (hSL2 : F.IsSL2Invariant) :
    F.IsCuspidal ↔ fjExpCoeff F 0 = 0 := by
  constructor
  · intro hF; exact (fjExp_isCuspidal_iff_fj F).mp hF |>.1
  · intro h0 T hnot
    obtain ⟨a, b, c, d, k, hdet, hmat⟩ := fjExp_rankLeOne_sl2_reduce hnot
    have hphi1 : SiegelQExp.phi1 F = 0 := by
      apply fjExp_ofElliptic_injective
      rw [← fjExp_coeff_zero_eq_ofElliptic_phi1, h0]
      ext n r; simp [fjExpOfElliptic]
    rw [← hSL2 a b c d hdet T, hmat, ← SiegelQExp.coeff_phi1, hphi1, map_zero]

/-- Klingen Eisenstein lift predicate: $F$ has Klingen boundary leading term $\Phi_1(F) = f$. -/
@[expose]
def FjExpIsKlingenLift [CommRing R] (f : PowerSeries R) (F : SiegelQExp R) : Prop :=
  SiegelQExp.phi1 F = f

/-- A genus-$2$ Siegel expansion $F$ is a Klingen lift of $f$ iff its $0$-th Fourier--Jacobi
slice equals `fjExpOfElliptic f`. -/
theorem fjExp_isKlingenLift_iff_phi0_eq [CommRing R] (f : PowerSeries R) (F : SiegelQExp R) :
    FjExpIsKlingenLift f F ↔ fjExpCoeff F 0 = fjExpOfElliptic f := by
  rw [FjExpIsKlingenLift, fjExp_coeff_zero_eq_ofElliptic_phi1]
  exact ⟨fun h ↦ by rw [h], fun h ↦ fjExp_ofElliptic_injective h⟩

/-- The difference of two $\mathrm{SL}_2(\mathbb{Z})$-invariant Klingen lifts of the same
elliptic form $f$ is automatically a Siegel cusp form. -/
theorem fjExp_sub_isCuspidal_of_klingenLift [CommRing R] {f : PowerSeries R}
    {F₁ F₂ : SiegelQExp R} (hSL1 : F₁.IsSL2Invariant) (hSL2 : F₂.IsSL2Invariant)
    (h1 : FjExpIsKlingenLift f F₁) (h2 : FjExpIsKlingenLift f F₂) :
    (F₁ - F₂).IsCuspidal := by
  have hSL : (F₁ - F₂).IsSL2Invariant := fun a b c d hdet T ↦ by
    simp only [SiegelQExp.coeff_sub, hSL1 a b c d hdet T, hSL2 a b c d hdet T]
  rw [fjExp_isCuspidal_iff_phi0_zero_of_isSL2Invariant hSL, fjExp_coeff_zero_eq_ofElliptic_phi1,
    map_sub, h1, h2, sub_self]
  ext n r; simp [fjExpOfElliptic]

/-- Any Klingen lift of an elliptic cusp form ($a_0(f) = 0$) has vanishing Siegel $0$-cusp
constant term $\Phi_0(F) = 0$. -/
theorem fjExp_klingenLift_phi0_zero_of_cusp [CommRing R] {f : PowerSeries R} {F : SiegelQExp R}
    (hK : FjExpIsKlingenLift f F) (hcusp : PowerSeries.constantCoeff f = 0) :
    SiegelQExp.phi0 F = 0 := by
  rw [← SiegelQExp.constantCoeff_phi1, hK, hcusp]

/-- Explicit boundary-split Klingen series with leading term $\phi_0 = f$ and positive-index
Fourier--Jacobi tail $(\psi_m)_{m \ge 1}$. -/
@[expose]
def fjExpKlingenSeries [CommRing R] (f : PowerSeries R)
    (tail : ∀ m : ℕ, 0 < m → JacFormExp m R) : SiegelQExp R :=
  fjExpAssemble fun m ↦
    match m with
    | 0 => fjExpOfElliptic f
    | m' + 1 => tail (m' + 1) (Nat.succ_pos m')

/-- `fjExpKlingenSeries f tail` has exact Klingen leading term $\phi_0 = f$. -/
theorem fjExp_klingenSeries_isKlingenLift [CommRing R] (f : PowerSeries R)
    (tail : ∀ m : ℕ, 0 < m → JacFormExp m R) :
    FjExpIsKlingenLift f (fjExpKlingenSeries f tail) := by
  ext n
  rw [SiegelQExp.coeff_phi1]
  simp [fjExpKlingenSeries, fjExpOfElliptic]

end SiegelPhiAndKlingen

/-! ### 3. Mod-$\ell$ Fourier--Jacobi Primitivity Propagation -/

section ModPrimitivity

variable {R : Type*} [CommRing R]

/-- Mod-$I$ primitivity of a formal genus-$2$ Siegel $q$-expansion: $F \notin I \cdot
R\llbracket \Lambda_2^+ \rrbracket$ (i.e., $F \not\equiv 0 \pmod{I}$). -/
@[expose]
def FjExpIsModPrimitive (I : Ideal R) (F : SiegelQExp R) : Prop :=
  F ∉ SiegelQExp.qExpIdeal I

/-- Mod-$I$ primitivity of an index-$m$ Jacobi expansion: some coefficient lies outside $I$. -/
@[expose]
def JacFormIsModPrimitive (I : Ideal R) {m : ℕ} (φ : JacFormExp m R) : Prop :=
  ∃ (n : ℕ) (r : ℤ), φ.coeff n r ∉ I

/-- **Mod-$I$ Fourier--Jacobi Primitivity Equivalence**: $F$ is mod-$I$ primitive iff some
Fourier--Jacobi slice $\phi_m(F)$ is mod-$I$ primitive. -/
theorem fjExp_modPrimitive_iff_exists_fj (I : Ideal R) (F : SiegelQExp R) :
    FjExpIsModPrimitive I F ↔ ∃ m : ℕ, JacFormIsModPrimitive I (fjExpCoeff F m) := by
  rw [FjExpIsModPrimitive, SiegelQExp.mem_qExpIdeal_iff]
  push Not
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨T.m, T.n, T.r, by rwa [fjExp_coeff_matrix F T]⟩
  · rintro ⟨m, n, r, hnr⟩
    by_cases h : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)
    · exact ⟨HalfIntSym2Pos.mk n r m h, by rwa [fjExp_coeff_of_nonneg F h] at hnr⟩
    · exfalso
      have hneg : jacFormDisc m n r < 0 := by rw [jacForm_disc_eq]; linarith
      rw [fjExp_coeff_supported F m n r hneg] at hnr
      exact hnr I.zero_mem

/-- Boundary-to-global primitivity propagation: if $f = \Phi_1(F)$ has a coefficient outside $I$,
then $F$ is mod-$I$ primitive. -/
theorem fjExp_modPrimitive_of_phi1_primitive (I : Ideal R) {F : SiegelQExp R} {n : ℕ}
    (hn : PowerSeries.coeff n (SiegelQExp.phi1 F) ∉ I) :
    FjExpIsModPrimitive I F := by
  rw [fjExp_modPrimitive_iff_exists_fj]
  refine ⟨0, n, 0, ?_⟩
  rw [fjExp_coeff_zero_eq_ofElliptic_phi1]
  simpa [fjExpOfElliptic] using hn

/-- **Klingen--Cuspidal Congruence Obstruction**: if $E$ is a Klingen lift of $f$ with a
coefficient $a_n(f) \notin \mathfrak{p}$ for a prime ideal $\mathfrak{p}$, and $G$ is cuspidal
with $c \cdot E - G \in \mathrm{qExpIdeal}\,\mathfrak{p}$, then necessarily $c \in \mathfrak{p}$. -/
theorem fjExp_klingen_congruence_obstruction {P : Ideal R} [P.IsPrime] {f : PowerSeries R}
    {E G : SiegelQExp R} (hK : FjExpIsKlingenLift f E) (hG : G.IsCuspidal) {c : R}
    (hcong : c • E - G ∈ SiegelQExp.qExpIdeal P) {n : ℕ} (hf : PowerSeries.coeff n f ∉ P) :
    c ∈ P := by
  rw [FjExpIsKlingenLift] at hK
  rw [SiegelQExp.mem_qExpIdeal_iff] at hcong
  have hT := hcong (HalfIntSym2Pos.klingenDiag n)
  simp only [SiegelQExp.coeff_sub, SiegelQExp.coeff_smul, ← SiegelQExp.coeff_phi1, hK,
    SiegelQExp.phi1_eq_zero_of_isCuspidal hG, map_zero, sub_zero] at hT
  exact (Ideal.IsPrime.mem_or_mem inferInstance hT).resolve_right hf

/-- Exact $\mathbb{Z} \to \mathrm{ZMod}\,\ell$ Fourier--Jacobi primitivity characterization. -/
theorem fjExp_modZMod_ne_zero_iff (ℓ : ℕ) (F : SiegelQExp ℤ) :
    SiegelQExp.map (Int.castRingHom (ZMod ℓ)) F ≠ 0 ↔
      ∃ (m n : ℕ) (r : ℤ), 0 ≤ jacFormDisc m n r ∧
        ((fjExpCoeff F m).coeff n r : ZMod ℓ) ≠ 0 := by
  constructor
  · intro hne
    by_contra hall; push Not at hall
    apply hne; ext T
    rw [SiegelQExp.coeff_map, SiegelQExp.coeff_zero, ← fjExp_coeff_matrix F T]
    have hnn : 0 ≤ jacFormDisc T.m T.n T.r := by rw [jacForm_disc_eq]; linarith [T.r_sq_le]
    exact hall T.m T.n T.r hnn
  · rintro ⟨m, n, r, hnn, hne⟩ h0
    have hle : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ) := by rw [jacForm_disc_eq] at hnn; linarith
    have hT := congrArg (fun G : SiegelQExp (ZMod ℓ) ↦ G.coeff (HalfIntSym2Pos.mk n r m hle)) h0
    rw [SiegelQExp.coeff_map, SiegelQExp.coeff_zero, ← fjExp_coeff_of_nonneg F hle] at hT
    exact hne hT

end ModPrimitivity

/-! ### 4. Swap Symmetry $(n, r, m) \leftrightarrow (m, r, n)$ and Explicit Maass Lift Injection -/

section SwapSymmetryAndMaassLift

variable {R : Type*}

/-- Transpose swap $(n, r, m) \mapsto (m, r, n)$ on the positive semi-definite matrix cone
$\Lambda_2^+$. -/
@[expose]
def fjExpSwapMat (T : HalfIntSym2Pos) : HalfIntSym2Pos :=
  HalfIntSym2Pos.mk T.m T.r T.n (by linarith [T.r_sq_le])

@[simp] theorem fjExp_swapMat_n (T : HalfIntSym2Pos) : (fjExpSwapMat T).n = T.m := rfl

@[simp] theorem fjExp_swapMat_r (T : HalfIntSym2Pos) : (fjExpSwapMat T).r = T.r := rfl

@[simp] theorem fjExp_swapMat_m (T : HalfIntSym2Pos) : (fjExpSwapMat T).m = T.n := rfl

/-- `fjExpSwapMat` is an involution preserving discriminant, positive definiteness, and addition. -/
@[simp]
theorem fjExp_swapMat_involutive (T : HalfIntSym2Pos) : fjExpSwapMat (fjExpSwapMat T) = T := by
  ext <;> rfl

theorem fjExp_swapMat_disc4 (T : HalfIntSym2Pos) : (fjExpSwapMat T).disc4 = T.disc4 := by
  apply Int.natCast_inj.mp
  rw [HalfIntSym2Pos.disc4_cast, HalfIntSym2Pos.disc4_cast, fjExp_swapMat_n, fjExp_swapMat_r,
    fjExp_swapMat_m]; ring

theorem fjExp_swapMat_isPosDef_iff (T : HalfIntSym2Pos) :
    (fjExpSwapMat T).IsPosDef ↔ T.IsPosDef := by
  rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos, HalfIntSym2Pos.isPosDef_iff_disc4_pos,
    fjExp_swapMat_disc4]

theorem fjExp_swapMat_add (T₁ T₂ : HalfIntSym2Pos) :
    fjExpSwapMat (T₁ + T₂) = fjExpSwapMat T₁ + fjExpSwapMat T₂ := by
  ext <;> rfl

theorem fjExp_swapMat_eq_matAct (T : HalfIntSym2Pos) :
    fjExpSwapMat T = matAct 0 1 1 0 T := by
  ext
  · apply Int.natCast_inj.mp; rw [matAct_n_cast, fjExp_swapMat_n]; ring
  · rw [matAct_r, fjExp_swapMat_r]; ring
  · apply Int.natCast_inj.mp; rw [matAct_m_cast, fjExp_swapMat_m]; ring

/-- Involutive ring automorphism `fjExpSwap R : SiegelQExp R ≃+* SiegelQExp R` exchanging
$(n, r, m) \leftrightarrow (m, r, n)$. -/
@[expose]
def fjExpSwap (R : Type*) [CommRing R] : SiegelQExp R ≃+* SiegelQExp R where
  toFun F := ⟨fun T ↦ F.coeff (fjExpSwapMat T)⟩
  invFun F := ⟨fun T ↦ F.coeff (fjExpSwapMat T)⟩
  left_inv F := by ext T; simp
  right_inv F := by ext T; simp
  map_mul' F G := by
    ext T
    change (F * G).coeff (fjExpSwapMat T) = _
    rw [SiegelQExp.coeff_mul, SiegelQExp.coeff_mul]
    refine Finset.sum_nbij' (fun p ↦ (fjExpSwapMat p.1, fjExpSwapMat p.2))
      (fun q ↦ (fjExpSwapMat q.1, fjExpSwapMat q.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp; rw [HalfIntSym2Pos.mem_antidiagonal] at hp ⊢
      rw [← fjExp_swapMat_add, hp, fjExp_swapMat_involutive]
    · intro q hq; rw [HalfIntSym2Pos.mem_antidiagonal] at hq ⊢
      rw [← fjExp_swapMat_add, hq]
    · intro p _; exact Prod.ext (fjExp_swapMat_involutive p.1) (fjExp_swapMat_involutive p.2)
    · intro q _; exact Prod.ext (fjExp_swapMat_involutive q.1) (fjExp_swapMat_involutive q.2)
    · intro p _; rfl
  map_add' _ _ := rfl

@[simp]
theorem fjExp_coeff_swap [CommRing R] (F : SiegelQExp R) (T : HalfIntSym2Pos) :
    (fjExpSwap R F).coeff T = F.coeff (fjExpSwapMat T) := rfl

/-- Fourier--Jacobi symmetry criterion: `fjExpSwap R F = F` iff $\phi_m(n, r) = \phi_n(m, r)$. -/
theorem fjExp_swap_eq_self_iff [CommRing R] (F : SiegelQExp R) :
    fjExpSwap R F = F ↔
      ∀ (n m : ℕ) (r : ℤ), (fjExpCoeff F m).coeff n r = (fjExpCoeff F n).coeff m r := by
  constructor
  · intro h n m r
    by_cases hle : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)
    · have hle' : r ^ 2 ≤ 4 * (m : ℤ) * (n : ℤ) := by linarith
      rw [fjExp_coeff_of_nonneg F hle, fjExp_coeff_of_nonneg F hle']
      have hT := congrArg (fun G : SiegelQExp R ↦ G.coeff (HalfIntSym2Pos.mk n r m hle)) h
      simpa [fjExpSwapMat] using hT.symm
    · have h1 : jacFormDisc m n r < 0 := by rw [jacForm_disc_eq]; linarith
      have h2 : jacFormDisc n m r < 0 := by rw [jacForm_disc_eq]; linarith
      rw [fjExp_coeff_supported F m n r h1, fjExp_coeff_supported F n m r h2]
  · intro h; ext T
    rw [fjExp_coeff_swap, ← fjExp_coeff_matrix F (fjExpSwapMat T), ← fjExp_coeff_matrix F T]
    exact h T.m T.n T.r

/-- Even-weight $\mathrm{GL}_2(\mathbb{Z})$-invariant expansions are swap-symmetric. -/
theorem fjExp_swap_eq_self_of_gl2_even [CommRing R] {k : ℕ} (hk : Even k) {F : SiegelQExp R}
    (hGL2 : FjExpIsGL2WeightInvariant k F) : fjExpSwap R F = F := by
  ext T
  rw [fjExp_coeff_swap, fjExp_swapMat_eq_matAct]
  have h := hGL2 0 1 1 0 (Or.inr (by norm_num)) T
  simpa [hk.neg_one_pow] using h

private lemma fjExp_matAct_neg_id (T : HalfIntSym2Pos) : matAct (-1) 0 0 (-1) T = T := by
  ext
  · apply Int.natCast_inj.mp; rw [matAct_n_cast]; ring
  · rw [matAct_r]; ring
  · apply Int.natCast_inj.mp; rw [matAct_m_cast]; ring

/-- **$\mathrm{SL}_2(\mathbb{Z})$ Generator Invariance Principle**: if $F$ is invariant under
the shear $T_{\mathrm{mat}} = \bigl(\begin{smallmatrix} 1 & 0 \\ 1 & 1 \end{smallmatrix}\bigr)$,
its inverse $T_{\mathrm{mat}}^{-1}$, and the inversion $S_{\mathrm{mat}} =
\bigl(\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr)$, then $F$ is fully
$\mathrm{SL}_2(\mathbb{Z})$-invariant (`F.IsSL2Invariant`). -/
theorem fjExp_isSL2Invariant_of_generators {F : SiegelQExp R}
    (hTpos : ∀ T : HalfIntSym2Pos, F.coeff (matAct 1 0 1 1 T) = F.coeff T)
    (hTneg : ∀ T : HalfIntSym2Pos, F.coeff (matAct 1 0 (-1) 1 T) = F.coeff T)
    (hS : ∀ T : HalfIntSym2Pos, F.coeff (matAct 0 (-1) 1 0 T) = F.coeff T) :
    F.IsSL2Invariant := by
  have hTk : ∀ (k : ℤ) (T : HalfIntSym2Pos), F.coeff (matAct 1 0 k 1 T) = F.coeff T := by
    intro k
    induction k using Int.induction_on with
    | zero => intro T; exact congrArg F.coeff (matAct_id T)
    | succ n ih =>
      intro T
      have hcomp : matAct 1 0 ((n : ℤ) + 1) 1 T = matAct 1 0 1 1 (matAct 1 0 (n : ℤ) 1 T) := by
        rw [matAct_comp]; congr 1; ring
      rw [hcomp, hTpos, ih]
    | pred n ih =>
      intro T
      have hcomp : matAct 1 0 (-(n : ℤ) - 1) 1 T =
          matAct 1 0 (-1) 1 (matAct 1 0 (-(n : ℤ)) 1 T) := by
        rw [matAct_comp]; congr 1 <;> ring
      rw [hcomp, hTneg, ih]
  have hUk : ∀ (k : ℤ) (T : HalfIntSym2Pos), F.coeff (matAct 1 k 0 1 T) = F.coeff T := by
    intro k T
    have hcomp : matAct 1 k 0 1 T =
        matAct 0 (-1) 1 0 (matAct 1 0 (-k) 1 (matAct 0 (-1) 1 0 (matAct (-1) 0 0 (-1) T))) := by
      rw [matAct_comp, matAct_comp, matAct_comp]
      congr 1 <;> ring
    rw [hcomp, hS, hTk, hS, fjExp_matAct_neg_id]
  have hmain : ∀ (N : ℕ) (a b c d : ℤ), c.natAbs = N → a * d - b * c = 1 →
      ∀ T : HalfIntSym2Pos, F.coeff (matAct a b c d T) = F.coeff T := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro a b c d hN hdet T
      by_cases hc0 : c = 0
      · subst hc0
        have had : a * d = 1 := by linarith
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hUk b T
        · have hcomp : matAct (-1) b 0 (-1) T = matAct (-1) 0 0 (-1) (matAct 1 (-b) 0 1 T) := by
            rw [matAct_comp]; congr 1 <;> ring
          rw [hcomp, fjExp_matAct_neg_id, hUk]
      · set q : ℤ := d / c
        set r : ℤ := d % c
        have hrem : c * q + r = d := Int.mul_ediv_add_emod d c
        have hr_lt : r.natAbs < c.natAbs := by
          have := Int.emod_lt d hc0
          have hnn := Int.emod_nonneg d hc0
          omega
        have hcomp : matAct a b c d T =
            matAct 1 q 0 1 (matAct 0 (-1) 1 0 (matAct (a * q - b) a (-r) c T)) := by
          rw [matAct_comp, matAct_comp]
          congr 1 <;> [ring; ring; ring; (rw [← hrem]; ring)]
        have hdet' : (a * q - b) * c - a * (-r) = 1 := by
          have : (a * q - b) * c - a * (-r) = a * (c * q + r) - b * c := by ring
          rw [this, hrem, hdet]
        rw [hcomp, hUk, hS]
        have hr_eq : (-r).natAbs = r.natAbs := Int.natAbs_neg r
        exact ih r.natAbs (hN ▸ hr_lt) (a * q - b) a (-r) c hr_eq hdet' T
  intro a b c d hdet T
  exact hmain c.natAbs a b c d rfl hdet T

/-- Explicit Maass--Saito--Kurokawa lift of $\phi \in \mathrm{JacFormExp}\ 1\ R$ of weight
$k \ge 1$ with prescribed $(0, 0, 0)$-constant term $c_0 \in R$. -/
@[expose]
def fjExpMaassLiftWithConst [CommRing R] (k : ℕ) (c₀ : R) (φ : JacFormExp 1 R) :
    SiegelQExp R :=
  ⟨fun T ↦
    if T.m = 0 then
      if T.n = 0 then c₀
      else (∑ a ∈ T.n.divisors, (a : R) ^ (k - 1)) * φ.coeff 0 0
    else (jacFormVOp k 1 T.m φ).coeff T.n T.r⟩

/-- Integral Maass lift $\mathcal{M}_k(\phi) \in R\llbracket \Lambda_2^+ \rrbracket$ with zero
constant term (canonical for Jacobi cusp forms over any commutative ring $R$). -/
@[expose]
def fjExpMaassLift [CommRing R] (k : ℕ) (φ : JacFormExp 1 R) : SiegelQExp R :=
  fjExpMaassLiftWithConst k 0 φ

/-- Rational Eichler--Zagier Maass lift $\mathcal{M}_k^{\mathrm{Eis}}(\phi) \in \mathbb{Q}
\llbracket \Lambda_2^+ \rrbracket$ with canonical constant term $-\frac{B_k}{2k} c_\phi(0, 0)$. -/
@[expose]
def fjExpMaassLiftEis (k : ℕ) (φ : JacFormExp 1 ℚ) : SiegelQExp ℚ :=
  fjExpMaassLiftWithConst k (-(bernoulli k / (2 * (k : ℚ))) * φ.coeff 0 0) φ

/-- Coefficient evaluation of `fjExpMaassLiftWithConst` at $T$ with $T.m > 0$. -/
theorem fjExp_coeff_maassLiftWithConst_of_m_pos [CommRing R] (k : ℕ) (c₀ : R)
    (φ : JacFormExp 1 R) {T : HalfIntSym2Pos} (hm : 0 < T.m) :
    (fjExpMaassLiftWithConst k c₀ φ).coeff T = (jacFormVOp k 1 T.m φ).coeff T.n T.r := by
  simp [fjExpMaassLiftWithConst, hm.ne']

/-- Coefficient evaluation of `fjExpMaassLift` at $T$ with $T.m > 0$. -/
theorem fjExp_coeff_maassLift_of_m_pos [CommRing R] (k : ℕ) (φ : JacFormExp 1 R)
    {T : HalfIntSym2Pos} (hm : 0 < T.m) :
    (fjExpMaassLift k φ).coeff T = (jacFormVOp k 1 T.m φ).coeff T.n T.r :=
  fjExp_coeff_maassLiftWithConst_of_m_pos k 0 φ hm

/-- Coefficient evaluation of `fjExpMaassLiftEis` at $T$ with $T.m > 0$. -/
theorem fjExp_coeff_maassLiftEis_of_m_pos (k : ℕ) (φ : JacFormExp 1 ℚ)
    {T : HalfIntSym2Pos} (hm : 0 < T.m) :
    (fjExpMaassLiftEis k φ).coeff T = (jacFormVOp k 1 T.m φ).coeff T.n T.r :=
  fjExp_coeff_maassLiftWithConst_of_m_pos k _ φ hm

/-- Primitive matrix collapse for the Maass lift: whenever $T.m > 0$ and
$\gcd(T.n, |T.r|, T.m) = 1$, the Maass relation reduces to the single coefficient
$c_\phi(T.n \cdot T.m, T.r)$. -/
theorem fjExp_coeff_maassLiftWithConst_of_primitive [CommRing R] (k : ℕ) (c₀ : R)
    (φ : JacFormExp 1 R) {T : HalfIntSym2Pos} (hm : 0 < T.m)
    (hprim : Nat.gcd T.n (Nat.gcd T.r.natAbs T.m) = 1) :
    (fjExpMaassLiftWithConst k c₀ φ).coeff T = φ.coeff (T.n * T.m) T.r := by
  rw [fjExp_coeff_maassLiftWithConst_of_m_pos k c₀ φ hm]
  exact jacForm_vOp_coeff_of_gcd_one hm φ hprim

/-- For every $m > 0$, the $m$-th Fourier--Jacobi slice of `fjExpMaassLiftWithConst k c₀ φ`
equals $V_m \phi$ (when $\phi$ is supported). -/
theorem fjExp_coeff_maassLiftWithConst_pos [CommRing R] {k m : ℕ} (hm : 0 < m) (c₀ : R)
    {φ : JacFormExp 1 R} (hsup : JacFormSupported 1 φ) :
    fjExpCoeff (fjExpMaassLiftWithConst k c₀ φ) m =
      ⟨fun n r ↦ (jacFormVOp k 1 m φ).coeff n r⟩ := by
  ext n r
  by_cases h : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ)
  · rw [fjExp_coeff_of_nonneg _ h]
    exact fjExp_coeff_maassLiftWithConst_of_m_pos k c₀ φ (T := HalfIntSym2Pos.mk n r m h) hm
  · have hneg : jacFormDisc m n r < 0 := by rw [jacForm_disc_eq]; linarith
    have hneg1 : jacFormDisc (1 * m) n r < 0 := by simpa using hneg
    rw [fjExp_coeff_supported _ m n r hneg]
    exact (jacForm_vOp_supported hsup n r hneg1).symm

/-- At $m = 1$, the first Fourier--Jacobi slice recovers $\phi$ identically. -/
theorem fjExp_coeff_maassLiftWithConst_one [CommRing R] (k : ℕ) (c₀ : R)
    {φ : JacFormExp 1 R} (hsup : JacFormSupported 1 φ) :
    fjExpCoeff (fjExpMaassLiftWithConst k c₀ φ) 1 = φ := by
  rw [fjExp_coeff_maassLiftWithConst_pos one_pos c₀ hsup]
  ext n r; exact jacForm_vOp_one_coeff k 1 φ n r

/-- **Maass Lift Injectivity Theorem**: on supported index-$1$ Jacobi forms, the Maass lift
$\phi \mapsto \mathcal{M}_k(\phi)$ is injective (with explicit left inverse $\phi_1$). -/
theorem fjExp_maassLift_injective [CommRing R] (k : ℕ) {φ₁ φ₂ : JacFormExp 1 R}
    (h1 : JacFormSupported 1 φ₁) (h2 : JacFormSupported 1 φ₂)
    (heq : fjExpMaassLift k φ₁ = fjExpMaassLift k φ₂) : φ₁ = φ₂ := by
  have h := congrArg (fun F ↦ fjExpCoeff F 1) heq
  simp only [fjExpMaassLift] at h
  rw [fjExp_coeff_maassLiftWithConst_one k 0 h1, fjExp_coeff_maassLiftWithConst_one k 0 h2] at h
  exact h

/-- **Exact Swap Symmetry of the Maass Lift**: `fjExpMaassLiftWithConst k c₀ φ` is identically
fixed by `fjExpSwap R` for every $\phi \in \mathrm{JacFormExp}\ 1\ R$. -/
theorem fjExp_maassLift_swap [CommRing R] (k : ℕ) (c₀ : R) (φ : JacFormExp 1 R) :
    fjExpSwap R (fjExpMaassLiftWithConst k c₀ φ) = fjExpMaassLiftWithConst k c₀ φ := by
  ext T
  rw [fjExp_coeff_swap]
  simp only [fjExpMaassLiftWithConst, fjExp_swapMat_n, fjExp_swapMat_r, fjExp_swapMat_m]
  by_cases hm : T.m = 0
  · by_cases hn : T.n = 0
    · simp [hm, hn]
    · have hnp : 0 < T.n := Nat.pos_of_ne_zero hn
      have hr0 : T.r = 0 := HalfIntSym2Pos.r_eq_zero_of_m_eq_zero hm
      simp only [hm, hn, hr0, ↓reduceIte]
      exact jacForm_vOp_coeff_zero_zero hnp φ
  · by_cases hn : T.n = 0
    · have hmp : 0 < T.m := Nat.pos_of_ne_zero hm
      have hr0 : T.r = 0 := HalfIntSym2Pos.r_eq_zero_of_n_eq_zero hn
      simp only [hm, hn, hr0, ↓reduceIte]
      exact (jacForm_vOp_coeff_zero_zero hmp φ).symm
    · have hmp : 0 < T.m := Nat.pos_of_ne_zero hm
      have hnp : 0 < T.n := Nat.pos_of_ne_zero hn
      simp only [hm, hn, ↓reduceIte]
      rw [jacForm_coeff_vOp_of_pos hnp, jacForm_coeff_vOp_of_pos hmp, Nat.mul_comm T.m T.n]
      have hgcd : Nat.gcd T.m (Nat.gcd T.r.natAbs T.n) = Nat.gcd T.n (Nat.gcd T.r.natAbs T.m) := by
        rw [Nat.gcd_comm T.r.natAbs T.n, ← Nat.gcd_assoc, Nat.gcd_comm T.m T.n, Nat.gcd_assoc,
          Nat.gcd_comm T.m T.r.natAbs]
      rw [hgcd]

/-- **Full $\mathrm{SL}_2(\mathbb{Z})$-Invariance of the Maass Lift**: for every
theta-invariant even-weight index-$1$ Jacobi form $\phi$, `fjExpMaassLiftWithConst k c₀ φ` is
fully $\mathrm{SL}_2(\mathbb{Z})$-invariant! -/
theorem fjExp_maassLift_isSL2Invariant [CommRing R] {k : ℕ} (hk : Even k) (c₀ : R)
    {φ : JacFormExp 1 R} (hinv : JacFormIsThetaInvariant 1 φ)
    (hpar : JacFormHasWeightParity k 1 φ) :
    (fjExpMaassLiftWithConst k c₀ φ).IsSL2Invariant := by
  have hshear : ∀ (lam : ℤ) (T : HalfIntSym2Pos),
      (fjExpMaassLiftWithConst k c₀ φ).coeff (matAct 1 0 lam 1 T) =
        (fjExpMaassLiftWithConst k c₀ φ).coeff T := by
    intro lam T
    by_cases hm : T.m = 0
    · have hT := HalfIntSym2Pos.eq_klingenDiag_of_m_eq_zero hm
      have hfix : matAct 1 0 lam 1 T = T := by
        rw [hT]; ext
        · apply Int.natCast_inj.mp; rw [matAct_n_cast]; simp
        · rw [matAct_r]; simp
        · apply Int.natCast_inj.mp; rw [matAct_m_cast]; simp
      rw [hfix]
    · have hmp : 0 < T.m := Nat.pos_of_ne_zero hm
      have hnn : 0 ≤ jacFormDisc (1 * T.m) T.n T.r := by
        rw [jacForm_disc_eq]; push_cast; linarith [T.r_sq_le]
      have hT' : matAct 1 0 lam 1 T =
          HalfIntSym2Pos.mk (jacFormShearN (1 * T.m) lam T.n T.r)
            (T.r + 2 * lam * ((1 * T.m : ℕ) : ℤ)) T.m (by
              have hd := jacForm_disc_shear (m := 1 * T.m) lam hnn
              rw [jacForm_disc_eq] at hd; push_cast at hd ⊢; linarith) := by
        ext
        · apply Int.natCast_inj.mp
          rw [matAct_n_cast, HalfIntSym2Pos.mk_n, jacForm_shearN_cast lam hnn]; push_cast; ring
        · rw [matAct_r, HalfIntSym2Pos.mk_r]; push_cast; ring
        · apply Int.natCast_inj.mp; rw [matAct_m_cast]; simp
      have hv_inv := jacForm_vOp_isThetaInvariant (k := k) one_pos hmp hinv
      have hsh := (jacForm_isThetaInvariant_iff_shear (by omega : 0 < 1 * T.m) _).mp hv_inv
        T.n T.r lam hnn
      rw [hT']
      simp only [fjExpMaassLiftWithConst, HalfIntSym2Pos.mk_m, HalfIntSym2Pos.mk_n,
        HalfIntSym2Pos.mk_r, hm, ↓reduceIte]
      exact hsh
  refine fjExp_isSL2Invariant_of_generators (hshear 1) (hshear (-1)) ?_
  intro T
  have hSmat : matAct 0 (-1) 1 0 T =
      HalfIntSym2Pos.mk T.m (-T.r) T.n (by linarith [T.r_sq_le]) := by
    ext
    · apply Int.natCast_inj.mp; rw [matAct_n_cast, HalfIntSym2Pos.mk_n]; ring
    · rw [matAct_r, HalfIntSym2Pos.mk_r]; ring
    · apply Int.natCast_inj.mp; rw [matAct_m_cast, HalfIntSym2Pos.mk_m]; ring
  rw [hSmat]
  have hswap := congrArg (fun G : SiegelQExp R ↦ G.coeff T) (fjExp_maassLift_swap k c₀ φ)
  rw [fjExp_coeff_swap] at hswap
  rw [← hswap]
  simp only [fjExpMaassLiftWithConst, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r,
    HalfIntSym2Pos.mk_m, fjExp_swapMat_n, fjExp_swapMat_r, fjExp_swapMat_m]
  by_cases hn : T.n = 0
  · simp only [hn, ↓reduceIte]; rfl
  · simp only [hn, ↓reduceIte]
    have hvpar := jacForm_vOp_hasWeightParity (l := T.n) hpar T.m T.r
    rw [hk.neg_one_pow] at hvpar
    exact hvpar.trans (one_mul _)

/-- The Maass lift of a Jacobi cusp form is a genus-$2$ Siegel cusp form. -/
theorem fjExp_maassLift_isCuspidal [CommRing R] (k : ℕ) {φ : JacFormExp 1 R}
    (hcusp : JacFormIsCusp 1 φ) : (fjExpMaassLift k φ).IsCuspidal := by
  rw [fjExp_isCuspidal_iff_fj]
  have h00 : φ.coeff 0 0 = 0 := hcusp.2 0 0 (jacForm_disc_zero_zero 1)
  have hphi0 : fjExpCoeff (fjExpMaassLift k φ) 0 = 0 := by
    ext n r
    by_cases hr : r = 0
    · subst hr
      rw [fjExp_coeff_of_nonneg _ (by simp), jacForm_coeff_zero]
      simp [fjExpMaassLift, fjExpMaassLiftWithConst, h00]
    · have hneg : jacFormDisc 0 n r < 0 := by
        rw [jacForm_disc_eq]; simp only [Nat.cast_zero, mul_zero, zero_mul, zero_sub]
        have : 0 < r ^ 2 := sq_pos_of_ne_zero hr; linarith
      rw [fjExp_coeff_supported _ 0 n r hneg, jacForm_coeff_zero]
  refine ⟨hphi0, fun m ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm; rw [hphi0]
    exact ⟨jacForm_supported_zero, fun _ _ _ ↦ rfl⟩
  · have hmp : 0 < m := Nat.pos_of_ne_zero hm
    have hslice := fjExp_coeff_maassLiftWithConst_pos hmp (0 : R) hcusp.1 (k := k)
    have hvc := jacForm_vOp_isCusp (k := k) (l := m) hcusp
    refine ⟨fjExp_coeff_supported _ m, fun n r hd ↦ ?_⟩
    rw [fjExpMaassLift, hslice]
    exact hvc.2 n r (by simpa using hd)

/-- **Maass Spezialschar Relation**: for every $T = (n, r, m) \in \Lambda_2^+$ with $m > 0$,
$$a((n, r, m); \mathcal{M}_k(\phi)) = \sum_{a \mid \gcd(n, r, m)} a^{k - 1}
a((n m / a^2, r / a, 1); \mathcal{M}_k(\phi)).$$ -/
theorem fjExp_maassLift_maassRelation [CommRing R] (k : ℕ) (c₀ : R) (φ : JacFormExp 1 R)
    {T : HalfIntSym2Pos} (hm : 0 < T.m) :
    (fjExpMaassLiftWithConst k c₀ φ).coeff T =
      ∑ a ∈ (Nat.gcd T.n (Nat.gcd T.r.natAbs T.m)).divisors,
        (a : R) ^ (k - 1) *
          (fjExpCoeff (fjExpMaassLiftWithConst k c₀ φ) 1).coeff
            (T.n * T.m / a ^ 2) (T.r / (a : ℤ)) := by
  rw [fjExp_coeff_maassLiftWithConst_of_m_pos k c₀ φ hm, jacForm_coeff_vOp_of_pos hm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Nat.mem_divisors, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff] at ha
  have hap : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at ha; omega
  have har : (a : ℤ) ∣ T.r := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr ha.1.2.1)
  have hsc := jacForm_disc_vOp_scale (m := 1) ha.1.1 har ha.1.2.2
  have hnn : 0 ≤ jacFormDisc (1 * T.m) T.n T.r := by
    rw [jacForm_disc_eq]; push_cast; linarith [T.r_sq_le]
  have ha2 : (0 : ℤ) < (a : ℤ) ^ 2 := sq_pos_of_pos (Int.natCast_pos.mpr hap)
  have hnn' : 0 ≤ jacFormDisc 1 (T.n * T.m / a ^ 2) (T.r / (a : ℤ)) := by nlinarith
  have hle' : (T.r / (a : ℤ)) ^ 2 ≤ 4 * ((T.n * T.m / a ^ 2 : ℕ) : ℤ) * (1 : ℤ) := by
    rw [jacForm_disc_eq] at hnn'; push_cast at hnn' ⊢; linarith
  rw [fjExp_coeff_of_nonneg _ hle']
  rw [fjExp_coeff_maassLiftWithConst_of_m_pos k c₀ φ (T := HalfIntSym2Pos.mk _ _ 1 hle') one_pos]
  rw [HalfIntSym2Pos.mk_m, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, jacForm_vOp_one_coeff]

/-- Mod-$I$ primitivity propagates directly from a supported index-$1$ Jacobi form $\phi$ to its
Maass lift $\mathcal{M}_k(\phi)$ via the $m = 1$ slice. -/
theorem fjExp_maassLift_modPrimitive [CommRing R] (I : Ideal R) (k : ℕ) (c₀ : R)
    {φ : JacFormExp 1 R} (hsup : JacFormSupported 1 φ) (hprim : JacFormIsModPrimitive I φ) :
    FjExpIsModPrimitive I (fjExpMaassLiftWithConst k c₀ φ) := by
  rw [fjExp_modPrimitive_iff_exists_fj]
  exact ⟨1, by rwa [fjExp_coeff_maassLiftWithConst_one k c₀ hsup]⟩

end SwapSymmetryAndMaassLift

/-! ### 5. Zero-Hypothesis Ground Realizations and Sharpness Suite -/

section GroundRealizationsAndSharpness

/-- **Ground Realization 1 (Igusa Cusp Form $\chi_{10} = \mathcal{M}_{10}(\phi_{10, 1})$)**:
the Maass lift of $\phi_{10, 1}$ is cuspidal, $\mathrm{SL}_2(\mathbb{Z})$-invariant,
swap-symmetric, has vanishing $\phi_0$, recovers $\phi_1 = \phi_{10, 1}$, and takes exact
leading Fourier values $a(1, 1, 1) = 1$, $a(1, 0, 1) = -2$, $a(1, -1, 1) = 1$. -/
theorem fjExp_ground_igusa_chi10 :
    let chi10 : SiegelQExp ℚ := fjExpMaassLift 10 jacFormCusp10
    chi10.IsCuspidal ∧
      chi10.IsSL2Invariant ∧
      fjExpSwap ℚ chi10 = chi10 ∧
      fjExpCoeff chi10 0 = 0 ∧
      fjExpCoeff chi10 1 = jacFormCusp10 ∧
      chi10.coeff (HalfIntSym2Pos.mk 1 1 1 (by norm_num)) = 1 ∧
      chi10.coeff (HalfIntSym2Pos.mk 1 0 1 (by norm_num)) = -2 ∧
      chi10.coeff (HalfIntSym2Pos.mk 1 (-1) 1 (by norm_num)) = 1 := by
  intro chi10
  obtain ⟨hsup, hinv, hpar, hcusp⟩ := jacForm_cusp10_properties
  have hc := fjExp_maassLift_isCuspidal 10 hcusp
  have hsl := fjExp_maassLift_isSL2Invariant ⟨5, rfl⟩ (0 : ℚ) hinv hpar
  have hsw := fjExp_maassLift_swap 10 (0 : ℚ) jacFormCusp10
  have h0 := (fjExp_isCuspidal_iff_fj chi10).mp hc |>.1
  have h1 : fjExpCoeff chi10 1 = jacFormCusp10 :=
    fjExp_coeff_maassLiftWithConst_one 10 (0 : ℚ) hsup
  refine ⟨hc, hsl, hsw, h0, h1, ?_, ?_, ?_⟩
  · rw [← fjExp_coeff_matrix chi10, HalfIntSym2Pos.mk_m, HalfIntSym2Pos.mk_n,
      HalfIntSym2Pos.mk_r, h1]
    exact jacForm_ground_k10_index1.2.2.2.2.2.1
  · rw [← fjExp_coeff_matrix chi10, HalfIntSym2Pos.mk_m, HalfIntSym2Pos.mk_n,
      HalfIntSym2Pos.mk_r, h1]
    exact jacForm_ground_k10_index1.2.2.2.2.2.2.2.1
  · rw [← fjExp_coeff_matrix chi10, HalfIntSym2Pos.mk_m, HalfIntSym2Pos.mk_n,
      HalfIntSym2Pos.mk_r, h1]
    exact jacForm_ground_k10_index1.2.2.2.2.2.2.1

/-- **Ground Realization 2 (Siegel Eisenstein Series $E_4^{(2)} = 240 \cdot
\mathcal{M}_4^{\mathrm{Eis}}(E_{4, 1})$)**: $\mathrm{SL}_2(\mathbb{Z})$-invariant,
swap-symmetric, with exact textbook Fourier coefficients $a(0) = 1$, $a(1, 0, 0) = 240$,
$a(1, 1, 1) = 13440$, $a(1, 0, 1) = 30240$, and $a(1, 1, 2) = 138240$. -/
theorem fjExp_ground_eisenstein_e4 :
    let E4 : SiegelQExp ℚ := (240 : ℚ) • fjExpMaassLiftEis 4 (jacFormEis 4)
    E4.IsSL2Invariant ∧
      fjExpSwap ℚ E4 = E4 ∧
      E4.coeff 0 = 1 ∧
      E4.coeff (HalfIntSym2Pos.klingenDiag 1) = 240 ∧
      E4.coeff (HalfIntSym2Pos.mk 1 1 1 (by norm_num)) = 13440 ∧
      E4.coeff (HalfIntSym2Pos.mk 1 0 1 (by norm_num)) = 30240 ∧
      E4.coeff (HalfIntSym2Pos.mk 1 1 2 (by norm_num)) = 138240 := by
  intro E4
  have hbase_sl : (fjExpMaassLiftEis 4 (jacFormEis 4)).IsSL2Invariant :=
    fjExp_maassLift_isSL2Invariant (k := 4) ⟨2, rfl⟩
      (-(bernoulli 4 / (2 * (4 : ℚ))) * (jacFormEis 4).coeff 0 0)
      (jacForm_eis_isThetaInvariant 4) (jacForm_eis_hasWeightParity ⟨2, rfl⟩)
  have hbase_sw :
      fjExpSwap ℚ (fjExpMaassLiftEis 4 (jacFormEis 4)) = fjExpMaassLiftEis 4 (jacFormEis 4) :=
    fjExp_maassLift_swap 4 (-(bernoulli 4 / (2 * (4 : ℚ))) * (jacFormEis 4).coeff 0 0)
      (jacFormEis 4)
  have hb4 : bernoulli 4 = -1 / 30 := by
    have hsum := sum_bernoulli 5
    have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by decide)
    rw [ite_eq_right (by decide : 5 ≠ 1), Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, bernoulli_zero, bernoulli_one, bernoulli_two, hb3] at hsum
    have hc0 : (5 : ℕ).choose 0 = 1 := by decide
    have hc1 : (5 : ℕ).choose 1 = 5 := by decide
    have hc2 : (5 : ℕ).choose 2 = 10 := by decide
    have hc3 : (5 : ℕ).choose 3 = 10 := by decide
    have hc4 : (5 : ℕ).choose 4 = 5 := by decide
    rw [hc0, hc1, hc2, hc3, hc4] at hsum
    linarith
  refine ⟨fun a b c d hdet T ↦ by
      simp only [E4, SiegelQExp.coeff_smul, hbase_sl a b c d hdet T], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext T; simp only [E4, fjExp_coeff_swap, SiegelQExp.coeff_smul]
    have := congrArg (fun G : SiegelQExp ℚ ↦ G.coeff T) hbase_sw
    rw [fjExp_coeff_swap] at this; rw [this]
  · simp only [E4, SiegelQExp.coeff_smul, fjExpMaassLiftEis, fjExpMaassLiftWithConst,
      HalfIntSym2Pos.zero_m, HalfIntSym2Pos.zero_n, ↓reduceIte, hb4, jacForm_eis_coeff_zero_zero]
    norm_num
  · simp only [E4, SiegelQExp.coeff_smul, fjExpMaassLiftEis, fjExpMaassLiftWithConst,
      HalfIntSym2Pos.klingenDiag_m, HalfIntSym2Pos.klingenDiag_n, ↓reduceIte,
      Nat.divisors_one, Finset.sum_singleton, jacForm_eis_coeff_zero_zero]
    norm_num
  · rw [SiegelQExp.coeff_smul, fjExp_coeff_maassLiftEis_of_m_pos 4 _ (by simp)]
    simp only [HalfIntSym2Pos.mk_m, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r,
      jacForm_vOp_one_coeff, jacForm_ground_eis_k4_index1.2.1]
    norm_num
  · rw [SiegelQExp.coeff_smul, fjExp_coeff_maassLiftEis_of_m_pos 4 _ (by simp)]
    simp only [HalfIntSym2Pos.mk_m, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r,
      jacForm_vOp_one_coeff, jacForm_ground_eis_k4_index1.2.2.1]
    norm_num
  · rw [SiegelQExp.coeff_smul, fjExp_coeff_maassLiftEis_of_m_pos 4 _ (by simp)]
    simp only [HalfIntSym2Pos.mk_m, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r,
      jacForm_ground_eis_k4_index1.2.2.2.2.2.2.2.2.1]
    norm_num

/-- **Sharpness 1 ($\phi_0 = 0$ Does Not Imply Cuspidality Without $\mathrm{SL}_2$-Invariance)**:
a formal expansion supported solely on the rank-$1$ matrix $T = (1, 2, 1)$ satisfies $\phi_0 = 0$
yet fails `IsCuspidal` and fails `JacFormIsCusp 1` on $\phi_1$. -/
theorem fjExp_sharpness_phi0_zero_not_cuspidal_without_sl2 :
    ∃ F : SiegelQExp ℚ, fjExpCoeff F 0 = 0 ∧ ¬ F.IsCuspidal ∧
      ¬ JacFormIsCusp 1 (fjExpCoeff F 1) := by
  let T₀ : HalfIntSym2Pos := HalfIntSym2Pos.mk 1 2 1 (by norm_num)
  let F : SiegelQExp ℚ := ⟨fun T ↦ if T = T₀ then 1 else 0⟩
  have hphi0 : fjExpCoeff F 0 = 0 := by
    ext n r
    by_cases h : r ^ 2 ≤ 4 * (n : ℤ) * (0 : ℤ)
    · rw [fjExp_coeff_of_nonneg F h, jacForm_coeff_zero]
      have hne : HalfIntSym2Pos.mk n r 0 h ≠ T₀ := fun heq ↦ by
        have hm := congrArg HalfIntSym2Pos.m heq; simp [T₀] at hm
      simp [F, hne]
    · have hneg : jacFormDisc 0 n r < 0 := by rw [jacForm_disc_eq]; push_cast at h ⊢; linarith
      rw [fjExp_coeff_supported F 0 n r hneg, jacForm_coeff_zero]
  have hnotc : ¬ F.IsCuspidal := by
    intro hc
    have hnotpd : ¬ T₀.IsPosDef := by
      rw [HalfIntSym2Pos.isPosDef_iff_disc4_pos]
      intro hpos
      have hc0 := HalfIntSym2Pos.disc4_cast T₀
      have hpos' : (0 : ℤ) < (T₀.disc4 : ℤ) := Int.natCast_pos.mpr hpos
      rw [hc0] at hpos'
      simp only [T₀, HalfIntSym2Pos.mk_n, HalfIntSym2Pos.mk_r, HalfIntSym2Pos.mk_m] at hpos'
      norm_num at hpos'
    have h0 := hc T₀ hnotpd
    simp [F] at h0
  refine ⟨F, hphi0, hnotc, fun h1 ↦
    hnotc ((fjExp_isCuspidal_iff_fj F).mpr ⟨hphi0, fun m ↦ ?_⟩)⟩
  by_cases hm : m = 1
  · subst hm; exact h1
  · refine ⟨fjExp_coeff_supported F m, fun n r hd ↦ ?_⟩
    have hle : r ^ 2 ≤ 4 * (n : ℤ) * (m : ℤ) := by rw [jacForm_disc_eq] at hd; linarith
    rw [fjExp_coeff_of_nonneg F hle]
    have hne : HalfIntSym2Pos.mk n r m hle ≠ T₀ :=
      fun heq ↦ hm (congrArg HalfIntSym2Pos.m heq)
    simp [F, hne]

/-- **Sharpness 2 (Non-Cuspidal $E_{4, 1}$ Lifts to Non-Cuspidal Siegel Form)**:
the Maass lift of $E_{4, 1}$ fails cuspidality because $a(1, 0, 0) = 1 \ne 0$. -/
theorem fjExp_sharpness_eisenstein_maassLift_not_cuspidal :
    ¬ (fjExpMaassLiftEis 4 (jacFormEis 4)).IsCuspidal := by
  intro hc
  have h0 := hc (HalfIntSym2Pos.klingenDiag 1) (HalfIntSym2Pos.not_isPosDef_klingenDiag 1)
  simp only [fjExpMaassLiftEis, fjExpMaassLiftWithConst, HalfIntSym2Pos.klingenDiag_m,
    HalfIntSym2Pos.klingenDiag_n, ↓reduceIte, Nat.divisors_one,
    Finset.sum_singleton, Nat.cast_one, one_pow, one_mul, jacForm_eis_coeff_zero_zero] at h0
  exact one_ne_zero h0

/-- **Sharpness 3 (Odd-Weight $\mathrm{GL}_2(\mathbb{Z})$-Invariance Forces Anti-Swap)**:
if `FjExpIsGL2WeightInvariant k F` holds for odd $k$, then `fjExpSwap R F = -F` (breaking swap
invariance whenever $2 F \ne 0$). -/
theorem fjExp_sharpness_odd_weight_anti_swap {R : Type*} [CommRing R] {k : ℕ} (hk : Odd k)
    {F : SiegelQExp R} (hGL2 : FjExpIsGL2WeightInvariant k F) :
    fjExpSwap R F = -F := by
  ext T
  rw [fjExp_coeff_swap, SiegelQExp.coeff_neg, fjExp_swapMat_eq_matAct]
  have h := hGL2 0 1 1 0 (Or.inr (by norm_num)) T
  simpa [hk.neg_one_pow] using h

/-- **Sharpness 4 (Scaling by $\ell = 11$ Destroys Mod-$11$ Primitivity at Every Slice)**:
for every $F \in \mathrm{SiegelQExp}\ \mathbb{Z}$, $(11 : \mathbb{Z}) \cdot F$ fails mod-$11$
primitivity at every Fourier--Jacobi index $m$. -/
theorem fjExp_sharpness_imprimitive_kills_all_fj (F : SiegelQExp ℤ) :
    ¬ FjExpIsModPrimitive (Ideal.span {(11 : ℤ)}) ((11 : ℤ) • F) ∧
      ∀ m : ℕ, ¬ JacFormIsModPrimitive (Ideal.span {(11 : ℤ)})
        (fjExpCoeff ((11 : ℤ) • F) m) := by
  have hmem : (11 : ℤ) • F ∈ SiegelQExp.qExpIdeal (Ideal.span {(11 : ℤ)}) := by
    rw [SiegelQExp.mem_qExpIdeal_iff]
    intro T
    rw [SiegelQExp.coeff_smul]
    exact Ideal.mem_span_singleton.mpr ⟨F.coeff T, rfl⟩
  refine ⟨fun hp ↦ hp hmem, fun m hm ↦ ?_⟩
  exact ((fjExp_modPrimitive_iff_exists_fj (Ideal.span {(11 : ℤ)})
    ((11 : ℤ) • F)).mpr ⟨m, hm⟩) hmem

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
