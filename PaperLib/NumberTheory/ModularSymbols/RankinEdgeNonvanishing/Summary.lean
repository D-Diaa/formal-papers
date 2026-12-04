module

public import PaperLib.NumberTheory.ModularSymbols.LandauPositiveDirichlet.Summary
public import PaperLib.NumberTheory.ModularSymbols.RankinEdgeNonvanishing.EisensteinEdgeWitness
public import PaperLib.NumberTheory.ModularSymbols.RankinEdgeNonvanishing.RankinSelbergUnfolding

import Mathlib.Analysis.Complex.Convex
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Rankin's Method and Non-Vanishing on the Edge of Convergence

This headline module synthesizes the theory of nonnegative Dirichlet series, Pringsheim--Landau
singularity pullbacks, formal Dirichlet exponentials, cubic Newton power-sum coercivity, and
Rankin--Selberg self-convolutions to establish edge non-vanishing theorems on the boundary line
$\mathrm{Re}(s) = (k + 1) / 2$ for holomorphic modular newforms (Rankin 1939, Selberg 1940,
Hecke 1937, Atkin--Li 1978, and Iwaniec 1997, Chapters 5 and 13):

1. **Multiplicative Auxiliary Rankin--Landau & $\chi^2$-Twisted Quartet Positivity (Part 1)**:
   Exponentiating `auxLandauLogCoeff`, `auxSquaredRankinLogCoeff`, and `auxTwoFourOneTwoLogCoeff`
   via `DirichletExp.dirichletExp` produces global nonnegative Dirichlet sequences
   `auxLandauCoeff`, `auxSquaredRankinCoeff`, and `auxTwoFourOneTwoCoeff` without assuming
   Deligne's Ramanujan--Petersson bound. We prove `auxSquaredRankinCoeff` dominates `1 / 2` at
   every prime (forcing divergence at $s = 1$ and $1 \le \sigma_a$), establish global
   `ModularForm.L` and good-prime log-$L$ identities for Rankin's $\chi^2$-twisted quartet attached
   to $g = f_0 \otimes \chi$ ($\chi_{f_0} = 1$), and prove sharpness of the $\zeta(w)$ factor at
   unitary Satake trace $-1 / 4$.
2. **Unconditional $\sigma_a(R_f) \le 2$ & Zero-Deligne Landau Abscissa Pullback (Part 2)**:
   Hecke's unconditional bound $\sigma_a(R_f) \le 2$, Ramanujan's global identity
   $L(R_f, s) = L(2s, \chi_0) \sum |\lambda_f(n)|^2 n^{-s}$, and the unconditional Landau abscissa
   pullback $\sigma_a(R_f) \le 1$, $\sigma_a(|\lambda_f|^2) \le 1$, and $\sigma_a(\lambda_f) \le 1$
   whenever $(w - 1) L(R_f, w)$ extends holomorphically past $w = 1$.
3. **Exact 9-Factor Rankin--Landau Convolution & Prime-Cube Divergence (Part 3)**:
   We construct the four-factor global Dirichlet convolution `rankinLandauProductCoeff f t`,
   prove the unconditional 9-root Newton--Girard prime-power recurrence, identify
   `auxLandauCoeff f t = rankinLandauProductCoeff f t`, deduce global nonnegativity across good
   and bad primes alike, and combine the $r = 0, 1, 2$ recurrences with universal cubic Newton
   coercivity to establish $\neg \mathrm{LSeriesSummable}$ at $s = 1 / 3$ and $1 / 3 \le \sigma_a$.
4. **Flagship Master Edge Non-Vanishing Theorems on $\mathrm{Re}(s) = (k + 1) / 2$ (Part 4)**:
   - *Master Theorem A (Universal Zero-Deligne Half-Plane Pole-Cancellation)*: if $(w - 1) R_f(w)$
     extends holomorphically to $\{\sigma_1 < \mathrm{Re}(w)\}$ for some $\sigma_1 < 1 / 3$, then
     `ModularForm.L` and `ModularForm.Λ` vanish nowhere on $\mathrm{Re}(s) \ge (k + 1) / 2$ (for
     all ordinates $t \in \mathbb{R}$, including $t = 0$ and self-dual forms, as well as all
     primitive twists $f \otimes \psi$).
   - *Master Theorem B (One-Sided Real-Axis Rankin $O((\sigma - 1)^{-1})$ Criterion)*: under
     `HasDeligneGoodPrimeBound` and the real-ray bound $R_f(\sigma) = O((\sigma - 1)^{-1})$ as
     $\sigma \to 1^+$ (requiring zero complex continuation of $R_f$), uniform bad-prime tail
     control and the $2$-$4$-$1$-$2$ dominance engine prove $L((k + 1) / 2 + i t, f) \ne 0$
     whenever $t \ne 0 \vee \chi_f \ne 1$.
5. **Unconditional Level-One Cuspidal Edge Non-Vanishing, Open Critical Strip Localization, &
   Concrete Realizations (Part 5)**:
   Combining geometric Rankin--Selberg unfolding (`Unfolding.entireLevelOneRankinReg`) with Master
   Theorem A proves **100% unconditionally** that for every level-`1` cuspidal newform
   `g : Newform 1 k` (`0 < k`), `ModularForm.L` and `ModularForm.Λ` vanish nowhere on
   $\mathrm{Re}(s) \ge (k + 1) / 2$ (equivalently $\mathrm{Re}(w) \ge 1$ in unitary normalization),
   all zeros of `ModularForm.Λ` lie strictly inside the open critical strip
   $(k - 1) / 2 < \mathrm{Re}(s) < (k + 1) / 2$, instantiating unconditionally on Ramanujan's
   discriminant $\Delta$ alongside character Eisenstein forms and central-zero sharpness witnesses.

## Main declarations

- `ModularSymbols.RankinEdge.auxLandauCoeff`, `ModularSymbols.RankinEdge.auxSquaredRankinCoeff`,
  `ModularSymbols.RankinEdge.auxTwoFourOneTwoCoeff`, and
  `ModularSymbols.RankinEdge.rankinLandauProductCoeff`: global nonnegative Rankin--Landau sequences.
- `ModularSymbols.RankinEdge.levelOne_L_and_Λ_ne_zero_of_le_re`,
  `ModularSymbols.RankinEdge.levelOne_unitary_edge_ne_zero`,
  `ModularSymbols.RankinEdge.levelOne_Λ_zero_mem_open_critical_strip`, and
  `ModularSymbols.RankinEdge.discriminantNewform_edge_nonvanishing_package`: flagship edge
  non-vanishing, open-critical-strip zero confinement, and Ramanujan $\Delta$ instantiations.

## Source correspondence

- E. Hecke (1937), *Über Modulfunktionen und die Dirichletschen Reihen mit Eulerscher
  Produktentwicklung. I, II*, Math. Ann. **114**, 1--28 and 316--351.
- R. A. Rankin (1939), *Contributions to the theory of Ramanujan's function $\tau(n)$ and similar
  arithmetical functions. II*, Proc. Cambridge Philos. Soc. **35**, 357--372.
- A. Selberg (1940), *Bemerkungen über eine Dirichletsche Reihe, die mit der Theorie der
  Modulformen nahe verbunden ist*, Arch. Math. Naturvid. **43**, 47--50.
- A. O. L. Atkin and W.-C. W. Li (1978), *Twists of newforms and pseudo-eigenvalues of
  $W$-operators*, Invent. Math. **48**, 221--243.
- H. Iwaniec (1997), *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics
  **17**, American Mathematical Society, Chapters 5 and 13.
-/

@[expose] public section

open Asymptotics Complex CongruenceSubgroup Filter Finset HeckeRing.GL2
open Matrix.SpecialLinearGroup ModularSymbols.LandauDirichlet Set TauCeti.EisensteinSeries
open UpperHalfPlane hiding I
open scoped ArithmeticFunction.zeta ComplexOrder LSeries.notation MatrixGroups ModularForm Topology

namespace ModularSymbols.RankinEdge

/-!
### Part 1: Auxiliary Multiplicative Rankin Sequences and the $\chi^2$-Twisted Quartet
-/

section AuxMultiplicativeRankin

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Global multiplicative `1-2-1` Rankin--Landau Dirichlet coefficient sequence attached to a
newform `f : Newform N k` and vertical shift `t : ℝ`, defined as the formal Dirichlet exponential
of `TwistedLog.auxLandauLogCoeff f t`. -/
noncomputable def auxLandauCoeff (f : Newform N k) (t : ℝ) : ℕ → ℂ :=
  DirichletExp.dirichletExp (TwistedLog.auxLandauLogCoeff f t)

/-- Definitional formula for `auxLandauCoeff`. -/
theorem auxLandauCoeff_def (f : Newform N k) (t : ℝ) :
    auxLandauCoeff f t = DirichletExp.dirichletExp (TwistedLog.auxLandauLogCoeff f t) :=
  rfl

/-- Global multiplicative `1-2-2` squared-Rankin Dirichlet coefficient sequence attached to `f`
and `t : ℝ`, defined as the formal Dirichlet exponential of `TwistedLog.auxSquaredRankinLogCoeff`.
-/
noncomputable def auxSquaredRankinCoeff (f : Newform N k) (t : ℝ) : ℕ → ℂ :=
  DirichletExp.dirichletExp (TwistedLog.auxSquaredRankinLogCoeff f t)

/-- Definitional formula for `auxSquaredRankinCoeff`. -/
theorem auxSquaredRankinCoeff_def (f : Newform N k) (t : ℝ) :
    auxSquaredRankinCoeff f t =
      DirichletExp.dirichletExp (TwistedLog.auxSquaredRankinLogCoeff f t) :=
  rfl

/-- Global multiplicative good-prime `2-4-1-2` Satake Dirichlet coefficient sequence attached to
`f` and `t : ℝ`, defined as the formal Dirichlet exponential of
`TwistedLog.auxTwoFourOneTwoLogCoeff f t`. -/
noncomputable def auxTwoFourOneTwoCoeff (f : Newform N k) (t : ℝ) : ℕ → ℂ :=
  DirichletExp.dirichletExp (TwistedLog.auxTwoFourOneTwoLogCoeff f t)

/-- Definitional formula for `auxTwoFourOneTwoCoeff`. -/
theorem auxTwoFourOneTwoCoeff_def (f : Newform N k) (t : ℝ) :
    auxTwoFourOneTwoCoeff f t =
      DirichletExp.dirichletExp (TwistedLog.auxTwoFourOneTwoLogCoeff f t) :=
  rfl

/-- `auxLandauCoeff` vanishes at `0`. -/
@[simp]
theorem auxLandauCoeff_zero (f : Newform N k) (t : ℝ) : auxLandauCoeff f t 0 = 0 :=
  DirichletExp.dirichletExp_apply_zero _

/-- `auxLandauCoeff` takes value `1` at `1`. -/
@[simp]
theorem auxLandauCoeff_one (f : Newform N k) (t : ℝ) : auxLandauCoeff f t 1 = 1 :=
  DirichletExp.dirichletExp_apply_one (TwistedLog.auxLandauLogCoeff_one f t)

/-- Unconditional global nonnegativity `0 ≤ auxLandauCoeff f t` in `ComplexOrder` (zero Deligne).
-/
theorem auxLandauCoeff_nonneg (f : Newform N k) (t : ℝ) : 0 ≤ auxLandauCoeff f t :=
  DirichletExp.dirichletExp_nonneg (TwistedLog.auxLandauLogCoeff_nonneg f t)

/-- Linear lower bound `TwistedLog.auxLandauLogCoeff f t ≤ auxLandauCoeff f t`. -/
theorem le_auxLandauCoeff (f : Newform N k) (t : ℝ) :
    TwistedLog.auxLandauLogCoeff f t ≤ auxLandauCoeff f t :=
  DirichletExp.le_dirichletExp (TwistedLog.auxLandauLogCoeff_nonneg f t)
    (TwistedLog.auxLandauLogCoeff_zero f t) (TwistedLog.auxLandauLogCoeff_one f t)

/-- `auxSquaredRankinCoeff` vanishes at `0`. -/
@[simp]
theorem auxSquaredRankinCoeff_zero (f : Newform N k) (t : ℝ) :
    auxSquaredRankinCoeff f t 0 = 0 :=
  DirichletExp.dirichletExp_apply_zero _

/-- `auxSquaredRankinCoeff` takes value `1` at `1`. -/
@[simp]
theorem auxSquaredRankinCoeff_one (f : Newform N k) (t : ℝ) :
    auxSquaredRankinCoeff f t 1 = 1 :=
  DirichletExp.dirichletExp_apply_one (TwistedLog.auxSquaredRankinLogCoeff_one f t)

/-- Unconditional global nonnegativity `0 ≤ auxSquaredRankinCoeff f t` (zero Deligne). -/
theorem auxSquaredRankinCoeff_nonneg (f : Newform N k) (t : ℝ) :
    0 ≤ auxSquaredRankinCoeff f t :=
  DirichletExp.dirichletExp_nonneg (TwistedLog.auxSquaredRankinLogCoeff_nonneg f t)

/-- Linear lower bound `TwistedLog.auxSquaredRankinLogCoeff f t ≤ auxSquaredRankinCoeff f t`. -/
theorem le_auxSquaredRankinCoeff (f : Newform N k) (t : ℝ) :
    TwistedLog.auxSquaredRankinLogCoeff f t ≤ auxSquaredRankinCoeff f t :=
  DirichletExp.le_dirichletExp (TwistedLog.auxSquaredRankinLogCoeff_nonneg f t)
    (TwistedLog.auxSquaredRankinLogCoeff_zero f t) (TwistedLog.auxSquaredRankinLogCoeff_one f t)

/-- `auxTwoFourOneTwoCoeff` vanishes at `0`. -/
@[simp]
theorem auxTwoFourOneTwoCoeff_zero (f : Newform N k) (t : ℝ) :
    auxTwoFourOneTwoCoeff f t 0 = 0 :=
  DirichletExp.dirichletExp_apply_zero _

/-- `auxTwoFourOneTwoCoeff` takes value `1` at `1`. -/
@[simp]
theorem auxTwoFourOneTwoCoeff_one (f : Newform N k) (t : ℝ) :
    auxTwoFourOneTwoCoeff f t 1 = 1 :=
  DirichletExp.dirichletExp_apply_one (TwistedLog.auxTwoFourOneTwoLogCoeff_one f t)

/-- Unconditional global nonnegativity `0 ≤ auxTwoFourOneTwoCoeff f t` (zero Deligne). -/
theorem auxTwoFourOneTwoCoeff_nonneg (f : Newform N k) (t : ℝ) :
    0 ≤ auxTwoFourOneTwoCoeff f t :=
  DirichletExp.dirichletExp_nonneg (TwistedLog.auxTwoFourOneTwoLogCoeff_nonneg f t)

/-- Linear lower bound `TwistedLog.auxTwoFourOneTwoLogCoeff f t ≤ auxTwoFourOneTwoCoeff f t`. -/
theorem le_auxTwoFourOneTwoCoeff (f : Newform N k) (t : ℝ) :
    TwistedLog.auxTwoFourOneTwoLogCoeff f t ≤ auxTwoFourOneTwoCoeff f t :=
  DirichletExp.le_dirichletExp (TwistedLog.auxTwoFourOneTwoLogCoeff_nonneg f t)
    (TwistedLog.auxTwoFourOneTwoLogCoeff_zero f t) (TwistedLog.auxTwoFourOneTwoLogCoeff_one f t)

/-- Pointwise dominance `auxLandauCoeff f t ≤ auxSquaredRankinCoeff f t` across all of `ℕ`. -/
theorem auxLandauCoeff_le_auxSquaredRankinCoeff (f : Newform N k) (t : ℝ) :
    auxLandauCoeff f t ≤ auxSquaredRankinCoeff f t :=
  DirichletExp.dirichletExp_mono (TwistedLog.auxLandauLogCoeff_nonneg f t)
    (TwistedLog.auxLandauLogCoeff_le_auxSquaredRankinLogCoeff f t)

/-- Exact additive decomposition of `auxSquaredRankinLogCoeff f t` into `auxLandauLogCoeff f t`
plus `Convolution.rankinSelfLogCoeff f`. -/
theorem auxSquaredRankinLogCoeff_eq_add_rankinSelfLogCoeff (f : Newform N k) (t : ℝ) :
    TwistedLog.auxSquaredRankinLogCoeff f t =
      TwistedLog.auxLandauLogCoeff f t + Convolution.rankinSelfLogCoeff f := by
  ext n
  by_cases hn : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    rw [Pi.add_apply, TwistedLog.auxSquaredRankinLogCoeff_prime_pow f t hp hm,
      TwistedLog.auxLandauLogCoeff_prime_pow f t hp hm,
      Convolution.rankinSelfLogCoeff_prime_pow f hp hm]
    push_cast
    ring
  · rw [Pi.add_apply, TwistedLog.auxSquaredRankinLogCoeff_eq_zero_of_not_isPrimePow f t hn,
      TwistedLog.auxLandauLogCoeff_eq_zero_of_not_isPrimePow f t hn,
      Convolution.rankinSelfLogCoeff_eq_zero_of_not_isPrimePow f hn, add_zero]

/-- **Unconditional Strict Prime Lower Bound**: at every prime `p` (good or bad, zero Deligne),
`(1 / 2 : ℝ) ≤ (auxSquaredRankinCoeff f t p).re`. -/
theorem one_half_le_re_auxSquaredRankinCoeff_prime (f : Newform N k) (t : ℝ) {p : ℕ}
    (hp : p.Prime) :
    (1 / 2 : ℝ) ≤ (auxSquaredRankinCoeff f t p).re :=
  (TwistedLog.one_half_le_re_auxSquaredRankinLogCoeff_prime f t hp).trans
    (DirichletExp.re_le_re_dirichletExp (TwistedLog.auxSquaredRankinLogCoeff_nonneg f t)
      (TwistedLog.auxSquaredRankinLogCoeff_zero f t)
      (TwistedLog.auxSquaredRankinLogCoeff_one f t) p)

/-- Strict positivity `0 < auxSquaredRankinCoeff f t p` in `ComplexOrder` at every prime `p`. -/
theorem auxSquaredRankinCoeff_pos_of_prime (f : Newform N k) (t : ℝ) {p : ℕ} (hp : p.Prime) :
    0 < auxSquaredRankinCoeff f t p :=
  lt_of_lt_of_le (TwistedLog.auxSquaredRankinLogCoeff_pos_of_prime f t hp)
    (le_auxSquaredRankinCoeff f t p)

/-- **Unconditional Divergence at `s = 1`**: for every newform `f` and shift `t : ℝ`,
`auxSquaredRankinCoeff f t` is not `LSeriesSummable` at `s = 1`. -/
theorem not_LSeriesSummable_auxSquaredRankinCoeff_one (f : Newform N k) (t : ℝ) :
    ¬ LSeriesSummable (auxSquaredRankinCoeff f t) 1 :=
  PrimeDivergence.not_LSeriesSummable_one_of_prime_re_le (auxSquaredRankinCoeff_nonneg f t)
    (by norm_num : (0 : ℝ) < 1 / 2) ∅ fun _ _ hp ↦
      one_half_le_re_auxSquaredRankinCoeff_prime f t hp

/-- **Unconditional Abscissa Lower Bound (`1 ≤ σ_a`)**: for every `f` and `t : ℝ`,
`(1 : EReal) ≤ LSeries.abscissaOfAbsConv (auxSquaredRankinCoeff f t)`. -/
theorem one_le_abscissaOfAbsConv_auxSquaredRankinCoeff (f : Newform N k) (t : ℝ) :
    (1 : EReal) ≤ LSeries.abscissaOfAbsConv (auxSquaredRankinCoeff f t) :=
  PrimeDivergence.one_le_abscissaOfAbsConv_of_prime_re_le (auxSquaredRankinCoeff_nonneg f t)
    (by norm_num : (0 : ℝ) < 1 / 2) ∅ fun _ _ hp ↦
      one_half_le_re_auxSquaredRankinCoeff_prime f t hp

/-- Under `HasDeligneGoodPrimeBound`, `auxSquaredRankinCoeff f t` has exact abscissa of absolute
convergence equal to `1`. -/
theorem abscissaOfAbsConv_auxSquaredRankinCoeff_of_deligne (f : Newform N k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k) (t : ℝ) :
    LSeries.abscissaOfAbsConv (auxSquaredRankinCoeff f t) = 1 := by
  refine le_antisymm ?_ (one_le_abscissaOfAbsConv_auxSquaredRankinCoeff f t)
  rw [auxSquaredRankinCoeff_def]
  exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    DirichletExp.LSeriesSummable_dirichletExp (TwistedLog.auxSquaredRankinLogCoeff_zero f t)
      (TwistedLog.auxSquaredRankinLogCoeff_one f t)
      (TwistedLog.LSeriesSummable_auxSquaredRankinLogCoeff f hD t (by simpa using hy))

end AuxMultiplicativeRankin

section TwistedQuartet

variable {N M : ℕ} [NeZero N] {k : ℤ}

/-- If two cusp forms `F₁` (on `Gamma1 N`) and `F₂` (on `Gamma1 M`) of positive weight `0 < k`
define the same holomorphic function on `ℍ`, their entire `L`-functions `ModularForm.L` agree
identically across all of `ℂ`. -/
theorem cuspForm_L_eq_of_coe_eq [NeZero M]
    (F₁ : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (F₂ : CuspForm ((Gamma1 M).map (mapGL ℝ)) k)
    (hk : 0 < k) (hcoe : (F₁ : ℍ → ℂ) = (F₂ : ℍ → ℂ)) (s : ℂ) :
    ModularForm.L hk F₁ s = ModularForm.L hk F₂ s := by
  have han₁ : AnalyticOnNhd ℂ (ModularForm.L hk F₁) univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (CuspForm.differentiable_L hk F₁)
  have han₂ : AnalyticOnNhd ℂ (ModularForm.L hk F₂) univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (CuspForm.differentiable_L hk F₂)
  let z₀ : ℂ := (((k : ℝ) / 2 + 2 : ℝ) : ℂ)
  have hev : ModularForm.L hk F₁ =ᶠ[𝓝 z₀] ModularForm.L hk F₂ := by
    refine eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | (k : ℝ) / 2 + 1 < z.re}, ?_, ?_⟩
    · refine (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_
      change (k : ℝ) / 2 + 1 < z₀.re
      simp only [z₀, ofReal_re]
      linarith
    · intro z hz
      have h1 : ModularForm.L hk F₁ z = LSeries (fun n ↦ (qExpansion 1 F₁).coeff n) z := by
        symm
        simpa [CongruenceSubgroup.strictWidthInfty_Gamma1] using
          CuspForm.LSeries_qExpansion_coeff_eq hk F₁ hz
      have h2 : ModularForm.L hk F₂ z = LSeries (fun n ↦ (qExpansion 1 F₂).coeff n) z := by
        symm
        simpa [CongruenceSubgroup.strictWidthInfty_Gamma1] using
          CuspForm.LSeries_qExpansion_coeff_eq hk F₂ hz
      rw [h1, h2, hcoe]
  exact congrFun (han₁.eq_of_eventuallyEq han₂ hev) s

/-- Global `ModularForm.L` conjugate-twist identity on `ℂ`: when `f₀.χ = 1`, `L(s, (f₀ ⊗ χ)^ρ) =
L(s, f₀ ⊗ χ⁻¹)` for all `s : ℂ`. -/
theorem L_conj_primitiveTwist_of_χ_eq_one [NeZero M] (f₀ : Newform N k) (hf₀ : f₀.χ = 1)
    (χ : DirichletCharacter ℂ M) (hk : 0 < k) (s : ℂ) :
    ModularForm.L hk (f₀.primitiveTwist χ).conj.toCuspForm s =
      ModularForm.L hk (f₀.primitiveTwist χ⁻¹).toCuspForm s :=
  cuspForm_L_eq_of_coe_eq _ _ hk (TwistedLog.coe_conj_primitiveTwist_of_χ_eq_one f₀ hf₀ χ) s

/-- **Global `χ²` Conjugate-Twist `L`-Function Recovery**: when `f₀.χ = 1` and `g = f₀ ⊗ χ`,
`L(s, g^ρ ⊗ χ²) = L(s, g)` identically for every `s : ℂ`. -/
theorem L_primitiveTwist_conj_sq_of_χ_eq_one [NeZero M] (f₀ : Newform N k) (hf₀ : f₀.χ = 1)
    (χ : DirichletCharacter ℂ M) (hk : 0 < k) (s : ℂ) :
    ModularForm.L hk (((f₀.primitiveTwist χ).conj).primitiveTwist (χ ^ 2)).toCuspForm s =
      ModularForm.L hk (f₀.primitiveTwist χ).toCuspForm s :=
  cuspForm_L_eq_of_coe_eq _ _ hk (TwistedLog.coe_primitiveTwist_conj_sq_of_χ_eq_one f₀ hf₀ χ) s

private lemma shiftedPrimePowTerm_apply {M' : ℕ} [NeZero M'] {k' : ℤ}
    (g : Newform M' k') (t : ℝ) (p m : ℕ) :
    TwistedLog.shiftedPrimePowTerm g t p m =
      (p : ℂ) ^ (-(I * (t : ℂ) * (m : ℂ))) * g.symmPowerLogDerivCoeff 1 (p ^ m) :=
  rfl

private lemma zetaLogCoeff_apply (n : ℕ) :
    TwistedLog.zetaLogCoeff n =
      if IsPrimePow n then (((1 / (n.factorization n.minFac : ℝ)) : ℝ) : ℂ) else 0 :=
  rfl

/-- Good-prime prime-power log-derivative recovery for `g = f₀.primitiveTwist χ` (`f₀.χ = 1`): at
every prime `p` coprime to `N` and `M` and `1 ≤ m`, twisting `g.conj` by `χ ^ 2` recovers both
`g.symmPowerLogDerivCoeff 1 (p ^ m)` and `TwistedLog.shiftedPrimePowTerm g t p m`. -/
theorem primitiveTwist_conj_sq_symmPowerLogDerivCoeff_one_prime_pow [NeZero M] (f₀ : Newform N k)
    (hf₀ : f₀.χ = 1) (χ : DirichletCharacter ℂ M) (t : ℝ) {p m : ℕ} (hp : p.Prime)
    (hpN : p.Coprime N) (hpM : p.Coprime M) (hm : 1 ≤ m) :
    (((f₀.primitiveTwist χ).conj).primitiveTwist (χ ^ 2)).symmPowerLogDerivCoeff 1 (p ^ m) =
        (f₀.primitiveTwist χ).symmPowerLogDerivCoeff 1 (p ^ m) ∧
      TwistedLog.shiftedPrimePowTerm (((f₀.primitiveTwist χ).conj).primitiveTwist (χ ^ 2)) t p m =
        TwistedLog.shiftedPrimePowTerm (f₀.primitiveTwist χ) t p m := by
  obtain ⟨α, β, hpair⟩ := (f₀.primitiveTwist χ).exists_unitarySatakeParameters_eq_pair p
  have hpair_sq :
      (((f₀.primitiveTwist χ).conj).primitiveTwist (χ ^ 2)).unitarySatakeParameters p = {α, β} := by
    rw [TwistedLog.primitiveTwist_conj_sq_unitarySatakeParameters f₀ hf₀ χ hp hpN hpM, hpair]
  have heq :
      (((f₀.primitiveTwist χ).conj).primitiveTwist (χ ^ 2)).symmPowerLogDerivCoeff 1 (p ^ m) =
        (f₀.primitiveTwist χ).symmPowerLogDerivCoeff 1 (p ^ m) := by
    rw [Newform.symmPowerLogDerivCoeff_of_eq_pair _ 1 hp hm hpair_sq,
      Newform.symmPowerLogDerivCoeff_of_eq_pair _ 1 hp hm hpair]
  refine ⟨heq, ?_⟩
  rw [shiftedPrimePowTerm_apply, shiftedPrimePowTerm_apply, heq]

/-- The `ζ`-free prime-power logarithmic sequence of the three-factor product
$L(w + it, g) \cdot L(w, g \times \bar{g})^2 \cdot L(w - it, g^\rho)$, obtained by subtracting
`TwistedLog.zetaLogCoeff` from `TwistedLog.auxSquaredRankinLogCoeff`. -/
noncomputable def unzetaQuartetLogCoeff (g : Newform N k) (t : ℝ) (n : ℕ) : ℂ :=
  TwistedLog.auxSquaredRankinLogCoeff g t n - TwistedLog.zetaLogCoeff n

/-- Definitional formula for `unzetaQuartetLogCoeff`. -/
theorem unzetaQuartetLogCoeff_def (g : Newform N k) (t : ℝ) (n : ℕ) :
    unzetaQuartetLogCoeff g t n =
      TwistedLog.auxSquaredRankinLogCoeff g t n - TwistedLog.zetaLogCoeff n :=
  rfl

/-- **Rankin's `χ²`-Twisted Quartet Log-L Identity & Strict Positivity Under `ζ(w)`**: for
`g = f₀.primitiveTwist χ` (`f₀.χ = 1`) and any good prime power `p ^ m` (`p.Coprime N`,
`p.Coprime M`, `1 ≤ m`), `unzetaQuartetLogCoeff g t (p ^ m)` equals
`((2 * (shiftedPrimePowTerm g t p m).re + 2 * ‖g.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2) / m)`
with `(g.conj ⊗ χ²)` matching `g`, and restoring `zetaLogCoeff (p ^ m) = 1 / m` enforces strict
positivity `≥ 1 / (2 * m)`. -/
theorem twisted_quartet_logCoeff_prime_pow [NeZero M] (f₀ : Newform N k) (hf₀ : f₀.χ = 1)
    (χ : DirichletCharacter ℂ M) (t : ℝ) {p m : ℕ} (hp : p.Prime)
    (hpN : p.Coprime N) (hpM : p.Coprime M) (hm : 1 ≤ m) :
    let g := f₀.primitiveTwist χ
    (((g.conj).primitiveTwist (χ ^ 2)).unitarySatakeParameters p = g.unitarySatakeParameters p) ∧
      unzetaQuartetLogCoeff g t (p ^ m) =
        (((2 * (TwistedLog.shiftedPrimePowTerm g t p m).re +
          2 * ‖g.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2) / (m : ℝ) : ℝ) : ℂ) ∧
      unzetaQuartetLogCoeff g t (p ^ m) + TwistedLog.zetaLogCoeff (p ^ m) =
        TwistedLog.auxSquaredRankinLogCoeff g t (p ^ m) ∧
      1 / (2 * (m : ℝ)) ≤
        (unzetaQuartetLogCoeff g t (p ^ m) + TwistedLog.zetaLogCoeff (p ^ m)).re := by
  dsimp only
  set g := f₀.primitiveTwist χ
  have hm0 : m ≠ 0 := by omega
  have hzeta : TwistedLog.zetaLogCoeff (p ^ m) = (((1 / (m : ℝ)) : ℝ) : ℂ) := by
    simp [zetaLogCoeff_apply, hp.isPrimePow.pow hm0, hp.pow_minFac hm0, hp.factorization_pow]
  have hunz : unzetaQuartetLogCoeff g t (p ^ m) =
      (((2 * (TwistedLog.shiftedPrimePowTerm g t p m).re +
        2 * ‖g.symmPowerLogDerivCoeff 1 (p ^ m)‖ ^ 2) / (m : ℝ) : ℝ) : ℂ) := by
    rw [unzetaQuartetLogCoeff_def, TwistedLog.auxSquaredRankinLogCoeff_prime_pow g t hp hm, hzeta,
      ← shiftedPrimePowTerm_apply g t p m]
    push_cast
    ring
  have hadd : unzetaQuartetLogCoeff g t (p ^ m) + TwistedLog.zetaLogCoeff (p ^ m) =
      TwistedLog.auxSquaredRankinLogCoeff g t (p ^ m) := by
    rw [unzetaQuartetLogCoeff_def, sub_add_cancel]
  exact ⟨TwistedLog.primitiveTwist_conj_sq_unitarySatakeParameters f₀ hf₀ χ hp hpN hpM, hunz, hadd,
    hadd.symm ▸ TwistedLog.one_div_two_mul_le_re_auxSquaredRankinLogCoeff_prime_pow g t hp hm⟩

/-- **Sharpness of the `ζ(w)` Factor in the Twisted Quartet**: dropping `+1` (`ζ(w)`) fails
positivity already on the compact unitary Satake torus `‖α‖ = ‖β‖ = 1`, `α * β = 1` at trace
`α + β = -1 / 4`, where `2 * Re(α + β) + 2 * ‖α + β‖ ^ 2 = -3 / 8 < 0` whereas adding `+1` gives
`strictRankinWeight (-1 / 4) = 5 / 8 ≥ 1 / 2`. -/
theorem unzeta_quartet_sharpness_witness :
    (∃ α β : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ α * β = 1 ∧ α + β = (-1 / 4 : ℂ) ∧
      2 * (α + β).re + 2 * ‖α + β‖ ^ 2 = -3 / 8 ∧
      Satake.strictRankinWeight (α + β) = 5 / 8) := by
  obtain ⟨α, β, hα, hβ, hprod, hsum, _, _⟩ := TwistedLog.exists_unitary_satake_pair_unzeta_neg
  refine ⟨α, β, hα, hβ, hprod, hsum, ?_, ?_⟩
  · rw [hsum]
    exact Satake.no_zeta_weight_at_neg_quarter
  · rw [hsum, Satake.strictRankinWeight_def, add_assoc, Satake.no_zeta_weight_at_neg_quarter]
    norm_num

end TwistedQuartet

/-!
### Part 2: Unconditional `σ_a(R_f) ≤ 2`, Ramanujan's Global Identity, and Zero-Deligne Landau
Abscissa Pullback
-/

section RankinAbscissaPullbackHeadline

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **Hecke's Unconditional Initial Abscissa Bound (`σ_a(R_f) ≤ 2`)**: for every newform
`f : Newform N k` (with zero Deligne hypotheses),
`LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≤ 2`. -/
theorem abscissaOfAbsConv_rankinSelfCoeff_le_two (f : Newform N k) :
    LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≤ 2 :=
  PoleSynthesis.abscissaOfAbsConv_rankinSelfCoeff_le_two f

/-- **Unconditional Absolute Summability of `R_f` on `2 < s.re`**: holds for every newform
`f : Newform N k` without assuming Deligne's bound. -/
theorem LSeriesSummable_rankinSelfCoeff_of_two_lt_re (f : Newform N k) {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (Convolution.rankinSelfCoeff f) s :=
  PoleSynthesis.LSeriesSummable_rankinSelfCoeff_of_two_lt_re f hs

/-- **Ramanujan's Global Rankin--Selberg Identity**: whenever `1 / 2 < s.re` and the second-moment
series `CuspBridge.normSqSeq (f.symmPowerCoeff 1)` is `LSeriesSummable` at `s` (in particular for
all `2 < s.re` unconditionally), `LSeries (Convolution.rankinSelfCoeff f) s` equals
`DirichletCharacter.LFunctionTrivChar N (2 * s) * LSeries (normSqSeq (f.symmPowerCoeff 1)) s`. -/
theorem LSeries_rankinSelfCoeff_eq_mul_normSqSeq (f : Newform N k) {s : ℂ}
    (hs_half : (1 / 2 : ℝ) < s.re)
    (hsq : LSeriesSummable (CuspBridge.normSqSeq (f.symmPowerCoeff 1)) s) :
    LSeries (Convolution.rankinSelfCoeff f) s =
      DirichletCharacter.LFunctionTrivChar N (2 * s) *
        LSeries (CuspBridge.normSqSeq (f.symmPowerCoeff 1)) s :=
  PoleSynthesis.LSeries_rankinSelfCoeff_eq_mul_normSqSeq f hs_half hsq

/-- **Master Zero-Deligne Rankin--Landau Abscissa Pullback Theorem**: if `(w - 1) * R_f(w)`
extends holomorphically from `{2 < w.re}` to `{σ₁ < w.re}` (`σ₁ < 1`), then without assuming
Deligne's bound one simultaneously obtains `σ_a(R_f) ≤ 1`, agreement `G w = (w - 1) * R_f(w)` on
all of `{1 < w.re}`, `σ_a(‖λ_f‖^2) ≤ 1`, and `σ_a(λ_f) ≤ 1`. -/
theorem rankin_landau_abscissa_pullback (f : Newform N k) {σ₁ : ℝ} (hσ₁ : σ₁ < 1) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G {w : ℂ | σ₁ < w.re})
    (hG_eq : ∀ w : ℂ, 2 < w.re → G w = (w - 1) * LSeries (Convolution.rankinSelfCoeff f) w) :
    LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≤ 1 ∧
      (∀ w : ℂ, 1 < w.re → G w = (w - 1) * LSeries (Convolution.rankinSelfCoeff f) w) ∧
      LSeries.abscissaOfAbsConv (fun n ↦ ((‖f.symmPowerCoeff 1 n‖ ^ 2 : ℝ) : ℂ)) ≤ 1 ∧
      LSeries.abscissaOfAbsConv (f.symmPowerCoeff 1) ≤ 1 := by
  have hR := PoleSynthesis.abscissaOfAbsConv_rankinSelfCoeff_le_one_of_continuation f hσ₁ hG hG_eq
  exact ⟨hR,
    fun _ hw ↦ PoleSynthesis.eq_sub_one_mul_LSeries_rankinSelfCoeff_of_one_lt_re f hσ₁ hG hG_eq hw,
    PoleSynthesis.abscissaOfAbsConv_normSq_le_one_of_rankinSelfCoeff_le_one f hR,
    (PoleSynthesis.abscissaOfAbsConv_symmPowerCoeff_le_one_of_rankinSelfCoeff_le_one f hR).1⟩

end RankinAbscissaPullbackHeadline

/-!
### Part 3: Exact 9-Factor Rankin--Landau Dirichlet Convolution and Universal Prime-Cube Divergence
-/

section NineFactorConvolution

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **The 4-Factor Global Rankin--Landau Dirichlet Convolution**: for `f : Newform N k` and
vertical shift `t : ℝ`, convolving `ζ`, `L(· + it, Sym¹ f)`, `L(· - it, Sym¹ f^ρ)`, and `R_f`
in the Dirichlet ring produces a global 9-local-root multiplicative coefficient sequence. -/
noncomputable def rankinLandauProductCoeff (f : Newform N k) (t : ℝ) : ℕ → ℂ :=
  (fun n : ℕ ↦ if n = 0 then 0 else 1) ⍟
    (fun n : ℕ ↦ f.symmPowerCoeff 1 n * (n : ℂ) ^ (-(I * (t : ℂ)))) ⍟
    (fun n : ℕ ↦ f.conj.symmPowerCoeff 1 n * (n : ℂ) ^ (I * (t : ℂ))) ⍟
    Convolution.rankinSelfCoeff f

/-- Definitional formula for `rankinLandauProductCoeff`. -/
theorem rankinLandauProductCoeff_def (f : Newform N k) (t : ℝ) :
    rankinLandauProductCoeff f t =
      (fun n : ℕ ↦ if n = 0 then 0 else 1) ⍟
        (fun n : ℕ ↦ f.symmPowerCoeff 1 n * (n : ℂ) ^ (-(I * (t : ℂ)))) ⍟
        (fun n : ℕ ↦ f.conj.symmPowerCoeff 1 n * (n : ℂ) ^ (I * (t : ℂ))) ⍟
        Convolution.rankinSelfCoeff f :=
  rfl

/-- `rankinLandauProductCoeff` vanishes at `0`. -/
@[simp]
theorem rankinLandauProductCoeff_zero (f : Newform N k) (t : ℝ) :
    rankinLandauProductCoeff f t 0 = 0 :=
  LSeries.convolution_map_zero _ _

/-- `rankinLandauProductCoeff` equals `1` at `1`. -/
@[simp]
theorem rankinLandauProductCoeff_one (f : Newform N k) (t : ℝ) :
    rankinLandauProductCoeff f t 1 = 1 := by
  have hc (a b : ℕ → ℂ) (ha : a 1 = 1) (hb : b 1 = 1) : (a ⍟ b) 1 = 1 := by
    simp [LSeries.convolution_def, ha, hb]
  exact hc _ _ (hc _ _ (hc _ _ (by simp) (by simp)) (by simp))
    (Convolution.rankinSelfCoeff_one f)

/-- Strict positivity `0 < rankinLandauProductCoeff f t 1` in `ComplexOrder`. -/
theorem rankinLandauProductCoeff_one_pos (f : Newform N k) (t : ℝ) :
    (0 : ℂ) < rankinLandauProductCoeff f t 1 := by
  rw [rankinLandauProductCoeff_one]
  exact zero_lt_one

/-- Coprime multiplicativity of `rankinLandauProductCoeff f t`. -/
theorem rankinLandauProductCoeff_mul (f : Newform N k) (t : ℝ) {x y : ℕ} (hcop : x.Coprime y) :
    rankinLandauProductCoeff f t (x * y) =
      rankinLandauProductCoeff f t x * rankinLandauProductCoeff f t y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hmul1 : (toArithmeticFunction fun n : ℕ ↦ if n = 0 then (0 : ℂ) else 1).IsMultiplicative :=
    PoleSynthesis.isMultiplicative_toArithmeticFunction (by simp) (by simp) fun {a b} _ ↦ by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      rcases eq_or_ne b 0 with rfl | hb
      · simp
      simp [ha, hb, mul_ne_zero ha hb]
  have hmul4 : (toArithmeticFunction (Convolution.rankinSelfCoeff f)).IsMultiplicative :=
    PoleSynthesis.isMultiplicative_toArithmeticFunction (Convolution.rankinSelfCoeff_zero f)
      (Convolution.rankinSelfCoeff_one f) fun hab ↦ Convolution.rankinSelfCoeff_mul f hab
  have hmul_f := PoleSynthesis.isMultiplicative_shiftedSymmOne f (-(I * (t : ℂ)))
  have hmul_fc := PoleSynthesis.isMultiplicative_shiftedSymmOne f.conj (I * (t : ℂ))
  have hmul_all := ((hmul1.mul hmul_f).mul hmul_fc).mul hmul4
  have h := hmul_all.2 hcop
  simpa only [rankinLandauProductCoeff_def, LSeries.convolution,
    ArithmeticFunction.toArithmeticFunction_eq_self] using h

/-- **Unconditional 9-Root Newton--Girard Prime-Power Recurrence**: at every prime `p` (good or
bad, zero Deligne) and every `r : ℕ`, `(r + 1) * rankinLandauProductCoeff f t (p ^ (r + 1))`
equals `∑ m ∈ range (r + 1), ‖1 + shiftedPrimePowTerm f t p (m + 1)‖ ^ 2 *
rankinLandauProductCoeff f t (p ^ (r - m))`. -/
theorem mul_rankinLandauProductCoeff_prime_pow_succ (f : Newform N k) (t : ℝ)
    {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ((r + 1 : ℕ) : ℂ) * rankinLandauProductCoeff f t (p ^ (r + 1)) =
      ∑ m ∈ Finset.range (r + 1),
        ((‖1 + TwistedLog.shiftedPrimePowTerm f t p (m + 1)‖ ^ 2 : ℝ) : ℂ) *
          rankinLandauProductCoeff f t (p ^ (r - m)) := by
  obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
  have hcpair : f.conj.unitarySatakeParameters p = {starRingEnd ℂ α, starRingEnd ℂ β} := by
    rw [Convolution.unitarySatakeParameters_conj, hpair, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, ← Multiset.insert_eq_cons]
  have hseq (e : ℕ) : rankinLandauProductCoeff f t (p ^ e) =
      RealAsymptotic.localNineFactorCauchy p t α β e := by
    rw [rankinLandauProductCoeff_def, RealAsymptotic.localNineFactorCauchy_def,
      PoleSynthesis.convolution_prime_pow _ _ hp e,
      PoleSynthesis.localCauchyConv_def, PoleSynthesis.localCauchyConv_def]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [PoleSynthesis.rankinSelfCoeff_prime_pow_eq_four_cauchy f hp hpair,
      PoleSynthesis.convolution_prime_pow _ _ hp e₁,
      PoleSynthesis.localCauchyConv_def, PoleSynthesis.localCauchyConv_def]
    congr 1
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    rw [PoleSynthesis.shiftedSymmOne_prime_pow_eq_cauchy f.conj (I * (t : ℂ)) hp hcpair,
      PoleSynthesis.convolution_prime_pow _ _ hp e₂,
      PoleSynthesis.localCauchyConv_def, PoleSynthesis.localCauchyConv_def]
    congr 1
    refine Finset.sum_congr rfl fun e₃ _ ↦ ?_
    rw [ite_eq_right (pow_ne_zero e₃ hp.ne_zero),
      PoleSynthesis.shiftedSymmOne_prime_pow_eq_cauchy f (-(I * (t : ℂ))) hp hpair]
    simp
  rw [hseq (r + 1), RealAsymptotic.mul_localNineFactorCauchy_succ f t hp hpair r]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hseq (r - m)]

/-- **Exact Identification `auxLandauCoeff f t = rankinLandauProductCoeff f t`**: the formal
Dirichlet exponential of `TwistedLog.auxLandauLogCoeff f t` coincides identically with the global
4-factor Dirichlet convolution `rankinLandauProductCoeff f t` (unconditionally, zero Deligne). -/
theorem auxLandauCoeff_eq_rankinLandauProductCoeff (f : Newform N k) (t : ℝ) :
    auxLandauCoeff f t = rankinLandauProductCoeff f t := by
  rw [auxLandauCoeff_def]
  refine PoleSynthesis.dirichletExp_eq_of_primePow_recurrence
    (fun n hn ↦ TwistedLog.auxLandauLogCoeff_eq_zero_of_not_isPrimePow f t hn)
    (rankinLandauProductCoeff_zero f t) (rankinLandauProductCoeff_one f t)
    (fun hcop ↦ rankinLandauProductCoeff_mul f t hcop) fun {p} hp r ↦ ?_
  rw [mul_rankinLandauProductCoeff_prime_pow_succ f t hp r]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hre := TwistedLog.re_auxLandauLogCoeff_prime_pow f t hp (Nat.succ_pos j)
  have hreal : TwistedLog.auxLandauLogCoeff f t (p ^ (j + 1)) =
      ((TwistedLog.auxLandauLogCoeff f t (p ^ (j + 1))).re : ℂ) :=
    Complex.eq_re_of_ofReal_le
      (Complex.ofReal_zero.symm ▸ TwistedLog.auxLandauLogCoeff_nonneg f t (p ^ (j + 1)))
  have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  rw [hreal, hre]
  push_cast
  have hj_c : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast hj_ne
  field_simp [hj_c]

/-- **Unconditional Global Nonnegativity of `rankinLandauProductCoeff f t`**:
`0 ≤ rankinLandauProductCoeff f t n` in `ComplexOrder` for every `n : ℕ` (good and bad primes
alike, zero Deligne). -/
theorem rankinLandauProductCoeff_nonneg (f : Newform N k) (t : ℝ) :
    0 ≤ rankinLandauProductCoeff f t := by
  rw [← auxLandauCoeff_eq_rankinLandauProductCoeff]
  exact auxLandauCoeff_nonneg f t

/-- Exact convolution factorization `auxSquaredRankinCoeff f t = rankinLandauProductCoeff f t ⍟
Convolution.rankinSelfCoeff f`. -/
theorem auxSquaredRankinCoeff_eq_convolution (f : Newform N k) (t : ℝ) :
    auxSquaredRankinCoeff f t = rankinLandauProductCoeff f t ⍟ Convolution.rankinSelfCoeff f := by
  rw [auxSquaredRankinCoeff_def, auxSquaredRankinLogCoeff_eq_add_rankinSelfLogCoeff,
    DirichletExp.dirichletExp_add (TwistedLog.auxLandauLogCoeff_zero f t)
      (TwistedLog.auxLandauLogCoeff_one f t) (Convolution.rankinSelfLogCoeff_zero f)
      (Convolution.rankinSelfLogCoeff_one f),
    ← auxLandauCoeff_def, auxLandauCoeff_eq_rankinLandauProductCoeff,
    PoleSynthesis.dirichletExp_rankinSelfLogCoeff]

/-- Coprime multiplicativity of `auxSquaredRankinCoeff f t`. -/
theorem auxSquaredRankinCoeff_mul (f : Newform N k) (t : ℝ) {x y : ℕ} (hcop : x.Coprime y) :
    auxSquaredRankinCoeff f t (x * y) =
      auxSquaredRankinCoeff f t x * auxSquaredRankinCoeff f t y := by
  have hm1 : (toArithmeticFunction (rankinLandauProductCoeff f t)).IsMultiplicative :=
    PoleSynthesis.isMultiplicative_toArithmeticFunction (rankinLandauProductCoeff_zero f t)
      (rankinLandauProductCoeff_one f t) fun hab ↦ rankinLandauProductCoeff_mul f t hab
  have hm2 : (toArithmeticFunction (Convolution.rankinSelfCoeff f)).IsMultiplicative :=
    PoleSynthesis.isMultiplicative_toArithmeticFunction (Convolution.rankinSelfCoeff_zero f)
      (Convolution.rankinSelfCoeff_one f) fun hab ↦ Convolution.rankinSelfCoeff_mul f hab
  have h := (hm1.mul hm2).2 hcop
  simpa only [auxSquaredRankinCoeff_eq_convolution, LSeries.convolution,
    ArithmeticFunction.toArithmeticFunction_eq_self] using h

/-- At `r = 0` (`p ^ 1 = p`), `rankinLandauProductCoeff f t p` equals
`‖1 + shiftedPrimePowTerm f t p 1‖ ^ 2`. -/
theorem rankinLandauProductCoeff_prime (f : Newform N k) (t : ℝ) {p : ℕ} (hp : p.Prime) :
    rankinLandauProductCoeff f t p =
      ((‖1 + TwistedLog.shiftedPrimePowTerm f t p 1‖ ^ 2 : ℝ) : ℂ) := by
  have h0 := mul_rankinLandauProductCoeff_prime_pow_succ f t hp 0
  simpa using h0

/-- Second-power Newton--Girard lower bound (`r = 1`): at every prime `p`,
`‖1 + shiftedPrimePowTerm f t p 2‖ ^ 2 / 2 ≤ (rankinLandauProductCoeff f t (p ^ 2)).re`. -/
theorem norm_shiftedPrimePowTerm_two_le_re_prime_sq (f : Newform N k) (t : ℝ)
    {p : ℕ} (hp : p.Prime) :
    ‖1 + TwistedLog.shiftedPrimePowTerm f t p 2‖ ^ 2 / 2 ≤
      (rankinLandauProductCoeff f t (p ^ 2)).re := by
  have h1 := congrArg Complex.re (mul_rankinLandauProductCoeff_prime_pow_succ f t hp 1)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.reduceAdd, Nat.cast_ofNat, Nat.sub_zero, pow_one, Nat.sub_self, pow_zero,
    rankinLandauProductCoeff_one, mul_one, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
    ofReal_re, ofReal_im] at h1
  have hc1 : 0 ≤ (rankinLandauProductCoeff f t p).re :=
    (Complex.nonneg_iff.mp (rankinLandauProductCoeff_nonneg f t p)).1
  have hdrop : 0 ≤ ‖1 + TwistedLog.shiftedPrimePowTerm f t p 1‖ ^ 2 *
      (rankinLandauProductCoeff f t p).re :=
    mul_nonneg (sq_nonneg _) hc1
  linarith

/-- Third-power Newton--Girard lower bound (`r = 2`): at every prime `p`,
`‖1 + shiftedPrimePowTerm f t p 3‖ ^ 2 / 3 ≤ (rankinLandauProductCoeff f t (p ^ 3)).re`. -/
theorem norm_shiftedPrimePowTerm_three_le_re_prime_cube (f : Newform N k) (t : ℝ)
    {p : ℕ} (hp : p.Prime) :
    ‖1 + TwistedLog.shiftedPrimePowTerm f t p 3‖ ^ 2 / 3 ≤
      (rankinLandauProductCoeff f t (p ^ 3)).re := by
  have h2 := congrArg Complex.re (mul_rankinLandauProductCoeff_prime_pow_succ f t hp 2)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
  simp only [Nat.reduceAdd, Nat.cast_ofNat, Nat.sub_zero, show 2 - 1 = 1 from rfl, pow_one,
    Nat.sub_self, pow_zero, rankinLandauProductCoeff_one, mul_one, add_re, mul_re, re_ofNat,
    im_ofNat, zero_mul, sub_zero, ofReal_re, ofReal_im] at h2
  have hc1 : 0 ≤ (rankinLandauProductCoeff f t p).re :=
    (Complex.nonneg_iff.mp (rankinLandauProductCoeff_nonneg f t p)).1
  have hc2 : 0 ≤ (rankinLandauProductCoeff f t (p ^ 2)).re :=
    (Complex.nonneg_iff.mp (rankinLandauProductCoeff_nonneg f t (p ^ 2))).1
  have hd1 : 0 ≤ ‖1 + TwistedLog.shiftedPrimePowTerm f t p 1‖ ^ 2 *
      (rankinLandauProductCoeff f t (p ^ 2)).re := mul_nonneg (sq_nonneg _) hc2
  have hd2 : 0 ≤ ‖1 + TwistedLog.shiftedPrimePowTerm f t p 2‖ ^ 2 *
      (rankinLandauProductCoeff f t p).re := mul_nonneg (sq_nonneg _) hc1
  linarith

/-- **Universal Prime-Cube Fibre Lower Bound**: for every newform `f`, shift `t : ℝ`, and prime `p`
(good or bad, zero Deligne), `(rankinLandauProductCoeff f t p).re +
(rankinLandauProductCoeff f t (p ^ 2)).re + (rankinLandauProductCoeff f t (p ^ 3)).re ≥ 1 / 32`. -/
theorem one_div_thirty_two_le_re_rankinLandauProductCoeff_cube_sum (f : Newform N k) (t : ℝ)
    {p : ℕ} (hp : p.Prime) :
    (1 / 32 : ℝ) ≤
      (rankinLandauProductCoeff f t p).re +
        (rankinLandauProductCoeff f t (p ^ 2)).re +
        (rankinLandauProductCoeff f t (p ^ 3)).re := by
  obtain ⟨α, β, hpair⟩ := f.exists_unitarySatakeParameters_eq_pair p
  set q : ℂ := (p : ℂ) ^ (-(I * (t : ℂ)))
  have hps (m : ℕ) (hm : 1 ≤ m) :
      1 + TwistedLog.shiftedPrimePowTerm f t p m =
        PrimeDivergence.shiftedPowerSum (q * α) (q * β) m := by
    have hqm : q ^ m = (p : ℂ) ^ (-(I * (t : ℂ) * (m : ℂ))) := by
      dsimp [q]
      rw [← PoleSynthesis.natCast_pow_cpow_eq hp.ne_zero m, Complex.cpow_def_of_ne_zero
        (Nat.cast_ne_zero.mpr (pow_ne_zero m hp.ne_zero)),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero),
        ← Complex.natCast_log, ← Complex.natCast_log, Nat.cast_pow, Real.log_pow,
        Complex.ofReal_mul, Complex.ofReal_natCast]
      congr 1
      ring
    have hΛ : f.symmPowerLogDerivCoeff 1 (p ^ m) = α ^ m + β ^ m := by
      rw [f.symmPowerLogDerivCoeff_of_eq_pair 1 hp hm hpair, Finset.sum_range_succ,
        Finset.sum_range_one]
      ring
    rw [PrimeDivergence.shiftedPowerSum_def, shiftedPrimePowTerm_apply, hΛ, ← hqm,
      mul_pow, mul_pow]
    ring
  have h1 : (rankinLandauProductCoeff f t p).re =
      ‖PrimeDivergence.shiftedPowerSum (q * α) (q * β) 1‖ ^ 2 := by
    rw [rankinLandauProductCoeff_prime f t hp, ofReal_re, hps 1 (by decide)]
  have h2 := norm_shiftedPrimePowTerm_two_le_re_prime_sq f t hp
  have h3 := norm_shiftedPrimePowTerm_three_le_re_prime_cube f t hp
  rw [hps 2 (by decide)] at h2
  rw [hps 3 (by decide)] at h3
  have hcub := PrimeDivergence.one_div_thirty_two_le_cubicNewtonEnergy (q * α) (q * β)
  rw [PrimeDivergence.cubicNewtonEnergy_def] at hcub
  linarith

/-- **Unconditional Prime-Cube Divergence at `s = 1 / 3`**: for every newform `f : Newform N k` and
shift `t : ℝ` (zero Deligne), `rankinLandauProductCoeff f t` is not `LSeriesSummable` at `1 / 3`.
-/
theorem not_LSeriesSummable_rankinLandauProductCoeff_one_third (f : Newform N k) (t : ℝ) :
    ¬ LSeriesSummable (rankinLandauProductCoeff f t) (1 / 3 : ℂ) :=
  PrimeDivergence.not_LSeriesSummable_one_third_of_prime_cube (rankinLandauProductCoeff_nonneg f t)
    (by norm_num : (0 : ℝ) < 1 / 32) ∅ fun _ _ hp ↦
      one_div_thirty_two_le_re_rankinLandauProductCoeff_cube_sum f t hp

/-- **Universal Unconditional `1 / 3` Abscissa Lower Bound**: for every newform `f : Newform N k`
and vertical shift `t : ℝ` (good and bad primes alike, zero Deligne),
`(1 / 3 : EReal) ≤ LSeries.abscissaOfAbsConv (rankinLandauProductCoeff f t)`. -/
theorem one_third_le_abscissaOfAbsConv_rankinLandauProductCoeff (f : Newform N k) (t : ℝ) :
    (1 / 3 : EReal) ≤ LSeries.abscissaOfAbsConv (rankinLandauProductCoeff f t) :=
  PrimeDivergence.one_third_le_abscissaOfAbsConv_of_prime_cube
    (rankinLandauProductCoeff_nonneg f t) (by norm_num : (0 : ℝ) < 1 / 32) ∅ fun _ _ hp ↦
      one_div_thirty_two_le_re_rankinLandauProductCoeff_cube_sum f t hp

/-- Unconditional upper bound `abscissaOfAbsConv (rankinLandauProductCoeff f t) ≤ 2` (hence `≠ ⊤`).
-/
theorem abscissaOfAbsConv_rankinLandauProductCoeff_le_two (f : Newform N k) (t : ℝ) :
    LSeries.abscissaOfAbsConv (rankinLandauProductCoeff f t) ≤ 2 ∧
      LSeries.abscissaOfAbsConv (rankinLandauProductCoeff f t) ≠ ⊤ := by
  have hle : LSeries.abscissaOfAbsConv (rankinLandauProductCoeff f t) ≤ ((2 : ℝ) : EReal) := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
    have hy_gt : (2 : ℝ) < y := by exact_mod_cast hy
    have hy1 : 1 < (y : ℂ).re := by
      rw [ofReal_re]
      linarith
    have hy32 : (3 / 2 : ℝ) < (y : ℂ).re := by
      rw [ofReal_re]
      linarith
    have h1 : LSeriesSummable (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else 1) (y : ℂ) :=
      (LSeriesSummable_one_iff.mpr hy1).congr fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp [hn]
    have h2 := RealAsymptotic.LSeriesSummable_shiftedSymmOne_of_three_halves_lt_re f t hy32
    have h3 : LSeriesSummable
        (fun n : ℕ ↦ f.conj.symmPowerCoeff 1 n * (n : ℂ) ^ (I * (t : ℂ))) (y : ℂ) := by
      simpa using
        RealAsymptotic.LSeriesSummable_shiftedSymmOne_of_three_halves_lt_re f.conj (-t) hy32
    exact (((h1.convolution h2).convolution h3).convolution
      (LSeriesSummable_rankinSelfCoeff_of_two_lt_re f (by simpa using hy_gt)))
  have h2 : ((2 : ℝ) : EReal) = (2 : EReal) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, EReal.coe_add, EReal.coe_one]
    exact one_add_one_eq_two
  exact ⟨h2 ▸ hle, (hle.trans_lt (EReal.coe_lt_top 2)).ne⟩

/-- **Exact 4-Factor Analytic `LSeries` Factorization of `rankinLandauProductCoeff`**: when
`0 < k`, `abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≤ 1`, and `1 < w.re`,
`rankinLandauProductCoeff f t` is `LSeriesSummable` at `w` and its `LSeries` factors as
`riemannZeta w * L(w + it + (k - 1)/2, f) * L(w - it + (k - 1)/2, f^ρ) * LSeries R_f w`. -/
theorem LSeries_rankinLandauProductCoeff_eq (f : Newform N k) (hk : 0 < k) (t : ℝ)
    (hR : LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff f) ≤ 1)
    {w : ℂ} (hw : 1 < w.re) :
    LSeriesSummable (rankinLandauProductCoeff f t) w ∧
      LSeries (rankinLandauProductCoeff f t) w =
        riemannZeta w *
          ModularForm.L hk f.toCuspForm (w + I * (t : ℂ) + ((k : ℂ) - 1) / 2) *
          ModularForm.L hk f.conj.toCuspForm (w - I * (t : ℂ) + ((k : ℂ) - 1) / 2) *
          LSeries (Convolution.rankinSelfCoeff f) w := by
  obtain ⟨habsc_f, habsc_fc⟩ :=
    PoleSynthesis.abscissaOfAbsConv_symmPowerCoeff_le_one_of_rankinSelfCoeff_le_one f hR
  have hs_zeta : LSeriesSummable (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else 1) w :=
    (LSeriesSummable_one_iff.mpr hw).congr fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hn]
  have heq_zeta : LSeries (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else 1) w = riemannZeta w := by
    rw [LSeries_congr (g := 1) (fun {n} hn ↦ by simp [hn]) w, LSeries_one_eq_riemannZeta hw]
  obtain ⟨hs_f, heq_f⟩ := RealAsymptotic.LSeriesSummable_and_eq_shiftedSymmOne f hk habsc_f t hw
  obtain ⟨hs_fc', heq_fc'⟩ :=
    RealAsymptotic.LSeriesSummable_and_eq_shiftedSymmOne f.conj hk habsc_fc (-t) hw
  have hneg_seq : (fun n : ℕ ↦ f.conj.symmPowerCoeff 1 n * (n : ℂ) ^ (-(I * ((-t : ℝ) : ℂ)))) =
      fun n : ℕ ↦ f.conj.symmPowerCoeff 1 n * (n : ℂ) ^ (I * (t : ℂ)) := by
    ext n
    simp
  rw [hneg_seq] at hs_fc' heq_fc'
  have hs_R : LSeriesSummable (Convolution.rankinSelfCoeff f) w :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (hR.trans_lt (by exact_mod_cast hw))
  have hs_all : LSeriesSummable (rankinLandauProductCoeff f t) w :=
    (((hs_zeta.convolution hs_f).convolution hs_fc').convolution hs_R)
  refine ⟨hs_all, ?_⟩
  rw [rankinLandauProductCoeff_def,
    LSeries_convolution' ((hs_zeta.convolution hs_f).convolution hs_fc') hs_R,
    LSeries_convolution' (hs_zeta.convolution hs_f) hs_fc',
    LSeries_convolution' hs_zeta hs_f, heq_zeta, heq_f, heq_fc']
  have hsub : w + I * ((-t : ℝ) : ℂ) + ((k : ℂ) - 1) / 2 =
      w - I * (t : ℂ) + ((k : ℂ) - 1) / 2 := by
    push_cast
    ring
  rw [hsub]

end NineFactorConvolution

/-!
### Part 4: Flagship Master Edge Non-Vanishing Theorems on `Re(s) = (k + 1) / 2`
-/

section MasterEdgeTheorems

variable {N M : ℕ} [NeZero N] {k : ℤ}

/-- **Master Theorem A (Vertical-Line Form — Universal Zero-Deligne Rankin--Landau Edge
Non-Vanishing)**: let `f : Newform N k` (`0 < k`), let `σ₁ < 1 / 3`, and suppose `(w - 1) * R_f(w)`
extends from `{2 < w.re}` to a function `G` complex differentiable on `{σ₁ < w.re}`. Then for
**every** ordinate `t : ℝ` (including `t = 0` and self-dual `f`),
`ModularForm.L hk f.toCuspForm ((((k : ℝ) + 1) / 2 : ℂ) + I * t) ≠ 0`. -/
theorem L_edge_ne_zero_of_rankin_continuation (f : Newform N k) (hk : 0 < k)
    {σ₁ : ℝ} (hσ₁ : σ₁ < 1 / 3) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G {w : ℂ | σ₁ < w.re})
    (hG_eq : ∀ w : ℂ, 2 < w.re → G w = (w - 1) * LSeries (Convolution.rankinSelfCoeff f) w)
    (t : ℝ) :
    ModularForm.L hk f.toCuspForm (((((k : ℝ) + 1) / 2 : ℝ) : ℂ) + I * (t : ℂ)) ≠ 0 := by
  have hσ₁_lt_one : σ₁ < 1 := hσ₁.trans (by norm_num)
  obtain ⟨hR_le, hG_on_one, _, _⟩ := rankin_landau_abscissa_pullback f hσ₁_lt_one hG hG_eq
  let P₂ : ℂ → ℂ := fun w ↦ (w - 1)⁻¹ * G w
  let H₁ : ℂ → ℂ := fun w ↦ ModularForm.L hk f.toCuspForm (w + I * (t : ℂ) + ((k : ℂ) - 1) / 2)
  let H₂ : ℂ → ℂ := fun w ↦
    ModularForm.L hk f.conj.toCuspForm (w - I * (t : ℂ) + ((k : ℂ) - 1) / 2)
  have hH₁_diff : Differentiable ℂ H₁ :=
    (CuspForm.differentiable_L hk f.toCuspForm).comp
      ((differentiable_id.add_const (I * (t : ℂ))).add_const (((k : ℂ) - 1) / 2))
  have hH₂_diff : Differentiable ℂ H₂ :=
    (CuspForm.differentiable_L hk f.conj.toCuspForm).comp
      ((differentiable_id.sub_const (I * (t : ℂ))).add_const (((k : ℂ) - 1) / 2))
  have hmin : (((1 / 3 : ℝ) : EReal)) ≤
      LSeries.abscissaOfAbsConv (rankinLandauProductCoeff f t) := by
    have hereal : (((1 / 3 : ℝ) : EReal)) = (1 / 3 : EReal) := by
      rw [EReal.coe_div, EReal.coe_one]
      rfl
    rw [hereal]
    exact one_third_le_abscissaOfAbsConv_rankinLandauProductCoeff f t
  have hpt1 : (1 : ℂ) + I * (t : ℂ) + ((k : ℂ) - 1) / 2 =
      ((((k : ℝ) + 1) / 2 : ℝ) : ℂ) + I * (t : ℂ) := by
    push_cast
    ring
  have hpt2 : (1 : ℂ) - I * (t : ℂ) + ((k : ℂ) - 1) / 2 =
      ((((k : ℝ) + 1) / 2 : ℝ) : ℂ) - I * (t : ℂ) := by
    push_cast
    ring
  have hconj_at_one : H₂ ((1 : ℝ) : ℂ) = starRingEnd ℂ (H₁ ((1 : ℝ) : ℂ)) := by
    simp only [H₁, H₂, ofReal_one, hpt1, hpt2]
    exact CuspBridge.L_conj_sub_I_mul f hk (((k : ℝ) + 1) / 2) t
  have hne := PoleCancel.ne_zero_of_doublePole_cancel_conj
    (a := rankinLandauProductCoeff f t)
    (P₁ := riemannZeta) (P₂ := P₂)
    (G₁ := PoleCancel.residueExtension riemannZeta 1 1) (G₂ := G)
    (H₁ := H₁) (H₂ := H₂)
    (σ₁ := σ₁) (σ_min := 1 / 3) (σ₀ := 1)
    (rankinLandauProductCoeff_nonneg f t)
    (abscissaOfAbsConv_rankinLandauProductCoeff_le_two f t).2
    hmin hσ₁ (by norm_num)
    (fun s (hs : (1 : ℝ) < s.re) ↦ by
      have hs_ne : s - 1 ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [sub_re, one_re, zero_re] at hre
        linarith
      have hP₂_eq : P₂ s = LSeries (Convolution.rankinSelfCoeff f) s := by
        dsimp [P₂]
        rw [hG_on_one s hs, inv_mul_cancel_left₀ hs_ne]
      rw [(LSeries_rankinLandauProductCoeff_eq f hk t hR_le hs).2, ← hP₂_eq]
      dsimp [H₁, H₂]
      ring)
    PoleCancel.differentiable_residueExtension_riemannZeta.differentiableOn
    hG
    (fun s _ hs ↦ by
      rw [ofReal_one] at hs ⊢
      exact PoleCancel.residueExtension_of_ne riemannZeta hs)
    (fun s _ hs ↦ by
      rw [ofReal_one] at hs ⊢
      exact (mul_inv_cancel_left₀ (sub_ne_zero.mpr hs) (G s)).symm)
    hH₁_diff.differentiableOn
    hH₂_diff.differentiableOn
    hconj_at_one
  simpa only [H₁, ofReal_one, hpt1] using hne

/-- **Master Theorem A (Closed Right Half-Plane Form)**: under holomorphic continuation of
`(w - 1) * R_f(w)` to `{σ₁ < w.re}` (`σ₁ < 1 / 3`), BOTH `ModularForm.L hk f.toCuspForm s ≠ 0` and
`ModularForm.Λ hk f.toCuspForm s ≠ 0` hold for **every** `s : ℂ` with `((k : ℝ) + 1) / 2 ≤ s.re`
(both in the open half-plane `((k : ℝ) + 1) / 2 < s.re` and along the entire critical edge
`s.re = ((k : ℝ) + 1) / 2`, without assuming Deligne's bound). -/
theorem L_and_Λ_ne_zero_of_le_re_of_rankin_continuation (f : Newform N k) (hk : 0 < k)
    {σ₁ : ℝ} (hσ₁ : σ₁ < 1 / 3) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G {w : ℂ | σ₁ < w.re})
    (hG_eq : ∀ w : ℂ, 2 < w.re → G w = (w - 1) * LSeries (Convolution.rankinSelfCoeff f) w)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 ≤ s.re) :
    ModularForm.L hk f.toCuspForm s ≠ 0 ∧ ModularForm.Λ hk f.toCuspForm s ≠ 0 := by
  have hL_ne : ModularForm.L hk f.toCuspForm s ≠ 0 := by
    rcases eq_or_lt_of_le hs with hre_eq | hre_gt
    · have hs_decomp : s = ((((k : ℝ) + 1) / 2 : ℝ) : ℂ) + I * (s.im : ℂ) := by
        apply Complex.ext
        · simp [← hre_eq, Complex.I_re, Complex.I_im]
        · simp [Complex.I_re, Complex.I_im]
      rw [hs_decomp]
      exact L_edge_ne_zero_of_rankin_continuation f hk hσ₁ hG hG_eq s.im
    · have hpull := rankin_landau_abscissa_pullback f (hσ₁.trans (by norm_num)) hG hG_eq
      exact CuspBridge.L_ne_zero_of_symmPowerCoeff_one_le_one f hk hpull.2.2.2 hre_gt
  refine ⟨hL_ne, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hs_ne_zero : s ≠ 0 := fun h0 ↦ by
    have h0re : s.re = 0 := by simp [h0]
    linarith
  intro hΛ0
  apply hL_ne
  rw [ModularForm.L_apply_of_ne_zero hk f.toCuspForm hs_ne_zero, hΛ0, zero_mul]

/-- Entire-continuation specialization of Master Theorem A (`σ₁ = 0 < 1 / 3`). -/
theorem L_and_Λ_ne_zero_of_entire_rankin_continuation (f : Newform N k) (hk : 0 < k)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hG_eq : ∀ w : ℂ, 2 < w.re → G w = (w - 1) * LSeries (Convolution.rankinSelfCoeff f) w)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 ≤ s.re) :
    ModularForm.L hk f.toCuspForm s ≠ 0 ∧ ModularForm.Λ hk f.toCuspForm s ≠ 0 :=
  L_and_Λ_ne_zero_of_le_re_of_rankin_continuation f hk (σ₁ := 0) (by norm_num)
    hG.differentiableOn hG_eq hs

/-- Global trivial-zero proof of `L(((k + 1) / 2) + it, f) ≠ 0` when `(w - 1) * R_f(w)` extends to
an entire function `G`, exploiting `riemannZeta (-2) = 0` via
`PoleCancel.ne_zero_of_entire_doublePole_trivial_zero`. -/
theorem L_edge_ne_zero_via_trivial_zero (f : Newform N k) (hk : 0 < k)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hG_eq : ∀ w : ℂ, 2 < w.re → G w = (w - 1) * LSeries (Convolution.rankinSelfCoeff f) w)
    (t : ℝ) :
    ModularForm.L hk f.toCuspForm (((((k : ℝ) + 1) / 2 : ℝ) : ℂ) + I * (t : ℂ)) ≠ 0 := by
  obtain ⟨hR_le, hG_on_one, _, _⟩ :=
    rankin_landau_abscissa_pullback f (σ₁ := 0) zero_lt_one hG.differentiableOn hG_eq
  let P₂ : ℂ → ℂ := fun w ↦ (w - 1)⁻¹ * G w
  let H₁ : ℂ → ℂ := fun w ↦ ModularForm.L hk f.toCuspForm (w + I * (t : ℂ) + ((k : ℂ) - 1) / 2)
  let H₂ : ℂ → ℂ := fun w ↦
    ModularForm.L hk f.conj.toCuspForm (w - I * (t : ℂ) + ((k : ℂ) - 1) / 2)
  have hH₁ : Differentiable ℂ H₁ :=
    (CuspForm.differentiable_L hk f.toCuspForm).comp
      ((differentiable_id.add_const (I * (t : ℂ))).add_const (((k : ℂ) - 1) / 2))
  have hH₂ : Differentiable ℂ H₂ :=
    (CuspForm.differentiable_L hk f.conj.toCuspForm).comp
      ((differentiable_id.sub_const (I * (t : ℂ))).add_const (((k : ℂ) - 1) / 2))
  have hfin : LSeries.abscissaOfAbsConv (rankinLandauProductCoeff f t) < ⊤ := by
    have hlt : (2 : EReal) < ⊤ := by
      rw [← one_add_one_eq_two, ← EReal.coe_one, ← EReal.coe_add]
      exact EReal.coe_lt_top _
    exact (abscissaOfAbsConv_rankinLandauProductCoeff_le_two f t).1.trans_lt hlt
  have hpt1 : (1 : ℂ) + I * (t : ℂ) + ((k : ℂ) - 1) / 2 =
      ((((k : ℝ) + 1) / 2 : ℝ) : ℂ) + I * (t : ℂ) := by
    push_cast
    ring
  have hpt2 : (1 : ℂ) - I * (t : ℂ) + ((k : ℂ) - 1) / 2 =
      ((((k : ℝ) + 1) / 2 : ℝ) : ℂ) - I * (t : ℂ) := by
    push_cast
    ring
  have hconj_at_one : H₂ ((1 : ℝ) : ℂ) = starRingEnd ℂ (H₁ ((1 : ℝ) : ℂ)) := by
    simp only [H₁, H₂, ofReal_one, hpt1, hpt2]
    exact CuspBridge.L_conj_sub_I_mul f hk (((k : ℝ) + 1) / 2) t
  have hzeta_neg2 : riemannZeta ((-2 : ℝ) : ℂ) = 0 := by
    simpa using riemannZeta_neg_two_mul_nat_add_one 0
  have hne := PoleCancel.ne_zero_of_entire_doublePole_trivial_zero
    (rankinLandauProductCoeff_nonneg f t) (rankinLandauProductCoeff_one_pos f t) hfin
    (P₁ := riemannZeta) (P₂ := P₂)
    (G₁ := PoleCancel.residueExtension riemannZeta 1 1) (G₂ := G)
    (H₁ := H₁) (H₂ := H₂) (σ₀ := 1) (y₀ := -2)
    (fun s (hs : (1 : ℝ) < s.re) ↦ by
      have hs_ne : s - 1 ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [sub_re, one_re, zero_re] at hre
        linarith
      have hP₂_eq : P₂ s = LSeries (Convolution.rankinSelfCoeff f) s := by
        dsimp [P₂]
        rw [hG_on_one s hs, inv_mul_cancel_left₀ hs_ne]
      rw [(LSeries_rankinLandauProductCoeff_eq f hk t hR_le hs).2, ← hP₂_eq]
      dsimp [H₁, H₂]
      ring)
    PoleCancel.differentiable_residueExtension_riemannZeta hG
    (fun s hs ↦ by
      rw [ofReal_one] at hs ⊢
      exact PoleCancel.residueExtension_of_ne riemannZeta hs)
    (fun s hs ↦ by
      rw [ofReal_one] at hs ⊢
      exact (mul_inv_cancel_left₀ (sub_ne_zero.mpr hs) (G s)).symm)
    hH₁ hH₂ (PoleCancel.eq_zero_of_eq_conj_of_eq_zero hconj_at_one) (by norm_num) hzeta_neg2
  simpa only [H₁, ofReal_one, hpt1] using hne

/-- **Primitive-Twist Corollary of Master Theorem A**: for any Dirichlet character
`ψ : DirichletCharacter ℂ M` (`[NeZero M]`), if `(w - 1) * R_{f ⊗ ψ}(w)` extends holomorphically
to `{σ₁ < w.re}` (`σ₁ < 1 / 3`), then `ModularForm.L` and `ModularForm.Λ` of `f.primitiveTwist ψ`
are nonzero across the entire closed right half-plane `((k : ℝ) + 1) / 2 ≤ s.re`. -/
theorem primitiveTwist_L_and_Λ_ne_zero_of_le_re [NeZero M] (f : Newform N k) (hk : 0 < k)
    (ψ : DirichletCharacter ℂ M) {σ₁ : ℝ} (hσ₁ : σ₁ < 1 / 3) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G {w : ℂ | σ₁ < w.re})
    (hG_eq : ∀ w : ℂ, 2 < w.re →
      G w = (w - 1) * LSeries (Convolution.rankinSelfCoeff (f.primitiveTwist ψ)) w)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 ≤ s.re) :
    ModularForm.L hk (f.primitiveTwist ψ).toCuspForm s ≠ 0 ∧
      ModularForm.Λ hk (f.primitiveTwist ψ).toCuspForm s ≠ 0 :=
  L_and_Λ_ne_zero_of_le_re_of_rankin_continuation (f.primitiveTwist ψ) hk hσ₁ hG hG_eq hs

/-- **Deligne-Regime `1-2-2` Real-Axis Quartet Lower Bound**: under `HasDeligneGoodPrimeBound`, for
every real `σ > 1` and `t : ℝ`,
`(riemannZeta (σ : ℂ)).re⁻¹ ≤ ‖L(σ + it + (k - 1)/2, f)‖ ^ 2 * ‖LSeries R_f σ‖ ^ 2`. -/
theorem inv_riemannZeta_le_norm_quartet_of_deligne (f : Newform N k) (hk : 0 < k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    (t : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta (σ : ℂ)).re⁻¹ ≤
      ‖ModularForm.L hk f.toCuspForm ((σ : ℂ) + I * (t : ℂ) + ((k : ℂ) - 1) / 2)‖ ^ 2 *
        ‖LSeries (Convolution.rankinSelfCoeff f) (σ : ℂ)‖ ^ 2 := by
  have hσ_re : 1 < (σ : ℂ).re := by simpa using hσ
  have hR_absc := RealAsymptotic.abscissaOfAbsConv_rankinSelfCoeff_le_one_of_deligne f hD
  obtain ⟨hRL_sum, hRL_eq⟩ := LSeries_rankinLandauProductCoeff_eq f hk t hR_absc hσ_re
  have hR_sum : LSeriesSummable (Convolution.rankinSelfCoeff f) (σ : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (hR_absc.trans_lt (by exact_mod_cast hσ_re))
  have hsq_eq : LSeries (auxSquaredRankinCoeff f t) (σ : ℂ) =
      LSeries (rankinLandauProductCoeff f t) (σ : ℂ) *
        LSeries (Convolution.rankinSelfCoeff f) (σ : ℂ) := by
    rw [auxSquaredRankinCoeff_eq_convolution f t, LSeries_convolution' hRL_sum hR_sum]
  have hone_le : 1 ≤ ‖LSeries (auxSquaredRankinCoeff f t) (σ : ℂ)‖ := by
    rw [auxSquaredRankinCoeff_def]
    refine DirichletExp.one_le_norm_LSeries_dirichletExp
      (TwistedLog.auxSquaredRankinLogCoeff_nonneg f t)
      (TwistedLog.auxSquaredRankinLogCoeff_zero f t)
      (TwistedLog.auxSquaredRankinLogCoeff_one f t) ?_
    exact (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      TwistedLog.LSeriesSummable_auxSquaredRankinLogCoeff f hD t (by simpa using hy)).trans_lt
      (EReal.coe_lt_coe_iff.mpr hσ)
  rw [hsq_eq, hRL_eq] at hone_le
  have hconj_norm :
      ‖ModularForm.L hk f.conj.toCuspForm ((σ : ℂ) - I * (t : ℂ) + ((k : ℂ) - 1) / 2)‖ =
        ‖ModularForm.L hk f.toCuspForm ((σ : ℂ) + I * (t : ℂ) + ((k : ℂ) - 1) / 2)‖ := by
    have hpt1 : (σ : ℂ) + I * (t : ℂ) + ((k : ℂ) - 1) / 2 =
        ((σ + ((k : ℝ) - 1) / 2 : ℝ) : ℂ) + I * (t : ℂ) := by
      push_cast
      ring
    have hpt2 : (σ : ℂ) - I * (t : ℂ) + ((k : ℂ) - 1) / 2 =
        ((σ + ((k : ℝ) - 1) / 2 : ℝ) : ℂ) - I * (t : ℂ) := by
      push_cast
      ring
    rw [hpt1, hpt2]
    exact CuspBridge.norm_L_conj_sub_I_mul f hk (σ + ((k : ℝ) - 1) / 2) t
  have hzeta_nn : 0 ≤ riemannZeta (σ : ℂ) := by
    rw [← LSeries_one_eq_riemannZeta hσ_re,
      TauCeti.LSeries.LSeries_eq_ofReal_tsum_norm_of_nonneg
        (a := (1 : ℕ → ℂ)) (fun _ ↦ zero_le_one) σ]
    exact Complex.zero_le_real.mpr (tsum_nonneg fun _ ↦ norm_nonneg _)
  have hzeta_pos : 0 < (riemannZeta (σ : ℂ)).re := by
    rw [← LSeries_one_eq_riemannZeta hσ_re]
    have hp := TauCeti.LSeries.positive_of_exists_pos_of_summable (a := (1 : ℕ → ℂ))
      (fun _ ↦ zero_le_one) ⟨1, one_ne_zero, zero_lt_one⟩ (LSeriesSummable_one_iff.mpr hσ_re)
    exact (Complex.pos_iff.mp hp).1
  have hzeta_norm : ‖riemannZeta (σ : ℂ)‖ = (riemannZeta (σ : ℂ)).re :=
    (Complex.re_eq_norm.mpr hzeta_nn).symm
  simp only [norm_mul] at hone_le
  rw [hconj_norm, hzeta_norm] at hone_le
  have hmul : 1 ≤ (riemannZeta (σ : ℂ)).re *
      (‖ModularForm.L hk f.toCuspForm ((σ : ℂ) + I * (t : ℂ) + ((k : ℂ) - 1) / 2)‖ ^ 2 *
        ‖LSeries (Convolution.rankinSelfCoeff f) (σ : ℂ)‖ ^ 2) := by
    nlinarith
  exact (inv_le_iff_one_le_mul₀' hzeta_pos).mpr hmul

/-- **Master Theorem B (One-Sided Real-Axis Rankin `O((σ - 1)⁻¹)` Edge Non-Vanishing — Zero
Meromorphic Continuation of `R_f` Needed)**: let `f : Newform N k` (`0 < k`) satisfy
`HasDeligneGoodPrimeBound` and the one-sided real-ray bound
`LSeries (Convolution.rankinSelfCoeff f) (σ : ℂ) =O[𝓝[>] 1] (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ)⁻¹)`.
Then for every `t : ℝ` with `t ≠ 0 ∨ f.χ ≠ 1`,
`ModularForm.L hk f.toCuspForm ((((k : ℝ) + 1) / 2 : ℂ) + I * t) ≠ 0`. -/
theorem L_edge_ne_zero_of_deligne_and_real_bigO (f : Newform N k) (hk : 0 < k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    (hR_bigO : (fun σ : ℝ ↦ LSeries (Convolution.rankinSelfCoeff f) (σ : ℂ)) =O[𝓝[>] (1 : ℝ)]
      fun σ : ℝ ↦ (((σ - 1 : ℝ) : ℂ))⁻¹)
    {t : ℝ} (ht : t ≠ 0 ∨ f.χ ≠ 1) :
    ModularForm.L hk f.toCuspForm (((((k : ℝ) + 1) / 2 : ℝ) : ℂ) + I * (t : ℂ)) ≠ 0 := by
  set C : ℂ := (Real.exp ((∑' n : ℕ, RealAsymptotic.badPrimeTailWeight N n) / 2) : ℂ)
  let Z : ℂ → ℂ := fun s ↦ C * riemannZeta s
  let F : ℂ → ℂ := fun s ↦ ModularForm.L hk f.toCuspForm (s + ((k : ℂ) - 1) / 2)
  let R : ℂ → ℂ := LSeries (Convolution.rankinSelfCoeff f)
  let X : ℂ → ℂ := f.dirichletLift.LFunction
  have hZ_base : (fun σ : ℝ ↦ riemannZeta (σ : ℂ)) =O[𝓝[>] (1 : ℝ)] fun σ : ℝ ↦ (σ - 1)⁻¹ :=
    PoleCancel.isBigO_inv_sub_of_tendsto_sub_mul (σ₀ := 1) (by simpa using riemannZeta_residue_one)
  have hZ : (fun σ : ℝ ↦ Z (σ : ℂ)) =O[𝓝[>] (1 : ℝ)] fun σ : ℝ ↦ (σ - 1)⁻¹ :=
    hZ_base.const_mul_left C
  have hR : (fun σ : ℝ ↦ R (σ : ℂ)) =O[𝓝[>] (1 : ℝ)] fun σ : ℝ ↦ (σ - 1)⁻¹ :=
    hR_bigO.trans (isBigO_of_le _ fun σ ↦
      le_of_eq (by rw [norm_inv, Complex.norm_real, norm_inv]))
  have hF_diff : DifferentiableAt ℝ F (((1 : ℝ) : ℂ) + I * (t : ℂ)) :=
    (((CuspForm.differentiable_L hk f.toCuspForm).comp
      (differentiable_id.add_const (((k : ℂ) - 1) / 2))).differentiableAt).restrictScalars ℝ
  have hX_cont : ContinuousAt X (((1 : ℝ) : ℂ) + 2 * I * (t : ℂ)) := by
    refine (DirichletCharacter.differentiableAt_LFunction f.dirichletLift _ ?_).continuousAt
    rcases ht with ht0 | hχ1
    · left
      intro heq
      have him := congrArg Complex.im heq
      simp only [add_im, ofReal_im, ofReal_re, mul_im, re_ofNat, im_ofNat, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, zero_add, one_im] at him
      exact ht0 (by linarith)
    · right
      intro hlift1
      apply hχ1
      rw [← f.dirichletLift_toUnitHom, hlift1]
      apply MonoidHom.ext
      intro x
      apply Units.ext
      simp
  have hbound : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      1 ≤ ‖Z (σ : ℂ) ^ 2 * F ((σ : ℂ) + I * (t : ℂ)) ^ 4 * R (σ : ℂ) *
            X ((σ : ℂ) + 2 * I * (t : ℂ)) ^ 2‖ := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    exact RealAsymptotic.one_le_norm_scaled_twoFourOneTwo_of_deligne f hk hD t hσ
  have hne := PoleCancel.ne_zero_of_twoFourOneTwo hbound hZ hR hF_diff hX_cont
  have hpt : ((1 : ℝ) : ℂ) + I * (t : ℂ) + ((k : ℂ) - 1) / 2 =
      ((((k : ℝ) + 1) / 2 : ℝ) : ℂ) + I * (t : ℂ) := by
    push_cast
    ring
  simpa only [F, hpt] using hne

/-- Nonzero-ordinate specialization (`t ≠ 0`) of Master Theorem B: requires only
`HasDeligneGoodPrimeBound` and `R_f(σ) = O((σ - 1)⁻¹)` as `σ → 1⁺`. -/
theorem L_edge_ne_zero_of_deligne_and_real_bigO_of_ne_zero (f : Newform N k) (hk : 0 < k)
    (hD : ModularForm.HasDeligneGoodPrimeBound N
      (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) k)
    (hR_bigO : (fun σ : ℝ ↦ LSeries (Convolution.rankinSelfCoeff f) (σ : ℂ)) =O[𝓝[>] (1 : ℝ)]
      fun σ : ℝ ↦ (((σ - 1 : ℝ) : ℂ))⁻¹)
    {t : ℝ} (ht : t ≠ 0) :
    ModularForm.L hk f.toCuspForm (((((k : ℝ) + 1) / 2 : ℝ) : ℂ) + I * (t : ℂ)) ≠ 0 :=
  L_edge_ne_zero_of_deligne_and_real_bigO f hk hD hR_bigO (.inl ht)

end MasterEdgeTheorems

/-!
### Part 5: Unconditional Level-One Cuspidal Edge Non-Vanishing, Critical Strip Localization,
Concrete Realizations (`Δ` and Character Eisenstein Forms), and Boundary Sharpness
-/

section ConcreteRealizationsAndSharpness

/-- **100% Unconditional Closed Right Half-Plane & Edge Non-Vanishing (`N = 1`, `0 < k`)**: for
every level-`1` cuspidal newform `g : Newform 1 k` of positive weight `0 < k` and every `s : ℂ`
satisfying `((k : ℝ) + 1) / 2 ≤ s.re`, both `ModularForm.L hk g.toCuspForm s ≠ 0` and
`ModularForm.Λ hk g.toCuspForm s ≠ 0` hold unconditionally (with zero external continuation or
Ramanujan--Petersson hypotheses). -/
theorem levelOne_L_and_Λ_ne_zero_of_le_re {k : ℤ} (g : Newform 1 k) (hk : 0 < k)
    {s : ℂ} (hs : ((k : ℝ) + 1) / 2 ≤ s.re) :
    ModularForm.L hk g.toCuspForm s ≠ 0 ∧ ModularForm.Λ hk g.toCuspForm s ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk.le⟩
  exact L_and_Λ_ne_zero_of_entire_rankin_continuation g hk
    (Unfolding.differentiable_entireLevelOneRankinReg g.toCuspForm)
    (fun w hw ↦ Unfolding.entireLevelOneRankinReg_eq_sub_one_mul_LSeries g (by linarith)) hs

/-- **Unitary Normalization (`Re(w) ≥ 1` and Edge `w = 1 + it`) Non-Vanishing (`N = 1`, `0 < k`)**:
for every level-`1` cuspidal newform `g : Newform 1 k` (`0 < k`), the unitarily shifted `L`- and
`Λ`-functions `w ↦ L(w + (k - 1)/2, g)` and `w ↦ Λ(w + (k - 1)/2, g)` vanish nowhere on the closed
half-plane `1 ≤ w.re`, and in particular nowhere along the unitary edge `w = 1 + I * t` (`t : ℝ`).
-/
theorem levelOne_unitary_edge_ne_zero {k : ℤ} (g : Newform 1 k) (hk : 0 < k) :
    (∀ w : ℂ, 1 ≤ w.re →
      ModularForm.L hk g.toCuspForm (w + ((k : ℂ) - 1) / 2) ≠ 0 ∧
        ModularForm.Λ hk g.toCuspForm (w + ((k : ℂ) - 1) / 2) ≠ 0) ∧
    (∀ t : ℝ,
      ModularForm.L hk g.toCuspForm (1 + I * (t : ℂ) + ((k : ℂ) - 1) / 2) ≠ 0 ∧
        ModularForm.Λ hk g.toCuspForm (1 + I * (t : ℂ) + ((k : ℂ) - 1) / 2) ≠ 0) := by
  have hw_all : ∀ w : ℂ, 1 ≤ w.re →
      ModularForm.L hk g.toCuspForm (w + ((k : ℂ) - 1) / 2) ≠ 0 ∧
        ModularForm.Λ hk g.toCuspForm (w + ((k : ℂ) - 1) / 2) ≠ 0 := fun w hw ↦ by
    refine levelOne_L_and_Λ_ne_zero_of_le_re g hk ?_
    simp only [add_re, div_ofNat_re, sub_re, intCast_re, one_re]
    linarith
  refine ⟨hw_all, fun t ↦ hw_all (1 + I * (t : ℂ)) ?_⟩
  simp [Complex.I_re, Complex.I_im]

/-- **100% Unconditional Open Critical Strip Localization (`N = 1`, `0 < k`)**: every zero `s : ℂ`
of the completed `L`-function `ModularForm.Λ hk g.toCuspForm` of a level-`1` cuspidal newform
`g : Newform 1 k` (`0 < k`) lies strictly inside the open critical strip
`((k : ℝ) - 1) / 2 < s.re ∧ s.re < ((k : ℝ) + 1) / 2`. -/
theorem levelOne_Λ_zero_mem_open_critical_strip {k : ℤ} (g : Newform 1 k) (hk : 0 < k)
    {s : ℂ} (hz : ModularForm.Λ hk g.toCuspForm s = 0) :
    ((k : ℝ) - 1) / 2 < s.re ∧ s.re < ((k : ℝ) + 1) / 2 := by
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have hre_sub : ((k : ℝ) + 1) / 2 ≤ ((k : ℂ) - s).re := by
      simp only [sub_re, intCast_re]
      linarith
    have hχ : g.χ = 1 := MonoidHom.ext fun u ↦ by
      rw [Subsingleton.elim u 1, map_one, MonoidHom.one_apply]
    have hsd : g.IsSelfDual := g.isSelfDual_of_χ_eq_one hχ
    have hfe := CuspForm.Λ_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul g.toCuspForm hk
      hsd.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul s
    rw [hz, mul_zero] at hfe
    exact (levelOne_L_and_Λ_ne_zero_of_le_re g hk hre_sub).2 hfe
  · by_contra! hge
    exact (levelOne_L_and_Λ_ne_zero_of_le_re g hk hge).2 hz

/-- **Cross-Pillar Landau Positivity Synthesis (`R_g` vs `exp(log ζ)` vs Alternating `η`)**: for
every level-`1` newform `g : Newform 1 (k : ℤ)` (`1 ≤ k`), both nonnegative Dirichlet series
`Convolution.rankinSelfCoeff g` and `DirichletExp.dirichletExp DirichletExp.logZetaCoeff` have
exact abscissa `1` with positive Petersson residue / pole obstruction at `s = 1`, whereas signed
`PoleCancel.altZetaCoeffs` cancels the pole at `s = 1` and drops ordinary convergence to `0`. -/
theorem levelOne_rankin_and_landau_positivity_contrast {k : ℕ} (hk : 1 ≤ k)
    (g : Newform 1 (k : ℤ)) :
    0 < (Unfolding.entireLevelOneRankinReg g.toCuspForm 1).re ∧
      LSeries.abscissaOfAbsConv (Convolution.rankinSelfCoeff g) = 1 ∧
      TauCeti.LSeries.abscissaOfConv
        (DirichletExp.dirichletExp DirichletExp.logZetaCoeff) = 1 ∧
      TauCeti.LSeries.abscissaOfConv PoleCancel.altZetaCoeffs = 0 :=
  ⟨(Unfolding.re_entireLevelOneRankinReg_one_pos hk (Unfolding.toCuspForm_ne_zero g)).1,
    Unfolding.abscissaOfAbsConv_rankinSelfCoeff_eq_one hk g,
    ModularSymbols.LandauDirichlet.sharpness_nonneg_expZeta_vs_signed_altZeta.1.2.1,
    ModularSymbols.LandauDirichlet.abscissaOfConv_altZetaCoeffs⟩

/-- **Ramanujan's Global Identity for `Δ × Δ` on `2 < s.re`**: for
`Convolution.discriminantNewform : Newform 1 12`, `LSeries (rankinSelfCoeff Δ) s` equals
`riemannZeta (2 * s) * LSeries (normSqSeq (Δ.symmPowerCoeff 1)) s`. -/
theorem discriminantNewform_rankinSelfCoeff_eq_zeta_mul {s : ℂ} (hs : 2 < s.re) :
    LSeries (Convolution.rankinSelfCoeff Convolution.discriminantNewform) s =
      riemannZeta (2 * s) *
        LSeries (CuspBridge.normSqSeq (Convolution.discriminantNewform.symmPowerCoeff 1)) s := by
  have hs_half : (1 / 2 : ℝ) < s.re := by linarith
  have hsq := CuspBridge.LSeriesSummable_norm_sq_symmPowerCoeff_one_of_two_lt_re
    Convolution.discriminantNewform hs
  rw [LSeries_rankinSelfCoeff_eq_mul_normSqSeq Convolution.discriminantNewform hs_half hsq,
    DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]

/-- Closed-form evaluation `rankinLandauProductCoeff discriminantNewform 0 2 = (41 - 24√2) / 32`.
-/
theorem discriminantNewform_rankinLandauProductCoeff_two :
    rankinLandauProductCoeff Convolution.discriminantNewform 0 2 =
      (((41 - 24 * Real.sqrt 2) / 32 : ℝ) : ℂ) := by
  have hEq : Convolution.discriminantNewform = TwistedLog.discriminantNewform := rfl
  rw [← auxLandauCoeff_eq_rankinLandauProductCoeff, auxLandauCoeff_def, hEq]
  have h2 := DirichletExp.dirichletExp_of_ne_zero
    (TwistedLog.auxLandauLogCoeff TwistedLog.discriminantNewform 0) (by decide : 2 ≠ 0)
  rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : DirichletExp.convPow
      (TwistedLog.auxLandauLogCoeff TwistedLog.discriminantNewform 0) 0 2 = 0 := by
    simp [LSeries.delta]
  have hc2 : DirichletExp.convPow
      (TwistedLog.auxLandauLogCoeff TwistedLog.discriminantNewform 0) 2 2 = 0 :=
    DirichletExp.convPow_eq_zero_of_lt_two_pow
      (TwistedLog.auxLandauLogCoeff_one TwistedLog.discriminantNewform 0) (by decide)
  rw [hc0, hc2, DirichletExp.convPow_one_apply_of_ne_zero _ (by decide),
    TwistedLog.discriminantNewform_auxLandauLogCoeff_two]
  norm_num

/-- Closed-form evaluation `auxSquaredRankinCoeff discriminantNewform 0 2 = (25 - 12√2) / 16`,
together with universal prime-cube abscissa lower bound `1 / 3 ≤ σ_a`. -/
theorem discriminantNewform_auxSquaredRankinCoeff_two_and_abscissa :
    auxSquaredRankinCoeff Convolution.discriminantNewform 0 2 =
        (((25 - 12 * Real.sqrt 2) / 16 : ℝ) : ℂ) ∧
      ∀ t : ℝ, (1 / 3 : EReal) ≤
        LSeries.abscissaOfAbsConv
          (rankinLandauProductCoeff Convolution.discriminantNewform t) := by
  refine ⟨?_, one_third_le_abscissaOfAbsConv_rankinLandauProductCoeff
    Convolution.discriminantNewform⟩
  have hEq : Convolution.discriminantNewform = TwistedLog.discriminantNewform := rfl
  rw [auxSquaredRankinCoeff_def, hEq,
    DirichletExp.dirichletExp_of_ne_zero _ (by decide : 2 ≠ 0),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : DirichletExp.convPow
      (TwistedLog.auxSquaredRankinLogCoeff TwistedLog.discriminantNewform 0) 0 2 = 0 := by
    simp [LSeries.delta]
  have hc2 : DirichletExp.convPow
      (TwistedLog.auxSquaredRankinLogCoeff TwistedLog.discriminantNewform 0) 2 2 = 0 :=
    DirichletExp.convPow_eq_zero_of_lt_two_pow
      (TwistedLog.auxSquaredRankinLogCoeff_one TwistedLog.discriminantNewform 0) (by decide)
  rw [hc0, hc2, DirichletExp.convPow_one_apply_of_ne_zero _ (by decide),
    TwistedLog.discriminantNewform_auxSquaredRankinLogCoeff_two]
  norm_num

/-- **100% Unconditional Master Discriminant Edge Non-Vanishing at `Re(s) = 13 / 2` (Rankin 1939)**:
for Ramanujan's weight-`12` discriminant `Δ = Convolution.discriminantNewform : Newform 1 12`:
1. The Rankin--Selberg continuation `entireLevelOneRankinReg Δ.toCuspForm` has strictly positive
   Petersson residue at `s = 1`, and `abscissaOfAbsConv (rankinSelfCoeff Δ) = 1`.
2. Unconditionally, BOTH `ModularForm.L` and `ModularForm.Λ` of `Δ` vanish nowhere on the closed
   half-plane `(13 / 2 : ℝ) ≤ s.re` (including along the entire edge `s = 13 / 2 + I * t`).
3. Every zero of `ModularForm.Λ` of `Δ` lies strictly inside the open critical strip
   `11 / 2 < s.re < 13 / 2`, while `ModularForm.L` vanishes trivially at the cusp `s = 0`. -/
theorem discriminantNewform_edge_nonvanishing_package :
    0 < (Unfolding.entireLevelOneRankinReg
        (k := 12) Convolution.discriminantNewform.toCuspForm 1).re ∧
      LSeries.abscissaOfAbsConv
        (Convolution.rankinSelfCoeff Convolution.discriminantNewform) = 1 ∧
      (∀ s : ℂ, (13 / 2 : ℝ) ≤ s.re →
        ModularForm.L (by decide : (0 : ℤ) < 12)
          Convolution.discriminantNewform.toCuspForm s ≠ 0 ∧
        ModularForm.Λ (by decide : (0 : ℤ) < 12)
          Convolution.discriminantNewform.toCuspForm s ≠ 0) ∧
      (∀ s : ℂ, ModularForm.Λ (by decide : (0 : ℤ) < 12)
          Convolution.discriminantNewform.toCuspForm s = 0 →
        (11 / 2 : ℝ) < s.re ∧ s.re < 13 / 2) ∧
      ModularForm.L (by decide : (0 : ℤ) < 12)
        Convolution.discriminantNewform.toCuspForm 0 = 0 := by
  refine ⟨(Unfolding.re_entireLevelOneRankinReg_one_pos (k := 12) (by decide)
      (Unfolding.toCuspForm_ne_zero Convolution.discriminantNewform)).1,
    Unfolding.abscissaOfAbsConv_rankinSelfCoeff_eq_one (k := 12) (by decide)
      Convolution.discriminantNewform,
    fun s hs ↦ ?_,
    fun s hz ↦ ?_,
    CuspBridge.L_zero_eq_zero Convolution.discriminantNewform (by decide)⟩
  · refine levelOne_L_and_Λ_ne_zero_of_le_re Convolution.discriminantNewform (by decide) ?_
    norm_num
    exact hs
  · have hstrip := levelOne_Λ_zero_mem_open_critical_strip Convolution.discriminantNewform
      (by decide) hz
    exact ⟨by linarith [hstrip.1], by linarith [hstrip.2]⟩

/-- **100% Unconditional Edge Non-Vanishing & Sharpness for Character Eisenstein Modular Forms**:
for `3 ≤ k`, `u * v ∣ N`, nontrivial `ψ` mod `u`, and primitive nontrivial `φ` mod `v` with
`ψ(-1) φ(-1) = (-1)^k`, `E = normalizedCharEisensteinSeriesMF ψ φ hk huv ∈ M_k(Γ_1(N))` has entire
`ModularForm.L` and `ModularForm.Λ`, vanishes nowhere on `(k : ℝ) ≤ s.re` (including the entire
edge line `s.re = k`), and vanishes at a concrete integer in `s.re ≤ k - 1`. -/
theorem eisenstein_edge_nonvanishing_and_sharpness {u v N k : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = (-1) ^ (k : ℤ))
    (hφ : φ.IsPrimitive) (hψne : ψ ≠ 1) (hφne : φ ≠ 1) :
    let E := normalizedCharEisensteinSeriesMF ψ φ hk huv
    Differentiable ℂ (ModularForm.L (by omega : 0 < (k : ℤ)) E) ∧
      Differentiable ℂ (ModularForm.Λ (by omega : 0 < (k : ℤ)) E) ∧
      (∀ s : ℂ, (k : ℝ) ≤ s.re →
        ModularForm.L (by omega : 0 < (k : ℤ)) E s ≠ 0 ∧
          ModularForm.Λ (by omega : 0 < (k : ℤ)) E s ≠ 0) ∧
      (∃ s₀ : ℂ, s₀.re ≤ (k : ℝ) - 1 ∧
        ModularForm.L (by omega : 0 < (k : ℤ)) E s₀ = 0) :=
  ⟨EisensteinWitness.differentiable_L_normalizedCharEisenstein ψ φ hk huv hψne hφne,
    EisensteinWitness.differentiable_Λ_normalizedCharEisenstein ψ φ hk huv hψne hφne,
    fun _ hs ↦
      ⟨EisensteinWitness.L_normalizedCharEisenstein_ne_zero_of_le_re ψ φ hk huv hpar hφ hψne hφne
          hs,
        EisensteinWitness.Λ_normalizedCharEisenstein_ne_zero_of_le_re ψ φ hk huv hpar hφ hψne hφne
          hs⟩,
    EisensteinWitness.exists_zero_L_normalizedCharEisenstein_le_sub_one ψ φ hk huv hpar hφ hψne
      hφne⟩

/-- **Concrete 100% Unconditional Modular-Form & Isobaric `GL(2)` Edge Non-Vanishing Suite**:
simultaneous unconditional realizations on `E_4^{χ₄, χ₄}`, `E_4^{χ₅, χ₅}`, `E_3^{χ₄, χ₅}`,
`E_3^{ω₅, χ₅}`, and isobaric `GL(2)` Rankin--Landau pole cancellation `L(χ, 1 + it) ≠ 0` (`χ ≠ 1`).
-/
theorem unconditional_modular_form_edge_suite :
    (∀ {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}, χ ≠ 1 →
      ∀ t : ℝ, χ.LFunction (1 + I * t) ≠ 0) ∧
    (
      let E := normalizedCharEisensteinSeriesMF EisensteinWitness.chiModFour
        EisensteinWitness.chiModFour (by omega : 3 ≤ ((4 : ℕ) : ℤ)) (dvd_refl (4 * 4))
      (∀ s : ℂ, (4 : ℝ) ≤ s.re → ModularForm.L (by omega : 0 < ((4 : ℕ) : ℤ)) E s ≠ 0) ∧
        ModularForm.L (by omega : 0 < ((4 : ℕ) : ℤ)) E 2 = 0) ∧
    (
      let E := normalizedCharEisensteinSeriesMF EisensteinWitness.chiModFiveQuad
        EisensteinWitness.chiModFiveQuad (by omega : 3 ≤ ((4 : ℕ) : ℤ)) (dvd_refl (5 * 5))
      (∀ s : ℂ, (4 : ℝ) ≤ s.re → ModularForm.L (by omega : 0 < ((4 : ℕ) : ℤ)) E s ≠ 0) ∧
        ModularForm.L (by omega : 0 < ((4 : ℕ) : ℤ)) E 3 = 0) ∧
    (
      let E := normalizedCharEisensteinSeriesMF EisensteinWitness.chiModFour
        EisensteinWitness.chiModFiveQuad (by omega : 3 ≤ ((3 : ℕ) : ℤ)) (dvd_refl (4 * 5))
      (∀ s : ℂ, (3 : ℝ) ≤ s.re → ModularForm.L (by omega : 0 < ((3 : ℕ) : ℤ)) E s ≠ 0) ∧
        ModularForm.L (by omega : 0 < ((3 : ℕ) : ℤ)) E 2 = 0) ∧
    (
      let E := normalizedCharEisensteinSeriesMF EisensteinWitness.chiModFiveQuartic
        EisensteinWitness.chiModFiveQuad (by omega : 3 ≤ ((3 : ℕ) : ℤ)) (dvd_refl (5 * 5))
      (∀ s : ℂ, (3 : ℝ) ≤ s.re → ModularForm.L (by omega : 0 < ((3 : ℕ) : ℤ)) E s ≠ 0) ∧
        ModularForm.L (by omega : 0 < ((3 : ℕ) : ℤ)) E 2 = 0) :=
  ⟨fun hχ t ↦ EisensteinWitness.LFunction_one_add_I_mul_ne_zero_via_rankin hχ t,
    ⟨EisensteinWitness.modFour_weightFour_eisenstein_edge_witness.2.2.1,
      EisensteinWitness.modFour_weightFour_eisenstein_edge_witness.2.2.2⟩,
    ⟨EisensteinWitness.modFive_weightFour_eisenstein_edge_witness.2.2.1,
      EisensteinWitness.modFive_weightFour_eisenstein_edge_witness.2.2.2⟩,
    ⟨EisensteinWitness.modFourModFive_weightThree_eisenstein_edge_witness.2.2.1,
      EisensteinWitness.modFourModFive_weightThree_eisenstein_edge_witness.2.2.2⟩,
    ⟨EisensteinWitness.modFiveQuartic_weightThree_eisenstein_edge_witness.2.2.1,
      EisensteinWitness.modFiveQuartic_weightThree_eisenstein_edge_witness.2.2.2⟩⟩

/-- **Sharpness of Cuspidal Non-Vanishing at `s = 0`**: for every positive-weight newform
`f : Newform N k` (`0 < k`) and every `σ ≤ 0`, `ModularForm.L hk f.toCuspForm` fails to be
zero-free on `{s : ℂ | σ ≤ s.re}` due to the trivial cusp zero `L(0, f) = 0`. -/
theorem not_forall_cusp_L_ne_zero_of_nonpos {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k)
    (hk : 0 < k) {σ : ℝ} (hσ : σ ≤ 0) :
    ¬ ∀ s : ℂ, σ ≤ s.re → ModularForm.L hk f.toCuspForm s ≠ 0 :=
  fun hall ↦ hall 0 (by simpa using hσ) (CuspBridge.L_zero_eq_zero f hk)

/-- **Sharpness of the Cuspidal Edge `Re(s) = (k + 1) / 2` Across Distance `1 / 2`**: whenever
`f : Newform N k` (`0 < k`) is self-dual of root number `-1`
(`Complex.I ^ k * f.frickePseudoEigenvalue ≠ 1`), the zero-free half-plane
`((k : ℝ) + 1) / 2 ≤ s.re` cannot be widened to `{σ ≤ s.re}` for any `σ ≤ (k : ℝ) / 2` because
`L(k / 2, f) = 0`. -/
theorem not_forall_cusp_L_ne_zero_of_le_central {N : ℕ} [NeZero N] {k : ℤ} {f : Newform N k}
    (hf : f.IsSelfDual) (hk : 0 < k)
    (hsign : Complex.I ^ k * f.frickePseudoEigenvalue ≠ 1)
    {σ : ℝ} (hσ : σ ≤ (k : ℝ) / 2) :
    ((k : ℂ) / 2).re < ((k : ℝ) + 1) / 2 ∧
      ¬ ∀ s : ℂ, σ ≤ s.re → ModularForm.L hk f.toCuspForm s ≠ 0 := by
  obtain ⟨_, hlt, hz⟩ := CuspBridge.L_central_eq_zero_of_sign_ne_one hf hk hsign
  exact ⟨hlt, fun hall ↦ hall ((k : ℂ) / 2) (by simpa using hσ) hz⟩

end ConcreteRealizationsAndSharpness

end ModularSymbols.RankinEdge
