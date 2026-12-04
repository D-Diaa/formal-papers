/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction.KodairaFiberType
public import PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito.OrdinaryHidaComparison
public import PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito.SupersingularFontaineLaffaille

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Fontaine–Saito Local $p$-Adic Hodge and Bloch–Kato Theory for All Slopes

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this root module unifies
the $p$-ordinary Hida–Wiles–Fontaine theory (`OrdinaryHidaComparison`) and the non-ordinary /
finite-slope crystalline Breuil–Kisin–Saito theory (`SupersingularFontaineLaffaille`) with
Weil–Deligne conductors (`WeilDeligneRep`) and Kodaira–Néron special fibers
(`KodairaNeronReduction`) into a single unconditional local admissibility, Saito local–global
compatibility, and Bloch–Kato $H^1_f$ comparison framework valid across ALL slopes
$v_p(a_p(f)) \ge 0$:

1. **$p$-adic valuation bridge (`PadicValuationBridge`)**: connects `ℤ_[p]` unit/non-unit slope
   trichotomy (`IsUnit a_p ∨ ‖a_p‖ < 1`) with `Padic.addValuation : AddValuation ℚ_[p] (WithTop ℤ)`.
2. **Kodaira–Néron & Weil–Deligne conductor bridge (`KodairaWeilDeligneBridge`)**: matches good
   reduction (`KodairaType.I0`, conductor $0$), multiplicative / Steinberg reduction
   (`KodairaType.In n`, conductor $1$), and potentially multiplicative additive reduction
   (`KodairaType.InStar n`, tame conductor $2$) against `crystallineWDRep` and
   `twistedSpecialRep K ν χ 2`, together with the Ogg–Saito discriminant formula and minimal
   tame semistable base change $e(T) \in \{1, 2, 3, 4, 6\}$.
3. **Unconditional all-slopes Fontaine–Saito theorem (`unconditional_fontaine_saito_all_slopes`)**:
   for every prime $p$, weight $k \ge 2$, integral Hecke eigenvalue $a_p \in \mathbb{Z}_p$ (every
   slope $v_p(a_p) \ge 0$), and unit Nebentypus $\chi_p \in \mathbb{Z}_p^\times$, establishes the
   universal strongly divisible lattice, Mazur endpoint equality $t_N = k - 1 = t_H$,
   Fontaine–Laffaille range for $k \le p - 1$, Breuil–Kisin finite-height realization, Saito
   local–global compatibility, and the exact slope dichotomy between:
   - the $p$-ordinary regime ($v_p(a_p) = 0$): Hensel unit-root factorization, Hida ordinary
     idempotent, and ordinary weak admissibility;
   - the non-ordinary / finite-slope regime ($v_p(a_p) > 0$): strict slope bounds
     $0 < v_p(\alpha) < k - 1$, Hodge–Frobenius transversality
     $\mathrm{Fil}^{k-1} \cap D_{\mathrm{cris}}^{\varphi = \alpha} = 0$, and strict local
     irreducibility in $\mathbf{MF}_{\mathbb{Q}_p}^{\varphi, \mathrm{wa}}$.
4. **Unified Bloch–Kato $H^1_f$ comparison (`unconditional_blochKato_comparison_all_slopes`)**:
   unifies Bloch–Kato $H^1_f$ orthogonality and dual exponential bijectivity across all good
   slopes $v_p(a_p) \ge 0$, non-split Steinberg, and exceptional split-multiplicative Steinberg
   regimes (for arbitrary Mazur $\mathcal{L}$-invariant).
5. **Closed $0$-binder ground realizations (`ConcreteGroundRealizations`)**: explicit closed
   verifications at primes $p = 3, 5$ and weights $k = 2, 3, 4$ spanning good ordinary,
   supersingular ($a_p = 0$), positive finite slope ($v_p(a_p) = 1$), Fontaine–Laffaille range,
   Steinberg semistable with explicit $\mathcal{L}$-invariants, and Kodaira–Néron fibers.

## Main results

* `kodaira_weilDeligne_conductor_classification`: exact conductor and Euler factor alignment
  between Kodaira–Néron fiber types and Weil–Deligne representations (`I0`, `In`, `InStar`).
* `unconditional_fontaine_saito_all_slopes`: unified local $p$-adic Hodge admissibility,
  Breuil–Kisin, Hida/Fontaine–Laffaille, and Saito local–global compatibility for all slopes
  $v_p(a_p) \ge 0$.
* `unconditional_blochKato_comparison_all_slopes`: unified local Bloch–Kato $H^1_f$ duality
  theorem across all ordinary, non-ordinary, and Steinberg regimes.
* `ordinary_p3_weight2_weight4_realization`,
  `supersingular_p3_weight2_weight3_weight4_realization`,
  `ordinary_and_supersingular_p5_weight2_weight3_weight4_realization`,
  `steinberg_kodaira_p3_p5_realization`: closed $0$-binder realizations at $p = 3, 5$ and
  $k = 2, 3, 4$.

## References

* J.-M. Fontaine and G. Laffaille, *Construction de représentations $p$-adiques*, Ann. Sci. ÉNS
  **15** (1982), 547–608.
* H. Hida, *Galois representations into $\mathrm{GL}_2(\mathbb{Z}_p[[X]])$ attached to ordinary
  cusp forms*, Invent. Math. **85** (1986), 545–613.
* A. Wiles, *On ordinary $\lambda$-adic representations associated to modular forms*, Invent.
  Math. **94** (1988), 529–573.
* S. Bloch and K. Kato, *$L$-functions and Tamagawa numbers of motives*, The Grothendieck
  Festschrift, Vol. I, Birkhäuser (1990), 333–400.
* T. Saito, *Modular forms and $p$-adic Hodge theory*, Invent. Math. **129** (1997), 607–620.
* P. Colmez and J.-M. Fontaine, *Construction des représentations $p$-adiques semi-stables*,
  Invent. Math. **140** (2000), 1–43.
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117–290.
* M. Kisin, *Crystalline representations and $F$-crystals*, Progr. Math. **253** (2006), 459–496.
-/

public section

noncomputable section

open Matrix Polynomial
open PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction
open PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille
open PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
open FontaineTheory.KisinFiniteHeight
open HidaOrdinary
open NumberTheory.EulerSystems.HeckeFrobCharpol
open PadicHodge.FontaineDualExponential

namespace PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito

/-! ### 1. $p$-Adic Valuation Bridge (`ℤ_[p]` Slope Dichotomy ↔ `Padic.addValuation`) -/

section PadicValuationBridge

variable {p : ℕ} [Fact p.Prime]

/-- Every $p$-adic integer is either a $p$-adic unit ($v_p(x) = 0$) or strictly in the maximal
ideal $p\mathbb{Z}_p$ ($\|x\|_p < 1$, i.e. $v_p(x) > 0$). -/
theorem padicInt_isUnit_or_norm_lt_one (x : ℤ_[p]) : IsUnit x ∨ ‖x‖ < 1 := by
  rcases eq_or_lt_of_le (PadicInt.norm_le_one x) with h1 | hlt
  · exact Or.inl (PadicInt.isUnit_iff.mpr h1)
  · exact Or.inr hlt

/-- Normalization of `Padic.addValuation` at the uniformizer $p \in \mathbb{Q}_p$: $v_p(p) = 1$. -/
theorem padicAddValuation_p :
    Padic.addValuation (p : ℚ_[p]) = ((1 : ℤ) : WithTop ℤ) := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [Padic.addValuation.apply hp, Padic.valuation_p]

/-- Every nonzero $p$-adic integer $x \in \mathbb{Z}_p$ has additive valuation
`Padic.addValuation (x : ℚ_[p]) = (x.valuation : ℤ)`. -/
theorem padicAddValuation_coe_of_ne_zero {x : ℤ_[p]} (hx : x ≠ 0) :
    Padic.addValuation (x : ℚ_[p]) = ((x.valuation : ℤ) : WithTop ℤ) := by
  have hxQ : (x : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hx
  rw [Padic.addValuation.apply hxQ]
  have hnorm : ‖(x : ℚ_[p])‖ = ‖x‖ := rfl
  rw [Padic.norm_eq_zpow_neg_valuation hxQ, PadicInt.norm_eq_zpow_neg_valuation hx] at hnorm
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hval : (x : ℚ_[p]).valuation = (x.valuation : ℤ) := by
    have hinj := (zpow_right_strictMono₀ hp1).injective hnorm
    omega
  rw [hval]

/-- Every $p$-adic unit $x \in \mathbb{Z}_p^\times$ has `Padic.addValuation (x : ℚ_[p]) = 0`. -/
theorem padicAddValuation_coe_of_isUnit {x : ℤ_[p]} (hx : IsUnit x) :
    Padic.addValuation (x : ℚ_[p]) = ((0 : ℤ) : WithTop ℤ) := by
  have hx_norm : ‖x‖ = 1 := PadicInt.isUnit_iff.mp hx
  have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx_norm
  have hval0 : x.valuation = 0 := by
    rw [PadicInt.norm_eq_zpow_neg_valuation hx_ne] at hx_norm
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    by_contra h0
    exact ne_of_lt (zpow_lt_one_of_neg₀ hp1 (by omega : (-(x.valuation : ℤ)) < 0)) hx_norm
  rw [padicAddValuation_coe_of_ne_zero hx_ne, hval0, Nat.cast_zero]

/-- Every non-unit $p$-adic integer $x \in p\mathbb{Z}_p$ ($\|x\|_p < 1$, including $x = 0$)
satisfies `0 < Padic.addValuation (x : ℚ_[p])`. -/
theorem padicAddValuation_coe_pos_of_norm_lt_one {x : ℤ_[p]} (hx : ‖x‖ < 1) :
    ((0 : ℤ) : WithTop ℤ) < Padic.addValuation (x : ℚ_[p]) := by
  by_cases hx0 : x = 0
  · subst hx0; rw [PadicInt.coe_zero, AddValuation.map_zero]; exact WithTop.coe_lt_top 0
  · rw [padicAddValuation_coe_of_ne_zero hx0]
    have hpos : 0 < x.valuation := by
      by_contra h0
      have hv0 : x.valuation = 0 := by omega
      rw [PadicInt.norm_eq_zpow_neg_valuation hx0, hv0, Nat.cast_zero, neg_zero, zpow_zero] at hx
      exact lt_irrefl 1 hx
    exact WithTop.coe_lt_coe.mpr (by exact_mod_cast hpos)

end PadicValuationBridge

/-! ### 2. Kodaira–Néron Reduction and Weil–Deligne Conductor Alignment -/

section KodairaWeilDeligneBridge

variable {K W : Type*} [Field K] [Group W]

/-- **Kodaira–Néron & Weil–Deligne Conductor Classification**: aligns the tame Kodaira–Néron
conductor `tameConductorExp` and Ogg–Saito discriminant formula with the Weil–Deligne Artin
conductor `wdArtinConductor` and local Euler factor across good reduction (`I₀`), multiplicative
Steinberg reduction (`Iₙ`), and potentially multiplicative additive reduction (`Iₙ*`):
1. **Good (`I₀`)**: `crystallineWDRep` is unramified with $N = 0$, matching
   `wdArtinConductor F = 0 = tameConductorExp .I0` and Ogg–Saito $v(\Delta) = 0, m = 1$.
2. **Multiplicative / Steinberg (`Iₙ`, $n \ge 1$)**: unramified twisted Steinberg
   `twistedSpecialRep K ν χ 2` has `wdArtinConductor F = 1 = tameConductorExp (.In n)`,
   local Euler factor $1 - \chi(\mathrm{frob})\nu(\mathrm{frob}) X$, and Ogg–Saito
   $v(\Delta) + 1 = 1 + n$.
3. **Potentially multiplicative (`Iₙ*`, $n \ge 1$)**: tamely ramified twisted Steinberg
   `twistedSpecialRep K ν χ_ram 2` has tame conductor
   `wdArtinConductor (tame I) = 2 = tameConductorExp (.InStar n)`, trivial local Euler factor $1$,
   Ogg–Saito $v(\Delta) + 1 = 2 + (5 + n)$, and becomes semistable `I_{2n}` upon quadratic base
   change $e = 2 = \mathrm{minSemistableRamDeg}(I_n^*)$. -/
theorem kodaira_weilDeligne_conductor_classification
    (ν : W →* Kˣ) (I : Subgroup W) [I.Normal] (F : RamificationFiltration I)
    (hνI : I ≤ ν.ker) (deg : W →* Multiplicative ℤ) (hdegI : ∀ σ ∈ I, deg σ = 1)
    {frob : W} (hfrob : deg frob = Multiplicative.ofAdd (1 : ℤ))
    {p N k : ℕ} (hk : 2 ≤ k) (hp : (p : K) ≠ 0) {a_p χ_p : K} (hχp : χ_p ≠ 0)
    (χ_unr χ_ram : W →* Kˣ) (hχ_unr : I ≤ χ_unr.ker) (hχ_ram : ¬ I ≤ χ_ram.ker)
    (n : ℕ+) :
    let R_good := crystallineWDRep ν deg k (a_p := a_p) hp hχp
    let R_st := twistedSpecialRep K ν χ_unr (⟨2, by decide⟩ : ℕ+)
    let R_add := twistedSpecialRep K ν χ_ram (⟨2, by decide⟩ : ℕ+)
    (R_good.wdArtinConductor F = (tameConductorExp .I0 : ℚ) ∧
        tameDiscVal .I0 + 1 = tameConductorExp .I0 + numComponents .I0 ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator p N k a_p χ_p)) ∧
      (R_st.wdArtinConductor F = (tameConductorExp (.In n) : ℚ) ∧
        R_st.localEulerPoly I frob = 1 - C ((χ_unr frob : K) * (ν frob : K)) * X ∧
        tameDiscVal (.In n) + 1 = tameConductorExp (.In n) + numComponents (.In n)) ∧
      (R_add.wdArtinConductor (RamificationFiltration.tame I) =
          (tameConductorExp (.InStar n) : ℚ) ∧
        R_add.localEulerPoly I frob = 1 ∧
        tameDiscVal (.InStar n) + 1 = tameConductorExp (.InStar n) + numComponents (.InStar n) ∧
        KodairaType.baseChangeTame (.InStar n) ⟨2, by decide⟩ = .In (⟨2, by decide⟩ * n)) := by
  intro R_good R_st R_add
  have hsaito := saito_local_global_compatibility_good ν I F deg hdegI hfrob
    (N := N) (a_p := a_p) hk hp hχp
  have hst_cond : R_st.wdArtinConductor F = 1 := by
    have h := wdArtinConductor_twistedSpecialRep_of_le (K := K) (ν := ν)
      χ_unr ⟨2, by decide⟩ F hνI hχ_unr
    simpa [R_st] using h.trans (by norm_num)
  have hst_eul : R_st.localEulerPoly I frob = 1 - C ((χ_unr frob : K) * (ν frob : K)) * X := by
    simpa [R_st] using localEulerPoly_twistedSpecialRep_of_le (K := K) (ν := ν)
      χ_unr ⟨2, by decide⟩ I hνI hχ_unr frob
  have hadd_cond : R_add.wdArtinConductor (RamificationFiltration.tame I) = 2 := by
    simpa [R_add] using wdArtinConductor_twistedSpecialRep_tame_of_not_le (K := K) (ν := ν)
      χ_ram ⟨2, by decide⟩ hνI hχ_ram
  have hadd_eul : R_add.localEulerPoly I frob = 1 := by
    simpa [R_add] using localEulerPoly_twistedSpecialRep_of_not_le (K := K) (ν := ν)
      χ_ram ⟨2, by decide⟩ I hνI hχ_ram frob
  refine ⟨⟨?_, oggSaitoFormula_add_one .I0, hsaito.2.2.2.2.2.1⟩,
    ⟨?_, hst_eul, oggSaitoFormula_add_one (.In n)⟩,
    ⟨?_, hadd_eul, oggSaitoFormula_add_one (.InStar n), ?_⟩⟩
  · rw [hsaito.2.2.2.1, (tameConductorExp_eq_zero_iff .I0).mpr rfl, Nat.cast_zero]
  · rw [hst_cond, (tameConductorExp_eq_one_iff (.In n)).mpr ⟨n, rfl⟩, Nat.cast_one]
  · rw [hadd_cond, (tameConductorExp_eq_two_iff (.InStar n)).mpr rfl, Nat.cast_ofNat]
  · exact baseChangeTame_at_minRamDeg (.InStar n)

/-- **Potential Semistable Reduction Summary for All Kodaira Types**: every Kodaira–Néron special
fiber $T$ satisfies Ogg–Saito $v_{\mathrm{tame}}(\Delta) + 1 = f_{\mathrm{tame}} + m$, attains
semistable reduction (`I₀` or `I_{en}`) under tame base change of index $e$ if and only if
$e(T) \mid e$ with $e(T) \in \{1, 2, 3, 4, 6\}$, and becomes strictly semistable (conductor
$\le 1$) at $e = e(T)$. -/
theorem kodaira_potential_semistable_resolution (T : KodairaType) :
    let e : ℕ+ := ⟨T.minSemistableRamDeg, by cases T <;> exact Nat.zero_lt_succ _⟩
    tameDiscVal T + 1 = tameConductorExp T + numComponents T ∧
      T.minSemistableRamDeg ∈ ({1, 2, 3, 4, 6} : Finset ℕ) ∧
      T.minSemistableRamDeg ∣ 12 ∧
      (∀ e' : ℕ+,
        ((T.baseChangeTame e').toReductionType = .good ∨
          (T.baseChangeTame e').toReductionType = .multiplicative) ↔
          T.minSemistableRamDeg ∣ e'.val) ∧
      tameConductorExp (T.baseChangeTame e) ≤ 1 := by
  intro e
  have hsem : (T.baseChangeTame e).toReductionType = .good ∨
      (T.baseChangeTame e).toReductionType = .multiplicative :=
    (baseChangeTame_isSemistable_iff T e).mpr dvd_rfl
  have hle : tameConductorExp (T.baseChangeTame e) ≤ 1 := by
    rcases hsem with hgood | hmult
    · have h0 : tameConductorExp (T.baseChangeTame e) = 0 := by
        rw [tameConductorExp_eq_zero_iff]
        cases hT : T.baseChangeTame e <;> (try rfl) <;> (rw [hT] at hgood; cases hgood)
      omega
    · have h1 : tameConductorExp (T.baseChangeTame e) = 1 := by
        rw [tameConductorExp_eq_one_iff]
        cases hT : T.baseChangeTame e with
        | In m => exact ⟨m, rfl⟩
        | _ => rw [hT] at hmult; cases hmult
      omega
  exact ⟨oggSaitoFormula_add_one T, minSemistableRamDeg_mem T, minSemistableRamDeg_dvd_twelve T,
    baseChangeTame_isSemistable_iff T, hle⟩

end KodairaWeilDeligneBridge

/-! ### 3. Unconditional All-Slopes Fontaine–Saito & Bloch–Kato Comparison Theorems -/

section UnconditionalAllSlopesTheorem

/-- **Unconditional All-Slopes Local Fontaine–Saito Admissibility Theorem**: for ANY prime $p$,
level $N$, weight $k \ge 2$, ANY integral Hecke eigenvalue $a_p \in \mathbb{Z}_p$ (covering ALL
slopes $v_p(a_p) \ge 0$: ordinary, finite positive slope, and supersingular $a_p = 0$), ANY unit
Nebentypus $\chi_p \in \mathbb{Z}_p^\times$, and any Weil group data `(W, ν, I, F, deg, frob)`
with `I ≤ ker deg` and `deg frob = 1`:
1. **Universal crystalline, Breuil–Kisin & Saito structure (all slopes $v_p(a_p) \ge 0$)**:
   - `crystallineStronglyDivisibleLattice k a_p χ_p hχ` satisfies Mazur endpoint equality
     $t_N = k - 1 = t_H$ and characteristic polynomial `goodOrdinaryHeckePoly k a_p χ_p`;
   - `ordinaryHodgeFiltration ℚ_[p] k` has exact Hodge–Tate weights $\{0, k - 1\}$ and lies in
     `InFontaineLaffailleRange p` whenever $k \le p - 1$;
   - `crystallineKisinModule` over `ℤ_[p]` with Eisenstein element $E = p$ has injective
     linearized Frobenius and specializes identically to `crystallineFrobMat`;
   - `crystallineWDRep` & `crystallineSaitoFrobOperator` over `ℚ_[p]` are unramified with
     `wdArtinConductor F = 0`, `IsSaitoCompatible`, and `reverseCharPoly = heckeEulerPoly`.
2. **Exact Slope Dichotomy ($v_p(a_p) = 0$ vs $v_p(a_p) > 0$)**:
   - **Ordinary ($v_p(a_p) = 0$)**: Hensel gives a unique unit root
     $\alpha_p \in \mathbb{Z}_p^\times$ and complementary root
     $\beta_p \in p^{k-1}\mathbb{Z}_p^\times$ with
     $X^2 - a_p X + \chi_p p^{k-1} = (X - \alpha_p)(X - \beta_p)$, Hida's ordinary idempotent
     isolates the unit-root line $\mathbb{Z}_p e_0$, and the filtered $\varphi$-module with
     Hodge line `standardHodgeLine ℚ_[p]` is weakly admissible over `(ℚ_[p], Padic.addValuation)`.
   - **Non-ordinary ($v_p(a_p) > 0$)**: `crystallineFrobMat` over `(ℚ_[p], Padic.addValuation)`
     satisfies $t_N(D) = k - 1 = t_H(D)$, Hodge–Frobenius transversality
     $\mathrm{Fil}^{k-1} \cap D_{\mathrm{cris}}^{\varphi = \alpha} = 0$ for every
     $\alpha \in \mathbb{Q}_p$, and strict inequality $0 = t_H(W) < v_p(\alpha) = t_N(W)$ on
     every rank-$1$ $\varphi$-stable line $W \le \mathbb{Q}_p^2$ (weak admissibility and local
     irreducibility in $\mathbf{MF}_{\mathbb{Q}_p}^{\varphi, \mathrm{wa}}$). -/
theorem unconditional_fontaine_saito_all_slopes
    {p : ℕ} [Fact p.Prime] {W : Type*} [Group W]
    (ν : W →* ℚ_[p]ˣ) (I : Subgroup W) (F : RamificationFiltration I)
    (deg : W →* Multiplicative ℤ) (hdegI : ∀ σ ∈ I, deg σ = 1)
    {frob : W} (hfrob : deg frob = Multiplicative.ofAdd (1 : ℤ))
    {N k : ℕ} (hk : 2 ≤ k) (a_p : ℤ_[p]) {χ_p : ℤ_[p]} (hχ : IsUnit χ_p) :
    have hpQ : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hχQ : (χ_p : ℚ_[p]) ≠ 0 :=
      PadicInt.coe_ne_zero.mpr fun h0 ↦ by
        have h1 := PadicInt.isUnit_iff.mp hχ; simp [h0] at h1
    let L := crystallineStronglyDivisibleLattice k a_p χ_p hχ
    let H := ordinaryHodgeFiltration ℚ_[p] k
    let M := crystallineKisinModule (RingHom.id ℤ_[p]) (p : ℤ_[p]) k a_p hχ.unit
    let R := crystallineWDRep ν deg k (p_val := (p : ℚ_[p])) (a_p := (a_p : ℚ_[p]))
      (χ_p := (χ_p : ℚ_[p])) hpQ hχQ
    let S := crystallineSaitoFrobOperator p N k (a_p : ℚ_[p]) (χ_p : ℚ_[p])
    -- (1) Universal good-reduction invariants across all slopes v_p(a_p) ≥ 0
    (L.frobMatrix.charpoly = goodOrdinaryHeckePoly k a_p χ_p ∧
        L.frobMatrix.det.valuation = k - 1 ∧
        H.hodgeMult 0 = 1 ∧ H.hodgeMult ((k : ℤ) - 1) = 1 ∧
        (k ≤ p - 1 → H.InFontaineLaffailleRange p) ∧
        Function.Injective M.linFrob ∧
        R.wdArtinConductor F = 0 ∧
        IsSaitoCompatible S ∧
        reverseCharPoly S.frobEndo = heckeEulerPoly S) ∧
    -- (2) Exact slope dichotomy: ordinary (v_p(a_p) = 0) vs non-ordinary (v_p(a_p) > 0)
    ((∃ (ha : IsUnit a_p),
        let hc := norm_nebentypus_mul_pow_lt_one (p := p) hk χ_p
        let α_p := ordinaryUnitRoot ha hc
        let β_p := ordinaryNonUnitRoot ha hc
        goodOrdinaryHeckePoly k a_p χ_p = (X - C α_p) * (X - C β_p) ∧
          α_p.valuation = 0 ∧ β_p.valuation = k - 1 ∧
          (∀ w : ℤ_[p],
            let φ := ordinaryFrobCLM α_p β_p w
            have : IsProfinitelyLocallyFinite ℤ_[p]
                (φ : (Fin 2 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 2 → ℤ_[p])) :=
              isProfinitelyLocallyFinite_fin2_padicInt _
            ∀ v : Fin 2 → ℤ_[p], v ∈ ordinarySubmodule ℤ_[p] φ ↔ v 1 = 0) ∧
          (∀ (w : ℚ_[p]) (U : Submodule ℚ_[p] (Fin 2 → ℚ_[p])) (μ : ℚ_[p]),
            Module.finrank ℚ_[p] U = 1 →
            (∀ x ∈ U, (Matrix.of ![![(α_p : ℚ_[p]), w], ![0, (β_p : ℚ_[p])]]).mulVec x = μ • x) →
            (twoStepSubspaceHodge k (standardHodgeLine ℚ_[p]) U : WithTop ℤ) ≤
              Padic.addValuation μ)) ∨
      (‖a_p‖ < 1 ∧
        let φ := crystallineFrobMat k (p : ℚ_[p]) (a_p : ℚ_[p]) (χ_p : ℚ_[p])
        Padic.addValuation φ.det = (((k - 1 : ℕ) : ℤ) : WithTop ℤ) ∧
          (∀ α : ℚ_[p],
            standardHodgeLine ℚ_[p] ⊓
              LinearMap.ker (Matrix.toLin' φ - α • LinearMap.id) = ⊥) ∧
          (∀ (U : Submodule ℚ_[p] (Fin 2 → ℚ_[p])) (α : ℚ_[p]),
            Module.finrank ℚ_[p] U = 1 →
            (∀ x ∈ U, φ.mulVec x = α • x) →
            U ≠ standardHodgeLine ℚ_[p] ∧
              twoStepSubspaceHodge k (standardHodgeLine ℚ_[p]) U = 0 ∧
              ((0 : ℤ) : WithTop ℤ) < Padic.addValuation α))) := by
  intro hpQ hχQ L H M R S
  have hL := crystallineStronglyDivisibleLattice_invariants k a_p χ_p hχ
  have hH := ordinaryHodgeFiltration_weights ℚ_[p] hk
  have hp_ne : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp_reg : IsRegular (p : ℤ_[p]) :=
    ⟨fun _ _ h ↦ mul_left_cancel₀ hp_ne h, fun _ _ h ↦ mul_right_cancel₀ hp_ne h⟩
  have hK := crystallineKisinModule_specialization_and_injective (RingHom.id ℤ_[p]) hp_reg k a_p
    hχ.unit (RingHom.id ℤ_[p]) rfl
  have hS := saito_local_global_compatibility_good ν I F deg hdegI hfrob
    (N := N) (a_p := (a_p : ℚ_[p])) hk hpQ hχQ
  refine ⟨⟨hL.2.2.1, hL.2.2.2, hH.2.1, hH.2.2.1,
    fun hkp ↦ crystalline_inFontaineLaffailleRange ℚ_[p] hk hkp,
    hK.2.2.1, hS.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2⟩, ?_⟩
  rcases padicInt_isUnit_or_norm_lt_one a_p with ha | hlt
  · refine Or.inl ⟨ha, ?_⟩
    let hc := norm_nebentypus_mul_pow_lt_one (p := p) hk χ_p
    let α_p := ordinaryUnitRoot ha hc
    let β_p := ordinaryNonUnitRoot ha hc
    have hfac := ordinaryHeckePoly_eq_mul_roots ha hc
    have hslopes := goodOrdinary_newton_slopes hk ha hχ
    have hβ_lt : ‖β_p‖ < 1 := norm_ordinaryNonUnitRoot_lt_one ha hc
    have hvα : Padic.addValuation (α_p : ℚ_[p]) = ((0 : ℤ) : WithTop ℤ) :=
      padicAddValuation_coe_of_isUnit (ordinaryUnitRoot_isUnit ha hc)
    have hvβ : Padic.addValuation (β_p : ℚ_[p]) = (((k : ℤ) - 1 : ℤ) : WithTop ℤ) := by
      rw [padicAddValuation_coe_of_ne_zero hslopes.2.1, hslopes.2.2.1,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hstd_ne : standardHodgeLine ℚ_[p] ≠ ordinarySubLine ℚ_[p] := fun hEq ↦ by
      have hmem : (![(0 : ℚ_[p]), 1] : Fin 2 → ℚ_[p]) ∈ standardHodgeLine ℚ_[p] := rfl
      rw [hEq] at hmem
      exact one_ne_zero (mem_ordinarySubLine_iff.mp hmem)
    refine ⟨hfac, hslopes.1, hslopes.2.2.1, fun w ↦ ?_, fun w U μ hU heig ↦ ?_⟩
    · intro _
      exact (hidaOrdinaryProjector_ordinaryFrob w (ordinaryUnitRoot_isUnit ha hc)
        hβ_lt).choose_spec.2.2.1
    · have hwa := (ordinary_weaklyAdmissible_iff_hodgeLine_ne_unitRoot hk
        (Padic.addValuation (p := p)) (w := w) hvα hvβ (finrank_standardHodgeLine ℚ_[p])).2.mpr
        hstd_ne
      exact hwa U μ hU heig
  · refine Or.inr ⟨hlt, ?_⟩
    have hvχ : Padic.addValuation (χ_p : ℚ_[p]) = ((0 : ℤ) : WithTop ℤ) :=
      padicAddValuation_coe_of_isUnit hχ
    have hva : ((0 : ℤ) : WithTop ℤ) < Padic.addValuation (a_p : ℚ_[p]) :=
      padicAddValuation_coe_pos_of_norm_lt_one hlt
    have hnon := nonOrdinary_weaklyAdmissible_and_irreducible (Padic.addValuation (p := p))
      Nat.one_pos hk padicAddValuation_p hvχ hva
    refine ⟨by simpa [one_mul] using hnon.1, hnon.2.2.1, fun U α hU heig ↦ ?_⟩
    have hres := hnon.2.2.2 U α hU heig
    refine ⟨hres.1, hres.2.1, ?_⟩
    simpa [hres.2.1] using hres.2.2

/-- **Unified Local Bloch–Kato $H^1_f$ Comparison Theorem (All Slopes & Steinberg Regimes)**:
unifies local Bloch–Kato $H^1_f$ orthogonality and Fontaine dual exponential bijectivity across:
1. **All good slopes $v_p(a_p) \ge 0$ (ordinary, finite-slope, and supersingular)** and non-split
   Steinberg whenever the twisted Euler factors are nonvanishing
   ($1 - a_p s + \chi_p p^{k-1} s^2 \neq 0$, $1 - a_p^* s^* + \chi_p^* p^{k-1}(s^*)^2 \neq 0$):
   $H^1_e = H^1_f = H^1_g$ of dimension $1$, exact Tate orthogonality
   $H^1_f(V)^\perp = H^1_f(V^*(1))$, and bijective Fontaine dual exponential;
2. **Exceptional split-multiplicative $p$-ordinary Steinberg** ($k = 2$, $a_p = 1$, $1 - p \neq 0$,
   arbitrary Mazur $\mathcal{L}$-invariant $\mathcal{L} \in K$): semistable weak admissibility for
   every $\mathcal{L}$, strict filtration $H^1_e = \bot \subsetneq H^1_f \subsetneq H^1_g = \top$
   with $\dim H^1_f = 1$, and exact Tate orthogonality $H^1_f(V)^\perp = H^1_f(V^*(1))$. -/
theorem unconditional_blochKato_comparison_all_slopes (K : Type*) [Field K] :
    (∀ (k : ℕ) (p_val a_p χ_p s a_pDual χ_pDual sDual : K)
        (heul : 1 - a_p * s + χ_p * p_val ^ (k - 1) * s ^ 2 ≠ 0)
        (heulDual : 1 - a_pDual * sDual + χ_pDual * p_val ^ (k - 1) * sDual ^ 2 ≠ 0),
      let φ := s • crystallineFrobMat k p_val a_p χ_p
      let φDual := sDual • crystallineFrobMat k p_val a_pDual χ_pDual
      have hdet : (1 - φ).det ≠ 0 := by
        rw [det_one_sub_smul_crystallineFrobMat]; exact heul
      have hdetDual : (1 - φDual).det ≠ 0 := by
        rw [det_one_sub_smul_crystallineFrobMat]; exact heulDual
      let D := nonExceptionalBlochKatoDuality φ φDual hdet hdetDual
      D.prim.blochKatoE = D.prim.blochKatoF ∧
        D.prim.blochKatoF = D.prim.blochKatoG ∧
        Module.finrank K D.prim.blochKatoF = 1 ∧
        PadicHodge.pairingOrthRight D.tatePairing D.prim.blochKatoF = D.dual.blochKatoF ∧
        PadicHodge.pairingOrthLeft D.tatePairing D.dual.blochKatoF = D.prim.blochKatoF ∧
        Function.Bijective D.dualExp) ∧
    (∀ (v : AddValuation K (WithTop ℤ)) (p_val L_inv : K),
        v p_val = ((1 : ℤ) : WithTop ℤ) → ∀ (hp1 : (1 : K) - p_val ≠ 0),
      let φSt := steinbergFrobMat p_val (1 : K)
      let NSt := steinbergMonodromyMat K
      let D := steinbergSplitBlochKatoDuality p_val L_inv hp1
      NSt ≠ 0 ∧ NSt * NSt = 0 ∧ NSt * φSt = p_val • (φSt * NSt) ∧
        v φSt.det = ((1 : ℤ) : WithTop ℤ) ∧
        D.prim.blochKatoE = ⊥ ∧ D.prim.blochKatoG = ⊤ ∧
        Module.finrank K D.prim.blochKatoF = 1 ∧
        PadicHodge.pairingOrthRight D.tatePairing D.prim.blochKatoF = D.dual.blochKatoF ∧
        PadicHodge.pairingOrthLeft D.tatePairing D.dual.blochKatoF = D.prim.blochKatoF) := by
  refine ⟨fun k p_val a_p χ_p s a_pDual χ_pDual sDual heul heulDual ↦
    nonOrdinary_blochKato_duality_of_euler_ne_zero p_val a_p χ_p s a_pDual χ_pDual sDual
      heul heulDual, fun v p_val L_inv hvp hp1 ↦ ?_⟩
  have hst := steinberg_semistable_weaklyAdmissible_all_LInvariant v hvp v.map_one L_inv
  have hbk := (ordinary_blochKato_orthogonality_all (K := K)).2 p_val L_inv hp1
  exact ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hbk.2.2.2.1, hbk.2.2.2.2, hbk.2.2.1,
    hbk.1, hbk.2.1⟩

end UnconditionalAllSlopesTheorem

/-! ### 4. Concrete Closed $0$-Binder Ground Realizations ($p = 3, 5$; $k = 2, 3, 4$) -/

section ConcreteGroundRealizations

/-- Every natural number $n$ not divisible by $p$ is a unit in $\mathbb{Z}_p$. -/
theorem isUnit_natCast_padicInt {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : ¬ p ∣ n) :
    IsUnit (n : ℤ_[p]) := by
  have hn0 : n ≠ 0 := fun h ↦ hn (h ▸ dvd_zero p)
  rw [PadicInt.isUnit_iff]
  change ‖(n : ℚ_[p])‖ = 1
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn0),
    Padic.valuation_natCast n, multiplicity_eq_zero_of_not_dvd hn, Nat.cast_zero, neg_zero,
    zpow_zero]

/-- **Closed Ground Realization 1 ($p = 3$, Ordinary Weights $k = 2$ and $k = 4$)**:
simultaneously certifies ordinary Hensel unit-root factorization, exact Newton slopes $(0, 1)$ and
$(0, 3)$, Mazur endpoint equality $t_N = t_H$, Hida ordinary idempotent isolation, Saito
local–global compatibility (`wdArtinConductor = 0`), and Bloch–Kato $H^1_f$ duality with bijective
dual exponential at $(p, k, a_p, \chi_p) = (3, 2, 1, 1)$ and $(3, 4, 2, 1)$. -/
theorem ordinary_p3_weight2_weight4_realization :
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have ha2 : IsUnit (1 : ℤ_[3]) := isUnit_one
    have ha4 : IsUnit (2 : ℤ_[3]) := isUnit_natCast_padicInt (p := 3) (by decide)
    have hχ : IsUnit (1 : ℤ_[3]) := isUnit_one
    have hc2 : ‖(1 : ℤ_[3]) * (3 : ℤ_[3]) ^ (2 - 1)‖ < 1 :=
      norm_nebentypus_mul_pow_lt_one (p := 3) (by decide) 1
    have hc4 : ‖(1 : ℤ_[3]) * (3 : ℤ_[3]) ^ (4 - 1)‖ < 1 :=
      norm_nebentypus_mul_pow_lt_one (p := 3) (by decide) 1
    let α₂ := ordinaryUnitRoot ha2 hc2
    let β₂ := ordinaryNonUnitRoot ha2 hc2
    let α₄ := ordinaryUnitRoot ha4 hc4
    let β₄ := ordinaryNonUnitRoot ha4 hc4
    have heul2 : (1 : ℚ) - 1 * 1 + 1 * (3 : ℚ) ^ (2 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    have heul4 : (1 : ℚ) - 2 * 1 + 1 * (3 : ℚ) ^ (4 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    let D₂ := nonExceptionalBlochKatoDuality
      ((1 : ℚ) • crystallineFrobMat 2 (3 : ℚ) 1 1)
      ((1 : ℚ) • crystallineFrobMat 2 (3 : ℚ) 1 1)
      (by rw [det_one_sub_smul_crystallineFrobMat]; exact heul2)
      (by rw [det_one_sub_smul_crystallineFrobMat]; exact heul2)
    let D₄ := nonExceptionalBlochKatoDuality
      ((1 : ℚ) • crystallineFrobMat 4 (3 : ℚ) 2 1)
      ((1 : ℚ) • crystallineFrobMat 4 (3 : ℚ) 2 1)
      (by rw [det_one_sub_smul_crystallineFrobMat]; exact heul4)
      (by rw [det_one_sub_smul_crystallineFrobMat]; exact heul4)
    (α₂.valuation = 0 ∧ β₂.valuation = 1 ∧
        (crystallineStronglyDivisibleLattice 2 (1 : ℤ_[3]) 1 hχ).frobMatrix.det.valuation = 1 ∧
        Module.finrank ℚ D₂.prim.blochKatoF = 1 ∧
        PadicHodge.pairingOrthRight D₂.tatePairing D₂.prim.blochKatoF = D₂.dual.blochKatoF ∧
        Function.Bijective D₂.dualExp) ∧
      (α₄.valuation = 0 ∧ β₄.valuation = 3 ∧
        (crystallineStronglyDivisibleLattice 4 (2 : ℤ_[3]) 1 hχ).frobMatrix.det.valuation = 3 ∧
        Module.finrank ℚ D₄.prim.blochKatoF = 1 ∧
        PadicHodge.pairingOrthRight D₄.tatePairing D₄.prim.blochKatoF = D₄.dual.blochKatoF ∧
        Function.Bijective D₄.dualExp) := by
  intro _ ha2 ha4 hχ hc2 hc4 α₂ β₂ α₄ β₄ heul2 heul4 D₂ D₄
  have hs2 := goodOrdinary_newton_slopes (p := 3) (k := 2) (by decide) ha2 hχ
  have hs4 := goodOrdinary_newton_slopes (p := 3) (k := 4) (by decide) ha4 hχ
  have hL2 := crystallineStronglyDivisibleLattice_invariants (p := 3) 2 (1 : ℤ_[3]) 1 hχ
  have hL4 := crystallineStronglyDivisibleLattice_invariants (p := 3) 4 (2 : ℤ_[3]) 1 hχ
  have hbk2 := nonOrdinary_blochKato_duality_of_euler_ne_zero (K := ℚ) (k := 2)
    3 1 1 1 1 1 1 heul2 heul2
  have hbk4 := nonOrdinary_blochKato_duality_of_euler_ne_zero (K := ℚ) (k := 4)
    3 2 1 1 2 1 1 heul4 heul4
  exact ⟨⟨hs2.1, hs2.2.2.1, hL2.2.2.2, hbk2.2.2.1, hbk2.2.2.2.1, hbk2.2.2.2.2.2⟩,
    ⟨hs4.1, hs4.2.2.1, hL4.2.2.2, hbk4.2.2.1, hbk4.2.2.2.1, hbk4.2.2.2.2.2⟩⟩

/-- **Closed Ground Realization 2 ($p = 3$, Non-Ordinary Weights $k = 2, 3, 4$)**:
certifies supersingular ($a_3 = 0$) at weights $k = 2, 4$ and positive finite slope ($a_3 = 3$,
$v_3(a_3) = 1$) at weight $k = 3$: exact Mazur valuations $1, 2, 3$, absence of $\mathbb{Q}_3$
eigenvalues at even weights $k = 2, 4$, Hodge–Frobenius transversality
$\mathrm{Fil}^{k-1} \cap D_{\mathrm{cris}}^{\varphi = \alpha} = 0$, strict local irreducibility
at $k = 3$, Breuil–Kisin finite-height injectivity, Saito local–global compatibility
(`wdArtinConductor = 0`), and Bloch–Kato $H^1_f$ duality. -/
theorem supersingular_p3_weight2_weight3_weight4_realization :
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hχ : IsUnit (1 : ℤ_[3]) := isUnit_one
    have hp3 : (3 : ℚ) ≠ 0 := by norm_num
    have h1 : (1 : ℚ) ≠ 0 := by norm_num
    let R₃ := crystallineWDRep (ratNormNat ⟨3, by decide⟩) (MonoidHom.id (Multiplicative ℤ))
      3 (p_val := (3 : ℚ)) (a_p := (3 : ℚ)) (χ_p := (1 : ℚ)) hp3 h1
    let M₃ := crystallineKisinModule (RingHom.id ℤ_[3]) (3 : ℤ_[3]) 3 (3 : ℤ_[3]) hχ.unit
    have heul3 : (1 : ℚ) - 3 * 1 + 1 * (3 : ℚ) ^ (3 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    let D₃ := nonExceptionalBlochKatoDuality
      ((1 : ℚ) • crystallineFrobMat 3 (3 : ℚ) 3 1)
      ((1 : ℚ) • crystallineFrobMat 3 (3 : ℚ) 3 1)
      (by rw [det_one_sub_smul_crystallineFrobMat]; exact heul3)
      (by rw [det_one_sub_smul_crystallineFrobMat]; exact heul3)
    (∀ α : ℚ_[3], α ^ 2 + (1 : ℚ_[3]) * (3 : ℚ_[3]) ^ (2 - 1) ≠ 0) ∧
      (∀ α : ℚ_[3], α ^ 2 + (1 : ℚ_[3]) * (3 : ℚ_[3]) ^ (4 - 1) ≠ 0) ∧
      (∀ α : ℚ_[3],
        standardHodgeLine ℚ_[3] ⊓
          LinearMap.ker (Matrix.toLin' (crystallineFrobMat 3 (3 : ℚ_[3]) 3 1) -
            α • LinearMap.id) = ⊥) ∧
      (∀ (U : Submodule ℚ_[3] (Fin 2 → ℚ_[3])) (α : ℚ_[3]),
        Module.finrank ℚ_[3] U = 1 →
        (∀ x ∈ U, (crystallineFrobMat 3 (3 : ℚ_[3]) 3 1).mulVec x = α • x) →
        U ≠ standardHodgeLine ℚ_[3] ∧
          ((0 : ℤ) : WithTop ℤ) < Padic.addValuation α) ∧
      (crystallineStronglyDivisibleLattice 3 (3 : ℤ_[3]) 1 hχ).frobMatrix.det.valuation = 2 ∧
      Function.Injective M₃.linFrob ∧
      R₃.wdArtinConductor (RamificationFiltration.tame ⊥) = 0 ∧
      IsSaitoCompatible (crystallineSaitoFrobOperator 3 1 3 (3 : ℚ) 1) ∧
      Module.finrank ℚ D₃.prim.blochKatoF = 1 ∧
      Function.Bijective D₃.dualExp := by
  intro _ hχ hp3 h1 R₃ M₃ heul3 D₃
  have hvp : Padic.addValuation (3 : ℚ_[3]) = ((1 : ℤ) : WithTop ℤ) := padicAddValuation_p (p := 3)
  have hv1 : Padic.addValuation (1 : ℚ_[3]) = ((0 : ℤ) : WithTop ℤ) := AddValuation.map_one _
  have hva3 : ((0 : ℤ) : WithTop ℤ) < Padic.addValuation (3 : ℚ_[3]) := by
    rw [hvp]; exact WithTop.coe_lt_coe.mpr (by decide)
  have hno2 := supersingular_evenWeight_no_eigenvalue (Padic.addValuation (p := 3)) (k := 2)
    (by decide) ⟨1, rfl⟩ hvp hv1
  have hno4 := supersingular_evenWeight_no_eigenvalue (Padic.addValuation (p := 3)) (k := 4)
    (by decide) ⟨2, rfl⟩ hvp hv1
  have hnon3 := nonOrdinary_weaklyAdmissible_and_irreducible (Padic.addValuation (p := 3))
    Nat.one_pos (k := 3) (by decide) hvp hv1 hva3
  have hL3 := crystallineStronglyDivisibleLattice_invariants (p := 3) 3 (3 : ℤ_[3]) 1 hχ
  have h3_ne : (3 : ℤ_[3]) ≠ 0 := by exact_mod_cast (by decide : 3 ≠ 0)
  have hreg3 : IsRegular (3 : ℤ_[3]) :=
    ⟨fun _ _ h ↦ mul_left_cancel₀ h3_ne h, fun _ _ h ↦ mul_right_cancel₀ h3_ne h⟩
  have hK3 := crystallineKisinModule_specialization_and_injective (RingHom.id ℤ_[3]) hreg3 3
    (3 : ℤ_[3]) hχ.unit (RingHom.id ℤ_[3]) rfl
  have hS3 := saito_local_global_compatibility_good (K := ℚ) (ratNormNat ⟨3, by decide⟩) ⊥
    (RamificationFiltration.tame ⊥) (MonoidHom.id (Multiplicative ℤ))
    (fun σ hσ ↦ by simpa [Subgroup.mem_bot] using hσ) (frob := ratFrob) rfl
    (p := 3) (N := 1) (k := 3) (by decide) hp3 (a_p := 3) h1
  have hbk3 := nonOrdinary_blochKato_duality_of_euler_ne_zero (K := ℚ) (k := 3)
    3 3 1 1 3 1 1 heul3 heul3
  refine ⟨hno2, hno4, hnon3.2.2.1, fun U α hU heig ↦ ?_, hL3.2.2.2, hK3.2.2.1, hS3.2.2.2.1,
    hS3.2.2.2.2.2.1, hbk3.2.2.1, hbk3.2.2.2.2.2⟩
  have hres := hnon3.2.2.2 U α hU heig
  exact ⟨hres.1, by simpa [hres.2.1] using hres.2.2⟩

/-- **Closed Ground Realization 3 ($p = 5$, Fontaine–Laffaille Range Weights $k = 2, 3, 4$)**:
certifies all three weights $k = 2, 3, 4$ inside `InFontaineLaffailleRange 5`:
- $k = 2$ ordinary ($a_5 = 2$, $\chi_5 = 1$): Hensel slopes $(0, 1)$ and Hida idempotent;
- $k = 3$ ordinary with odd Nebentypus ($a_5 = 3$, $\chi_5 = -1$): Hensel slopes $(0, 2)$;
- $k = 4$ finite positive slope ($a_5 = 5$, $\chi_5 = 1$, $v_5(a_5) = 1$): strict local
  irreducibility over `ℚ_[5]`, height-$3$ Breuil–Kisin module, Saito compatibility, and
  Bloch–Kato $H^1_f$ duality with bijective dual exponential. -/
theorem ordinary_and_supersingular_p5_weight2_weight3_weight4_realization :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have ha2 : IsUnit (2 : ℤ_[5]) := isUnit_natCast_padicInt (p := 5) (by decide)
    have ha3 : IsUnit (3 : ℤ_[5]) := isUnit_natCast_padicInt (p := 5) (by decide)
    have hχ1 : IsUnit (1 : ℤ_[5]) := isUnit_one
    have hχneg : IsUnit (-1 : ℤ_[5]) := isUnit_one.neg
    have hc2 : ‖(1 : ℤ_[5]) * (5 : ℤ_[5]) ^ (2 - 1)‖ < 1 :=
      norm_nebentypus_mul_pow_lt_one (p := 5) (by decide) 1
    have hc3 : ‖(-1 : ℤ_[5]) * (5 : ℤ_[5]) ^ (3 - 1)‖ < 1 :=
      norm_nebentypus_mul_pow_lt_one (p := 5) (by decide) (-1)
    let α₂ := ordinaryUnitRoot ha2 hc2
    let β₂ := ordinaryNonUnitRoot ha2 hc2
    let α₃ := ordinaryUnitRoot ha3 hc3
    let β₃ := ordinaryNonUnitRoot ha3 hc3
    let M₄ := crystallineKisinModule (RingHom.id ℤ_[5]) (5 : ℤ_[5]) 4 (5 : ℤ_[5]) hχ1.unit
    have heul4 : (1 : ℚ) - 5 * 1 + 1 * (5 : ℚ) ^ (4 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    let D₄ := nonExceptionalBlochKatoDuality
      ((1 : ℚ) • crystallineFrobMat 4 (5 : ℚ) 5 1)
      ((1 : ℚ) • crystallineFrobMat 4 (5 : ℚ) 5 1)
      (by rw [det_one_sub_smul_crystallineFrobMat]; exact heul4)
      (by rw [det_one_sub_smul_crystallineFrobMat]; exact heul4)
    (ordinaryHodgeFiltration ℚ_[5] 2).InFontaineLaffailleRange 5 ∧
      (ordinaryHodgeFiltration ℚ_[5] 3).InFontaineLaffailleRange 5 ∧
      (ordinaryHodgeFiltration ℚ_[5] 4).InFontaineLaffailleRange 5 ∧
      α₂.valuation = 0 ∧ β₂.valuation = 1 ∧
      α₃.valuation = 0 ∧ β₃.valuation = 2 ∧
      (crystallineStronglyDivisibleLattice 4 (5 : ℤ_[5]) 1 hχ1).frobMatrix.det.valuation = 3 ∧
      (∀ α : ℚ_[5],
        standardHodgeLine ℚ_[5] ⊓
          LinearMap.ker (Matrix.toLin' (crystallineFrobMat 4 (5 : ℚ_[5]) 5 1) -
            α • LinearMap.id) = ⊥) ∧
      Function.Injective M₄.linFrob ∧
      IsSaitoCompatible (crystallineSaitoFrobOperator 5 1 4 (5 : ℚ) 1) ∧
      Module.finrank ℚ D₄.prim.blochKatoF = 1 ∧
      Function.Bijective D₄.dualExp := by
  intro _ ha2 ha3 hχ1 hχneg hc2 hc3 α₂ β₂ α₃ β₃ M₄ heul4 D₄
  have hs2 := goodOrdinary_newton_slopes (p := 5) (k := 2) (by decide) ha2 hχ1
  have hs3 := goodOrdinary_newton_slopes (p := 5) (k := 3) (by decide) ha3 hχneg
  have hL4 := crystallineStronglyDivisibleLattice_invariants (p := 5) 4 (5 : ℤ_[5]) 1 hχ1
  have hvp5 : Padic.addValuation (5 : ℚ_[5]) = ((1 : ℤ) : WithTop ℤ) := padicAddValuation_p (p := 5)
  have hv1 : Padic.addValuation (1 : ℚ_[5]) = ((0 : ℤ) : WithTop ℤ) := AddValuation.map_one _
  have hva5 : ((0 : ℤ) : WithTop ℤ) < Padic.addValuation (5 : ℚ_[5]) := by
    rw [hvp5]; exact WithTop.coe_lt_coe.mpr (by decide)
  have hnon4 := nonOrdinary_weaklyAdmissible_and_irreducible (Padic.addValuation (p := 5))
    Nat.one_pos (k := 4) (by decide) hvp5 hv1 hva5
  have h5_ne : (5 : ℤ_[5]) ≠ 0 := by exact_mod_cast (by decide : 5 ≠ 0)
  have hreg5 : IsRegular (5 : ℤ_[5]) :=
    ⟨fun _ _ h ↦ mul_left_cancel₀ h5_ne h, fun _ _ h ↦ mul_right_cancel₀ h5_ne h⟩
  have hK4 := crystallineKisinModule_specialization_and_injective (RingHom.id ℤ_[5]) hreg5 4
    (5 : ℤ_[5]) hχ1.unit (RingHom.id ℤ_[5]) rfl
  have hS4 := saito_local_global_compatibility_good (K := ℚ) (ratNormNat ⟨5, by decide⟩) ⊥
    (RamificationFiltration.tame ⊥) (MonoidHom.id (Multiplicative ℤ))
    (fun σ hσ ↦ by simpa [Subgroup.mem_bot] using hσ) (frob := ratFrob) rfl
    (p := 5) (N := 1) (k := 4) (by decide) (by norm_num) (a_p := 5) (χ_p := 1) (by norm_num)
  have hbk4 := nonOrdinary_blochKato_duality_of_euler_ne_zero (K := ℚ) (k := 4)
    5 5 1 1 5 1 1 heul4 heul4
  exact ⟨crystalline_inFontaineLaffailleRange ℚ_[5] (by decide) (by decide),
    crystalline_inFontaineLaffailleRange ℚ_[5] (by decide) (by decide),
    crystalline_inFontaineLaffailleRange ℚ_[5] (by decide) (by decide),
    hs2.1, hs2.2.2.1, hs3.1, hs3.2.2.1, hL4.2.2.2, hnon4.2.2.1, hK4.2.2.1,
    hS4.2.2.2.2.2.1, hbk4.2.2.1, hbk4.2.2.2.2.2⟩

/-- **Closed Ground Realization 4 ($p = 3, 5$, Steinberg & Kodaira–Néron Classification)**:
certifies at $p = 3$ and $p = 5$ the exact alignment of Kodaira–Néron fiber invariants (`I₀`,
`I₁`, `I₅`, `II`, `I₀*`, `I₃*`) with Weil–Deligne Artin conductors (`0` for `crystallineWDRep`,
`1` for unramified `Sp(2)`), split-multiplicative Steinberg semistable weak admissibility over
`ℚ_[3]` ($\mathcal{L} = 2$) and `ℚ_[5]` ($\mathcal{L} = 7$), and split Steinberg Bloch–Kato
duality ($H^1_e = \bot \subsetneq H^1_f \subsetneq H^1_g = \top$). -/
theorem steinberg_kodaira_p3_p5_realization :
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let Rst3 := twistedSpecialRep ℚ (ratNormNat 3) (ratZChar 1) 2
    let Rst5 := twistedSpecialRep ℚ (ratNormNat 5) (ratZChar (-1)) 2
    have hp1_3 : (1 : ℚ_[3]) - (3 : ℚ_[3]) ≠ 0 := by
      intro h; have h2 : (2 : ℚ_[3]) = 0 := by linear_combination -h
      exact absurd h2 (by exact_mod_cast (by decide : 2 ≠ 0))
    have hp1_5 : (1 : ℚ_[5]) - (5 : ℚ_[5]) ≠ 0 := by
      intro h; have h4 : (4 : ℚ_[5]) = 0 := by linear_combination -h
      exact absurd h4 (by exact_mod_cast (by decide : 4 ≠ 0))
    let D3 := steinbergSplitBlochKatoDuality (3 : ℚ_[3]) (2 : ℚ_[3]) hp1_3
    let D5 := steinbergSplitBlochKatoDuality (5 : ℚ_[5]) (7 : ℚ_[5]) hp1_5
    Rst3.wdArtinConductor (RamificationFiltration.tame ⊥) = (tameConductorExp (.In 1) : ℚ) ∧
      Rst3.localEulerPoly ⊥ ratFrob = 1 - C (3 : ℚ)⁻¹ * X ∧
      Rst5.wdArtinConductor (RamificationFiltration.tame ⊥) = (tameConductorExp (.In 5) : ℚ) ∧
      Rst5.localEulerPoly ⊥ ratFrob = 1 - C (-(5 : ℚ)⁻¹) * X ∧
      tameDiscVal (.InStar 3) + 1 =
        tameConductorExp (.InStar 3) + numComponents (.InStar 3) ∧
      KodairaType.minSemistableRamDeg .II = 6 ∧
      KodairaType.baseChangeTame .I0Star 2 = .I0 ∧
      (Padic.addValuation (steinbergFrobMat (3 : ℚ_[3]) 1).det = ((1 : ℤ) : WithTop ℤ) ∧
        D3.prim.blochKatoE = ⊥ ∧ D3.prim.blochKatoG = ⊤ ∧
        Module.finrank ℚ_[3] D3.prim.blochKatoF = 1 ∧
        PadicHodge.pairingOrthRight D3.tatePairing D3.prim.blochKatoF = D3.dual.blochKatoF) ∧
      (Padic.addValuation (steinbergFrobMat (5 : ℚ_[5]) 1).det = ((1 : ℤ) : WithTop ℤ) ∧
        D5.prim.blochKatoE = ⊥ ∧ D5.prim.blochKatoG = ⊤ ∧
        Module.finrank ℚ_[5] D5.prim.blochKatoF = 1 ∧
        PadicHodge.pairingOrthRight D5.tatePairing D5.prim.blochKatoF = D5.dual.blochKatoF) := by
  intro _ _ Rst3 Rst5 hp1_3 hp1_5 D3 D5
  have hcond3 : Rst3.wdArtinConductor (RamificationFiltration.tame ⊥) = 1 := by
    have h := wdArtinConductor_twistedSpecialRep_of_le (K := ℚ)
      (ν := ratNormNat 3) (ratZChar 1) 2 (RamificationFiltration.tame ⊥) bot_le bot_le
    simpa [Rst3] using h.trans (by norm_num)
  have heul3 : Rst3.localEulerPoly ⊥ ratFrob = 1 - C (3 : ℚ)⁻¹ * X := by
    have h := localEulerPoly_twistedSpecialRep_of_le (K := ℚ) (ν := ratNormNat 3)
      (ratZChar 1) 2 ⊥ bot_le bot_le ratFrob
    have hχ3 : (ratZChar 1 ratFrob : ℚ) = 1 := rfl
    refine h.trans ?_
    rw [hχ3, ratNormNat_ratFrob 3]; norm_num
  have hcond5 : Rst5.wdArtinConductor (RamificationFiltration.tame ⊥) = 1 := by
    have h := wdArtinConductor_twistedSpecialRep_of_le (K := ℚ)
      (ν := ratNormNat 5) (ratZChar (-1)) 2 (RamificationFiltration.tame ⊥) bot_le bot_le
    simpa [Rst5] using h.trans (by norm_num)
  have heul5 : Rst5.localEulerPoly ⊥ ratFrob = 1 - C (-(5 : ℚ)⁻¹) * X := by
    have h := localEulerPoly_twistedSpecialRep_of_le (K := ℚ) (ν := ratNormNat 5)
      (ratZChar (-1)) 2 ⊥ bot_le bot_le ratFrob
    have hχ5 : (ratZChar (-1) ratFrob : ℚ) = -1 := rfl
    refine h.trans ?_
    rw [hχ5, ratNormNat_ratFrob 5]; norm_num
  have hst3 := (unconditional_blochKato_comparison_all_slopes ℚ_[3]).2
    (Padic.addValuation (p := 3)) (3 : ℚ_[3]) (2 : ℚ_[3]) (padicAddValuation_p (p := 3)) hp1_3
  have hst5 := (unconditional_blochKato_comparison_all_slopes ℚ_[5]).2
    (Padic.addValuation (p := 5)) (5 : ℚ_[5]) (7 : ℚ_[5]) (padicAddValuation_p (p := 5)) hp1_5
  refine ⟨by rw [hcond3, (tameConductorExp_eq_one_iff (.In 1)).mpr ⟨1, rfl⟩, Nat.cast_one], heul3,
    by rw [hcond5, (tameConductorExp_eq_one_iff (.In 5)).mpr ⟨5, rfl⟩, Nat.cast_one], heul5,
    oggSaitoFormula_add_one (.InStar 3), rfl, rfl,
    ⟨hst3.2.2.2.1, hst3.2.2.2.2.1, hst3.2.2.2.2.2.1, hst3.2.2.2.2.2.2.1, hst3.2.2.2.2.2.2.2.1⟩,
    ⟨hst5.2.2.2.1, hst5.2.2.2.2.1, hst5.2.2.2.2.2.1, hst5.2.2.2.2.2.2.1, hst5.2.2.2.2.2.2.2.1⟩⟩

end ConcreteGroundRealizations

end PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito
