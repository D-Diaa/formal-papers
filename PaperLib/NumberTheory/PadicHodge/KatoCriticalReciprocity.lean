module

public import PaperLib.NumberTheory.PadicHodge.KatoReciprocity.RankinBettiPairing
public import PaperLib.NumberTheory.PadicHodge.KatoReciprocity.GaussTwistedEuler
public import PaperLib.NumberTheory.PadicHodge.SyntomicModularDifferential

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# Pro-$p$ Modular Tower-Trace Descent and Conditional Reciprocity Formulas

This module formalizes an abstract pro-$p$ norm-compatible tower-trace descent framework and Galois
local $p$-Euler operator identities motivated by Kato's explicit reciprocity law (Theorem 12.5).
Rather than constructing Bloch–Kato dual-exponential maps on $p$-adic Galois cohomology
unconditionally, the main descent theorems (`kato_explicit_reciprocity_ramified` and
`kato_explicit_reciprocity_unramified`) take a base-level identification (`hzm` or `hz₀`) with the
smoothed Betti cup pairing from
`PaperLib.NumberTheory.PadicHodge.KatoReciprocity.RankinBettiPairing` as an explicit hypothesis
and propagate it across all pro-$p$ tower levels $n \ge 1$ under standard Lean axioms:

1. **Pro-$p$ Norm-Compatible Tower Cocycles and Conditional Descent Formulas**:
   * `NumberTheory.KatoCriticalReciprocity.sum_mul_comp_unitsMap_eq_zero_of_not_factorsThrough`:
     character orthogonality against lower-level pullbacks on unit reduction fibers.
   * `NumberTheory.KatoCriticalReciprocity.galoisEulerOperatorAtP`,
     `NumberTheory.KatoCriticalReciprocity.sum_char_mul_galoisEulerOperatorAtP`: Galois local
     $p$-Euler operator $(1 - a_p p^{-r}\sigma_p + \varepsilon(p) p^{k - 1}(p^{-r})^2\sigma_p^2)$
     and its exact character-sum factorization.
   * `NumberTheory.KatoCriticalReciprocity.KatoTowerCocycle`,
     `NumberTheory.KatoCriticalReciprocity.canonicalKatoTowerCocycle`,
     `NumberTheory.KatoCriticalReciprocity.ramifiedWaveKatoTowerCocycle`: abstract norm-compatible
     pro-$p$ tower cocycles (with norm and parity axioms enforced for $n \ge 1$) and constructive
     tame and ramified-wave producers.
   * `NumberTheory.KatoCriticalReciprocity.kato_explicit_reciprocity_ramified`,
     `NumberTheory.KatoCriticalReciprocity.kato_explicit_reciprocity_unramified`,
     `NumberTheory.KatoCriticalReciprocity.kato_explicit_reciprocity_principal_euler`: conditional
     tower-trace descent formulas in the ramified $p^m$-conductor ($1 \le m \le n$) and unramified
     $\chi_p = 1$ Euler-factor regimes, plus the principal-character Euler-factor trace formula.
2. **Abstract Equivariant Non-Vanishing Criterion**:
   * `NumberTheory.KatoCriticalReciprocity.galoisExpStar`,
     `NumberTheory.KatoCriticalReciprocity.regularGaloisRep`,
     `NumberTheory.KatoCriticalReciprocity.evalOneLinear`,
     `NumberTheory.KatoCriticalReciprocity.kato_nonvanishing_iff_criticalRatio_ne_zero`,
     `NumberTheory.KatoCriticalReciprocity.kato_locP_not_mem_ker_expStar`: abstract equivariant
     evaluation map on a $(\mathbb{Z}/M\mathbb{Z})^\times$-representation and non-vanishing
     consequences conditioned on a scalar factorization identity `hrecip`.
3. **Concrete Non-Degenerate Realizations and Sharpness Counterexamples**:
   * `NumberTheory.KatoCriticalReciprocity.legendreDirichletChar`,
     `NumberTheory.KatoCriticalReciprocity.wildLogIndex`,
     `NumberTheory.KatoCriticalReciprocity.wildRamifiedChar`: quadratic Legendre characters and
     deeply ramified conductor-$p^2$ characters via the discrete $p$-adic logarithm index on
     $(\mathbb{Z}/p^2\mathbb{Z})^\times$.
   * `NumberTheory.KatoCriticalReciprocity.realization_weight2_level11_p5_n2`,
     `NumberTheory.KatoCriticalReciprocity.realization_weight4_level5_p7_n2_all_twists`: concrete
     numerical realizations at $(N, k, p) = (11, 2, 5)$ ($n = 1, 2$) and $(5, 4, 7)$ ($n = 2$,
     $r \in \{1, 2, 3\}$) in both unramified and deeply ramified conductor-$p^2$ regimes.
   * `NumberTheory.KatoCriticalReciprocity.sharpness_opposite_parity_vanishes`,
     `NumberTheory.KatoCriticalReciprocity.sharpness_degenerate_smoothing_level14_p5_n2`,
     `NumberTheory.KatoCriticalReciprocity.sharpness_exceptional_zero_euler_vanishes`: sharpness
     counterexamples for opposite Betti parity, degenerate $(c, d)$-smoothing
     $c^{k - 1 - r}\chi(c) = 1$, and local Euler-factor exceptional zeros.

## References

* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), 117–290, Theorems 6.6, 9.7, and 12.5.
* G. Kings, *Eisenstein classes, elliptic Soulé elements and the $\ell$-adic elliptic
  polylogarithm*, London Math. Soc. Lecture Note Ser. 427 (2015), 239–296, §5.
-/

@[expose] public section

open scoped BigOperators
open NumberTheory.RankinBettiPairing
open scoped NumberTheory.RankinBettiPairing
open scoped NumberTheory.RankinBettiPairing.HeckeNewform
open scoped NumberTheory.RankinBettiPairing.PlusMinusSign
open scoped NumberTheory.RankinBettiPairing.PlusMinusPeriods
open scoped NumberTheory.RankinBettiPairing.ModularBettiSymbols
open scoped NumberTheory.KubotaTwistedFactor NumberTheory.KubotaTwistedFactor.TowerModulus
open scoped NumberTheory.GaussTwistedEuler NumberTheory.SyntomicLogKernel
open scoped NumberTheory.SiegelLogResidue NumberTheory.SiegelLogResidue.SmoothingPair
open scoped NumberTheory.SiegelLogDifferential NumberTheory.SyntomicModularDifferential

namespace NumberTheory.KatoCriticalReciprocity

/-! ### 1. Pro-$p$ Norm-Compatible Tower Cocycles and Conditional Descent Formulas -/

section KatoReciprocity

private lemma sum_changeLevel_mul_eq_fiber_trace {E : Type*} [CommRing E] {M₁ M₂ : ℕ}
    [NeZero M₁] [NeZero M₂] (h : M₁ ∣ M₂) (χ₁ : DirichletCharacter E M₁)
    (z : (ZMod M₂)ˣ → E) :
    ∑ u : (ZMod M₂)ˣ, (DirichletCharacter.changeLevel h χ₁) u * z u =
      ∑ v : (ZMod M₁)ˣ, χ₁ v *
        (∑ u ∈ Finset.univ.filter (fun u : (ZMod M₂)ˣ => ZMod.unitsMap h u = v), z u) := by
  have hpart :
      ∑ v : (ZMod M₁)ˣ,
          ∑ u ∈ Finset.univ.filter (fun u : (ZMod M₂)ˣ => ZMod.unitsMap h u = v),
            (DirichletCharacter.changeLevel h χ₁) u * z u =
        ∑ u : (ZMod M₂)ˣ, (DirichletCharacter.changeLevel h χ₁) u * z u :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [← hpart]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  have huv : ZMod.unitsMap h u = v := (Finset.mem_filter.mp hu).2
  have hch : (DirichletCharacter.changeLevel h χ₁) u = χ₁ v := by
    rw [← MulChar.coe_toUnitHom, DirichletCharacter.changeLevel_toUnitHom,
      MonoidHom.comp_apply, huv, MulChar.coe_toUnitHom]
  rw [hch]

/-- Orthogonal annihilation of any lower-level pullback $u \mapsto g(\mathrm{unitsMap}\,h\,u)$
against a Dirichlet character $\chi$ modulo $M_2$ that does not factor through $M_1 \mid M_2$. -/
theorem sum_mul_comp_unitsMap_eq_zero_of_not_factorsThrough {E : Type*} [Field E]
    {M₁ M₂ : ℕ} [NeZero M₂] (h : M₁ ∣ M₂) {χ : DirichletCharacter E M₂}
    (hnot : ¬ χ.FactorsThrough M₁) (g : (ZMod M₁)ˣ → E) :
    ∑ u : (ZMod M₂)ˣ, χ u * g (ZMod.unitsMap h u) = 0 := by
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap h] at hnot
  have hex : ∃ k₀ : (ZMod M₂)ˣ, k₀ ∈ (ZMod.unitsMap h).ker ∧ χ.toUnitHom k₀ ≠ 1 := by
    by_contra hall
    apply hnot
    intro u hu
    by_contra hne
    exact hall ⟨u, hu, hne⟩
  rcases hex with ⟨k₀, hk₀_ker, hk₀_ne⟩
  have hk₀_map : ZMod.unitsMap h k₀ = 1 := MonoidHom.mem_ker.mp hk₀_ker
  have hχk₀ : χ k₀ ≠ 1 := by
    intro h1
    apply hk₀_ne
    ext
    exact (MulChar.coe_toUnitHom χ k₀).trans h1
  set S : E := ∑ u : (ZMod M₂)ˣ, χ u * g (ZMod.unitsMap h u)
  have hbij : ∑ u : (ZMod M₂)ˣ, χ (u * k₀) * g (ZMod.unitsMap h (u * k₀)) = S :=
    Equiv.sum_comp (Equiv.mulRight k₀) (fun u : (ZMod M₂)ˣ => χ u * g (ZMod.unitsMap h u))
  have hscale : ∑ u : (ZMod M₂)ˣ, χ (u * k₀) * g (ZMod.unitsMap h (u * k₀)) = χ k₀ * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [map_mul, map_mul, hk₀_map, mul_one]
    ring
  have heq : χ k₀ * S = S := hscale.symm.trans hbij
  have hdiff : (1 - χ k₀) * S = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]
    exact heq.symm
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hχk₀.symm)

private lemma card_fiber_of_surjective_monoidHom {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq H]
    (φ : G →* H) (hsurj : Function.Surjective φ) (v : H) :
    (Finset.univ.filter (fun u : G => φ u = v)).card = Fintype.card G / Fintype.card H := by
  have hsame : ∀ w : H,
      (Finset.univ.filter (fun u : G => φ u = w)).card =
        (Finset.univ.filter (fun k : G => φ k = 1)).card := by
    intro w
    rcases hsurj w with ⟨u₀, rfl⟩
    refine Finset.card_bij (fun (u : G) _ => u₀⁻¹ * u) ?_
      (fun _ _ _ _ heq => mul_left_cancel heq) ?_
    · intro u hu
      have hφu : φ u = φ u₀ := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, map_inv, hφu, inv_mul_cancel]
    · intro k hk
      have hφk : φ k = 1 := (Finset.mem_filter.mp hk).2
      refine ⟨u₀ * k, ?_, inv_mul_cancel_left u₀ k⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, hφk, mul_one]
  set c₀ : ℕ := (Finset.univ.filter (fun k : G => φ k = 1)).card
  have htot : Fintype.card G = Fintype.card H * c₀ := by
    have hpart : ∑ w : H, (Finset.univ.filter (fun u : G => φ u = w)).card = Fintype.card G := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := φ) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    rw [← hpart, Finset.sum_congr rfl (fun w _ => hsame w), Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  rw [hsame v, htot, Nat.mul_div_right c₀ Fintype.card_pos]

private lemma card_fiber_tower_step {N p n : ℕ} [NeZero N] [Fact p.Prime] (hNp : Nat.Coprime N p)
    (hn : 1 ≤ n) (v : (ZMod (towerModulus N p n))ˣ) :
    (Finset.univ.filter (fun u : (ZMod (towerModulus N p (n + 1)))ˣ =>
      ZMod.unitsMap (towerModulus_dvd_of_le (Nat.le_succ n)) u = v)).card = p := by
  have hp : p.Prime := Fact.out
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hstep : towerModulus N p n ∣ towerModulus N p (n + 1) :=
    towerModulus_dvd_of_le (Nat.le_succ n)
  rw [card_fiber_of_surjective_monoidHom (ZMod.unitsMap hstep) (ZMod.unitsMap_surjective hstep) v,
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    Nat.totient_mul (coprime_tame_prime_pow hNp (n + 1)),
    Nat.totient_mul (coprime_tame_prime_pow hNp n),
    Nat.totient_prime_pow hp (Nat.succ_pos n), Nat.totient_prime_pow hp hn]
  have hpow : p ^ (n + 1 - 1) = p ^ (n - 1) * p := by
    change p ^ n = p ^ (n - 1) * p
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  have hden_pos : 0 < N.totient * (p ^ (n - 1) * (p - 1)) :=
    Nat.mul_pos (Nat.totient_pos.mpr hN)
      (Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt))
  have hmul :
      N.totient * (p ^ (n + 1 - 1) * (p - 1)) =
        (N.totient * (p ^ (n - 1) * (p - 1))) * p := by
    rw [hpow]
    ring
  rw [hmul, Nat.mul_div_cancel_left _ hden_pos]

private lemma card_fiber_tame_step {N p : ℕ} [NeZero N] [Fact p.Prime] (hNp : Nat.Coprime N p)
    (w : (ZMod N)ˣ) :
    (Finset.univ.filter (fun v : (ZMod (towerModulus N p 1))ˣ =>
      ZMod.unitsMap (tame_dvd_towerModulus N p 1) v = w)).card = p - 1 := by
  have hp : p.Prime := Fact.out
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have htame : N ∣ towerModulus N p 1 := tame_dvd_towerModulus N p 1
  rw [card_fiber_of_surjective_monoidHom (ZMod.unitsMap htame) (ZMod.unitsMap_surjective htame) w,
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]
  change (N * p ^ 1).totient / N.totient = p - 1
  rw [pow_one, Nat.totient_mul hNp, Nat.totient_prime hp,
    Nat.mul_div_cancel_left _ (Nat.totient_pos.mpr hN)]

/-- Galois local $p$-Euler operator acting on a tame Galois-indexed class
$z_{\mathrm{tame}} : (\mathbb{Z}/N\mathbb{Z})^\times \to E$ by
$(1 - a_p(f) p^{-r}\sigma_p + \varepsilon(p) p^{k - 1 - 2r}\sigma_p^2) z_{\mathrm{tame}}$. -/
def galoisEulerOperatorAtP {E : Type*} [Field E] {N k p : ℕ}
    (f : HeckeNewform E N k) (hNp : Nat.Coprime N p) (r : ℕ)
    (zTame : (ZMod N)ˣ → E) (w : (ZMod N)ˣ) : E :=
  zTame w - f.coeff p * ((p : E) ^ r)⁻¹ * zTame (w * ZMod.unitOfCoprime p hNp.symm) +
    f.nebentypus p * (p : E) ^ (k - 1) * (((p : E) ^ r)⁻¹) ^ 2 *
      zTame (w * (ZMod.unitOfCoprime p hNp.symm * ZMod.unitOfCoprime p hNp.symm))

@[scoped simp]
theorem galoisEulerOperatorAtP_zero {E : Type*} [Field E] {N k p : ℕ}
    (f : HeckeNewform E N k) (hNp : Nat.Coprime N p) (r : ℕ) (w : (ZMod N)ˣ) :
    galoisEulerOperatorAtP f hNp r (fun _ => 0) w = 0 := by
  simp [galoisEulerOperatorAtP]

/-- Summing $\chi_0(w)$ against `galoisEulerOperatorAtP` over $(\mathbb{Z}/N\mathbb{Z})^\times$
factors out `twistedEulerFactorAtP f χ₀ p r`. -/
theorem sum_char_mul_galoisEulerOperatorAtP {E : Type*} [Field E] {N k p : ℕ} [NeZero N]
    (f : HeckeNewform E N k) (hNp : Nat.Coprime N p) (χ₀ : DirichletCharacter E N) (r : ℕ)
    (zTame : (ZMod N)ˣ → E) :
    ∑ w : (ZMod N)ˣ, χ₀ w * galoisEulerOperatorAtP f hNp r zTame w =
      twistedEulerFactorAtP f χ₀ p r * ∑ w : (ZMod N)ˣ, χ₀ w * zTame w := by
  set up : (ZMod N)ˣ := ZMod.unitOfCoprime p hNp.symm
  have hup_val : (up : ZMod N) = (p : ZMod N) := ZMod.coe_unitOfCoprime p hNp.symm
  have hχ_inv_p : χ₀ ((up⁻¹ : (ZMod N)ˣ) : ZMod N) = χ₀⁻¹ p := by
    have hmul1 : χ₀ (up : ZMod N) * χ₀ ((up⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hup_val] at hmul1
    rw [MulChar.inv_apply_eq_inv']
    exact (inv_eq_of_mul_eq_one_right hmul1).symm
  have hshift1 :
      ∑ w : (ZMod N)ˣ, χ₀ w * zTame (w * up) = χ₀⁻¹ p * ∑ v : (ZMod N)ˣ, χ₀ v * zTame v := by
    have hbij :
        ∑ v : (ZMod N)ˣ, χ₀ (v * up⁻¹) * zTame ((v * up⁻¹) * up) =
          ∑ w : (ZMod N)ˣ, χ₀ w * zTame (w * up) :=
      Equiv.sum_comp (Equiv.mulRight up⁻¹) (fun w : (ZMod N)ˣ => χ₀ w * zTame (w * up))
    rw [← hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [inv_mul_cancel_right, map_mul, hχ_inv_p]
    ring
  have hshift2 :
      ∑ w : (ZMod N)ˣ, χ₀ w * zTame (w * (up * up)) =
        (χ₀⁻¹ p) ^ 2 * ∑ v : (ZMod N)ˣ, χ₀ v * zTame v := by
    have hbij :
        ∑ v : (ZMod N)ˣ, χ₀ (v * (up * up)⁻¹) * zTame ((v * (up * up)⁻¹) * (up * up)) =
          ∑ w : (ZMod N)ˣ, χ₀ w * zTame (w * (up * up)) :=
      Equiv.sum_comp (Equiv.mulRight (up * up)⁻¹)
        (fun w : (ZMod N)ˣ => χ₀ w * zTame (w * (up * up)))
    rw [← hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hinv2 : χ₀ (((up * up)⁻¹ : (ZMod N)ˣ) : ZMod N) = (χ₀⁻¹ p) ^ 2 := by
      rw [mul_inv_rev, Units.val_mul, map_mul, hχ_inv_p, sq]
    rw [inv_mul_cancel_right, map_mul, hinv2]
    ring
  have hexpand :
      ∑ w : (ZMod N)ˣ, χ₀ w * galoisEulerOperatorAtP f hNp r zTame w =
        (∑ w : (ZMod N)ˣ, χ₀ w * zTame w) -
          f.coeff p * ((p : E) ^ r)⁻¹ * (∑ w : (ZMod N)ˣ, χ₀ w * zTame (w * up)) +
          f.nebentypus p * (p : E) ^ (k - 1) * (((p : E) ^ r)⁻¹) ^ 2 *
            (∑ w : (ZMod N)ˣ, χ₀ w * zTame (w * (up * up))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    unfold galoisEulerOperatorAtP
    ring
  rw [hexpand, hshift1, hshift2, twistedEulerFactorAtP_def]
  ring

/-- **Kato's Norm-Compatible Modular Tower Cocycle (`KatoTowerCocycle`)**: a pro-$p$ family of
dual-exponential local evaluations across all tower levels $n \ge 1$ together with a tame
level-$N$ evaluation, satisfying complex-conjugation sign parity, wild pro-$p$ norm compatibility,
and tame-to-$p$ Euler-system norm compatibility. -/
structure KatoTowerCocycle (E : Type*) [Field E] {N k p : ℕ} [NeZero N] [NeZero p]
    (f : HeckeNewform E N k) (hNp : Nat.Coprime N p) (r : ℕ) (s : PlusMinusSign) where
  /-- Tame level-$N$ dual-exponential pairing. -/
  tameClass : (ZMod N)ˣ → E
  /-- Pro-$p$ tower dual-exponential pairings at every level $n \ge 1$. -/
  towerClass : ∀ n : ℕ, (ZMod (towerModulus N p n))ˣ → E
  /-- Complex-conjugation sign equivariance at every tower level $n \ge 1$. -/
  towerClass_neg : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ u : (ZMod (towerModulus N p n))ˣ,
    towerClass n (-u) = s.signScalar E * (-1 : E) ^ (r - 1) * towerClass n u
  /-- Wild pro-$p$ norm compatibility from $N p^{n+1}$ to $N p^n$ for every $n \ge 1$. -/
  wild_norm_step : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ v : (ZMod (towerModulus N p n))ˣ,
    (∑ u ∈ Finset.univ.filter (fun u : (ZMod (towerModulus N p (n + 1)))ˣ =>
        ZMod.unitsMap (towerModulus_dvd_of_le (Nat.le_succ n)) u = v),
      towerClass (n + 1) u) = towerClass n v
  /-- Tame-to-$p$ Euler-factor norm relation from $N p$ down to $N$. -/
  tame_euler_norm : ∀ w : (ZMod N)ˣ,
    (∑ v ∈ Finset.univ.filter (fun v : (ZMod (towerModulus N p 1))ˣ =>
        ZMod.unitsMap (tame_dvd_towerModulus N p 1) v = w),
      towerClass 1 v) = galoisEulerOperatorAtP f hNp r tameClass w

/-- Multi-step pro-$p$ norm compatibility from level $n$ down to any $1 \le m \le n$. -/
theorem KatoTowerCocycle.wild_norm_to_level {E : Type*} [Field E] {N k p : ℕ}
    [NeZero N] [Fact p.Prime] {f : HeckeNewform E N k} {hNp : Nat.Coprime N p}
    {r : ℕ} {s : PlusMinusSign} (Z : KatoTowerCocycle E f hNp r s)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (v : (ZMod (towerModulus N p m))ˣ) :
    (∑ u ∈ Finset.univ.filter (fun u : (ZMod (towerModulus N p n))ˣ =>
        ZMod.unitsMap (towerModulus_dvd_of_le hmn) u = v),
      Z.towerClass n u) = Z.towerClass m v := by
  induction hmn with
  | refl =>
    have hself :
        Finset.univ.filter (fun u : (ZMod (towerModulus N p m))ˣ =>
          ZMod.unitsMap (towerModulus_dvd_of_le (le_refl m)) u = v) = {v} := by
      ext u
      simp [ZMod.unitsMap_self]
    rw [hself, Finset.sum_singleton]
  | @step l hml ih =>
    have hl : 1 ≤ l := le_trans hm hml
    have hstep : towerModulus N p l ∣ towerModulus N p (l + 1) :=
      towerModulus_dvd_of_le (Nat.le_succ l)
    have hlow : towerModulus N p m ∣ towerModulus N p l := towerModulus_dvd_of_le hml
    have hpart :
        ∑ y ∈ Finset.univ.filter (fun y : (ZMod (towerModulus N p l))ˣ =>
            ZMod.unitsMap hlow y = v),
          ∑ u ∈ (Finset.univ.filter (fun u : (ZMod (towerModulus N p (l + 1)))ˣ =>
              ZMod.unitsMap (towerModulus_dvd_of_le (Nat.le_succ_of_le hml)) u = v)).filter
              (fun u => ZMod.unitsMap hstep u = y),
            Z.towerClass (l + 1) u =
          ∑ u ∈ Finset.univ.filter (fun u : (ZMod (towerModulus N p (l + 1)))ˣ =>
              ZMod.unitsMap (towerModulus_dvd_of_le (Nat.le_succ_of_le hml)) u = v),
            Z.towerClass (l + 1) u := by
      refine Finset.sum_fiberwise_of_maps_to (fun u hu => ?_) _
      have huv : ZMod.unitsMap (towerModulus_dvd_of_le (Nat.le_succ_of_le hml)) u = v :=
        (Finset.mem_filter.mp hu).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcomp := DFunLike.congr_fun (ZMod.unitsMap_comp hlow hstep) u
      simpa using hcomp.trans huv
    rw [← hpart, ← ih]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    have hyv : ZMod.unitsMap hlow y = v := (Finset.mem_filter.mp hy).2
    have hfeq :
        (Finset.univ.filter (fun u : (ZMod (towerModulus N p (l + 1)))ˣ =>
            ZMod.unitsMap (towerModulus_dvd_of_le (Nat.le_succ_of_le hml)) u = v)).filter
            (fun u => ZMod.unitsMap hstep u = y) =
          Finset.univ.filter (fun u : (ZMod (towerModulus N p (l + 1)))ˣ =>
            ZMod.unitsMap hstep u = y) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro huy
      have hcomp := DFunLike.congr_fun (ZMod.unitsMap_comp hlow hstep) u
      exact hcomp.symm.trans (by simpa [huy] using hyv)
    rw [hfeq, Z.wild_norm_step hl y]

/-- Full tower-to-tame trace formula for every pro-$p$ tower level $n \ge 1$. -/
theorem KatoTowerCocycle.trace_to_tame {E : Type*} [Field E] {N k p : ℕ}
    [NeZero N] [Fact p.Prime] {f : HeckeNewform E N k} {hNp : Nat.Coprime N p}
    {r : ℕ} {s : PlusMinusSign} (Z : KatoTowerCocycle E f hNp r s)
    {n : ℕ} (hn : 1 ≤ n) (w : (ZMod N)ˣ) :
    (∑ u ∈ Finset.univ.filter (fun u : (ZMod (towerModulus N p n))ˣ =>
        ZMod.unitsMap (tame_dvd_towerModulus N p n) u = w),
      Z.towerClass n u) = galoisEulerOperatorAtP f hNp r Z.tameClass w := by
  have htame1 : N ∣ towerModulus N p 1 := tame_dvd_towerModulus N p 1
  have h1n : towerModulus N p 1 ∣ towerModulus N p n := towerModulus_dvd_of_le hn
  have hpart :
      ∑ v ∈ Finset.univ.filter (fun v : (ZMod (towerModulus N p 1))ˣ =>
          ZMod.unitsMap htame1 v = w),
        ∑ u ∈ (Finset.univ.filter (fun u : (ZMod (towerModulus N p n))ˣ =>
            ZMod.unitsMap (tame_dvd_towerModulus N p n) u = w)).filter
            (fun u => ZMod.unitsMap h1n u = v),
          Z.towerClass n u =
        ∑ u ∈ Finset.univ.filter (fun u : (ZMod (towerModulus N p n))ˣ =>
            ZMod.unitsMap (tame_dvd_towerModulus N p n) u = w),
          Z.towerClass n u := by
    refine Finset.sum_fiberwise_of_maps_to (fun u hu => ?_) _
    have huw : ZMod.unitsMap (tame_dvd_towerModulus N p n) u = w := (Finset.mem_filter.mp hu).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcomp := DFunLike.congr_fun (ZMod.unitsMap_comp htame1 h1n) u
    simpa using hcomp.trans huw
  rw [← hpart, ← Z.tame_euler_norm w]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  have hvw : ZMod.unitsMap htame1 v = w := (Finset.mem_filter.mp hv).2
  have hfeq :
      (Finset.univ.filter (fun u : (ZMod (towerModulus N p n))ˣ =>
          ZMod.unitsMap (tame_dvd_towerModulus N p n) u = w)).filter
          (fun u => ZMod.unitsMap h1n u = v) =
        Finset.univ.filter (fun u : (ZMod (towerModulus N p n))ˣ => ZMod.unitsMap h1n u = v) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro huv
    have hcomp := DFunLike.congr_fun (ZMod.unitsMap_comp htame1 h1n) u
    exact hcomp.symm.trans (by simpa [huv] using hvw)
  rw [hfeq, Z.wild_norm_to_level le_rfl hn v]

/-- **Kato Theorem 12.5 — Ramified Conductor Regime**: for any pro-$p$ tower level $n \ge 1$ and
ramification depth $1 \le m \le n$, summing $\chi(\sigma)$ against `Z.towerClass n` unfolds into
$\mathrm{smoothingFactorCD} \cdot \tau(\chi_m, e_m) \cdot L_{\{p\}}(f, \chi_m^{-1}, r, s) /
\Omega_f^s$. -/
theorem kato_explicit_reciprocity_ramified {E : Type*} [Field E] {N k p : ℕ}
    [NeZero N] [Fact p.Prime] (f : HeckeNewform E N k) (hNp : Nat.Coprime N p)
    {r m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (s : PlusMinusSign)
    (Z : KatoTowerCocycle E f hNp r s)
    (μm : ModularBettiSymbols E (towerModulus N p m) r) (Ω : PlusMinusPeriods E)
    (em : AddChar (ZMod (towerModulus N p m)) E)
    {χm : DirichletCharacter E (towerModulus N p m)} (hχm : χm.IsPrimitive)
    (c d : ℕ) (hc : c.Coprime (towerModulus N p n)) (hd : d.Coprime (towerModulus N p n))
    (hzm : Z.towerClass m =
      μm.smoothedCupPairing (k := k) f.nebentypus Ω em c d
        (hc.coprime_dvd_right (towerModulus_dvd_of_le hmn))
        (hd.coprime_dvd_right (towerModulus_dvd_of_le hmn)) s) :
    let χ : DirichletCharacter E (towerModulus N p n) :=
      DirichletCharacter.changeLevel (towerModulus_dvd_of_le hmn) χm
    ∑ σ : (ZMod (towerModulus N p n))ˣ, χ σ * Z.towerClass n σ =
      smoothingFactorCD f.nebentypus χ k r c d * gaussSum χm em *
        μm.algebraicCriticalRatio Ω χm s := by
  intro χ
  rw [sum_changeLevel_mul_eq_fiber_trace (towerModulus_dvd_of_le hmn) χm (Z.towerClass n)]
  have htrace :
      ∑ v : (ZMod (towerModulus N p m))ˣ, χm v *
          (∑ u ∈ Finset.univ.filter (fun u : (ZMod (towerModulus N p n))ˣ =>
              ZMod.unitsMap (towerModulus_dvd_of_le hmn) u = v), Z.towerClass n u) =
        ∑ v : (ZMod (towerModulus N p m))ˣ, χm v * Z.towerClass m v := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Z.wild_norm_to_level hm hmn v]
  rw [htrace, hzm,
    rankinPetersson_cupProduct_unfolding f.nebentypus μm Ω em hχm c d
      (hc.coprime_dvd_right (towerModulus_dvd_of_le hmn))
      (hd.coprime_dvd_right (towerModulus_dvd_of_le hmn)) s,
    ← smoothingFactorCD_changeLevel (towerModulus_dvd_of_le hmn) f.nebentypus χm k r hc hd]

/-- **Kato Theorem 12.5 — Unramified $\chi_p = 1$ Euler-Factor Regime**: for EVERY pro-$p$ tower
level $n \ge 1$ and any character $\chi = \mathrm{changeLevel}\,\chi_0$ with $\chi_p = 1$, summing
$\chi(\sigma)$ against `Z.towerClass n` produces `twistedEulerFactorAtP f χ₀ p r` times the
$(c, d)$-smoothing factor, tame Gauss sum, and critical $L$-ratio. -/
theorem kato_explicit_reciprocity_unramified {E : Type*} [Field E] {N k p : ℕ}
    [NeZero N] [Fact p.Prime] (f : HeckeNewform E N k) (hNp : Nat.Coprime N p)
    {r n : ℕ} (hn : 1 ≤ n) (s : PlusMinusSign)
    (Z : KatoTowerCocycle E f hNp r s)
    (μ₀ : ModularBettiSymbols E N r) (Ω : PlusMinusPeriods E)
    (e₀ : AddChar (ZMod N) E)
    {χ₀ : DirichletCharacter E N} (hχ₀ : χ₀.IsPrimitive)
    (c d : ℕ) (hc : c.Coprime (towerModulus N p n)) (hd : d.Coprime (towerModulus N p n))
    (hz₀ : Z.tameClass =
      μ₀.smoothedCupPairing (k := k) f.nebentypus Ω e₀ c d
        (hc.coprime_dvd_right (tame_dvd_towerModulus N p n))
        (hd.coprime_dvd_right (tame_dvd_towerModulus N p n)) s) :
    let χ : DirichletCharacter E (towerModulus N p n) :=
      DirichletCharacter.changeLevel (tame_dvd_towerModulus N p n) χ₀
    ∑ σ : (ZMod (towerModulus N p n))ˣ, χ σ * Z.towerClass n σ =
      smoothingFactorCD f.nebentypus χ k r c d * gaussSum χ₀ e₀ *
        twistedEulerFactorAtP f χ₀ p r * μ₀.algebraicCriticalRatio Ω χ₀ s := by
  intro χ
  rw [sum_changeLevel_mul_eq_fiber_trace (tame_dvd_towerModulus N p n) χ₀ (Z.towerClass n)]
  have htrace :
      ∑ w : (ZMod N)ˣ, χ₀ w *
          (∑ u ∈ Finset.univ.filter (fun u : (ZMod (towerModulus N p n))ˣ =>
              ZMod.unitsMap (tame_dvd_towerModulus N p n) u = w), Z.towerClass n u) =
        ∑ w : (ZMod N)ˣ, χ₀ w * galoisEulerOperatorAtP f hNp r Z.tameClass w := by
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Z.trace_to_tame hn w]
  rw [htrace, sum_char_mul_galoisEulerOperatorAtP f hNp χ₀ r Z.tameClass, hz₀,
    rankinPetersson_cupProduct_unfolding f.nebentypus μ₀ Ω e₀ hχ₀ c d
      (hc.coprime_dvd_right (tame_dvd_towerModulus N p n))
      (hd.coprime_dvd_right (tame_dvd_towerModulus N p n)) s,
    ← smoothingFactorCD_changeLevel (tame_dvd_towerModulus N p n) f.nebentypus χ₀ k r hc hd]
  ring

/-- **Principal Untwisted Euler-Factor Specialization**: at $\chi = 1$ (lifted from tame level
$N = 1$ or evaluated on the principal tame character $\chi_0 = 1$), the unramified tower trace sum
at any $n \ge 1$ factors out $1 - a_p(f) p^{-r} + \varepsilon(p) p^{k - 1 - 2r}$. -/
theorem kato_explicit_reciprocity_principal_euler {E : Type*} [Field E] [CharZero E]
    {N k p : ℕ} [NeZero N] [Fact p.Prime] (f : HeckeNewform E N k) (hNp : Nat.Coprime N p)
    {r n : ℕ} (hn : 1 ≤ n) (s : PlusMinusSign) (Z : KatoTowerCocycle E f hNp r s) :
    ∑ σ : (ZMod (towerModulus N p n))ˣ,
        (1 : DirichletCharacter E (towerModulus N p n)) σ * Z.towerClass n σ =
      untwistedEulerFactorAtP f p r *
        ∑ w : (ZMod N)ˣ, (1 : DirichletCharacter E N) w * Z.tameClass w := by
  have hp : p.Prime := Fact.out
  have h1 :
      (1 : DirichletCharacter E (towerModulus N p n)) =
        DirichletCharacter.changeLevel (tame_dvd_towerModulus N p n) 1 :=
    (map_one _).symm
  rw [h1, sum_changeLevel_mul_eq_fiber_trace (tame_dvd_towerModulus N p n) 1 (Z.towerClass n)]
  have htrace :
      ∑ w : (ZMod N)ˣ, (1 : DirichletCharacter E N) w *
          (∑ u ∈ Finset.univ.filter (fun u : (ZMod (towerModulus N p n))ˣ =>
              ZMod.unitsMap (tame_dvd_towerModulus N p n) u = w), Z.towerClass n u) =
        ∑ w : (ZMod N)ˣ,
          (1 : DirichletCharacter E N) w * galoisEulerOperatorAtP f hNp r Z.tameClass w := by
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Z.trace_to_tame hn w]
  rw [htrace, sum_char_mul_galoisEulerOperatorAtP f hNp 1 r Z.tameClass,
    twistedEulerFactorAtP_one_eq_untwisted f hp hNp r]

/-- Canonical constructive producer building a `KatoTowerCocycle` across all $n \ge 1$ from any
complex-conjugation-equivariant tame class $z_{\mathrm{tame}}$. -/
noncomputable def canonicalKatoTowerCocycle {E : Type*} [Field E] [CharZero E] {N k p : ℕ}
    [NeZero N] [Fact p.Prime] (f : HeckeNewform E N k) (hNp : Nat.Coprime N p)
    (r : ℕ) (s : PlusMinusSign) (zTame : (ZMod N)ˣ → E)
    (hzTame_neg : ∀ w : (ZMod N)ˣ, zTame (-w) = s.signScalar E * (-1 : E) ^ (r - 1) * zTame w) :
    KatoTowerCocycle E f hNp r s where
  tameClass := zTame
  towerClass n u :=
    (((p : E) ^ (n - 1) * ((p - 1 : ℕ) : E))⁻¹) *
      galoisEulerOperatorAtP f hNp r zTame (ZMod.unitsMap (tame_dvd_towerModulus N p n) u)
  towerClass_neg := by
    intro n _ u
    have hmap_neg :
        ZMod.unitsMap (tame_dvd_towerModulus N p n) (-u) =
          -ZMod.unitsMap (tame_dvd_towerModulus N p n) u :=
      Units.ext (by simp [ZMod.unitsMap_def])
    have heul_neg : ∀ w : (ZMod N)ˣ,
        galoisEulerOperatorAtP f hNp r zTame (-w) =
          s.signScalar E * (-1 : E) ^ (r - 1) * galoisEulerOperatorAtP f hNp r zTame w := by
      intro w
      unfold galoisEulerOperatorAtP
      rw [neg_mul, neg_mul, hzTame_neg w, hzTame_neg (w * _), hzTame_neg (w * _)]
      ring
    rw [hmap_neg, heul_neg]
    ring
  wild_norm_step := by
    intro n hn v
    have hp : p.Prime := Fact.out
    have hstep : towerModulus N p n ∣ towerModulus N p (n + 1) :=
      towerModulus_dvd_of_le (Nat.le_succ n)
    have hconst :
        ∑ u ∈ Finset.univ.filter (fun u : (ZMod (towerModulus N p (n + 1)))ˣ =>
            ZMod.unitsMap hstep u = v),
          (((p : E) ^ (n + 1 - 1) * ((p - 1 : ℕ) : E))⁻¹) *
            galoisEulerOperatorAtP f hNp r zTame
              (ZMod.unitsMap (tame_dvd_towerModulus N p (n + 1)) u) =
          ∑ _u ∈ Finset.univ.filter (fun u : (ZMod (towerModulus N p (n + 1)))ˣ =>
              ZMod.unitsMap hstep u = v),
            (((p : E) ^ n * ((p - 1 : ℕ) : E))⁻¹) *
              galoisEulerOperatorAtP f hNp r zTame
                (ZMod.unitsMap (tame_dvd_towerModulus N p n) v) := by
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have huv : ZMod.unitsMap hstep u = v := (Finset.mem_filter.mp hu).2
      have hcomp := DFunLike.congr_fun
        (ZMod.unitsMap_comp (tame_dvd_towerModulus N p n) hstep) u
      have htame_eq :
          ZMod.unitsMap (tame_dvd_towerModulus N p (n + 1)) u =
            ZMod.unitsMap (tame_dvd_towerModulus N p n) v := by
        simpa [huv] using hcomp.symm
      rw [htame_eq]
      rfl
    rw [hconst, Finset.sum_const, card_fiber_tower_step hNp hn v, nsmul_eq_mul]
    have hp_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpow : (p : E) ^ n = (p : E) * (p : E) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    rw [hpow]
    field_simp [hp_ne]
  tame_euler_norm := by
    intro w
    have hp : p.Prime := Fact.out
    have hconst :
        ∑ v ∈ Finset.univ.filter (fun v : (ZMod (towerModulus N p 1))ˣ =>
            ZMod.unitsMap (tame_dvd_towerModulus N p 1) v = w),
          (((p : E) ^ (1 - 1) * ((p - 1 : ℕ) : E))⁻¹) *
            galoisEulerOperatorAtP f hNp r zTame
              (ZMod.unitsMap (tame_dvd_towerModulus N p 1) v) =
          ∑ _v ∈ Finset.univ.filter (fun v : (ZMod (towerModulus N p 1))ˣ =>
              ZMod.unitsMap (tame_dvd_towerModulus N p 1) v = w),
            (((p - 1 : ℕ) : E))⁻¹ * galoisEulerOperatorAtP f hNp r zTame w := by
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have hvw : ZMod.unitsMap (tame_dvd_towerModulus N p 1) v = w :=
        (Finset.mem_filter.mp hv).2
      simp [hvw]
    rw [hconst, Finset.sum_const, card_fiber_tame_step hNp w, nsmul_eq_mul]
    have hp1_ne : ((p - 1 : ℕ) : E) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.sub_pos_of_lt hp.one_lt))
    rw [← mul_assoc, mul_inv_cancel₀ hp1_ne, one_mul]

@[scoped simp]
theorem canonicalKatoTowerCocycle_tameClass {E : Type*} [Field E] [CharZero E] {N k p : ℕ}
    [NeZero N] [Fact p.Prime] (f : HeckeNewform E N k) (hNp : Nat.Coprime N p)
    (r : ℕ) (s : PlusMinusSign) (zTame : (ZMod N)ˣ → E)
    (hzTame_neg : ∀ w : (ZMod N)ˣ, zTame (-w) = s.signScalar E * (-1 : E) ^ (r - 1) * zTame w) :
    (canonicalKatoTowerCocycle f hNp r s zTame hzTame_neg).tameClass = zTame := rfl

/-- Second constructive producer superposing a `KatoTowerCocycle` with a fiber-traceless ramified
wave $\delta$ concentrated at tower depth $n_0 \ge 2$ and lifted norm-compatibly to all
$n \ge n_0$. -/
noncomputable def ramifiedWaveKatoTowerCocycle {E : Type*} [Field E] [CharZero E] {N k p : ℕ}
    [NeZero N] [Fact p.Prime] (f : HeckeNewform E N k) (hNp : Nat.Coprime N p)
    {r n₀ : ℕ} (hn₀ : 2 ≤ n₀) (s : PlusMinusSign)
    (Z₀ : KatoTowerCocycle E f hNp r s)
    (δ : (ZMod (towerModulus N p n₀))ˣ → E)
    (hδ_neg : ∀ v : (ZMod (towerModulus N p n₀))ˣ,
      δ (-v) = s.signScalar E * (-1 : E) ^ (r - 1) * δ v)
    (hδ_trace : ∀ y : (ZMod (towerModulus N p (n₀ - 1)))ˣ,
      (∑ v ∈ Finset.univ.filter (fun v : (ZMod (towerModulus N p n₀))ˣ =>
          ZMod.unitsMap (towerModulus_dvd_of_le (Nat.sub_le n₀ 1)) v = y), δ v) = 0) :
    KatoTowerCocycle E f hNp r s where
  tameClass := Z₀.tameClass
  towerClass n u :=
    Z₀.towerClass n u +
      if hle : n₀ ≤ n then
        (((p : E) ^ (n - n₀))⁻¹) * δ (ZMod.unitsMap (towerModulus_dvd_of_le hle) u)
      else 0
  towerClass_neg := by
    intro n hn u
    rw [Z₀.towerClass_neg hn u]
    split_ifs with hle
    · have hmap_neg :
          ZMod.unitsMap (towerModulus_dvd_of_le hle) (-u) =
            -ZMod.unitsMap (towerModulus_dvd_of_le hle) u :=
        Units.ext (by simp [ZMod.unitsMap_def])
      rw [hmap_neg, hδ_neg]
      ring
    · ring
  wild_norm_step := by
    intro n hn v
    have hp : p.Prime := Fact.out
    have hp_ne : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [Finset.sum_add_distrib, Z₀.wild_norm_step hn v]
    by_cases hle : n₀ ≤ n
    · have hle_succ : n₀ ≤ n + 1 := Nat.le_succ_of_le hle
      simp only [dite_eq_left hle_succ, dite_eq_left hle]
      congr 1
      have hstep : towerModulus N p n ∣ towerModulus N p (n + 1) :=
        towerModulus_dvd_of_le (Nat.le_succ n)
      have hconst :
          ∑ u ∈ Finset.univ.filter (fun u : (ZMod (towerModulus N p (n + 1)))ˣ =>
              ZMod.unitsMap hstep u = v),
            (((p : E) ^ (n + 1 - n₀))⁻¹) *
              δ (ZMod.unitsMap (towerModulus_dvd_of_le hle_succ) u) =
            ∑ _u ∈ Finset.univ.filter (fun u : (ZMod (towerModulus N p (n + 1)))ˣ =>
                ZMod.unitsMap hstep u = v),
              (((p : E) ^ (n + 1 - n₀))⁻¹) *
                δ (ZMod.unitsMap (towerModulus_dvd_of_le hle) v) := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        have huv : ZMod.unitsMap hstep u = v := (Finset.mem_filter.mp hu).2
        have hcomp := DFunLike.congr_fun
          (ZMod.unitsMap_comp (towerModulus_dvd_of_le hle) hstep) u
        have heq_u :
            ZMod.unitsMap (towerModulus_dvd_of_le hle_succ) u =
              ZMod.unitsMap (towerModulus_dvd_of_le hle) v := by
          simpa [huv] using hcomp.symm
        rw [heq_u]
      rw [hconst, Finset.sum_const, card_fiber_tower_step hNp hn v, nsmul_eq_mul]
      have hexp : n + 1 - n₀ = (n - n₀) + 1 := Nat.succ_sub hle
      rw [hexp, pow_succ']
      field_simp [hp_ne]
    · simp only [dite_eq_right hle, add_zero]
      by_cases heq : n₀ = n + 1
      · subst heq
        have hle_self : n + 1 ≤ n + 1 := le_rfl
        simp only [dite_eq_left hle_self, Nat.sub_self, pow_zero, inv_one, one_mul,
          ZMod.unitsMap_self, MonoidHom.id_apply]
        simpa using hδ_trace v
      · have hnot_succ : ¬ n₀ ≤ n + 1 := by omega
        simp [dite_eq_right hnot_succ]
  tame_euler_norm := by
    intro w
    have hnot1 : ¬ n₀ ≤ 1 := by omega
    rw [Finset.sum_add_distrib, Z₀.tame_euler_norm w]
    simp [dite_eq_right hnot1]

@[scoped simp]
theorem ramifiedWaveKatoTowerCocycle_tameClass {E : Type*} [Field E] [CharZero E] {N k p : ℕ}
    [NeZero N] [Fact p.Prime] (f : HeckeNewform E N k) (hNp : Nat.Coprime N p)
    {r n₀ : ℕ} (hn₀ : 2 ≤ n₀) (s : PlusMinusSign)
    (Z₀ : KatoTowerCocycle E f hNp r s)
    (δ : (ZMod (towerModulus N p n₀))ˣ → E)
    (hδ_neg : ∀ v : (ZMod (towerModulus N p n₀))ˣ,
      δ (-v) = s.signScalar E * (-1 : E) ^ (r - 1) * δ v)
    (hδ_trace : ∀ y : (ZMod (towerModulus N p (n₀ - 1)))ˣ,
      (∑ v ∈ Finset.univ.filter (fun v : (ZMod (towerModulus N p n₀))ˣ =>
          ZMod.unitsMap (towerModulus_dvd_of_le (Nat.sub_le n₀ 1)) v = y), δ v) = 0) :
    (ramifiedWaveKatoTowerCocycle f hNp hn₀ s Z₀ δ hδ_neg hδ_trace).tameClass = Z₀.tameClass :=
  rfl

/-- Closed ground `KatoTowerCocycle` at weight $k = 2$, tame level $N = 11$, prime $p = 5$,
critical twist $r = 1$, and period sign `.plus`. -/
noncomputable def level11Prime5KatoCocycle :
    KatoTowerCocycle ℚ ratEllipticLevel11Newform (by decide : Nat.Coprime 11 5) 1 .plus :=
  @canonicalKatoTowerCocycle ℚ _ _ 11 2 5 _ ⟨by decide⟩
    ratEllipticLevel11Newform (by decide) 1 .plus (fun _ => 1) (fun _ => by norm_num)

/-- Closed ground `KatoTowerCocycle` at weight $k = 4$, tame level $N = 5$, prime $p = 7$,
critical twist $r = 2$, and period sign `.minus`. -/
noncomputable def weight4Prime7KatoCocycle :
    KatoTowerCocycle ℚ ratWeightFourLevel5Newform (by decide : Nat.Coprime 5 7) 2 .minus :=
  @canonicalKatoTowerCocycle ℚ _ _ 5 4 7 _ ⟨by decide⟩
    ratWeightFourLevel5Newform (by decide) 2 .minus (fun _ => 1) (fun _ => by norm_num)

theorem level11Prime5KatoCocycle_eval :
    level11Prime5KatoCocycle.tameClass 1 = 1 ∧
      level11Prime5KatoCocycle.towerClass 1 1 = 1 / 4 := by
  refine ⟨rfl, ?_⟩
  change (((5 : ℚ) ^ (1 - 1) * ((5 - 1 : ℕ) : ℚ))⁻¹) *
    galoisEulerOperatorAtP ratEllipticLevel11Newform (by decide) 1 (fun _ => 1) _ = 1 / 4
  unfold galoisEulerOperatorAtP
  have hc5 : ratEllipticLevel11Newform.coeff 5 = 1 := by
    change (heckeNewformOfPrimeEigenvalues (E := ℚ) (N := 11) (k := 2)
      (by decide) (by decide) 1 _).coeff 5 = 1
    rw [heckeNewformOfPrimeEigenvalues_coeff_prime _ _ _ _ (by decide : Nat.Prime 5)]
    simp
  have hn5 : ratEllipticLevel11Newform.nebentypus (5 : ℕ) = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime 5 11).mpr (by decide))
  rw [hc5, hn5]
  norm_num

theorem weight4Prime7KatoCocycle_eval :
    weight4Prime7KatoCocycle.tameClass 1 = 1 ∧
      weight4Prime7KatoCocycle.towerClass 1 1 = 25 / 147 := by
  refine ⟨rfl, ?_⟩
  change (((7 : ℚ) ^ (1 - 1) * ((7 - 1 : ℕ) : ℚ))⁻¹) *
    galoisEulerOperatorAtP ratWeightFourLevel5Newform (by decide) 2 (fun _ => 1) _ = 25 / 147
  unfold galoisEulerOperatorAtP
  have hn7 : ratWeightFourLevel5Newform.nebentypus (7 : ℕ) = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime 7 5).mpr (by decide))
  rw [ratWeightFourLevel5Newform_coeff_seven, hn7]
  norm_num

end KatoReciprocity

/-! ### 2. Non-Vanishing Criterion and Bloch–Kato Selmer-Regulator Consequence -/

section SelmerRegulator

/-- Equivariant Bloch–Kato dual exponential map
$\mathbf{exp}^* : H^1_{\mathrm{loc}} \to E[(\mathbb{Z}/M\mathbb{Z})^\times]$. -/
def galoisExpStar {E : Type*} [CommRing E] {M : ℕ}
    {H1Loc : Type*} [AddCommGroup H1Loc] [Module E H1Loc]
    (ρ : (ZMod M)ˣ →* (H1Loc ≃ₗ[E] H1Loc)) (expStar : H1Loc →ₗ[E] E) :
    H1Loc →ₗ[E] ((ZMod M)ˣ → E) where
  toFun z σ := expStar (ρ σ z)
  map_add' z₁ z₂ := by
    funext σ
    simp
  map_smul' c z := by
    funext σ
    simp

@[scoped simp]
theorem galoisExpStar_apply {E : Type*} [CommRing E] {M : ℕ}
    {H1Loc : Type*} [AddCommGroup H1Loc] [Module E H1Loc]
    (ρ : (ZMod M)ˣ →* (H1Loc ≃ₗ[E] H1Loc)) (expStar : H1Loc →ₗ[E] E)
    (z : H1Loc) (σ : (ZMod M)ˣ) :
    galoisExpStar ρ expStar z σ = expStar (ρ σ z) := rfl

/-- Regular Galois representation of $(\mathbb{Z}/M\mathbb{Z})^\times$ on
$(\mathbb{Z}/M\mathbb{Z})^\times \to E$. -/
def regularGaloisRep (E : Type*) [CommRing E] (M : ℕ) :
    (ZMod M)ˣ →* (((ZMod M)ˣ → E) ≃ₗ[E] ((ZMod M)ˣ → E)) where
  toFun σ :=
    { toFun := fun v τ => v (τ * σ)
      invFun := fun v τ => v (τ * σ⁻¹)
      left_inv := fun v => by
        funext τ
        simp [mul_assoc]
      right_inv := fun v => by
        funext τ
        simp [mul_assoc]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext v τ
    simp
  map_mul' σ₁ σ₂ := by
    ext v τ
    simp [mul_assoc]

/-- Identity-component evaluation functional $v \mapsto v(1)$ on
$(\mathbb{Z}/M\mathbb{Z})^\times \to E$. -/
def evalOneLinear (E : Type*) [CommRing E] (M : ℕ) : ((ZMod M)ˣ → E) →ₗ[E] E where
  toFun v := v 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[scoped simp]
theorem evalOneLinear_apply {E : Type*} [CommRing E] {M : ℕ} (v : (ZMod M)ˣ → E) :
    evalOneLinear E M v = v 1 := rfl

@[scoped simp]
theorem galoisExpStar_regular_evalOne {E : Type*} [CommRing E] {M : ℕ}
    (v : (ZMod M)ˣ → E) :
    galoisExpStar (regularGaloisRep E M) (evalOneLinear E M) v = v := by
  funext σ
  simp [galoisExpStar, regularGaloisRep]

/-- **Kato's Non-Vanishing Criterion**: when $\Pi \neq 0$, the twisted dual-exponential sum is
non-zero if and only if the algebraic critical twisted $L$-ratio $R_{\mathrm{alg}}$ is non-zero. -/
theorem kato_nonvanishing_iff_criticalRatio_ne_zero {E : Type*} [Field E] {M : ℕ} [NeZero M]
    {H1Loc : Type*} [AddCommGroup H1Loc] [Module E H1Loc]
    (ρ : (ZMod M)ˣ →* (H1Loc ≃ₗ[E] H1Loc)) (expStar : H1Loc →ₗ[E] E)
    (χ : DirichletCharacter E M) (zLoc : H1Loc) {prefactor criticalRatio : E}
    (hrecip : ∑ σ : (ZMod M)ˣ, χ σ * expStar (ρ σ zLoc) = prefactor * criticalRatio)
    (hpref : prefactor ≠ 0) :
    (∑ σ : (ZMod M)ˣ, χ σ * expStar (ρ σ zLoc) ≠ 0) ↔ criticalRatio ≠ 0 := by
  rw [hrecip, mul_ne_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨hpref, h⟩⟩

/-- **Kato's Selmer-Regulator Consequence**: non-vanishing of both the reciprocity prefactor and
the algebraic critical twisted $L$-ratio forces $\mathrm{loc}_p(z_{f, p^n}) \notin
\ker(\mathbf{exp}^*)$ and $\mathrm{loc}_p(z_{f, p^n}) \neq 0$. -/
theorem kato_locP_not_mem_ker_expStar {E : Type*} [Field E] {M : ℕ} [NeZero M]
    {H1Loc : Type*} [AddCommGroup H1Loc] [Module E H1Loc]
    (ρ : (ZMod M)ˣ →* (H1Loc ≃ₗ[E] H1Loc)) (expStar : H1Loc →ₗ[E] E)
    (χ : DirichletCharacter E M) (zLoc : H1Loc) {prefactor criticalRatio : E}
    (hrecip : ∑ σ : (ZMod M)ˣ, χ σ * expStar (ρ σ zLoc) = prefactor * criticalRatio)
    (hpref : prefactor ≠ 0) (hratio : criticalRatio ≠ 0) :
    zLoc ∉ LinearMap.ker (galoisExpStar ρ expStar) ∧
      (∃ σ : (ZMod M)ˣ, ρ σ zLoc ∉ LinearMap.ker expStar) ∧
      zLoc ≠ 0 := by
  have hsum_ne : ∑ σ : (ZMod M)ˣ, χ σ * expStar (ρ σ zLoc) ≠ 0 :=
    (kato_nonvanishing_iff_criticalRatio_ne_zero ρ expStar χ zLoc hrecip hpref).mpr hratio
  have hexists : ∃ σ : (ZMod M)ˣ, expStar (ρ σ zLoc) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hsum_ne
    refine Finset.sum_eq_zero (fun σ _ => ?_)
    rw [hall σ, mul_zero]
  rcases hexists with ⟨σ₀, hσ₀⟩
  have hnot_ker_gal : zLoc ∉ LinearMap.ker (galoisExpStar ρ expStar) := by
    intro hmem
    rw [LinearMap.mem_ker] at hmem
    exact hσ₀ (congrFun hmem σ₀)
  have hnot_ker_σ : ρ σ₀ zLoc ∉ LinearMap.ker expStar := by rwa [LinearMap.mem_ker]
  have hz_ne : zLoc ≠ 0 := fun hz0 => hnot_ker_gal (hz0 ▸ Submodule.zero_mem _)
  exact ⟨hnot_ker_gal, ⟨σ₀, hnot_ker_σ⟩, hz_ne⟩

end SelmerRegulator

/-! ### 3. Concrete Non-Degenerate Realizations and Sharpness Counterexamples -/

section ConcreteAndSharpness

private lemma euler_criterion_sq_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (u : (ZMod p)ˣ) :
    ((u : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hmul : ((p - 1) / 2) * 2 = p - 1 := by
    rcases hodd with ⟨m, rfl⟩
    omega
  rw [← pow_mul, hmul]
  exact ZMod.pow_card_sub_one_eq_one u.ne_zero

private lemma zmod_neg_one_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (-1 : ZMod p) ≠ 1 := by
  have hp : p.Prime := Fact.out
  intro heq
  have h0 : (-1 : ZMod p) + 1 = 0 := neg_add_cancel 1
  rw [heq] at h0
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by simpa [one_add_one_eq_two] using h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp.two_le)

/-- Quadratic Legendre Dirichlet character $x \mapsto (\frac{x}{p}) \in \{\pm 1\} \subset E^\times$
modulo any odd prime $p$ over an arbitrary field $E$. -/
noncomputable def legendreDirichletChar (E : Type*) [Field E] (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) : DirichletCharacter E p :=
  MulChar.ofUnitHom
    { toFun := fun u => if (u : ZMod p) ^ ((p - 1) / 2) = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun u v => by
        have hu := sq_eq_one_iff.mp (euler_criterion_sq_eq_one hp2 u)
        have hv := sq_eq_one_iff.mp (euler_criterion_sq_eq_one hp2 v)
        have hne := zmod_neg_one_ne_one hp2
        rw [Units.val_mul, mul_pow]
        rcases hu with hu1 | hu_neg
        · rcases hv with hv1 | hv_neg
          · simp [hu1, hv1]
          · simp [hu1, hv_neg, hne]
        · rcases hv with hv1 | hv_neg
          · simp [hu_neg, hv1, hne]
          · simp [hu_neg, hv_neg, hne] }

theorem legendreDirichletChar_apply_unit {E : Type*} [Field E] {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (u : (ZMod p)ˣ) :
    legendreDirichletChar E p hp2 u =
      if (u : ZMod p) ^ ((p - 1) / 2) = 1 then (1 : E) else -1 := by
  simp only [legendreDirichletChar, MulChar.ofUnitHom_coe, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs
  · simp
  · simp

theorem legendreDirichletChar_isPrimitive {E : Type*} [Field E] [CharZero E] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {a : ℕ} (ha : a.Coprime p)
    (hnonres : (a : ZMod p) ^ ((p - 1) / 2) ≠ 1) :
    (legendreDirichletChar E p hp2).IsPrimitive := by
  have hp : p.Prime := Fact.out
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : (legendreDirichletChar E p hp2).conductor ∣ p :=
    (legendreDirichletChar E p hp2).conductor_dvd_level
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · exfalso
    have htriv : legendreDirichletChar E p hp2 = 1 :=
      DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1
    let ua : (ZMod p)ˣ := ZMod.unitOfCoprime a ha
    have hua_val : (ua : ZMod p) = (a : ZMod p) := ZMod.coe_unitOfCoprime a ha
    have heval := legendreDirichletChar_apply_unit (E := E) hp2 ua
    rw [htriv, MulChar.one_apply_coe, hua_val, ite_eq_right hnonres] at heval
    exact (by norm_num : (1 : E) ≠ -1) heval
  · exact hp_eq

private lemma principal_unit_mul_div_p {p a₁ a₂ : ℕ} (hp : p.Prime) :
    (((p * a₁ + 1) * (p * a₂ + 1)) % (p ^ 2)) / p = (a₁ + a₂) % p := by
  set r : ℕ := (a₁ + a₂) % p
  set q : ℕ := (a₁ + a₂) / p
  have hsum : a₁ + a₂ = p * q + r := (Nat.div_add_mod (a₁ + a₂) p).symm
  have hr_lt : r < p := Nat.mod_lt (a₁ + a₂) hp.pos
  have hlt_sq : p * r + 1 < p ^ 2 := by
    have hr1 : r + 1 ≤ p := Nat.succ_le_of_lt hr_lt
    calc
      p * r + 1 < p * r + p := Nat.add_lt_add_left hp.two_le (p * r)
      _ = p * (r + 1) := by ring
      _ ≤ p * p := Nat.mul_le_mul_left p hr1
      _ = p ^ 2 := (sq p).symm
  have hexp :
      (p * a₁ + 1) * (p * a₂ + 1) = (p * r + 1) + (p ^ 2) * (a₁ * a₂ + q) := by
    calc
      (p * a₁ + 1) * (p * a₂ + 1) = p ^ 2 * (a₁ * a₂) + p * (a₁ + a₂) + 1 := by ring
      _ = p ^ 2 * (a₁ * a₂) + p * (p * q + r) + 1 := by rw [hsum]
      _ = (p * r + 1) + (p ^ 2) * (a₁ * a₂ + q) := by ring
  rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_sq,
    add_comm (p * r) 1, Nat.add_mul_div_left 1 r hp.pos,
    Nat.div_eq_of_lt hp.one_lt, zero_add]

/-- Discrete $p$-adic logarithm index
$((u^{p - 1} \bmod p^2) / p \bmod p) \in \mathbb{Z}/p\mathbb{Z}$ on
$(\mathbb{Z}/p^2\mathbb{Z})^\times$. -/
def wildLogIndex (p : ℕ) (u : (ZMod (p ^ 2))ˣ) : ZMod p :=
  ((((u ^ (p - 1) : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)).val / p : ℕ) : ZMod p)

@[scoped simp]
theorem wildLogIndex_one (p : ℕ) [Fact p.Prime] : wildLogIndex p 1 = 0 := by
  have hp : p.Prime := Fact.out
  have h1lt : 1 < p ^ 2 := by
    calc
      1 < 2 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
  have hval1 : ((1 : ZMod (p ^ 2)).val) = 1 := @ZMod.val_one (p ^ 2) ⟨h1lt⟩
  unfold wildLogIndex
  rw [one_pow, Units.val_one, hval1, Nat.div_eq_of_lt hp.one_lt, Nat.cast_zero]

theorem wildLogIndex_mul (p : ℕ) [Fact p.Prime] (u₁ u₂ : (ZMod (p ^ 2))ˣ) :
    wildLogIndex p (u₁ * u₂) = wildLogIndex p u₁ + wildLogIndex p u₂ := by
  have hp : p.Prime := Fact.out
  have hdvd : p ∣ p ^ 2 := dvd_pow_self p (by decide)
  have hmod1 : ∀ u : (ZMod (p ^ 2))ˣ,
      ((u ^ (p - 1) : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)).val % p = 1 := by
    intro u
    have hunit : ZMod.unitsMap hdvd (u ^ (p - 1)) = 1 := by
      have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
      rw [map_pow, ← hcard, pow_card_eq_one]
    have hcast : (((u ^ (p - 1) : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)).cast : ZMod p) =
        ((1 : ℕ) : ZMod p) := by
      exact (ZMod.unitsMap_val hdvd (u ^ (p - 1))).symm.trans
        (by simpa using congrArg Units.val hunit)
    rw [ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff'] at hcast
    rwa [Nat.mod_eq_of_lt hp.one_lt] at hcast
  unfold wildLogIndex
  rw [mul_pow]
  set v₁ : (ZMod (p ^ 2))ˣ := u₁ ^ (p - 1)
  set v₂ : (ZMod (p ^ 2))ˣ := u₂ ^ (p - 1)
  set a₁ : ℕ := (v₁ : ZMod (p ^ 2)).val / p
  set a₂ : ℕ := (v₂ : ZMod (p ^ 2)).val / p
  have hv₁ : (v₁ : ZMod (p ^ 2)).val = p * a₁ + 1 := by
    have hd := (Nat.div_add_mod (v₁ : ZMod (p ^ 2)).val p).symm
    rwa [hmod1 u₁] at hd
  have hv₂ : (v₂ : ZMod (p ^ 2)).val = p * a₂ + 1 := by
    have hd := (Nat.div_add_mod (v₂ : ZMod (p ^ 2)).val p).symm
    rwa [hmod1 u₂] at hd
  have hval_mul : ((v₁ * v₂ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)).val =
      ((v₁ : ZMod (p ^ 2)).val * (v₂ : ZMod (p ^ 2)).val) % (p ^ 2) := by
    rw [Units.val_mul, ZMod.val_mul]
  rw [hval_mul, hv₁, hv₂, principal_unit_mul_div_p hp, ZMod.natCast_mod, Nat.cast_add]

/-- Deeply ramified Dirichlet character modulo $p^2$ constructed from an additive character
$e : \mathrm{AddChar}\,(\mathbb{Z}/p\mathbb{Z})\,E$ via `wildLogIndex`. -/
noncomputable def wildRamifiedChar {E : Type*} [Field E] (p : ℕ) [Fact p.Prime]
    (e : AddChar (ZMod p) E) : DirichletCharacter E (p ^ 2) :=
  MulChar.ofUnitHom
    { toFun := fun u =>
        Units.mk0 (e (wildLogIndex p u)) (by
          intro hz
          have h1 : e (wildLogIndex p u) * e (-wildLogIndex p u) = 1 := by
            rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
          rw [hz, zero_mul] at h1
          exact zero_ne_one h1)
      map_one' := by
        apply Units.ext
        simp
      map_mul' := fun u₁ u₂ => by
        apply Units.ext
        simp [wildLogIndex_mul, AddChar.map_add_eq_mul] }

theorem wildRamifiedChar_isPrimitive_of_addChar {E : Type*} [Field E] {p : ℕ} [Fact p.Prime]
    {e : AddChar (ZMod p) E} (he : e.IsPrimitive)
    (hidx_ne : wildLogIndex p (ZMod.unitOfCoprime (p + 1)
      ((Nat.coprime_self_add_left.mpr (Nat.coprime_one_left p)).pow_right 2)) ≠ 0) :
    (wildRamifiedChar p e).IsPrimitive ∧ ¬ (wildRamifiedChar p e).FactorsThrough p := by
  have hp : p.Prime := Fact.out
  have hcop : (p + 1).Coprime (p ^ 2) :=
    (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left p)).pow_right 2
  let u₀ : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime (p + 1) hcop
  have hu₀_ker : ZMod.unitsMap (dvd_pow_self p (by decide)) u₀ = 1 := by
    ext
    change ((u₀ : ZMod (p ^ 2)).cast : ZMod p) = 1
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast (dvd_pow_self p (by decide)) (p + 1)]
    simp
  have he_ne_one : e (wildLogIndex p u₀) ≠ 1 := by
    rw [ne_eq, he.zmod_char_eq_one_iff p]
    exact hidx_ne
  have hnot_ft : ¬ (wildRamifiedChar p e).FactorsThrough p := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (dvd_pow_self p (by decide))]
    intro hker
    have hu1 : (wildRamifiedChar p e).toUnitHom u₀ = 1 := hker hu₀_ker
    have hval1 : wildRamifiedChar p e u₀ = 1 := by
      simpa using congrArg Units.val hu1
    rw [wildRamifiedChar, MulChar.ofUnitHom_coe] at hval1
    exact he_ne_one (by simpa using hval1)
  refine ⟨?_, hnot_ft⟩
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : (wildRamifiedChar p e).conductor ∣ p ^ 2 :=
    (wildRamifiedChar p e).conductor_dvd_level
  rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, _, hcond_eq⟩
  have hk2 : k = 2 := by
    by_contra hk_ne
    have hdvd_p : (wildRamifiedChar p e).conductor ∣ p := by
      rw [hcond_eq]
      simpa using pow_dvd_pow p (by omega : k ≤ 1)
    exact hnot_ft ((wildRamifiedChar p e).factorsThrough_conductor.mono
      (wildRamifiedChar p e) hdvd_p (dvd_pow_self p (by decide)))
  rw [hcond_eq, hk2]

/-- **Concrete Realization 1 (Weight $k = 2, r = 1, N = 11, p = 5, n = 1, 2$)**:
`ellipticLevel11Newform` has non-zero local $5$-Euler factor $1$, and at tower level $n = 2$
($M = 275$) with the deeply ramified character $\chi = \chi_{11} \boxtimes \chi_{25}$ over
$\mathbb{C}$ ($\chi$ primitive at $275$, not factoring through $55$) and smoothing $(c, d) =
(2, 3)$, Kato's twisted dual-exponential sum is non-zero. -/
theorem realization_weight2_level11_p5_n2 :
    untwistedEulerFactorAtP (ellipticLevel11Newform ℚ) 5 1 = 1 ∧
    ∃ (χ : DirichletCharacter ℂ (towerModulus 11 5 2))
      (μ : ModularBettiSymbols ℂ (towerModulus 11 5 2) 1),
      χ.IsPrimitive ∧ ¬ χ.FactorsThrough (towerModulus 11 5 1) ∧
      μ.algebraicCriticalRatio (unitPlusMinusPeriods ℂ) χ (selectSign χ 1) ≠ 0 ∧
      (∑ σ : (ZMod (towerModulus 11 5 2))ˣ,
        χ σ * μ.smoothedCupPairing (k := 2) (ellipticLevel11Newform ℂ).nebentypus
          (unitPlusMinusPeriods ℂ) ZMod.stdAddChar 2 3 (by decide) (by decide)
          (selectSign χ 1) σ) ≠ 0 := by
  constructor
  · rw [untwistedEulerFactorAtP_def]
    have hcoeff : (ellipticLevel11Newform ℚ).coeff 5 = 1 := by
      change (heckeNewformOfPrimeEigenvalues (E := ℚ) (N := 11) (k := 2)
        (by decide) (by decide) 1 _).coeff 5 = 1
      rw [heckeNewformOfPrimeEigenvalues_coeff_prime _ _ _ _ (by decide : Nat.Prime 5)]
      simp
    have hneb : (ellipticLevel11Newform ℚ).nebentypus (5 : ℕ) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime 5 11).mpr (by decide))
    rw [hcoeff, hneb]
    norm_num
  · let χ₁₁ : DirichletCharacter ℂ 11 :=
      @legendreDirichletChar ℂ _ 11 ⟨by decide⟩ (by decide)
    let χ₂₅ : DirichletCharacter ℂ (5 ^ 2) :=
      @wildRamifiedChar ℂ _ 5 ⟨by decide⟩ ZMod.stdAddChar
    have hχ11_prim : χ₁₁.IsPrimitive :=
      @legendreDirichletChar_isPrimitive ℂ _ _ 11 ⟨by decide⟩ (by decide) 2 (by decide) (by decide)
    have hidx5 : wildLogIndex 5 (ZMod.unitOfCoprime 6 (by decide)) ≠ 0 := by decide
    have hχ25 := @wildRamifiedChar_isPrimitive_of_addChar ℂ _ 5 ⟨by decide⟩
      ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar 5) hidx5
    set χ : DirichletCharacter ℂ (towerModulus 11 5 2) :=
      DirichletCharacter.chineseRemainderProd (by decide : Nat.Coprime 11 (5 ^ 2)) χ₁₁ χ₂₅
    have hcond11 : χ₁₁.conductor = 11 := by rwa [DirichletCharacter.isPrimitive_def] at hχ11_prim
    have hcond25 : χ₂₅.conductor = 5 ^ 2 := by
      have hp25 := hχ25.1
      rwa [DirichletCharacter.isPrimitive_def] at hp25
    have hχ_cond : χ.conductor = towerModulus 11 5 2 := by
      rw [DirichletCharacter.conductor_chineseRemainderProd, hcond11, hcond25]
    have hχ_prim : χ.IsPrimitive := by rwa [DirichletCharacter.isPrimitive_def]
    have hnot_ft55 : ¬ χ.FactorsThrough (towerModulus 11 5 1) := by
      intro hft
      have hdvd : χ.conductor ∣ towerModulus 11 5 1 :=
        DirichletCharacter.conductor_dvd_of_mem_conductorSet χ hft
      rw [hχ_cond] at hdvd
      exact (by decide : ¬ (275 ∣ 55)) hdvd
    set μ : ModularBettiSymbols ℂ (towerModulus 11 5 2) 1 := charEigenBettiSymbols χ 1
    set s : PlusMinusSign := selectSign χ 1
    have hmatch : MatchesPeriodSign χ 1 s := matchesPeriodSign_selectSign χ 1
    have hL : μ.twistedCriticalLValue χ s = ((towerModulus 11 5 2).totient : ℂ) :=
      charEigenBettiSymbols_twistedCriticalLValue_eq_totient χ 1 hmatch
    have hratio : μ.algebraicCriticalRatio (unitPlusMinusPeriods ℂ) χ s ≠ 0 := by
      rw [ModularBettiSymbols.algebraicCriticalRatio_def, hL]
      exact div_ne_zero (by norm_num) ((unitPlusMinusPeriods ℂ).period_ne_zero s)
    have hgauss : gaussSum χ ZMod.stdAddChar ≠ 0 := by
      rw [DirichletCharacter.gaussSum_stdAddChar_ne_zero_iff, hχ_cond,
        Nat.div_self (by decide : 0 < towerModulus 11 5 2)]
      exact ⟨squarefree_one, Nat.coprime_one_left _⟩
    have hχ2_val : χ (2 : ℕ) = (-1 : ℂ) * χ₂₅ (2 : ℕ) := by
      rw [DirichletCharacter.chineseRemainderProd_natCast]
      congr 1
      let u2 : (ZMod 11)ˣ := ZMod.unitOfCoprime 2 (by decide)
      have hu2 : (u2 : ZMod 11) = (2 : ℕ) := ZMod.coe_unitOfCoprime 2 (by decide)
      have hl2 := @legendreDirichletChar_apply_unit ℂ _ 11 ⟨by decide⟩ (by decide) u2
      rw [← hu2, hl2, ite_eq_right (by decide)]
    have hw2 : χ₂₅ (2 : ℕ) = ZMod.stdAddChar (3 : ZMod 5) := by
      let v2 : (ZMod 25)ˣ := ZMod.unitOfCoprime 2 (by decide)
      have hv2 : (v2 : ZMod 25) = (2 : ℕ) := ZMod.coe_unitOfCoprime 2 (by decide)
      have hidx2 : wildLogIndex 5 v2 = 3 := by decide
      rw [← hv2]
      change (@wildRamifiedChar ℂ _ 5 ⟨by decide⟩ ZMod.stdAddChar) v2 = _
      rw [wildRamifiedChar, MulChar.ofUnitHom_coe]
      simp [hidx2]
    have hsmoothC : smoothingFactorC χ 2 1 2 ≠ 0 := by
      rw [ne_eq, smoothingFactorC_eq_zero_iff χ 2 1 (by decide)]
      simp only [Nat.reduceSub, pow_zero, one_mul]
      rw [hχ2_val, hw2]
      intro heq
      have hsq : (ZMod.stdAddChar (1 : ZMod 5)) = 1 := by
        have h6 : ZMod.stdAddChar (6 • (1 : ZMod 5)) = 1 := by
          have h3eq : (6 • (1 : ZMod 5)) = 2 • (3 : ZMod 5) := by decide
          rw [h3eq, AddChar.map_nsmul_eq_pow]
          calc
            (ZMod.stdAddChar (3 : ZMod 5)) ^ 2 = ((-1 : ℂ) * ZMod.stdAddChar (3 : ZMod 5)) ^ 2 := by
              ring
            _ = 1 ^ 2 := by rw [heq]
            _ = 1 := one_pow 2
        have h61 : (6 • (1 : ZMod 5)) = (1 : ZMod 5) := by decide
        rwa [h61] at h6
      have h10 : (1 : ZMod 5) = 0 :=
        ((ZMod.isPrimitive_stdAddChar 5).zmod_char_eq_one_iff 5 (1 : ZMod 5)).mp hsq
      exact (by decide : (1 : ZMod 5) ≠ 0) h10
    have hχ3_val : χ (3 : ℕ) = (1 : ℂ) * χ₂₅ (3 : ℕ) := by
      rw [DirichletCharacter.chineseRemainderProd_natCast]
      congr 1
      let u3 : (ZMod 11)ˣ := ZMod.unitOfCoprime 3 (by decide)
      have hu3 : (u3 : ZMod 11) = (3 : ℕ) := ZMod.coe_unitOfCoprime 3 (by decide)
      have hl3 := @legendreDirichletChar_apply_unit ℂ _ 11 ⟨by decide⟩ (by decide) u3
      rw [← hu3, hl3, ite_eq_left (by decide)]
    have hw3 : χ₂₅ (3 : ℕ) = ZMod.stdAddChar (1 : ZMod 5) := by
      let v3 : (ZMod 25)ˣ := ZMod.unitOfCoprime 3 (by decide)
      have hv3 : (v3 : ZMod 25) = (3 : ℕ) := ZMod.coe_unitOfCoprime 3 (by decide)
      have hidx3 : wildLogIndex 5 v3 = 1 := by decide
      rw [← hv3]
      change (@wildRamifiedChar ℂ _ 5 ⟨by decide⟩ ZMod.stdAddChar) v3 = _
      rw [wildRamifiedChar, MulChar.ofUnitHom_coe]
      simp [hidx3]
    have hsmoothD : smoothingFactorD (ellipticLevel11Newform ℂ).nebentypus χ 1 3 ≠ 0 := by
      rw [ne_eq, smoothingFactorD_eq_zero_iff _ χ 1 (by decide)]
      have hneb3 : (ellipticLevel11Newform ℂ).nebentypus (3 : ℕ) = 1 :=
        MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 11).mpr (by decide))
      simp only [Nat.sub_self, pow_zero, one_mul]
      rw [hneb3, one_mul, hχ3_val, one_mul, hw3,
        (ZMod.isPrimitive_stdAddChar 5).zmod_char_eq_one_iff 5]
      decide
    refine ⟨χ, μ, hχ_prim, hnot_ft55, hratio, ?_⟩
    rw [rankinPetersson_cupProduct_unfolding (ellipticLevel11Newform ℂ).nebentypus μ
      (unitPlusMinusPeriods ℂ) ZMod.stdAddChar hχ_prim 2 3 (by decide) (by decide) s,
      smoothingFactorCD_def]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hsmoothC hsmoothD) hgauss) hratio

/-- **Concrete Realization 2 (Weight $k = 4, N = 5, p = 7, n = 2$ Across All Critical Twists
$r \in \{1, 2, 3\}$)**: for `weightFourLevel5Newform`, all three critical twists $r = 1, 2, 3$ have
strictly positive rational $7$-Euler factors $(50/7, 50/49, 338/343)$, and under the odd quadratic
character $\chi_7$ lifted to tower level $n = 2$ ($M = 245$) with smoothing $(c, d) = (3, 3)$,
period selection alternates $(- , + , -)$ with non-zero $(3, 3)$-smoothing across every critical
twist $r \in \{1, 2, 3\}$. -/
theorem realization_weight4_level5_p7_n2_all_twists :
    untwistedEulerFactorAtP (weightFourLevel5Newform ℚ) 7 1 = 50 / 7 ∧
    untwistedEulerFactorAtP (weightFourLevel5Newform ℚ) 7 2 = 50 / 49 ∧
    untwistedEulerFactorAtP (weightFourLevel5Newform ℚ) 7 3 = 338 / 343 ∧
    let χ : DirichletCharacter ℚ (towerModulus 5 7 2) :=
      DirichletCharacter.changeLevel (by decide : 7 ∣ towerModulus 5 7 2)
        (@legendreDirichletChar ℚ _ 7 ⟨by decide⟩ (by decide))
    MatchesPeriodSign χ 1 .minus ∧
    MatchesPeriodSign χ 2 .plus ∧
    MatchesPeriodSign χ 3 .minus ∧
    ∀ r ∈ ({1, 2, 3} : Finset ℕ),
      smoothingFactorCD (weightFourLevel5Newform ℚ).nebentypus χ 4 r 3 3 ≠ 0 := by
  have hcoeff7 : (weightFourLevel5Newform ℚ).coeff 7 = 6 := by
    change (heckeNewformOfPrimeEigenvalues (E := ℚ) (N := 5) (k := 4)
      (by decide) (by decide) 1 _).coeff 7 = 6
    rw [heckeNewformOfPrimeEigenvalues_coeff_prime _ _ _ _ (by decide : Nat.Prime 7)]
    simp
  have hneb7 : (weightFourLevel5Newform ℚ).nebentypus (7 : ℕ) = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime 7 5).mpr (by decide))
  have he1 : untwistedEulerFactorAtP (weightFourLevel5Newform ℚ) 7 1 = 50 / 7 := by
    rw [untwistedEulerFactorAtP_def, hcoeff7, hneb7]
    norm_num
  have he2 : untwistedEulerFactorAtP (weightFourLevel5Newform ℚ) 7 2 = 50 / 49 := by
    rw [untwistedEulerFactorAtP_def, hcoeff7, hneb7]
    norm_num
  have he3 : untwistedEulerFactorAtP (weightFourLevel5Newform ℚ) 7 3 = 338 / 343 := by
    rw [untwistedEulerFactorAtP_def, hcoeff7, hneb7]
    norm_num
  refine ⟨he1, he2, he3, ?_⟩
  dsimp only
  set χ₇ : DirichletCharacter ℚ 7 := @legendreDirichletChar ℚ _ 7 ⟨by decide⟩ (by decide)
  set χ : DirichletCharacter ℚ (towerModulus 5 7 2) :=
    DirichletCharacter.changeLevel (by decide : 7 ∣ towerModulus 5 7 2) χ₇
  have hχ7_neg1 : χ₇ (-1) = -1 := by
    change χ₇ ((-1 : (ZMod 7)ˣ) : ZMod 7) = -1
    exact (@legendreDirichletChar_apply_unit ℚ _ 7 ⟨by decide⟩ (by decide) (-1)).trans (by decide)
  have hχ7_3 : χ₇ (3 : ℕ) = -1 := by
    rw [← ZMod.coe_unitOfCoprime 3 (by decide : Nat.Coprime 3 7)]
    exact (@legendreDirichletChar_apply_unit ℚ _ 7 ⟨by decide⟩ (by decide) _).trans (by decide)
  have hχ_3 : χ (3 : ℕ) = -1 := by
    rw [DirichletCharacter.changeLevel_natCast_of_coprime
      (by decide : 7 ∣ towerModulus 5 7 2) χ₇ (by decide), hχ7_3]
  have hneb3 : (weightFourLevel5Newform ℚ).nebentypus (3 : ℕ) = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime 3 5).mpr (by decide))
  have hm1 : MatchesPeriodSign χ 1 .minus := by
    rw [matchesPeriodSign_iff, twistParitySign_changeLevel, twistParitySign_def, hχ7_neg1]
    norm_num
  have hm2 : MatchesPeriodSign χ 2 .plus := by
    rw [matchesPeriodSign_iff, twistParitySign_changeLevel, twistParitySign_def, hχ7_neg1]
    norm_num
  have hm3 : MatchesPeriodSign χ 3 .minus := by
    rw [matchesPeriodSign_iff, twistParitySign_changeLevel, twistParitySign_def, hχ7_neg1]
    norm_num
  refine ⟨hm1, hm2, hm3, fun r hr => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rw [smoothingFactorCD_def, smoothingFactorC_def, smoothingFactorD_def, hneb3, hχ_3]
  rcases hr with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

/-- **Sharpness Counterexample 1 (Opposite-Parity Period Cancellation)**: whenever
$(-1)^{r - 1}\chi(-1) = -s.\mathrm{signScalar}\,E$, projecting a `KatoTowerCocycle` onto the
wrong Betti period component $s$ forces $\sum_\sigma \chi(\sigma)\,Z_n(\sigma) = 0$ identically at
every tower level $n \ge 1$. -/
theorem sharpness_opposite_parity_vanishes {E : Type*} [Field E] [CharZero E] {N k p : ℕ}
    [NeZero N] [Fact p.Prime] (f : HeckeNewform E N k) (hNp : Nat.Coprime N p)
    {r n : ℕ} (hn : 1 ≤ n) (s : PlusMinusSign)
    (Z : KatoTowerCocycle E f hNp r s)
    (χ : DirichletCharacter E (towerModulus N p n))
    (hopp : MatchesPeriodSign χ r s.opposite) :
    ∑ σ : (ZMod (towerModulus N p n))ˣ, χ σ * Z.towerClass n σ = 0 := by
  have hpar : twistParitySign χ r = -s.signScalar E := by
    rw [matchesPeriodSign_iff, PlusMinusSign.signScalar_opposite] at hopp
    exact hopp
  exact unitSum_eq_zero_of_opposite_parity χ r s (Z.towerClass n) (Z.towerClass_neg hn) hpar

/-- **Sharpness Counterexample 2 (Degenerate $(c, d)$-Smoothing $c^{k - 1 - r}\chi(c) = 1$ at
$N = 14, k = 2, r = 1, p = 5, n = 2$)**: for $\chi_5$ lifted to $14 \cdot 5^2 = 350$, $c = 11$ is
coprime to $6 \cdot 14 \cdot 5 = 420$ yet satisfies $11^0 \chi_5(11) = 1$, killing the
$(11, 13)$-smoothed Kato pairing despite non-zero algebraic critical $L$-ratio, while $c' = 13$
($\gcd(13, 420) = 1$) satisfies $13^0 \chi_5(13) = -1 \neq 1$ and yields non-zero smoothing. -/
theorem sharpness_degenerate_smoothing_level14_p5_n2 :
    let hdiv : 5 ∣ towerModulus 14 5 2 := by decide
    let χ₅ : DirichletCharacter ℚ 5 := @legendreDirichletChar ℚ _ 5 ⟨by decide⟩ (by decide)
    let χ : DirichletCharacter ℚ (towerModulus 14 5 2) := DirichletCharacter.changeLevel hdiv χ₅
    let μ : ModularBettiSymbols ℚ (towerModulus 14 5 2) 1 := charEigenBettiSymbols χ 1
    let hc11 : (11 : ℕ).Coprime (towerModulus 14 5 2) := by decide
    let hd13 : (13 : ℕ).Coprime (towerModulus 14 5 2) := by decide
    Nat.Coprime 11 (6 * 14 * 5) ∧ Nat.Coprime 13 (6 * 14 * 5) ∧
    MatchesPeriodSign χ 1 .plus ∧
    μ.algebraicCriticalRatio (unitPlusMinusPeriods ℚ) χ .plus ≠ 0 ∧
    (∑ σ : (ZMod (towerModulus 14 5 2))ˣ,
      χ σ * μ.smoothedCupPairing (k := 2) (ellipticLevel14Newform ℚ).nebentypus
        (unitPlusMinusPeriods ℚ) 1 11 13 hc11 hd13 .plus σ) = 0 ∧
    smoothingFactorCD (ellipticLevel14Newform ℚ).nebentypus χ 2 1 13 13 ≠ 0 := by
  intro hdiv χ₅ χ μ hc11 hd13
  have hχ5_neg1 : χ₅ (-1) = 1 := by
    change χ₅ ((-1 : (ZMod 5)ˣ) : ZMod 5) = 1
    exact (@legendreDirichletChar_apply_unit ℚ _ 5 ⟨by decide⟩ (by decide) (-1)).trans (by decide)
  have hmatch : MatchesPeriodSign χ 1 .plus := by
    rw [matchesPeriodSign_iff, twistParitySign_changeLevel, twistParitySign_def, hχ5_neg1]
    norm_num
  have hratio : μ.algebraicCriticalRatio (unitPlusMinusPeriods ℚ) χ .plus ≠ 0 := by
    rw [ModularBettiSymbols.algebraicCriticalRatio_def,
      charEigenBettiSymbols_twistedCriticalLValue_eq_totient χ 1 hmatch]
    exact div_ne_zero (by norm_num) ((unitPlusMinusPeriods ℚ).period_ne_zero .plus)
  have hχ_11 : χ (11 : ℕ) = 1 := by
    rw [DirichletCharacter.changeLevel_natCast_of_coprime hdiv χ₅ hc11,
      ← ZMod.coe_unitOfCoprime 11 (by decide : Nat.Coprime 11 5)]
    exact (@legendreDirichletChar_apply_unit ℚ _ 5 ⟨by decide⟩ (by decide) _).trans (by decide)
  have hχ_13 : χ (13 : ℕ) = -1 := by
    rw [DirichletCharacter.changeLevel_natCast_of_coprime hdiv χ₅ hd13,
      ← ZMod.coe_unitOfCoprime 13 (by decide : Nat.Coprime 13 5)]
    exact (@legendreDirichletChar_apply_unit ℚ _ 5 ⟨by decide⟩ (by decide) _).trans (by decide)
  have hneb13 : (ellipticLevel14Newform ℚ).nebentypus (13 : ℕ) = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime 13 14).mpr (by decide))
  have hkill :
      (∑ σ : (ZMod (towerModulus 14 5 2))ˣ,
        χ σ * μ.smoothedCupPairing (k := 2) (ellipticLevel14Newform ℚ).nebentypus
          (unitPlusMinusPeriods ℚ) 1 11 13 hc11 hd13 .plus σ) = 0 := by
    change ∑ σ : (ZMod (towerModulus 14 5 2))ˣ,
        χ σ * galoisSmoothCD (ellipticLevel14Newform ℚ).nebentypus 2 1 11 13
          hc11 hd13 (μ.rawCupPairing (unitPlusMinusPeriods ℚ) 1 .plus) σ = 0
    rw [sum_char_mul_galoisSmoothCD, smoothingFactorCD_def, smoothingFactorC_def, hχ_11]
    norm_num
  have hgood : smoothingFactorCD (ellipticLevel14Newform ℚ).nebentypus χ 2 1 13 13 ≠ 0 := by
    rw [smoothingFactorCD_def, smoothingFactorC_def, smoothingFactorD_def, hneb13, hχ_13]
    norm_num
  exact ⟨by decide, by decide, hmatch, hratio, hkill, hgood⟩

/-- **Sharpness Counterexample 3 (Exceptional-Zero Local Euler Vanishing)**: at weight $k = 2$,
tame level $N = 11$, any prime $p$ coprime to $11$, and critical twist $r = 1$, the multiplicative
Hecke newform with exceptional prime eigenvalue $a_p = p + 1$ satisfies
$1 - a_p p^{-1} + p^{-1} = 0$, annihilating the unramified tower sum across EVERY tower level
$n \ge 1$ even when the tame class has non-zero sum $10$. -/
theorem sharpness_exceptional_zero_euler_vanishes {p : ℕ} [Fact p.Prime]
    (hNp : Nat.Coprime 11 p) (n : ℕ) (hn : 1 ≤ n) :
    let fExc : HeckeNewform ℚ 11 2 :=
      heckeNewformOfPrimeEigenvalues (by decide) (by decide) 1
        (fun q => if q = p then (p : ℚ) + 1 else 0)
    let Z : KatoTowerCocycle ℚ fExc hNp 1 .plus :=
      canonicalKatoTowerCocycle fExc hNp 1 .plus (fun _ => 1) (fun _ => by simp)
    untwistedEulerFactorAtP fExc p 1 = 0 ∧
    (∑ w : (ZMod 11)ˣ, (1 : DirichletCharacter ℚ 11) w * Z.tameClass w) = 10 ∧
    (∑ σ : (ZMod (towerModulus 11 p n))ˣ,
      (1 : DirichletCharacter ℚ (towerModulus 11 p n)) σ * Z.towerClass n σ) = 0 := by
  intro fExc Z
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have heul0 : untwistedEulerFactorAtP fExc p 1 = 0 := by
    rw [untwistedEulerFactorAtP_def]
    have hcp : fExc.coeff p = (p : ℚ) + 1 := by
      change (heckeNewformOfPrimeEigenvalues (E := ℚ) (N := 11) (k := 2)
        (by decide) (by decide) 1 _).coeff p = (p : ℚ) + 1
      rw [heckeNewformOfPrimeEigenvalues_coeff_prime _ _ _ _ hp, ite_eq_left rfl]
    have hnp : fExc.nebentypus (p : ℕ) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime p 11).mpr hNp.symm)
    have hpow : (p : ℚ) ^ (((2 : ℕ) : ℤ) - 1 - 2 * ((1 : ℕ) : ℤ)) = ((p : ℚ))⁻¹ := by
      have hexp : (((2 : ℕ) : ℤ) - 1 - 2 * ((1 : ℕ) : ℤ)) = -1 := by norm_num
      rw [hexp, zpow_neg_one]
    rw [hcp, hnp, pow_one, one_mul, hpow]
    field_simp [hp_ne]
    ring
  have htame_sum : (∑ w : (ZMod 11)ˣ, (1 : DirichletCharacter ℚ 11) w * Z.tameClass w) = 10 := by
    have h1 : ∀ w : (ZMod 11)ˣ, (1 : DirichletCharacter ℚ 11) w * Z.tameClass w = 1 := by
      intro w
      change (1 : DirichletCharacter ℚ 11) w * 1 = 1
      simp [MulChar.one_apply_coe]
    rw [Finset.sum_congr rfl (fun w _ => h1 w), Finset.sum_const, Finset.card_univ,
      ZMod.card_units_eq_totient, Nat.totient_prime (by decide : Nat.Prime 11)]
    norm_num
  have htower0 :
      (∑ σ : (ZMod (towerModulus 11 p n))ˣ,
        (1 : DirichletCharacter ℚ (towerModulus 11 p n)) σ * Z.towerClass n σ) = 0 := by
    rw [kato_explicit_reciprocity_principal_euler fExc hNp hn .plus Z, heul0, zero_mul]
  exact ⟨heul0, htame_sum, htower0⟩

/-- **Perrin-Riou / Kato Crystalline Satake Reciprocity Synthesis**: for any normalized Hecke
newform $f$ of tame level $N$ and weight $k$ paired with a local Satake root pair
$S = (\alpha_p, \beta_p)$ at $p \nmid N$ satisfying $1 - \alpha_p p^{-r} \neq 0$, multiplying the
pro-$p$ principal tower trace sum of a `KatoTowerCocycle` at level $n \ge 1$ by the crystalline
Frobenius multiplier $\mathcal{C}_{p, r}(\alpha_p)$ cancels $(1 - \alpha_p p^{-r})$ and isolates
$(1 - p^{r-1}\alpha_p^{-1})(1 - \beta_p p^{-r})$ times the tame pairing sum. -/
theorem kato_crystalline_satake_principal_reciprocity {E : Type*} [Field E] [CharZero E]
    {N k p : ℕ} [NeZero N] [Fact p.Prime] (f : HeckeNewform E N k) (hNp : Nat.Coprime N p)
    (S : NumberTheory.GaussTwistedEuler.SatakeRootPair E)
    (hpS : S.prime = p) (hkS : S.weight = k)
    (hap : S.ap = f.coeff p) (heps : S.epsP = f.nebentypus p)
    {r n : ℕ} (hn : 1 ≤ n) (s : PlusMinusSign) (Z : KatoTowerCocycle E f hNp r s)
    (hnondeg : 1 - S.alpha * (S.prime : E) ^ (-(r : ℤ)) ≠ 0) :
    NumberTheory.GaussTwistedEuler.crystallineMultiplier S.prime (r : ℤ) S.alpha *
        (∑ σ : (ZMod (towerModulus N p n))ˣ,
          (1 : DirichletCharacter E (towerModulus N p n)) σ * Z.towerClass n σ) =
      (1 - (S.prime : E) ^ ((r : ℤ) - 1) * S.alpha⁻¹) *
        (1 - S.beta * (S.prime : E) ^ (-(r : ℤ))) *
        ∑ w : (ZMod N)ˣ, (1 : DirichletCharacter E N) w * Z.tameClass w := by
  have hp_ne : (S.prime : E) ≠ 0 := Nat.cast_ne_zero.mpr S.prime_isPrime.ne_zero
  have heul_eq : untwistedEulerFactorAtP f p r =
      NumberTheory.GaussTwistedEuler.unramifiedEulerFactor S (r : ℤ) := by
    rw [untwistedEulerFactorAtP_def,
      NumberTheory.GaussTwistedEuler.unramifiedEulerFactor_eq_hecke_zpow S hp_ne (r : ℤ),
      hpS, hkS, hap, heps, zpow_neg, zpow_natCast]
  rw [kato_explicit_reciprocity_principal_euler f hNp hn s Z, ← mul_assoc, heul_eq,
    NumberTheory.GaussTwistedEuler.crystallineMultiplier_mul_unramifiedEulerFactor S (r : ℤ)
      hnondeg]

/-- **Syntomic Dual-Exponential Wild-Corestriction Synthesis**: on the ordinary weight-$2$
Beilinson–Kato syntomic tower at $(N, p) = (11, 5)$, wild corestriction from $n = 2$ to $n = 1$
preserves non-vanishing of the Bloch–Kato dual exponential $\exp^*_{5^n, 1}$. -/
theorem ordinarySiegelTowerMod5_cores_expDual_ne_zero :
    let hinv :=
      (NumberTheory.SyntomicLogKernel.ordinaryWeight2Mod5_matrix_and_invertible).2.2.2
    NumberTheory.SyntomicModularDifferential.expDual
        NumberTheory.SyntomicLogKernel.ordinaryWeight2Mod5 (le_refl 2) 11 1 1 hinv
        (NumberTheory.SyntomicModularDifferential.coresSyntomic
          NumberTheory.SyntomicLogKernel.ordinaryWeight2Mod5 11 1 1
          (NumberTheory.SyntomicModularDifferential.beilinsonKatoSyntomicElement
            NumberTheory.SyntomicModularDifferential.ordinarySiegelTowerMod5 2
              (le_refl 1) (le_refl 1) 1 7 13
              NumberTheory.SyntomicModularDifferential.isAdmissibleSmoothing_mod5_7_13)) ≠ 0 := by
  intro hinv h_zero
  have h_tr := (NumberTheory.SyntomicModularDifferential.kato_expDual_beilinsonKato_tower
    NumberTheory.SyntomicModularDifferential.ordinarySiegelTowerMod5 (le_refl 2)
    (le_refl 1) (le_refl 1) (le_refl 1) hinv 1 7 13
    NumberTheory.SyntomicModularDifferential.isAdmissibleSmoothing_mod5_7_13).2.1
  rw [NumberTheory.SyntomicModularDifferential.traceTowerFil_expDual, h_zero] at h_tr
  exact NumberTheory.SyntomicModularDifferential.ordinarySiegelTowerMod5_expDual_ne_zero.1 h_tr.symm

end ConcreteAndSharpness

end NumberTheory.KatoCriticalReciprocity
