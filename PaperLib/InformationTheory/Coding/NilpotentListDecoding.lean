module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.Nilpotent
public import PaperLib.InformationTheory.Coding.HomomorphismCode

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.GroupTheory.Solvable.SmallestIndexNormal
import PaperLib.InformationTheory.Coding.MeanListDecoding
import PaperLib.InformationTheory.Coding.StrongNegativeCorrelation

/-!
# Combinatorial List-Decodability of Nilpotent and Abelian Homomorphism Codes

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that affine homomorphism codes `aHom(G, H)` with finite nilpotent domain `G` and
arbitrary (possibly infinite) codomain `H` are combinatorially economically list-decodable
(`CombEcon`):

- For every finite nilpotent group `G`, arbitrary group `H`, and `ε > 0`,
  `ℓ(aHom(G, H), Λ_{G, H} + ε) ≤ 5 * (1 / ε)^6`.

As immediate corollaries, we obtain:

- Universal `CombEcon` for finite abelian domains with arbitrary codomains;
- Combinatorial list-decodability of abelian-to-abelian homomorphism codes (Dinur–Grigorescu–
  Kopparty–Sudan, STOC 2008) and nilpotent-to-nilpotent homomorphism codes (Guo–Sudan,
  APPROX/RANDOM 2014);
- Universal `CombEcon` for arbitrary finite domains with finite nilpotent codomains (via
  quasivariety domain relaxation);
- Sharpness check showing the `2^m` blowup at `ε = 0` for `(Fin m → ZMod 2) → ZMod 2`.

## Main results

- `PaperLib.Coding.nilpotent_domain_combEcon`: for every finite nilpotent `G`, arbitrary `H`,
  and `ε > 0`, `ℓ(aHom(G, H), Λ_{G, H} + ε) ≤ 5 * (1 / ε)^6`.
- `PaperLib.Coding.dgks_abelian_combEcon`: finite abelian-to-abelian homomorphism codes are
  `CombEcon`.
- `PaperLib.Coding.guoSudan_nilpotent_combEcon`: finite nilpotent-to-nilpotent homomorphism codes
  are `CombEcon`.
- `PaperLib.Coding.abelian_universally_combEcon`: finite abelian `G`, arbitrary `H` is `CombEcon`.
- `PaperLib.Coding.nilpotent_codomain_combEcon`: arbitrary finite `G`, finite nilpotent `H` is
  `CombEcon`.

## References

- I. Dinur, E. Grigorescu, S. Kopparty, and M. Sudan, "Decodability of group homomorphisms beyond
  the Johnson bound", *Proceedings of the 40th Annual ACM Symposium on Theory of Computing
  (STOC 2008)*, pp. 275–284, 2008.
- A. Guo and M. Sudan, "List decoding group homomorphisms between supersolvable groups",
  *Approximation, Randomization, and Combinatorial Optimization. Algorithms and Techniques
  (APPROX/RANDOM 2014)*, LIPIcs vol. 28, pp. 737–747, 2014.
- L. Babai, T. J. F. Black, and A. Wuu, "List-decoding homomorphism codes with arbitrary
  codomains", arXiv:1806.02969, 2018.
-/

public section

namespace PaperLib.Coding

open PaperLib.GroupTheory
open scoped BigOperators

/-! ### Elementary Complex Bessel Inequality and Prime-Order Character Orthogonality -/

section FourierBessel

/-- Elementary finite-dimensional Bessel inequality over `ℂ`: if `e : ι → G → ℂ` satisfies
`∑ g, e i g * conj (e j g) = if i = j then |G| else 0`, then for any `F : G → ℂ` the normalized
Fourier coefficients `c i = (∑ g, F g * conj (e i g)) / |G|` satisfy
`∑ i, normSq (c i) ≤ (∑ g, normSq (F g)) / |G|`. -/
private theorem complex_bessel_ineq {G ι : Type*} [Fintype G] [Nonempty G] [Fintype ι]
    [DecidableEq ι] (e : ι → G → ℂ) (F : G → ℂ)
    (horth : ∀ i j : ι,
      ∑ g : G, e i g * starRingEnd ℂ (e j g) = if i = j then (Fintype.card G : ℂ) else 0) :
    ∑ i : ι, Complex.normSq ((∑ g : G, F g * starRingEnd ℂ (e i g)) / (Fintype.card G : ℂ)) ≤
      (∑ g : G, Complex.normSq (F g)) / (Fintype.card G : ℝ) := by
  let N : ℝ := Fintype.card G
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  let c : ι → ℂ := fun i => (∑ g : G, F g * starRingEnd ℂ (e i g)) / (N : ℂ)
  let R : G → ℂ := fun g => F g - ∑ i : ι, c i * e i g
  have hnonneg : (0 : ℝ) ≤ ∑ g : G, Complex.normSq (R g) :=
    Finset.sum_nonneg fun g _ => Complex.normSq_nonneg _
  have hnormSq_eq : ∀ z : ℂ, (Complex.normSq z : ℂ) = z * starRingEnd ℂ z := fun z =>
    (Complex.mul_conj z).symm
  have hsum_Fc : ∀ i : ι, ∑ g : G, F g * starRingEnd ℂ (e i g) = (N : ℂ) * c i := fun i => by
    dsimp only [c]; exact (mul_div_cancel₀ _ hNc).symm
  have hsum_cF : ∀ i : ι, ∑ g : G, e i g * starRingEnd ℂ (F g) = (N : ℂ) * starRingEnd ℂ (c i) := by
    intro i
    have h1 := congrArg (starRingEnd ℂ) (hsum_Fc i)
    simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h1
    have hNconj : starRingEnd ℂ (N : ℂ) = (N : ℂ) := Complex.conj_ofReal N
    rw [hNconj] at h1
    calc
      ∑ g : G, e i g * starRingEnd ℂ (F g)
          = ∑ g : G, starRingEnd ℂ (F g) * e i g :=
            Finset.sum_congr rfl fun g _ => mul_comm _ _
      _ = (N : ℂ) * starRingEnd ℂ (c i) := h1
  have hexp : (∑ g : G, R g * starRingEnd ℂ (R g)) =
      (∑ g : G, F g * starRingEnd ℂ (F g)) - (N : ℂ) * ∑ i : ι, c i * starRingEnd ℂ (c i) := by
    have hpt : ∀ g : G, R g * starRingEnd ℂ (R g) =
        F g * starRingEnd ℂ (F g) -
        (∑ i : ι, starRingEnd ℂ (c i) * (F g * starRingEnd ℂ (e i g))) -
        (∑ i : ι, c i * (e i g * starRingEnd ℂ (F g))) +
        ∑ i : ι, ∑ j : ι, c i * starRingEnd ℂ (c j) * (e i g * starRingEnd ℂ (e j g)) := by
      intro g
      dsimp only [R]
      rw [map_sub, map_sum]
      simp_rw [map_mul]
      rw [sub_mul, mul_sub, mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul_sum]
      have h1 : ∑ i : ι, F g * (starRingEnd ℂ (c i) * starRingEnd ℂ (e i g)) =
          ∑ i : ι, starRingEnd ℂ (c i) * (F g * starRingEnd ℂ (e i g)) :=
        Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ i : ι, c i * e i g * starRingEnd ℂ (F g) =
          ∑ i : ι, c i * (e i g * starRingEnd ℂ (F g)) :=
        Finset.sum_congr rfl fun i _ => by ring
      have h3 : ∑ i : ι, ∑ j : ι, c i * e i g * (starRingEnd ℂ (c j) * starRingEnd ℂ (e j g)) =
          ∑ i : ι, ∑ j : ι, c i * starRingEnd ℂ (c j) * (e i g * starRingEnd ℂ (e j g)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, h3]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA : ∑ g : G, ∑ i : ι, starRingEnd ℂ (c i) * (F g * starRingEnd ℂ (e i g)) =
        (N : ℂ) * ∑ i : ι, c i * starRingEnd ℂ (c i) := by
      rw [Finset.sum_comm]
      calc
        ∑ i : ι, ∑ g : G, starRingEnd ℂ (c i) * (F g * starRingEnd ℂ (e i g))
            = ∑ i : ι, starRingEnd ℂ (c i) * ∑ g : G, F g * starRingEnd ℂ (e i g) :=
              Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : ι, starRingEnd ℂ (c i) * ((N : ℂ) * c i) := by simp_rw [hsum_Fc]
        _ = (N : ℂ) * ∑ i : ι, c i * starRingEnd ℂ (c i) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hB : ∑ g : G, ∑ i : ι, c i * (e i g * starRingEnd ℂ (F g)) =
        (N : ℂ) * ∑ i : ι, c i * starRingEnd ℂ (c i) := by
      rw [Finset.sum_comm]
      calc
        ∑ i : ι, ∑ g : G, c i * (e i g * starRingEnd ℂ (F g))
            = ∑ i : ι, c i * ∑ g : G, e i g * starRingEnd ℂ (F g) :=
              Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : ι, c i * ((N : ℂ) * starRingEnd ℂ (c i)) := by simp_rw [hsum_cF]
        _ = (N : ℂ) * ∑ i : ι, c i * starRingEnd ℂ (c i) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hC : ∑ g : G, ∑ i : ι, ∑ j : ι,
          c i * starRingEnd ℂ (c j) * (e i g * starRingEnd ℂ (e j g)) =
        (N : ℂ) * ∑ i : ι, c i * starRingEnd ℂ (c i) := by
      rw [Finset.sum_comm]
      have hswap : ∀ i : ι,
          ∑ g : G, ∑ j : ι, c i * starRingEnd ℂ (c j) * (e i g * starRingEnd ℂ (e j g)) =
          ∑ j : ι, c i * starRingEnd ℂ (c j) * ∑ g : G, e i g * starRingEnd ℂ (e j g) := by
        intro i
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      simp_rw [hswap, horth]
      calc
        ∑ i : ι, ∑ j : ι, c i * starRingEnd ℂ (c j) * (if i = j then (N : ℂ) else 0)
            = ∑ i : ι, c i * starRingEnd ℂ (c i) * (N : ℂ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = (N : ℂ) * ∑ i : ι, c i * starRingEnd ℂ (c i) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hA, hB, hC]
    ring
  have hre := congrArg Complex.re hexp
  have hre_sum : ∀ u : G → ℂ,
      (∑ x : G, u x * starRingEnd ℂ (u x)).re = ∑ x : G, Complex.normSq (u x) := by
    intro u
    have : ∑ x : G, u x * starRingEnd ℂ (u x) = ((∑ x : G, Complex.normSq (u x) : ℝ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun x _ => Complex.mul_conj (u x)
    rw [this, Complex.ofReal_re]
  rw [Complex.sub_re, hre_sum R, hre_sum F] at hre
  have hre_c : ((N : ℂ) * ∑ i : ι, c i * starRingEnd ℂ (c i)).re =
      N * ∑ i : ι, Complex.normSq (c i) := by
    have : (N : ℂ) * ∑ i : ι, c i * starRingEnd ℂ (c i) =
        ((N * ∑ i : ι, Complex.normSq (c i) : ℝ) : ℂ) := by
      push_cast; congr 1; exact Finset.sum_congr rfl fun i _ => Complex.mul_conj (c i)
    rw [this, Complex.ofReal_re]
  rw [hre_c] at hre
  have hle : N * ∑ i : ι, Complex.normSq (c i) ≤ ∑ g : G, Complex.normSq (F g) := by linarith
  have hle' : (∑ i : ι, Complex.normSq (c i)) * N ≤ ∑ g : G, Complex.normSq (F g) := by linarith
  exact (le_div_iff₀ hNpos).mpr hle'

/-- Prime-order character map `zmodChar q k = exp (2 π i * k.val / q)`. -/
private noncomputable def zmodChar (q : ℕ) (k : ZMod q) : ℂ :=
  (Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))) ^ k.val

private theorem zmodChar_normSq (q : ℕ) (k : ZMod q) :
    Complex.normSq (zmodChar q k) = 1 := by
  have h1 : Complex.normSq (Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))) = 1 := by
    have hrew : (2 * Real.pi * Complex.I / (q : ℂ)) =
        ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [zmodChar, map_pow, h1, one_pow]

private theorem zmodChar_add {q : ℕ} [NeZero q] (a b : ZMod q) :
    zmodChar q (a + b) = zmodChar q a * zmodChar q b := by
  have hω : Complex.exp (2 * Real.pi * Complex.I / (q : ℂ)) ^ q = 1 :=
    (Complex.isPrimitiveRoot_exp q (NeZero.ne q)).pow_eq_one
  simp only [zmodChar, ← pow_add, ZMod.val_add]
  have hmod : a.val + b.val = q * ((a.val + b.val) / q) + (a.val + b.val) % q :=
    (Nat.div_add_mod (a.val + b.val) q).symm
  conv_rhs => rw [hmod, pow_add, pow_mul, hω, one_pow, one_mul]

private theorem zmodChar_zero {q : ℕ} : zmodChar q 0 = 1 := by
  simp [zmodChar]

private theorem zmodChar_conj {q : ℕ} [NeZero q] (a : ZMod q) :
    starRingEnd ℂ (zmodChar q a) = zmodChar q (-a) := by
  have hne : zmodChar q a ≠ 0 := by
    intro h0
    have := zmodChar_normSq q a
    rw [h0, map_zero] at this
    norm_num at this
  apply mul_left_cancel₀ hne
  rw [Complex.mul_conj, zmodChar_normSq q a, Complex.ofReal_one,
    ← zmodChar_add, add_neg_cancel, zmodChar_zero]

private theorem zmodChar_mul_nat {q : ℕ} [NeZero q] (a : ℕ) (z : ZMod q) :
    zmodChar q ((a : ZMod q) * z) = (zmodChar q z) ^ a := by
  induction a with
  | zero => simp [zmodChar_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, zmodChar_add, ih, pow_succ]

private theorem zmodChar_ne_one_of_ne_zero {q : ℕ} (hq : Nat.Prime q) {z : ZMod q} (hz : z ≠ 0) :
    zmodChar q z ≠ 1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hω := Complex.isPrimitiveRoot_exp q hq.ne_zero
  have hpos : z.val ≠ 0 := fun h0 => hz ((ZMod.val_eq_zero z).mp h0)
  have hlt : z.val < q := ZMod.val_lt z
  exact hω.pow_ne_one_of_pos_of_lt hpos hlt

private theorem sum_Ico_zmodChar {q : ℕ} (hq : Nat.Prime q) (z : ZMod q) :
    ∑ a ∈ Finset.Ico 1 q, zmodChar q ((a : ZMod q) * z) =
      if z = 0 then ((q - 1 : ℕ) : ℂ) else (-1 : ℂ) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  by_cases hz : z = 0
  · subst hz
    simp only [mul_zero, zmodChar_zero, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      ↓reduceIte]
  · simp only [hz, ↓reduceIte]
    simp_rw [zmodChar_mul_nat]
    set ζ : ℂ := zmodChar q z
    have hζ1 : ζ ≠ 1 := zmodChar_ne_one_of_ne_zero hq hz
    have hζq : ζ ^ q = 1 := by
      rw [← zmodChar_mul_nat, ZMod.natCast_self, zero_mul, zmodChar_zero]
    have hrange : ∑ a ∈ Finset.range q, ζ ^ a = 0 := by
      have hgeom : (ζ - 1) * ∑ a ∈ Finset.range q, ζ ^ a = ζ ^ q - 1 := by
        rw [mul_comm]; exact geom_sum_mul ζ q
      rw [hζq, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ1)
    have hsplit : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have hqpos : 0 < q := hq.pos
      omega
    rw [hsplit, Finset.sum_insert (by simp)] at hrange
    simp only [pow_zero] at hrange
    exact eq_neg_of_add_eq_zero_right hrange

/-- Orthogonality of prime-order group characters `G →* Multiplicative (ZMod q)`. -/
private theorem sum_zmodChar_hom_eq_zero {G : Type*} [Group G] [Fintype G] {q : ℕ}
    (hq : Nat.Prime q) {a : ℕ} (ha1 : 1 ≤ a) (haq : a < q)
    {χ : G →* Multiplicative (ZMod q)} (hχ : χ ≠ 1) :
    ∑ g : G, zmodChar q ((a : ZMod q) * Multiplicative.toAdd (χ g)) = 0 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨h, hh⟩ : ∃ h : G, χ h ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hχ (MonoidHom.ext hall)
  have hh0 : Multiplicative.toAdd (χ h) ≠ 0 := fun h0 =>
    hh (Multiplicative.toAdd.injective (by simpa using h0))
  have hmul0 : (a : ZMod q) * Multiplicative.toAdd (χ h) ≠ 0 := by
    intro h0
    set z : ZMod q := Multiplicative.toAdd (χ h)
    have hcast : ((a * z.val : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact h0
    have hdvd : q ∣ a * z.val := (ZMod.natCast_eq_zero_iff (a * z.val) q).mp hcast
    rcases hq.dvd_mul.mp hdvd with hda | hdz
    · exact absurd (Nat.le_of_dvd (by omega) hda) (by omega)
    · have hzpos : 0 < z.val := Nat.pos_of_ne_zero fun hzv => hh0 ((ZMod.val_eq_zero z).mp hzv)
      exact absurd (Nat.le_of_dvd hzpos hdz) (not_le_of_gt (ZMod.val_lt z))
  let ξ : G → ℂ := fun g => zmodChar q ((a : ZMod q) * Multiplicative.toAdd (χ g))
  have hξ_mul : ∀ x y : G, ξ (x * y) = ξ x * ξ y := fun x y => by
    simp only [ξ, map_mul, toAdd_mul, mul_add, zmodChar_add]
  have hξ_ne : ξ h ≠ 1 := zmodChar_ne_one_of_ne_zero hq hmul0
  have hshift : ξ h * ∑ g : G, ξ g = ∑ g : G, ξ g := by
    rw [Finset.mul_sum]
    simp_rw [← hξ_mul]
    exact Equiv.sum_comp (Equiv.mulLeft h) ξ
  have hzero : (ξ h - 1) * ∑ g : G, ξ g = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hξ_ne)

/-- Fourier–Bessel list-size bound for homomorphisms from any finite group `G` into a fixed
prime-order subgroup `U ≤ H` (`|U| = q ≥ p`): at most `(1 / ε)^2` homomorphisms `G →* H` with
image inside `U` can agree with `f_ψ : G → H` on at least `1 / p + ε` of `G`. -/
private theorem card_hom_into_prime_subgroup_le {G H : Type*} [Group G] [Fintype G] [Group H]
    {U : Subgroup H} {p q : ℕ} (hq : Nat.Prime q) (hpq : p ≤ q) (hp_pos : 0 < p)
    (hUcard : Nat.card U = q) (f_ψ : G → H) {ε : ℝ} (hε : 0 < ε)
    (S : Finset (G →* H))
    (hS_range : ∀ δ ∈ S, δ.range ≤ U)
    (hS_agr : ∀ δ ∈ S, 1 / (p : ℝ) + ε ≤ agreement (δ : G → H) f_ψ) :
    (S.card : ℝ) ≤ (1 / ε) ^ 2 := by
  classical
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Finite U := Nat.finite_of_card_ne_zero (hUcard ▸ hq.ne_zero)
  let _ : Fintype U := Fintype.ofFinite U
  have : IsCyclic U := isCyclic_of_prime_card hUcard
  let ι : U ≃* Multiplicative (ZMod q) :=
    mulEquivOfCyclicCardEq (by
      rw [hUcard, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  -- Convert each `δ : S` to a homomorphism `χ δ : G →* Multiplicative (ZMod q)`.
  let χ : S → (G →* Multiplicative (ZMod q)) := fun δ =>
    ι.toMonoidHom.comp (δ.1.codRestrict U fun g => hS_range δ.1 δ.2 ⟨g, rfl⟩)
  have hχ_inj : Function.Injective χ := by
    intro δ₁ δ₂ hEq
    apply Subtype.ext; ext g
    have hg := DFunLike.congr_fun hEq g
    have hg' := ι.injective hg
    exact congrArg Subtype.val hg'
  let e : ℕ → S → G → ℂ := fun a δ g =>
    zmodChar q ((a : ZMod q) * Multiplicative.toAdd (χ δ g))
  let F : ℕ → G → ℂ := fun a g =>
    if h : f_ψ g ∈ U then zmodChar q ((a : ZMod q) * Multiplicative.toAdd (ι ⟨f_ψ g, h⟩)) else 0
  let c : ℕ → S → ℂ := fun a δ =>
    (∑ g : G, F a g * starRingEnd ℂ (e a δ g)) / (Fintype.card G : ℂ)
  -- Step 1: For each `a ∈ Ico 1 q`, `e a` is orthogonal, so Bessel gives
  -- `∑ δ : S, normSq (c a δ) ≤ 1`.
  have hbessel : ∀ a ∈ Finset.Ico 1 q, ∑ δ : S, Complex.normSq (c a δ) ≤ 1 := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
    have haq : a < q := (Finset.mem_Ico.mp ha).2
    have horth : ∀ i j : S,
        ∑ g : G, e a i g * starRingEnd ℂ (e a j g) = if i = j then (Fintype.card G : ℂ) else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have h1 : ∀ g : G, e a i g * starRingEnd ℂ (e a i g) = 1 := fun g => by
          rw [Complex.mul_conj, zmodChar_normSq q, Complex.ofReal_one]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      · simp only [hij, ↓reduceIte]
        let η : G →* Multiplicative (ZMod q) :=
          { toFun := fun g => χ i g * (χ j g)⁻¹
            map_one' := by simp
            map_mul' := fun x y => by
              simp only [map_mul, mul_inv]
              ac_rfl }
        have hη_ne : η ≠ 1 := by
          intro h1
          apply hij
          apply hχ_inj
          apply MonoidHom.ext
          intro g
          have hg : χ i g * (χ j g)⁻¹ = 1 := DFunLike.congr_fun h1 g
          exact mul_inv_eq_one.mp hg
        have hpt : ∀ g : G, e a i g * starRingEnd ℂ (e a j g) =
            zmodChar q ((a : ZMod q) * Multiplicative.toAdd (η g)) := fun g => by
          simp only [e, η, MonoidHom.coe_mk, OneHom.coe_mk, zmodChar_conj, ← zmodChar_add,
            toAdd_mul, toAdd_inv]
          congr 1; ring
        simp_rw [hpt]
        exact sum_zmodChar_hom_eq_zero hq ha1 haq hη_ne
    have hB := complex_bessel_ineq (e a) (F a) horth
    have hF_le : (∑ g : G, Complex.normSq (F a g)) / (Fintype.card G : ℝ) ≤ 1 := by
      have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      rw [div_le_one hGpos]
      calc
        ∑ g : G, Complex.normSq (F a g)
            ≤ ∑ _g : G, (1 : ℝ) := by
              refine Finset.sum_le_sum fun g _ => ?_
              dsimp only [F]
              split_ifs
              · rw [zmodChar_normSq q]
              · simp
        _ = (Fintype.card G : ℝ) := by simp
    exact hB.trans hF_le
  -- Step 2: For each `δ : S`, `(∑ a ∈ Ico 1 q, c a δ).re ≥ q * ε`.
  have hlower : ∀ δ : S, (q : ℝ) * ε ≤ ∑ a ∈ Finset.Ico 1 q, ‖c a δ‖ := by
    intro δ
    have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_c : ∑ a ∈ Finset.Ico 1 q, c a δ =
        ((∑ g : G, if h : f_ψ g ∈ U then
            if δ.1 g = f_ψ g then ((q - 1 : ℕ) : ℂ) else (-1 : ℂ) else 0) /
          (Fintype.card G : ℂ)) := by
      simp only [c, ← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hgU : f_ψ g ∈ U
      · simp only [F, e, hgU, ↓reduceDIte]
        have hterm : ∀ a ∈ Finset.Ico 1 q,
            zmodChar q ((a : ZMod q) * Multiplicative.toAdd (ι ⟨f_ψ g, hgU⟩)) *
              starRingEnd ℂ (zmodChar q ((a : ZMod q) * Multiplicative.toAdd (χ δ g))) =
            zmodChar q ((a : ZMod q) *
              (Multiplicative.toAdd (ι ⟨f_ψ g, hgU⟩) - Multiplicative.toAdd (χ δ g))) := by
          intro a _
          rw [zmodChar_conj, ← zmodChar_add]
          congr 1; ring
        rw [Finset.sum_congr rfl hterm, sum_Ico_zmodChar hq]
        have hiff : Multiplicative.toAdd (ι ⟨f_ψ g, hgU⟩) - Multiplicative.toAdd (χ δ g) = 0 ↔
            δ.1 g = f_ψ g := by
          rw [sub_eq_zero]
          constructor
          · intro hEq
            have h1 := ι.injective (Multiplicative.toAdd.injective hEq)
            exact (congrArg Subtype.val h1).symm
          · intro hEq
            apply congrArg Multiplicative.toAdd
            apply congrArg ι
            apply Subtype.ext
            exact hEq.symm
        by_cases hfg : δ.1 g = f_ψ g
        · simp only [hiff.mpr hfg, hfg, ↓reduceIte]
        · simp only [mt hiff.mp hfg, hfg, ↓reduceIte]
      · simp [F, hgU]
    -- Take real parts:
    have hre_eq : (∑ a ∈ Finset.Ico 1 q, c a δ).re =
        (q : ℝ) * agreement (δ.1 : G → H) f_ψ -
          ((Finset.univ.filter fun g : G => f_ψ g ∈ U).card : ℝ) / (Fintype.card G : ℝ) := by
      rw [hsum_c]
      have hnum : (∑ g : G, if h : f_ψ g ∈ U then
            if δ.1 g = f_ψ g then ((q - 1 : ℕ) : ℂ) else (-1 : ℂ) else 0) =
          (((q : ℝ) * ((Finset.univ.filter fun g : G => δ.1 g = f_ψ g).card : ℝ) -
            ((Finset.univ.filter fun g : G => f_ψ g ∈ U).card : ℝ) : ℝ) : ℂ) := by
        have hpt : ∀ g : G,
            (if h : f_ψ g ∈ U then
              if δ.1 g = f_ψ g then ((q - 1 : ℕ) : ℂ) else (-1 : ℂ) else 0) =
            (if δ.1 g = f_ψ g then (q : ℂ) else 0) - (if f_ψ g ∈ U then (1 : ℂ) else 0) := by
          intro g
          by_cases hgU : f_ψ g ∈ U
          · by_cases hfg : δ.1 g = f_ψ g
            · simp only [hgU, hfg, ↓reduceDIte, ↓reduceIte]
              rw [Nat.cast_sub hq.one_lt.le, Nat.cast_one]
            · simp only [hgU, hfg, ↓reduceDIte, ↓reduceIte, zero_sub]
          · have hne : δ.1 g ≠ f_ψ g := fun h => hgU (h ▸ hS_range δ.1 δ.2 ⟨g, rfl⟩)
            simp [hgU, hne]
        simp_rw [hpt]
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
        push_cast; ring
      rw [hnum]
      have hdiv_cast : (((q : ℝ) * ((Finset.univ.filter fun g : G => δ.1 g = f_ψ g).card : ℝ) -
            ((Finset.univ.filter fun g : G => f_ψ g ∈ U).card : ℝ) : ℝ) : ℂ) /
          (Fintype.card G : ℂ) =
          ((((q : ℝ) * ((Finset.univ.filter fun g : G => δ.1 g = f_ψ g).card : ℝ) -
            ((Finset.univ.filter fun g : G => f_ψ g ∈ U).card : ℝ)) /
            (Fintype.card G : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hdiv_cast, Complex.ofReal_re, sub_div, mul_div_assoc]
      congr 2
      rw [agreement_eq_ncard_div, Set.ncard_eq_toFinset_card']
      have hfin_eq : (equalizer (δ.1 : G → H) f_ψ).toFinset =
          Finset.univ.filter fun g : G => δ.1 g = f_ψ g := by
        ext g; simp [mem_equalizer_iff]
      rw [hfin_eq]
    have hagr := hS_agr δ.1 δ.2
    have hU_le_1 : ((Finset.univ.filter fun g : G => f_ψ g ∈ U).card : ℝ) /
        (Fintype.card G : ℝ) ≤ 1 := by
      rw [div_le_one hGpos]
      exact_mod_cast (Finset.card_le_univ _)
    have hqp : (1 : ℝ) ≤ (q : ℝ) * (1 / (p : ℝ)) := by
      rw [mul_one_div, one_le_div (Nat.cast_pos.mpr hp_pos)]
      exact_mod_cast hpq
    have hre_ge : (q : ℝ) * ε ≤ (∑ a ∈ Finset.Ico 1 q, c a δ).re := by
      rw [hre_eq]
      have hq_nn : (0 : ℝ) ≤ q := by positivity
      have hmul := mul_le_mul_of_nonneg_left hagr hq_nn
      linarith
    calc
      (q : ℝ) * ε ≤ (∑ a ∈ Finset.Ico 1 q, c a δ).re := hre_ge
      _ = ∑ a ∈ Finset.Ico 1 q, (c a δ).re := by simp
      _ ≤ ∑ a ∈ Finset.Ico 1 q, ‖c a δ‖ := Finset.sum_le_sum fun a _ => Complex.re_le_norm _
  -- Step 3: Cauchy–Schwarz on `a ∈ Ico 1 q`, then sum over `δ : S`.
  have hcs_each : ∀ δ : S, ((q : ℝ) * ε) ^ 2 ≤
      ((q - 1 : ℕ) : ℝ) * ∑ a ∈ Finset.Ico 1 q, Complex.normSq (c a δ) := by
    intro δ
    have h1 := hlower δ
    have hsq : ((q : ℝ) * ε) ^ 2 ≤ (∑ a ∈ Finset.Ico 1 q, ‖c a δ‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico 1 q) (f := fun a => ‖c a δ‖)
    simp only [Nat.card_Ico, ← Complex.normSq_eq_norm_sq] at hcs
    exact hsq.trans hcs
  have hsum_S : (S.card : ℝ) * ((q : ℝ) * ε) ^ 2 ≤ ((q - 1 : ℕ) : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) * ((q : ℝ) * ε) ^ 2
          = ∑ _δ : S, ((q : ℝ) * ε) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ δ : S, ((q - 1 : ℕ) : ℝ) * ∑ a ∈ Finset.Ico 1 q, Complex.normSq (c a δ) :=
            Finset.sum_le_sum fun δ _ => hcs_each δ
      _ = ((q - 1 : ℕ) : ℝ) * ∑ a ∈ Finset.Ico 1 q, ∑ δ : S, Complex.normSq (c a δ) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ ((q - 1 : ℕ) : ℝ) * ∑ _a ∈ Finset.Ico 1 q, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => hbessel a ha) (by positivity)
      _ = ((q - 1 : ℕ) : ℝ) ^ 2 := by
            simp [Finset.sum_const, Nat.card_Ico, sq]
  have hqm1_le : ((q - 1 : ℕ) : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by
    have hle : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
    exact pow_le_pow_left₀ (by positivity) hle 2
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hq.pos) 2
  have hcomb : (S.card : ℝ) * ε ^ 2 * (q : ℝ) ^ 2 ≤ 1 * (q : ℝ) ^ 2 := by
    have : (S.card : ℝ) * ((q : ℝ) * ε) ^ 2 = (S.card : ℝ) * ε ^ 2 * (q : ℝ) ^ 2 := by ring
    linarith
  have hS_eps2 : (S.card : ℝ) * ε ^ 2 ≤ 1 := le_of_mul_le_mul_right hcomb hq2_pos
  rw [div_pow, one_pow]
  exact (le_div_iff₀ (pow_pos hε 2)).mpr hS_eps2

end FourierBessel

/-! ### Bucket Analysis for Finite Nilpotent Domains -/

section NilpotentBucket

/-- In a finite nilpotent group `G`, if a subgroup `K ≠ ⊤` has index `< p^2` and every prime
divisor of `[G : K]` is `≥ p`, then `[G : K]` is prime, `K` is maximal (`IsCoatom`), and `K` is
normal in `G`. -/
private theorem nilpotent_prime_index_normal_of_index_lt_sq {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {p : ℕ} {K : Subgroup G}
    (hKtop : K ≠ ⊤) (hidx_lt : K.index < p ^ 2)
    (hprime_ge : ∀ q : ℕ, Nat.Prime q → q ∣ K.index → p ≤ q) :
    Nat.Prime K.index ∧ IsCoatom K ∧ K.Normal := by
  let _ : Fintype G := Fintype.ofFinite G
  have hidx_pos : 0 < K.index := by
    have hmul := Subgroup.index_mul_card K
    by_contra hle
    have h0 : K.index = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
    rw [h0, zero_mul] at hmul
    exact Fintype.card_ne_zero (Nat.card_eq_fintype_card.symm.trans hmul.symm)
  have hidx_ge2 : 2 ≤ K.index := by
    have hne1 : K.index ≠ 1 := fun h1 => hKtop (Subgroup.index_eq_one.mp h1)
    omega
  have hprime : Nat.Prime K.index := by
    by_contra hnot
    obtain ⟨q₁, hq₁p, hq₁d⟩ := Nat.exists_prime_and_dvd (by omega : K.index ≠ 1)
    obtain ⟨m, hm⟩ := hq₁d
    have hm1 : m ≠ 1 := by
      intro hm1
      subst hm1
      rw [mul_one] at hm
      exact hnot (hm ▸ hq₁p)
    obtain ⟨q₂, hq₂p, hq₂d⟩ := Nat.exists_prime_and_dvd hm1
    have hq₂K : q₂ ∣ K.index := hm ▸ dvd_mul_of_dvd_right hq₂d q₁
    have hp1 : p ≤ q₁ := hprime_ge q₁ hq₁p (hm ▸ dvd_mul_right q₁ m)
    have hp2 : p ≤ q₂ := hprime_ge q₂ hq₂p hq₂K
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hm; omega
      · exact hpos
    have hq2_le : q₂ ≤ m := Nat.le_of_dvd hm_pos hq₂d
    have hsq : p ^ 2 ≤ K.index := by
      rw [hm, sq]
      exact Nat.mul_le_mul hp1 (hp2.trans hq2_le)
    omega
  have hcoat : IsCoatom K := Subgroup.isCoatom_of_index_prime hprime
  have hnorm : K.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom K Group.normalizerCondition_of_isNilpotent hcoat
  exact ⟨hprime, hcoat, hnorm⟩

/-- Distinct subgroups of prime orders intersect trivially. -/
private theorem inf_eq_bot_of_prime_card_ne {H : Type*} [Group H] {U₁ U₂ : Subgroup H} {q₁ q₂ : ℕ}
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
    (h1 : Nat.card U₁ = q₁) (h2 : Nat.card U₂ = q₂) (hne : U₁ ≠ U₂) :
    U₁ ⊓ U₂ = ⊥ := by
  have : Finite U₁ := Nat.finite_of_card_ne_zero (h1 ▸ hq₁.ne_zero)
  have : Finite U₂ := Nat.finite_of_card_ne_zero (h2 ▸ hq₂.ne_zero)
  have hdvd1 : Nat.card (U₁ ⊓ U₂ : Subgroup H) ∣ q₁ := h1 ▸ Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime hq₁).mp hdvd1 with hc1 | hcq1
  · exact (Subgroup.card_eq_one.mp hc1)
  · exfalso
    have hle1 : U₁ ≤ U₁ ⊓ U₂ := by
      have hcard_eq : Nat.card (U₁ ⊓ U₂ : Subgroup H) = Nat.card U₁ := hcq1.trans h1.symm
      have : Finite (U₁ ⊓ U₂ : Subgroup H) := Finite.of_injective
        (Set.inclusion (SetLike.coe_subset_coe.mpr inf_le_left)) (Set.inclusion_injective _)
      have hset := Set.eq_of_subset_of_ncard_le (SetLike.coe_subset_coe.mpr (inf_le_left (b := U₂)))
        (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact le_of_eq hcard_eq.symm)
      exact (SetLike.coe_injective hset).ge
    have hU12 : U₁ ≤ U₂ := hle1.trans inf_le_right
    have hdvd2 : q₁ ∣ q₂ := h1 ▸ h2 ▸ Subgroup.card_dvd_of_le hU12
    rcases (Nat.dvd_prime hq₂).mp hdvd2 with hq1_1 | hq12
    · exact hq₁.ne_one hq1_1
    · subst hq12
      have hset := Set.eq_of_subset_of_ncard_le (SetLike.coe_subset_coe.mpr hU12)
        (by
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
          change Nat.card U₂ ≤ Nat.card U₁
          rw [h1, h2])
      exact hne (SetLike.coe_injective hset)

/-- Central-cocycle criterion: if `K₁ = Eq(ψ, φ₁)` and `K₂ = Eq(ψ, φ₂)` are distinct maximal
normal subgroups of `G` and `K₁ ⊓ K₂ < Eq(φ₁, φ₂)`, then `g ↦ ψ(g)⁻¹ * φ₁(g)` takes values in
the centralizer of `ψ(G)`. -/
private theorem central_cocycle_of_eq_gt_inf {G H : Type*} [Group G] [Group H]
    {ψ φ₁ φ₂ : G →* H}
    (hK1_coat : IsCoatom (equalizerSubgroup ψ φ₁))
    (hK2_coat : IsCoatom (equalizerSubgroup ψ φ₂))
    (hK1_norm : (equalizerSubgroup ψ φ₁).Normal)
    (hK2_norm : (equalizerSubgroup ψ φ₂).Normal)
    (hK_ne : equalizerSubgroup ψ φ₁ ≠ equalizerSubgroup ψ φ₂)
    (hgt : equalizerSubgroup ψ φ₁ ⊓ equalizerSubgroup ψ φ₂ < equalizerSubgroup φ₁ φ₂) :
    ∀ g y : G, (ψ g)⁻¹ * φ₁ g * ψ y = ψ y * ((ψ g)⁻¹ * φ₁ g) := by
  let K₁ := equalizerSubgroup ψ φ₁
  let K₂ := equalizerSubgroup ψ φ₂
  have hsup : K₂ ⊔ K₁ = ⊤ := by
    have hnot : ¬ K₁ ≤ K₂ := fun hle => hK_ne (le_antisymm hle (by
      rcases hK1_coat.2 K₂ (lt_of_le_of_ne hle hK_ne) with htop
      exact absurd htop hK2_coat.1))
    have hlt : K₂ < K₂ ⊔ K₁ := lt_of_le_of_ne le_sup_left fun hEq =>
      hnot (le_sup_right.trans hEq.symm.le)
    exact hK2_coat.2 _ hlt
  -- Every `g ∈ G` can be written as `a * b` with `a ∈ K₂` and `b ∈ K₁`.
  have hmul_cov : ∀ g : G, ∃ a ∈ K₂, ∃ b ∈ K₁, a * b = g := by
    let P : Subgroup G :=
      { carrier := {g | ∃ a ∈ K₂, ∃ b ∈ K₁, a * b = g}
        one_mem' := ⟨1, K₂.one_mem, 1, K₁.one_mem, mul_one 1⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * a₂, K₂.mul_mem ha₁ ha₂, (a₂⁻¹ * b₁ * a₂) * b₂,
            K₁.mul_mem (by simpa only [inv_inv] using hK1_norm.conj_mem b₁ hb₁ a₂⁻¹) hb₂, ?_⟩
          group
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          refine ⟨a⁻¹, K₂.inv_mem ha, a * b⁻¹ * a⁻¹,
            hK1_norm.conj_mem b⁻¹ (K₁.inv_mem hb) a, ?_⟩
          group }
    have hPtop : P = ⊤ := eq_top_iff.mpr (hsup ▸ sup_le
      (fun a ha => ⟨a, ha, 1, K₁.one_mem, mul_one a⟩)
      (fun b hb => ⟨1, K₂.one_mem, b, hb, one_mul b⟩))
    intro g
    exact show g ∈ P from hPtop ▸ Subgroup.mem_top g
  -- Pick `x ∈ Eq(φ₁, φ₂) \ (K₁ ⊓ K₂)`.
  obtain ⟨x, hxE, hxnot⟩ : ∃ x ∈ equalizerSubgroup φ₁ φ₂, x ∉ K₁ ⊓ K₂ := by
    by_contra hall
    push Not at hall
    exact hgt.ne (le_antisymm hgt.le hall)
  obtain ⟨a, haK2, b, hbK1, habx⟩ := hmul_cov x
  have ha_notK1 : a ∉ K₁ := by
    intro haK1
    have hxK1 : x ∈ K₁ := habx ▸ K₁.mul_mem haK1 hbK1
    have hxK2 : x ∈ K₂ := (mem_equalizerSubgroup_iff ψ φ₂ x).mpr
      ((mem_equalizerSubgroup_iff ψ φ₁ x).mp hxK1 |>.trans
        ((mem_equalizerSubgroup_iff φ₁ φ₂ x).mp hxE))
    exact hxnot ⟨hxK1, hxK2⟩
  -- `u := ψ(a)⁻¹ * φ₁(a) = φ₂(b) * ψ(b)⁻¹` commutes with both `ψ(K₁)` and `ψ(K₂)`.
  let u : H := (ψ a)⁻¹ * φ₁ a
  have hu_eq : u = φ₂ b * (ψ b)⁻¹ := by
    have hxEq : φ₁ (a * b) = φ₂ (a * b) := habx ▸ (mem_equalizerSubgroup_iff φ₁ φ₂ x).mp hxE
    have hφ1b : φ₁ b = ψ b := ((mem_equalizerSubgroup_iff ψ φ₁ b).mp hbK1).symm
    have hφ2a : φ₂ a = ψ a := ((mem_equalizerSubgroup_iff ψ φ₂ a).mp haK2).symm
    rw [map_mul, map_mul, hφ1b, hφ2a] at hxEq
    dsimp only [u]
    calc
      (ψ a)⁻¹ * φ₁ a = (ψ a)⁻¹ * (φ₁ a * ψ b) * (ψ b)⁻¹ := by group
      _ = (ψ a)⁻¹ * (ψ a * φ₂ b) * (ψ b)⁻¹ := by rw [hxEq]
      _ = φ₂ b * (ψ b)⁻¹ := by group
  have hu_comm_K1 : ∀ k ∈ K₁, u * ψ k = ψ k * u := by
    intro k hk
    have hconj : a * k * a⁻¹ ∈ K₁ := hK1_norm.conj_mem k hk a
    have hEq : ψ (a * k * a⁻¹) = φ₁ (a * k * a⁻¹) := (mem_equalizerSubgroup_iff ψ φ₁ _).mp hconj
    have hφ1k : φ₁ k = ψ k := ((mem_equalizerSubgroup_iff ψ φ₁ k).mp hk).symm
    simp only [map_mul, map_inv, hφ1k] at hEq
    dsimp only [u]
    have h1 := congrArg (fun z => (ψ a)⁻¹ * z * φ₁ a) hEq
    have hL : (ψ a)⁻¹ * (ψ a * ψ k * (ψ a)⁻¹) * φ₁ a = ψ k * ((ψ a)⁻¹ * φ₁ a) := by group
    have hR : (ψ a)⁻¹ * (φ₁ a * ψ k * (φ₁ a)⁻¹) * φ₁ a = (ψ a)⁻¹ * φ₁ a * ψ k := by group
    rw [hL, hR] at h1
    exact h1.symm
  have hu_comm_K2 : ∀ k ∈ K₂, u * ψ k = ψ k * u := by
    intro k hk
    have hconj : b⁻¹ * k * b ∈ K₂ := by simpa only [inv_inv] using hK2_norm.conj_mem k hk b⁻¹
    have hEq : ψ (b⁻¹ * k * b) = φ₂ (b⁻¹ * k * b) := (mem_equalizerSubgroup_iff ψ φ₂ _).mp hconj
    have hφ2k : φ₂ k = ψ k := ((mem_equalizerSubgroup_iff ψ φ₂ k).mp hk).symm
    simp only [map_mul, map_inv, hφ2k] at hEq
    rw [hu_eq]
    have h1 := congrArg (fun z => φ₂ b * z * (ψ b)⁻¹) hEq
    have hL : φ₂ b * ((ψ b)⁻¹ * ψ k * ψ b) * (ψ b)⁻¹ = φ₂ b * (ψ b)⁻¹ * ψ k := by group
    have hR : φ₂ b * ((φ₂ b)⁻¹ * ψ k * φ₂ b) * (ψ b)⁻¹ = ψ k * (φ₂ b * (ψ b)⁻¹) := by group
    rw [hL, hR] at h1
    exact h1
  have hu_comm_all : ∀ y : G, u * ψ y = ψ y * u := by
    intro y
    obtain ⟨y₂, hy₂, y₁, hy₁, rfl⟩ := hmul_cov y
    rw [map_mul]
    calc
      u * (ψ y₂ * ψ y₁) = (u * ψ y₂) * ψ y₁ := by group
      _ = (ψ y₂ * u) * ψ y₁ := by rw [hu_comm_K2 y₂ hy₂]
      _ = ψ y₂ * (u * ψ y₁) := by group
      _ = ψ y₂ * (ψ y₁ * u) := by rw [hu_comm_K1 y₁ hy₁]
      _ = ψ y₂ * ψ y₁ * u := by group
  -- `S := {g | (ψ g)⁻¹ * φ₁ g commutes with all ψ y}` is a subgroup containing `K₁` and `a`.
  let S : Subgroup G :=
    { carrier := {g | ∀ y : G, (ψ g)⁻¹ * φ₁ g * ψ y = ψ y * ((ψ g)⁻¹ * φ₁ g)}
      one_mem' := fun y => by simp
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ y => by
        have hstep : (ψ (g₁ * g₂))⁻¹ * φ₁ (g₁ * g₂) =
            ((ψ g₁)⁻¹ * φ₁ g₁) * ((ψ g₂)⁻¹ * φ₁ g₂) := by
          rw [map_mul, map_mul, mul_inv_rev]
          have hc := hg₁ g₂⁻¹
          rw [map_inv] at hc
          calc
            (ψ g₂)⁻¹ * (ψ g₁)⁻¹ * (φ₁ g₁ * φ₁ g₂)
                = (ψ g₂)⁻¹ * ((ψ g₁)⁻¹ * φ₁ g₁) * φ₁ g₂ := by group
            _ = ((ψ g₁)⁻¹ * φ₁ g₁) * (ψ g₂)⁻¹ * φ₁ g₂ := by rw [← hc]
            _ = (ψ g₁)⁻¹ * φ₁ g₁ * ((ψ g₂)⁻¹ * φ₁ g₂) := by group
        rw [hstep, mul_assoc, hg₂ y, ← mul_assoc, hg₁ y, mul_assoc]
      inv_mem' := fun {g} hg y => by
        have hstep : (ψ g⁻¹)⁻¹ * φ₁ g⁻¹ = ((ψ g)⁻¹ * φ₁ g)⁻¹ := by
          rw [map_inv, map_inv, inv_inv]
          have hc : (ψ g)⁻¹ * φ₁ g * ψ g = ψ g * ((ψ g)⁻¹ * φ₁ g) := hg g
          have h2 : φ₁ g = (ψ g)⁻¹ * φ₁ g * ψ g := by
            calc
              φ₁ g = ψ g * ((ψ g)⁻¹ * φ₁ g) := by group
              _ = (ψ g)⁻¹ * φ₁ g * ψ g := hc.symm
          have h3 := congrArg (·⁻¹) h2
          simp only [mul_inv_rev, inv_inv] at h3
          calc
            ψ g * (φ₁ g)⁻¹ = ψ g * ((ψ g)⁻¹ * ((φ₁ g)⁻¹ * ψ g)) := by conv_lhs => rw [h3]
            _ = (φ₁ g)⁻¹ * ψ g := by group
            _ = ((ψ g)⁻¹ * φ₁ g)⁻¹ := by group
        rw [hstep]
        have h1 := congrArg (fun z => ((ψ g)⁻¹ * φ₁ g)⁻¹ * z * ((ψ g)⁻¹ * φ₁ g)⁻¹) (hg y)
        simpa [mul_assoc] using h1.symm }
  have hK1S : K₁ ≤ S := fun k hk y => by
    have hEq : φ₁ k = ψ k := ((mem_equalizerSubgroup_iff ψ φ₁ k).mp hk).symm
    change (ψ k)⁻¹ * φ₁ k * ψ y = ψ y * ((ψ k)⁻¹ * φ₁ k)
    rw [hEq, inv_mul_cancel, one_mul, mul_one]
  have hStop : S = ⊤ := hK1_coat.2 S (lt_of_le_of_ne hK1S fun hEq =>
    ha_notK1 (show a ∈ equalizerSubgroup ψ φ₁ by rw [hEq]; exact hu_comm_all))
  intro g y
  exact (show g ∈ S from hStop ▸ Subgroup.mem_top g) y

variable {G H : Type*} [Group G] [Fintype G] [Group.IsNilpotent G] [Group H]

/-- Bucket size bound for finite nilpotent `G` and arbitrary `H`: when `Λ = 1 / p` (`p` minimal
prime realizing both a normal index-`p` subgroup of `G` and an order-`p` element of `H`), every
bucket around `ψ : G →* H` inside `L(Hom(G, H), f, 1/p + ε)` has cardinality at most
`1 + (1 / ε)^3 + (1 / (4 (1/p + ε) ε) + 1) * (1 / ε)`. -/
private theorem bucket_card_le_of_isNilpotent (f : G → H) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} (hp : Nat.Prime p)
    (hmin : ∀ q : ℕ, Nat.Prime q →
      (∃ N : Subgroup G, N.Normal ∧ N.index = q) → (∃ h : H, orderOf h = q) → p ≤ q)
    (hΛ : homMaxAgreement G H = 1 / (p : ℝ))
    (ψ : G →* H) (B : Finset (G → H))
    (hB : (B : Set (G → H)) ⊆ bucket (homCode G H) f ε (ψ : G → H)) :
    (B.card : ℝ) ≤ 1 + (1 / ε) ^ 3 + (1 / (4 * (homMaxAgreement G H + ε) * ε) + 1) * (1 / ε) := by
  classical
  -- Extract `G →* H` representatives for `B \ {ψ}`.
  let B' : Finset (G → H) := B.erase (ψ : G → H)
  have hB_le : B.card ≤ 1 + B'.card := by
    by_cases hψB : (ψ : G → H) ∈ B
    · have h1 : B'.card = B.card - 1 := Finset.card_erase_of_mem hψB
      have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨_, hψB⟩
      omega
    · have h1 : B' = B := Finset.erase_eq_of_notMem hψB
      rw [h1]; omega
  have hB'_hom : ∀ w ∈ B', ∃ φ : G →* H, (φ : G → H) = w := fun w hw =>
    (hB (Finset.mem_of_mem_erase hw)).1.1
  let B_hom : Finset (G →* H) :=
    B'.attach.image fun w => (hB'_hom w.1 w.2).choose
  have hB'_card : B'.card = B_hom.card := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro w₁ _ w₂ _ hEq
      dsimp only at hEq
      apply Subtype.ext
      have h1 := (hB'_hom w₁.1 w₁.2).choose_spec
      have h2 := (hB'_hom w₂.1 w₂.2).choose_spec
      rw [← h1, ← h2, hEq]
  have hB_hom_prop : ∀ φ ∈ B_hom,
      φ ≠ ψ ∧
      1 / (p : ℝ) + ε ≤ agreement (φ : G → H) f ∧
      Nat.Prime (equalizerSubgroup ψ φ).index ∧
      IsCoatom (equalizerSubgroup ψ φ) ∧
      (equalizerSubgroup ψ φ).Normal ∧
      p ≤ (equalizerSubgroup ψ φ).index := by
    intro φ hφ
    obtain ⟨⟨w, hw⟩, -, rfl⟩ := Finset.mem_image.mp hφ
    set φ₀ := (hB'_hom w hw).choose
    have hφ₀ : (φ₀ : G → H) = w := (hB'_hom w hw).choose_spec
    have hwB := Finset.mem_of_mem_erase hw
    have hwne : w ≠ (ψ : G → H) := (Finset.mem_erase.mp hw).1
    have hφne : φ₀ ≠ ψ := fun h => hwne (hφ₀.symm.trans (congrArg DFunLike.coe h))
    have hbuck := hB hwB
    have hagr_f : 1 / (p : ℝ) + ε ≤ agreement (φ₀ : G → H) f := by
      rw [hφ₀, ← hΛ]; exact hbuck.1.2
    have hagr_ψ : (1 / (p : ℝ)) ^ 2 < agreement (φ₀ : G → H) ψ := by
      rw [hφ₀, ← hΛ]; exact hbuck.2
    have hK_ne_top : equalizerSubgroup ψ φ₀ ≠ ⊤ := fun htop =>
      hφne (MonoidHom.ext fun g => ((mem_equalizerSubgroup_iff ψ φ₀ g).mp (htop ▸ trivial)).symm)
    have hK_idx_pos : 0 < (equalizerSubgroup ψ φ₀).index := by
      have hmul := Subgroup.index_mul_card (equalizerSubgroup ψ φ₀)
      by_contra hle
      have h0 : (equalizerSubgroup ψ φ₀).index = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
      rw [h0, zero_mul] at hmul
      exact Fintype.card_ne_zero (Nat.card_eq_fintype_card.symm.trans hmul.symm)
    have hK_idx_lt : (equalizerSubgroup ψ φ₀).index < p ^ 2 := by
      have hdens : agreement (φ₀ : G → H) ψ = 1 / ((equalizerSubgroup ψ φ₀).index : ℝ) := by
        rw [agreement_comm, agreement_eq_density_equalizer, ← coe_equalizerSubgroup,
          density_subgroup]
      rw [hdens, div_pow, one_pow] at hagr_ψ
      have hlt := (one_div_lt_one_div (pow_pos (Nat.cast_pos.mpr hp.pos) 2)
        (Nat.cast_pos.mpr hK_idx_pos)).mp hagr_ψ
      exact_mod_cast hlt
    have hprime_ge : ∀ q : ℕ, Nat.Prime q → q ∣ (equalizerSubgroup ψ φ₀).index → p ≤ q := by
      intro q hq hq_dvd
      have hirr_le : irrelevantKernel G H ≤ equalizerSubgroup ψ φ₀ := fun x hx => by
        rw [mem_equalizerSubgroup_iff, mem_irrelevantKernel_iff.mp hx ψ,
          mem_irrelevantKernel_iff.mp hx φ₀]
      have hq_irr : q ∣ (irrelevantKernel G H).index :=
        hq_dvd.trans (Subgroup.index_dvd_of_le hirr_le)
      obtain ⟨h, hh⟩ := exists_orderOf_eq_of_prime_dvd_index_irrelevantKernel hq hq_irr
      have hq_card : q ∣ Nat.card G := hq_dvd.trans (Subgroup.index_dvd_card _)
      obtain ⟨N, hNidx, hNnorm⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hq_card
      exact hmin q hq ⟨N, hNnorm, hNidx⟩ ⟨h, hh⟩
    obtain ⟨hqp, hcoat, hnorm⟩ :=
      nilpotent_prime_index_normal_of_index_lt_sq hK_ne_top hK_idx_lt hprime_ge
    exact ⟨hφne, hagr_f, hqp, hcoat, hnorm, hprime_ge _ hqp dvd_rfl⟩
  -- Split `B_hom` into central (`B_cent`) and non-central (`B_noncent`) w.r.t. `ψ`.
  let isCent : (G →* H) → Prop := fun φ =>
    ∀ g y : G, (ψ g)⁻¹ * φ g * ψ y = ψ y * ((ψ g)⁻¹ * φ g)
  let B_cent := B_hom.filter isCent
  let B_noncent := B_hom.filter (fun φ => ¬ isCent φ)
  have hsplit : B_hom.card = B_cent.card + B_noncent.card :=
    (Finset.card_filter_add_card_filter_not (s := B_hom) (p := isCent)).symm
  -- === Part A: Bound `B_cent.card ≤ (1 / ε)^3` ===
  let f_ψ : G → H := fun g => (ψ g)⁻¹ * f g
  have hcent_bound : (B_cent.card : ℝ) ≤ (1 / ε) ^ 3 := by
    let δOf : (φ : G →* H) → isCent φ → (G →* H) := fun φ hcent =>
      { toFun := fun g => (ψ g)⁻¹ * φ g
        map_one' := by simp
        map_mul' := fun a b => by
          rw [map_mul, map_mul, mul_inv_rev]
          have hc := hcent a b⁻¹
          rw [map_inv] at hc
          calc
            (ψ b)⁻¹ * (ψ a)⁻¹ * (φ a * φ b)
                = (ψ b)⁻¹ * ((ψ a)⁻¹ * φ a) * φ b := by group
            _ = ((ψ a)⁻¹ * φ a) * (ψ b)⁻¹ * φ b := by rw [← hc]
            _ = (ψ a)⁻¹ * φ a * ((ψ b)⁻¹ * φ b) := by group }
    have hδ_ker : ∀ φ (hc : isCent φ), (δOf φ hc).ker = equalizerSubgroup ψ φ := fun φ hc => by
      ext g
      simp only [δOf, MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk,
        mem_equalizerSubgroup_iff, inv_mul_eq_one]
    have hδ_agr : ∀ φ (hc : isCent φ),
        agreement (δOf φ hc : G → H) f_ψ = agreement (φ : G → H) f := fun φ hc => by
      rw [agreement_eq_density_equalizer, agreement_eq_density_equalizer]
      congr 1; ext g
      simp only [mem_equalizer_iff, δOf, MonoidHom.coe_mk, OneHom.coe_mk, f_ψ,
        mul_right_inj]
    have hδ_range_card : ∀ φ (hφ : φ ∈ B_cent),
        Nat.card (δOf φ (Finset.mem_filter.mp hφ).2).range = (equalizerSubgroup ψ φ).index := by
      intro φ hφ
      have hc := (Finset.mem_filter.mp hφ).2
      have e := QuotientGroup.quotientKerEquivRange (δOf φ hc)
      rw [← Nat.card_congr e.toEquiv, hδ_ker φ hc]
      rfl
    -- Collect distinct prime-order image subgroups `U_set`.
    let U_set : Finset (Subgroup H) :=
      B_cent.attach.image fun φ => (δOf φ.1 (Finset.mem_filter.mp φ.2).2).range
    have hU_props : ∀ U ∈ U_set, ∃ q : ℕ, Nat.Prime q ∧ p ≤ q ∧ Nat.card U = q ∧
        ε * (Fintype.card G : ℝ) ≤
          ((Finset.univ.filter fun g : G => f_ψ g ∈ U ∧ f_ψ g ≠ 1).card : ℝ) := by
      intro U hU
      obtain ⟨⟨φ, hφ⟩, -, rfl⟩ := Finset.mem_image.mp hU
      have hφB := (Finset.mem_filter.mp hφ).1
      have hφC := (Finset.mem_filter.mp hφ).2
      obtain ⟨-, hagr, hqp, -, -, hpq⟩ := hB_hom_prop φ hφB
      refine ⟨(equalizerSubgroup ψ φ).index, hqp, hpq, hδ_range_card φ hφ, ?_⟩
      -- `{g | δ(g) = f_ψ(g)} \ ker(δ) ⊆ {g | f_ψ(g) ∈ U ∧ f_ψ(g) ≠ 1}`.
      let E1 := Finset.univ.filter fun g : G => δOf φ hφC g = f_ψ g
      let E2 := Finset.univ.filter fun g : G => g ∈ equalizerSubgroup ψ φ
      let E3 := Finset.univ.filter fun g : G => f_ψ g ∈ (δOf φ hφC).range ∧ f_ψ g ≠ 1
      have hsub : E1 \ E2 ⊆ E3 := by
        intro g hg
        have hg1 : δOf φ hφC g = f_ψ g := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hg).1).2
        have hg2 : g ∉ equalizerSubgroup ψ φ := fun hmem =>
          (Finset.mem_sdiff.mp hg).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨g, hg1⟩, ?_⟩
        intro hf1
        apply hg2
        rw [← hδ_ker φ hφC, MonoidHom.mem_ker, hg1, hf1]
      have hcard_diff : E1.card ≤ E3.card + E2.card := by
        have h1 : E1.card ≤ (E1 \ E2).card + E2.card := by
          have := Finset.card_sdiff_add_card_inter E1 E2
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := E1) (s₂ := E2))
          omega
        exact h1.trans (Nat.add_le_add_right (Finset.card_le_card hsub) _)
      have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      have hE1_ge : (1 / (p : ℝ) + ε) * (Fintype.card G : ℝ) ≤ (E1.card : ℝ) := by
        rw [← hδ_agr φ hφC, agreement_eq_ncard_div, Set.ncard_eq_toFinset_card'] at hagr
        have hEq : (equalizer (δOf φ hφC : G → H) f_ψ).toFinset = E1 := by
          ext g; simp [E1, mem_equalizer_iff]
        rw [hEq] at hagr
        exact (le_div_iff₀ hGpos).mp hagr
      have hE2_eq :
          (E2.card : ℝ) = (1 / ((equalizerSubgroup ψ φ).index : ℝ)) * (Fintype.card G : ℝ) := by
        have h1 : density (equalizerSubgroup ψ φ : Set G) =
            1 / ((equalizerSubgroup ψ φ).index : ℝ) := density_subgroup _
        rw [density_eq_ncard_div, Set.ncard_eq_toFinset_card'] at h1
        have hEq : (equalizerSubgroup ψ φ : Set G).toFinset = E2 := by
          ext g; simp [E2]
        rw [hEq] at h1
        exact (div_eq_iff hGpos.ne').mp h1
      have hqp_inv : (1 / ((equalizerSubgroup ψ φ).index : ℝ)) ≤ 1 / (p : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr hp.pos) (by exact_mod_cast hpq)
      have hcard_diffR : (E1.card : ℝ) ≤ (E3.card : ℝ) + (E2.card : ℝ) := by
        exact_mod_cast hcard_diff
      have hE3_ge : ε * (Fintype.card G : ℝ) ≤ (E3.card : ℝ) := by nlinarith
      convert hE3_ge using 2
      congr 1; ext g; simp [E3]
    -- Bound `U_set.card ≤ 1 / ε` via pairwise disjointness of `{g | f_ψ g ∈ U \ {1}}`.
    have hU_card : (U_set.card : ℝ) ≤ 1 / ε := by
      let S_of : Subgroup H → Finset G := fun U =>
        Finset.univ.filter fun g : G => f_ψ g ∈ U ∧ f_ψ g ≠ 1
      have hdisj : Set.PairwiseDisjoint (U_set : Set (Subgroup H)) S_of := by
        intro U₁ hU₁ U₂ hU₂ hne
        change Disjoint (S_of U₁) (S_of U₂)
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        have h1 := (Finset.mem_filter.mp hg1).2
        have h2 := (Finset.mem_filter.mp hg2).2
        obtain ⟨q₁, hq₁, -, hU1c, -⟩ := hU_props U₁ hU₁
        obtain ⟨q₂, hq₂, -, hU2c, -⟩ := hU_props U₂ hU₂
        have hbot := inf_eq_bot_of_prime_card_ne hq₁ hq₂ hU1c hU2c hne
        have hmem : f_ψ g ∈ U₁ ⊓ U₂ := ⟨h1.1, h2.1⟩
        rw [hbot, Subgroup.mem_bot] at hmem
        exact h1.2 hmem
      have hsum_le : ∑ U ∈ U_set, (S_of U).card ≤ Fintype.card G := by
        rw [← Finset.card_biUnion hdisj]
        exact Finset.card_le_univ _
      have hsum_ge : (U_set.card : ℝ) * (ε * (Fintype.card G : ℝ)) ≤
          ∑ U ∈ U_set, ((S_of U).card : ℝ) := by
        calc
          (U_set.card : ℝ) * (ε * (Fintype.card G : ℝ))
              = ∑ _U ∈ U_set, (ε * (Fintype.card G : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ U ∈ U_set, ((S_of U).card : ℝ) :=
                Finset.sum_le_sum fun U hU => (hU_props U hU).choose_spec.2.2.2
      have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      have hsum_leR : ∑ U ∈ U_set, ((S_of U).card : ℝ) ≤ (Fintype.card G : ℝ) := by
        exact_mod_cast hsum_le
      have h1 : (U_set.card : ℝ) * ε * (Fintype.card G : ℝ) ≤ 1 * (Fintype.card G : ℝ) := by
        linarith
      exact (le_div_iff₀ hε).mpr (le_of_mul_le_mul_right h1 hGpos)
    -- Bound each fiber `{φ ∈ B_cent | range (δOf φ) = U}` by `(1 / ε)^2` via Fourier–Bessel!
    have hfiber : ∀ U ∈ U_set,
        ((B_cent.attach.filter fun φ =>
          (δOf φ.1 (Finset.mem_filter.mp φ.2).2).range = U).card : ℝ) ≤ (1 / ε) ^ 2 := by
      intro U hU
      obtain ⟨q, hq, hpq, hUcard, -⟩ := hU_props U hU
      let fib := B_cent.attach.filter fun φ =>
        (δOf φ.1 (Finset.mem_filter.mp φ.2).2).range = U
      let Sδ : Finset (G →* H) := fib.image fun φ => δOf φ.1 (Finset.mem_filter.mp φ.2).2
      have hinj : Set.InjOn (fun φ : B_cent => δOf φ.1 (Finset.mem_filter.mp φ.2).2) fib := by
        intro φ₁ _ φ₂ _ hEq
        apply Subtype.ext; ext g
        have hg := DFunLike.congr_fun hEq g
        exact mul_left_cancel hg
      rw [← Finset.card_image_of_injOn hinj]
      refine card_hom_into_prime_subgroup_le hq hpq hp.pos hUcard f_ψ hε Sδ ?_ ?_
      · intro δ hδ
        obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hδ
        exact (Finset.mem_filter.mp hφ).2.le
      · intro δ hδ
        obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hδ
        rw [hδ_agr φ.1 (Finset.mem_filter.mp φ.2).2]
        exact (hB_hom_prop φ.1 (Finset.mem_filter.mp φ.2).1).2.1
    have hcov : B_cent.attach ⊆ U_set.biUnion fun U =>
        B_cent.attach.filter fun φ => (δOf φ.1 (Finset.mem_filter.mp φ.2).2).range = U := by
      intro φ _
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨φ, Finset.mem_attach _ _, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩
    have hcard_le : B_cent.card ≤ ∑ U ∈ U_set,
        (B_cent.attach.filter fun φ =>
          (δOf φ.1 (Finset.mem_filter.mp φ.2).2).range = U).card := by
      rw [← Finset.card_attach (s := B_cent)]
      exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hcard_R : (B_cent.card : ℝ) ≤ (U_set.card : ℝ) * (1 / ε) ^ 2 := by
      calc
        (B_cent.card : ℝ) ≤ ∑ U ∈ U_set,
            ((B_cent.attach.filter fun φ =>
              (δOf φ.1 (Finset.mem_filter.mp φ.2).2).range = U).card : ℝ) := by
              exact_mod_cast hcard_le
        _ ≤ ∑ _U ∈ U_set, (1 / ε) ^ 2 := Finset.sum_le_sum hfiber
        _ = (U_set.card : ℝ) * (1 / ε) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    calc
      (B_cent.card : ℝ) ≤ (U_set.card : ℝ) * (1 / ε) ^ 2 := hcard_R
      _ ≤ (1 / ε) * (1 / ε) ^ 2 := mul_le_mul_of_nonneg_right hU_card (by positivity)
      _ = (1 / ε) ^ 3 := by ring
  -- === Part B: Bound `B_noncent.card ≤ (1 / (4 (Λ + ε) ε) + 1) * (1 / ε)` ===
  have hnoncent_bound : (B_noncent.card : ℝ) ≤
      (1 / (4 * (homMaxAgreement G H + ε) * ε) + 1) * (1 / ε) := by
    let K_set : Finset (Subgroup G) := B_noncent.image (equalizerSubgroup ψ)
    -- Step B1: `K_set.card ≤ 1 / (4 (Λ + ε) ε) + 1` via sphere packing!
    have hK_card : (K_set.card : ℝ) ≤ 1 / (4 * (homMaxAgreement G H + ε) * ε) + 1 := by
      have hrep : ∀ K ∈ K_set, ∃ φ ∈ B_noncent, equalizerSubgroup ψ φ = K := fun K hK =>
        Finset.mem_image.mp hK
      let ΨK : Finset (G → H) := K_set.attach.image fun K => ((hrep K.1 K.2).choose : G → H)
      have hinj : Set.InjOn (fun K : K_set => ((hrep K.1 K.2).choose : G → H)) Set.univ := by
        intro K₁ _ K₂ _ hEq
        apply Subtype.ext
        have hφEq : (hrep K₁.1 K₁.2).choose = (hrep K₂.1 K₂.2).choose := DFunLike.coe_injective hEq
        rw [← (hrep K₁.1 K₁.2).choose_spec.2, ← (hrep K₂.1 K₂.2).choose_spec.2, hφEq]
      have hcard_eq : K_set.card = ΨK.card := by
        rw [Finset.card_image_of_injOn
          (fun K₁ _ K₂ _ h => hinj (Set.mem_univ _) (Set.mem_univ _) h)]
        simp
      rw [hcard_eq]
      refine card_le_sphere_packing_finset f hε ?_ ?_
      · intro w hw
        obtain ⟨K, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
        have hφB := (Finset.mem_filter.mp (hrep K.1 K.2).choose_spec.1).1
        refine ⟨homCode_subset_aHomCode G H ⟨_, rfl⟩, ?_⟩
        rw [hΛ]; exact (hB_hom_prop _ hφB).2.1
      · intro w₁ hw₁ w₂ hw₂ hne
        obtain ⟨K₁, -, rfl⟩ := Finset.mem_image.mp hw₁
        obtain ⟨K₂, -, rfl⟩ := Finset.mem_image.mp hw₂
        set φ₁ := (hrep K₁.1 K₁.2).choose
        set φ₂ := (hrep K₂.1 K₂.2).choose
        have h1m := Finset.mem_filter.mp (hrep K₁.1 K₁.2).choose_spec.1
        have h2m := Finset.mem_filter.mp (hrep K₂.1 K₂.2).choose_spec.1
        have hK1_eq : equalizerSubgroup ψ φ₁ = K₁.1 := (hrep K₁.1 K₁.2).choose_spec.2
        have hK2_eq : equalizerSubgroup ψ φ₂ = K₂.1 := (hrep K₂.1 K₂.2).choose_spec.2
        have hK_ne : equalizerSubgroup ψ φ₁ ≠ equalizerSubgroup ψ φ₂ := by
          intro hEq; apply hne
          have : K₁ = K₂ := Subtype.ext (hK1_eq.symm.trans (hEq.trans hK2_eq))
          subst this; rfl
        obtain ⟨-, -, hq1p, hK1c, hK1n, hp1⟩ := hB_hom_prop φ₁ h1m.1
        obtain ⟨-, -, hq2p, hK2c, hK2n, hp2⟩ := hB_hom_prop φ₂ h2m.1
        -- `Eq(φ₁, φ₂) = K₁ ⊓ K₂` (else `φ₁` is central by `central_cocycle_of_eq_gt_inf`!).
        have hinf_le : equalizerSubgroup ψ φ₁ ⊓ equalizerSubgroup ψ φ₂ ≤
            equalizerSubgroup φ₁ φ₂ := fun g ⟨h1, h2⟩ =>
          (mem_equalizerSubgroup_iff φ₁ φ₂ g).mpr
            (((mem_equalizerSubgroup_iff ψ φ₁ g).mp h1).symm.trans
              ((mem_equalizerSubgroup_iff ψ φ₂ g).mp h2))
        have hEq_inf : equalizerSubgroup φ₁ φ₂ =
            equalizerSubgroup ψ φ₁ ⊓ equalizerSubgroup ψ φ₂ := by
          by_contra hne_inf
          have hgt : equalizerSubgroup ψ φ₁ ⊓ equalizerSubgroup ψ φ₂ <
              equalizerSubgroup φ₁ φ₂ := lt_of_le_of_ne hinf_le (Ne.symm hne_inf)
          exact h1m.2 (central_cocycle_of_eq_gt_inf hK1c hK2c hK1n hK2n hK_ne hgt)
        -- Index of `K₁ ⊓ K₂` is `q₁ * q₂ ≥ p^2`.
        have hidx_ge : p ^ 2 ≤ (equalizerSubgroup φ₁ φ₂).index := by
          rw [hEq_inf]
          have hsup : equalizerSubgroup ψ φ₁ ⊔ equalizerSubgroup ψ φ₂ = ⊤ := by
            have hnot : ¬ equalizerSubgroup ψ φ₁ ≤ equalizerSubgroup ψ φ₂ := fun hle =>
              hK_ne (le_antisymm hle (by
                exact absurd (hK1c.2 _ (lt_of_le_of_ne hle hK_ne)) hK2c.1))
            exact hK2c.2 _ (lt_of_le_of_ne le_sup_right fun hEq =>
              hnot (le_sup_left.trans hEq.symm.le))
          -- By second isomorphism theorem: `[K₁ : K₁ ⊓ K₂] = [K₁ ⊔ K₂ : K₂] = [G : K₂]`.
          have : (equalizerSubgroup ψ φ₂).Normal := hK2n
          have hmul := Subgroup.relIndex_mul_index
            (inf_le_left : equalizerSubgroup ψ φ₁ ⊓ equalizerSubgroup ψ φ₂ ≤ equalizerSubgroup ψ φ₁)
          have hrel : (equalizerSubgroup ψ φ₁ ⊓ equalizerSubgroup ψ φ₂).relIndex
              (equalizerSubgroup ψ φ₁) = (equalizerSubgroup ψ φ₂).index := by
            have e := QuotientGroup.quotientInfEquivProdNormalQuotient
              (equalizerSubgroup ψ φ₁) (equalizerSubgroup ψ φ₂)
            have hsub_eq : (equalizerSubgroup ψ φ₁ ⊓ equalizerSubgroup ψ φ₂).subgroupOf
                (equalizerSubgroup ψ φ₁) =
                (equalizerSubgroup ψ φ₂).subgroupOf (equalizerSubgroup ψ φ₁) := by
              ext ⟨x, _⟩; simp [Subgroup.mem_subgroupOf]
            have hc1 : (equalizerSubgroup ψ φ₁ ⊓ equalizerSubgroup ψ φ₂).relIndex
                (equalizerSubgroup ψ φ₁) =
                Nat.card (equalizerSubgroup ψ φ₁ ⧸
                  (equalizerSubgroup ψ φ₂).subgroupOf (equalizerSubgroup ψ φ₁)) := by
              rw [Subgroup.relIndex, hsub_eq, Subgroup.index]
            have hc2 : Nat.card ((equalizerSubgroup ψ φ₁ ⊔ equalizerSubgroup ψ φ₂ : Subgroup G) ⧸
                (equalizerSubgroup ψ φ₂).subgroupOf
                  (equalizerSubgroup ψ φ₁ ⊔ equalizerSubgroup ψ φ₂)) =
                (equalizerSubgroup ψ φ₂).index := by
              rw [hsup, Subgroup.index]
              let f : (⊤ : Subgroup G) ⧸ (equalizerSubgroup ψ φ₂).subgroupOf ⊤ →
                  G ⧸ equalizerSubgroup ψ φ₂ :=
                QuotientGroup.lift _
                  ((QuotientGroup.mk' (equalizerSubgroup ψ φ₂)).comp (⊤ : Subgroup G).subtype)
                  (fun ⟨x, _⟩ hx => (QuotientGroup.eq_one_iff x).mpr hx)
              have hf : Function.Bijective f := by
                refine ⟨fun a b hab => ?_, fun q => ?_⟩
                · refine Quotient.inductionOn₂' a b (fun ⟨x, _⟩ ⟨y, _⟩ h => ?_) hab
                  change QuotientGroup.mk x = QuotientGroup.mk y at h
                  have h' : x⁻¹ * y ∈ equalizerSubgroup ψ φ₂ := QuotientGroup.eq.mp h
                  exact QuotientGroup.eq.mpr h'
                · refine Quotient.inductionOn' q fun x => ?_
                  exact ⟨QuotientGroup.mk ⟨x, trivial⟩, rfl⟩
              exact Nat.card_congr (Equiv.ofBijective f hf)
            exact hc1.trans ((Nat.card_congr e.toEquiv).trans hc2)
          rw [hrel] at hmul
          rw [← hmul, sq]
          exact Nat.mul_le_mul hp2 hp1
        rw [agreement_eq_density_equalizer, ← coe_equalizerSubgroup, density_subgroup, hΛ,
          div_pow, one_pow]
        exact one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.mpr hp.pos) 2)
          (by exact_mod_cast hidx_ge)
    -- Step B2: For each fixed `K ∈ K_set`, at most `1 / ε` homs in `B_noncent` have `Eq(ψ, φ) = K`.
    have hK_fib : ∀ K ∈ K_set,
        ((B_noncent.filter fun φ => equalizerSubgroup ψ φ = K).card : ℝ) ≤ 1 / ε := by
      intro K hK
      let fib := B_noncent.filter fun φ => equalizerSubgroup ψ φ = K
      let E_of : (G →* H) → Finset G := fun φ =>
        Finset.univ.filter fun g : G => g ∉ K ∧ φ g = f g
      have hdisj : Set.PairwiseDisjoint (fib : Set (G →* H)) E_of := by
        intro φ₁ hφ₁ φ₂ hφ₂ hne
        change Disjoint (E_of φ₁) (E_of φ₂)
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        have h1 := (Finset.mem_filter.mp hg1).2
        have h2 := (Finset.mem_filter.mp hg2).2
        have hK1 : equalizerSubgroup ψ φ₁ = K := (Finset.mem_filter.mp hφ₁).2
        have hK2 : equalizerSubgroup ψ φ₂ = K := (Finset.mem_filter.mp hφ₂).2
        have hKcoat : IsCoatom K := hK1 ▸ (hB_hom_prop φ₁
          (Finset.mem_filter.mp (Finset.mem_filter.mp hφ₁).1).1).2.2.2.1
        have hKle : K ≤ equalizerSubgroup φ₁ φ₂ := fun x hx => by
          have hx1 := (mem_equalizerSubgroup_iff ψ φ₁ x).mp (hK1.symm ▸ hx)
          have hx2 := (mem_equalizerSubgroup_iff ψ φ₂ x).mp (hK2.symm ▸ hx)
          exact (mem_equalizerSubgroup_iff φ₁ φ₂ x).mpr (hx1.symm.trans hx2)
        have hg_eq : g ∈ equalizerSubgroup φ₁ φ₂ :=
          (mem_equalizerSubgroup_iff φ₁ φ₂ g).mpr (h1.2.trans h2.2.symm)
        have htop : equalizerSubgroup φ₁ φ₂ = ⊤ :=
          hKcoat.2 _ (lt_of_le_of_ne hKle fun hEq => h1.1 (hEq ▸ hg_eq))
        exact hne (MonoidHom.ext fun x => (mem_equalizerSubgroup_iff φ₁ φ₂ x).mp (htop ▸ trivial))
      have heach : ∀ φ ∈ fib, ε * (Fintype.card G : ℝ) ≤ ((E_of φ).card : ℝ) := by
        intro φ hφ
        have hφB := (Finset.mem_filter.mp (Finset.mem_filter.mp hφ).1).1
        have hKeq : equalizerSubgroup ψ φ = K := (Finset.mem_filter.mp hφ).2
        obtain ⟨-, hagr, -, -, -, hpq⟩ := hB_hom_prop φ hφB
        rw [hKeq] at hpq
        let E1 := Finset.univ.filter fun g : G => φ g = f g
        let E2 := Finset.univ.filter fun g : G => g ∈ K
        have hsub : E1 \ E2 ⊆ E_of φ := by
          intro g hg
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hg).1).2⟩
          intro hmem
          exact (Finset.mem_sdiff.mp hg).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        have hcard_diff : E1.card ≤ (E_of φ).card + E2.card := by
          have h1 : E1.card ≤ (E1 \ E2).card + E2.card := by
            have := Finset.card_sdiff_add_card_inter E1 E2
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := E1) (s₂ := E2))
            omega
          exact h1.trans (Nat.add_le_add_right (Finset.card_le_card hsub) _)
        have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
        have hE1_ge : (1 / (p : ℝ) + ε) * (Fintype.card G : ℝ) ≤ (E1.card : ℝ) := by
          rw [agreement_eq_ncard_div, Set.ncard_eq_toFinset_card'] at hagr
          have hEq : (equalizer (φ : G → H) f).toFinset = E1 := by
            ext g; simp [E1, mem_equalizer_iff]
          rw [hEq] at hagr
          exact (le_div_iff₀ hGpos).mp hagr
        have hE2_eq : (E2.card : ℝ) = (1 / (K.index : ℝ)) * (Fintype.card G : ℝ) := by
          have h1 : density (K : Set G) = 1 / (K.index : ℝ) := density_subgroup K
          rw [density_eq_ncard_div, Set.ncard_eq_toFinset_card'] at h1
          have hEq : (K : Set G).toFinset = E2 := by ext g; simp [E2]
          rw [hEq] at h1
          exact (div_eq_iff hGpos.ne').mp h1
        have hqp_inv : 1 / (K.index : ℝ) ≤ 1 / (p : ℝ) :=
          one_div_le_one_div_of_le (Nat.cast_pos.mpr hp.pos) (by exact_mod_cast hpq)
        have hcard_diffR : (E1.card : ℝ) ≤ ((E_of φ).card : ℝ) + (E2.card : ℝ) := by
          exact_mod_cast hcard_diff
        nlinarith
      have hsum_le : ∑ φ ∈ fib, (E_of φ).card ≤ Fintype.card G := by
        rw [← Finset.card_biUnion hdisj]
        exact Finset.card_le_univ _
      have hsum_ge : (fib.card : ℝ) * (ε * (Fintype.card G : ℝ)) ≤
          ∑ φ ∈ fib, ((E_of φ).card : ℝ) := by
        calc
          (fib.card : ℝ) * (ε * (Fintype.card G : ℝ))
              = ∑ _φ ∈ fib, (ε * (Fintype.card G : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ φ ∈ fib, ((E_of φ).card : ℝ) := Finset.sum_le_sum heach
      have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      have hsum_leR : ∑ φ ∈ fib, ((E_of φ).card : ℝ) ≤ (Fintype.card G : ℝ) := by
        exact_mod_cast hsum_le
      have h1 : (fib.card : ℝ) * ε * (Fintype.card G : ℝ) ≤ 1 * (Fintype.card G : ℝ) := by
        linarith
      exact (le_div_iff₀ hε).mpr (le_of_mul_le_mul_right h1 hGpos)
    have hcov : B_noncent ⊆ K_set.biUnion fun K =>
        B_noncent.filter fun φ => equalizerSubgroup ψ φ = K := by
      intro φ hφ
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hφ,
        Finset.mem_filter.mpr ⟨hφ, rfl⟩⟩
    have hcard_le : B_noncent.card ≤ ∑ K ∈ K_set,
        (B_noncent.filter fun φ => equalizerSubgroup ψ φ = K).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    calc
      (B_noncent.card : ℝ)
          ≤ ∑ K ∈ K_set, ((B_noncent.filter fun φ => equalizerSubgroup ψ φ = K).card : ℝ) := by
            exact_mod_cast hcard_le
      _ ≤ ∑ _K ∈ K_set, (1 / ε) := Finset.sum_le_sum hK_fib
      _ = (K_set.card : ℝ) * (1 / ε) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / (4 * (homMaxAgreement G H + ε) * ε) + 1) * (1 / ε) :=
            mul_le_mul_of_nonneg_right hK_card (by positivity)
  have hB_R : (B.card : ℝ) ≤ 1 + (B_cent.card : ℝ) + (B_noncent.card : ℝ) := by
    have : B.card ≤ 1 + B_cent.card + B_noncent.card := by omega
    exact_mod_cast this
  linarith

end NilpotentBucket

/-! ### Main Universal `CombEcon` Theorems -/

/-- **Universal `CombEcon` for Finite Nilpotent Domains**:
for every finite nilpotent group `G`, arbitrary (possibly infinite) group `H`, and `ε > 0`,
`ℓ(aHom(G, H), Λ_{G, H} + ε) ≤ 5 * (1 / ε)^6`. -/
theorem nilpotent_domain_combEcon.{u, v} :
    ∃ (K : ℝ) (C : ℕ), 0 < K ∧
      ∀ (G : Type u) [Group G] [Fintype G] [Group.IsNilpotent G]
        (H : Type v) [Group H] (ε : ℝ), 0 < ε →
        maxListSize (aHomCode G H) (homMaxAgreement G H + ε) ≤
          (Nat.floor (K * (1 / ε) ^ C) : ℕ∞) := by
  refine ⟨5, 6, by norm_num, fun G _ _ _ H _ ε hε => ?_⟩
  classical
  let Λ := homMaxAgreement G H
  have hΛ0 : 0 ≤ Λ := codeMaxAgreement_nonneg _
  by_cases hε1 : 1 < ε
  · rw [maxListSize_eq_zero_of_one_lt _ (by linarith)]
    exact bot_le
  · push Not at hε1
    have h1e : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
    by_cases hsmall : Λ ≤ ε ^ 2 / 2
    · refine (maxListSize_le_of_homMaxAgreement_le_half_sq hε hsmall).trans
        (Nat.cast_le.mpr (Nat.floor_mono ?_))
      have hsq : 1 / (2 * ε ^ 2) = (1 / 2) * (1 / ε) ^ 2 := by field_simp [hε.ne']
      have h2 : (1 / ε) ^ 2 ≤ (1 / ε) ^ 6 := pow_le_pow_right₀ h1e (by omega)
      have h1 : (1 : ℝ) ≤ (1 / ε) ^ 6 := one_le_pow₀ h1e
      linarith
    · push Not at hsmall
      have hΛpos : 0 < Λ := by nlinarith
      -- First prove `ℓ(Hom(G, H), Λ + ε) ≤ 5 * (1 / ε)^5`:
      have hHom : maxListSize (homCode G H) (Λ + ε) ≤ (Nat.floor (5 * (1 / ε) ^ 5) : ℕ∞) := by
        rw [maxListSize_le_floor_iff _ _ (by positivity)]
        intro f B hB
        rcases homMaxAgreement_eq_of_isSolvable (G := G) (H := H) (Or.inl inferInstance) with
          ⟨-, h0, -⟩ | ⟨p, hp, -, -, hmin, hΛeq⟩
        · exfalso; linarith
        · obtain ⟨Ψ, hΨsub, -, hΨcard, hΨcov⟩ :=
            exists_bucket_covering (homCode_subset_aHomCode G H) f hε
          have hΨhom : ∀ ψ ∈ Ψ, ∃ ψ₀ : G →* H, (ψ₀ : G → H) = ψ := fun ψ hψ => (hΨsub hψ).1
          have hBcov : B ⊆ Ψ.biUnion fun ψ => B.filter fun φ => φ ∈ bucket (homCode G H) f ε ψ := by
            intro φ hφ
            obtain ⟨ψ, hψ, hφb⟩ := Set.mem_iUnion₂.mp (hΨcov (hB hφ))
            exact Finset.mem_biUnion.mpr ⟨ψ, hψ, Finset.mem_filter.mpr ⟨hφ, hφb⟩⟩
          have hcard_le : B.card ≤ ∑ ψ ∈ Ψ,
              (B.filter fun φ => φ ∈ bucket (homCode G H) f ε ψ).card :=
            (Finset.card_le_card hBcov).trans Finset.card_biUnion_le
          have hfac : 1 / (4 * (Λ + ε) * ε) + 1 ≤ (5 / 4 : ℝ) * (1 / ε) ^ 2 := by
            have h1 : 1 / (4 * (Λ + ε) * ε) ≤ 1 / (4 * ε ^ 2) :=
              one_div_le_one_div_of_le (by positivity) (by nlinarith)
            have h2 : 1 / (4 * ε ^ 2) = (1 / 4) * (1 / ε) ^ 2 := by field_simp [hε.ne']
            have h3 : (1 : ℝ) ≤ (1 / ε) ^ 2 := one_le_pow₀ h1e
            linarith
          have hper : ∀ ψ ∈ Ψ,
              ((B.filter fun φ => φ ∈ bucket (homCode G H) f ε ψ).card : ℝ) ≤
                (13 / 4 : ℝ) * (1 / ε) ^ 3 := by
            intro ψ hψ
            set ψ₀ := (hΨhom ψ hψ).choose
            have hψ₀ : (ψ₀ : G → H) = ψ := (hΨhom ψ hψ).choose_spec
            have hsub : ((B.filter fun φ => φ ∈ bucket (homCode G H) f ε ψ : Finset (G → H)) :
                Set (G → H)) ⊆ bucket (homCode G H) f ε (ψ₀ : G → H) := by
              intro φ hφ; rw [hψ₀]; exact (Finset.mem_filter.mp hφ).2
            have hb := bucket_card_le_of_isNilpotent f hε hp hmin hΛeq ψ₀ _ hsub
            have h13 : (1 : ℝ) ≤ (1 / ε) ^ 3 := one_le_pow₀ h1e
            have hmul : (1 / (4 * (Λ + ε) * ε) + 1) * (1 / ε) ≤ (5 / 4 : ℝ) * (1 / ε) ^ 3 := by
              calc
                (1 / (4 * (Λ + ε) * ε) + 1) * (1 / ε)
                    ≤ ((5 / 4 : ℝ) * (1 / ε) ^ 2) * (1 / ε) :=
                      mul_le_mul_of_nonneg_right hfac (by positivity)
                _ = (5 / 4 : ℝ) * (1 / ε) ^ 3 := by ring
            linarith
          have hsum : (B.card : ℝ) ≤ (Ψ.card : ℝ) * ((13 / 4 : ℝ) * (1 / ε) ^ 3) := by
            calc
              (B.card : ℝ) ≤ ∑ ψ ∈ Ψ,
                  ((B.filter fun φ => φ ∈ bucket (homCode G H) f ε ψ).card : ℝ) := by
                    exact_mod_cast hcard_le
              _ ≤ ∑ _ψ ∈ Ψ, ((13 / 4 : ℝ) * (1 / ε) ^ 3) := Finset.sum_le_sum hper
              _ = (Ψ.card : ℝ) * ((13 / 4 : ℝ) * (1 / ε) ^ 3) := by
                    simp [Finset.sum_const, nsmul_eq_mul]
          have hΨle : (Ψ.card : ℝ) ≤ (5 / 4 : ℝ) * (1 / ε) ^ 2 := hΨcard.trans hfac
          calc
            (B.card : ℝ) ≤ (Ψ.card : ℝ) * ((13 / 4 : ℝ) * (1 / ε) ^ 3) := hsum
            _ ≤ ((5 / 4 : ℝ) * (1 / ε) ^ 2) * ((13 / 4 : ℝ) * (1 / ε) ^ 3) :=
                  mul_le_mul_of_nonneg_right hΨle (by positivity)
            _ = (65 / 16 : ℝ) * (1 / ε) ^ 5 := by ring
            _ ≤ 5 * (1 / ε) ^ 5 := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / ε by positivity) 5]
      -- Lift from `Hom(G, H)` to `aHom(G, H)`:
      refine (maxListSize_aHom_le_div_mul_hom (G := G) (H := H) (by linarith) (by positivity)
        hHom).trans (Nat.cast_le.mpr (Nat.floor_mono ?_))
      have hdiv : 1 / (Λ + ε) ≤ 1 / ε := one_div_le_one_div_of_le hε (by linarith)
      have hrew : 5 * (1 / ε) ^ 5 / (Λ + ε) = 5 * (1 / ε) ^ 5 * (1 / (Λ + ε)) := by
        rw [div_eq_mul_one_div]
      rw [hrew]
      calc
        5 * (1 / ε) ^ 5 * (1 / (Λ + ε)) ≤ 5 * (1 / ε) ^ 5 * (1 / ε) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 5 * (1 / ε) ^ 6 := by ring

/-- **Dinur–Grigorescu–Kopparty–Sudan Theorem** (proved unconditionally under standard Lean axioms):
the class of affine homomorphism codes `aHom(G, H)` between finite abelian groups is `CombEcon`. -/
theorem dgks_abelian_combEcon.{u, v} :
    ∃ (K : ℝ) (C : ℕ), 0 < K ∧
      ∀ (G : Type u) [CommGroup G] [Fintype G] (H : Type v) [CommGroup H] [Fintype H]
        (ε : ℝ), 0 < ε →
        maxListSize (aHomCode G H) (homMaxAgreement G H + ε) ≤
          (Nat.floor (K * (1 / ε) ^ C) : ℕ∞) := by
  obtain ⟨K, C, hK, hNil⟩ := nilpotent_domain_combEcon.{u, v}
  exact ⟨K, C, hK, fun G _ _ H _ _ ε hε => hNil G H ε hε⟩

/-- **Guo–Sudan Theorem for Nilpotent Groups** (proved unconditionally under standard Lean axioms):
the class of affine homomorphism codes `aHom(G, H)` between finite nilpotent groups is `CombEcon`.
-/
theorem guoSudan_nilpotent_combEcon.{u, v} :
    ∃ (K : ℝ) (C : ℕ), 0 < K ∧
      ∀ (G : Type u) [Group G] [Fintype G] [Group.IsNilpotent G]
        (H : Type v) [Group H] [Fintype H] [Group.IsNilpotent H]
        (ε : ℝ), 0 < ε →
        maxListSize (aHomCode G H) (homMaxAgreement G H + ε) ≤
          (Nat.floor (K * (1 / ε) ^ C) : ℕ∞) := by
  obtain ⟨K, C, hK, hNil⟩ := nilpotent_domain_combEcon.{u, v}
  exact ⟨K, C, hK, fun G _ _ _ H _ _ _ ε hε => hNil G H ε hε⟩

/-- **Universal `CombEcon` for Finite Abelian Domains**:
there exist `K > 0` and `D : ℕ` such that for every finite abelian group `G` and every (possibly
infinite) group `H`, `ℓ(aHom(G, H), Λ_{G, H} + ε) ≤ K * (1 / ε)^D` for all `ε > 0`. -/
theorem abelian_universally_combEcon.{u, v} :
    ∃ (K : ℝ) (D : ℕ), 0 < K ∧
      ∀ (G : Type u) [CommGroup G] [Fintype G] (H : Type v) [Group H]
        (ε : ℝ), 0 < ε →
        maxListSize (aHomCode G H) (homMaxAgreement G H + ε) ≤
          (Nat.floor (K * (1 / ε) ^ D) : ℕ∞) := by
  obtain ⟨K, C, hK, hNil⟩ := nilpotent_domain_combEcon.{u, v}
  exact ⟨K, C, hK, fun G _ _ H _ ε hε => hNil G H ε hε⟩

/-- Helper: finite nilpotent groups form a quasivariety (closed under subgroups and finite direct
products). -/
private theorem isQuasivariety_isNilpotent.{u} :
    IsQuasivariety (fun (A : Type u) [Group A] [Fintype A] => Group.IsNilpotent A) := by
  constructor
  · intro A _ _ B _ _ f hf hB
    have : Group.IsNilpotent B := hB
    have : Group.IsNilpotent f.range := inferInstance
    let e : f.range ≃* A := (MulEquiv.ofBijective f.rangeRestrict
      ⟨fun x y h => hf (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩).symm
    exact Group.nilpotent_of_mulEquiv e
  · intro A _ _ ι _ _ hA
    have : Group.IsNilpotent A := hA
    infer_instance

/-- **Universal `CombEcon` for Finite Nilpotent Codomains**:
there exist `K > 0` and `D : ℕ` such that for every finite group `G` and every finite nilpotent
group `H`, `ℓ(aHom(G, H), Λ_{G, H} + ε) ≤ K * (1 / ε)^D` for all `ε > 0`. -/
theorem nilpotent_codomain_combEcon.{u} :
    ∃ (K : ℝ) (D : ℕ), 0 < K ∧
      ∀ (G : Type u) [Group G] [Fintype G] (H : Type u) [Group H] [Fintype H]
        [Group.IsNilpotent H] (ε : ℝ), 0 < ε →
        maxListSize (aHomCode G H) (homMaxAgreement G H + ε) ≤
          (Nat.floor (K * (1 / ε) ^ D) : ℕ∞) := by
  obtain ⟨K, C, hK, hGS⟩ := guoSudan_nilpotent_combEcon.{u, u}
  refine ⟨2 * K * (2 : ℝ) ^ C, C + 1, by positivity, fun G _ _ H _ _ hH ε hε => ?_⟩
  exact combEcon_of_quasivariety isQuasivariety_isNilpotent hK
    (fun A _ _ B _ _ hA hB ε' hε' => hGS A B ε' hε') G H hH hε

/-! ### Base Case and Sharpness Checks -/

/-- Base case: for any finite `G` and codomain `H` with `Λ_{G, H} = 0`,
`ℓ(aHom(G, H), Λ + ε) ≤ 1 / (2 ε²) + 1` via strong negative correlation. -/
theorem homCode_list_bound_of_homMaxAgreement_zero {G H : Type*} [Group G] [Fintype G] [Group H]
    (h0 : homMaxAgreement G H = 0) {ε : ℝ} (hε : 0 < ε) :
    maxListSize (aHomCode G H) (homMaxAgreement G H + ε) ≤
      (Nat.floor (1 / (2 * ε ^ 2) + 1) : ℕ∞) :=
  maxListSize_le_of_homMaxAgreement_le_half_sq hε (by rw [h0]; positivity)

/-- Sharpness witness (`ε = 0` blowup): for `G = Fin m → Multiplicative (ZMod 2)` and
`H = Multiplicative (ZMod 2)`, every homomorphism `G →* H` agrees with the constant `1` word on at
least `1 / 2 = Λ_{G, H}` of `G`, so `|L(Hom(G, H), 1, Λ_{G, H})| ≥ 2 ^ m`. -/
theorem homCode_zmod_two_blowup_at_zero (m : ℕ) :
    ((2 ^ m : ℕ) : ℕ∞) ≤
      (codeListAgr (homCode (Fin m → Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
        (fun _ => 1) (1 / 2)).encard := by
  classical
  let G := Fin m → Multiplicative (ZMod 2)
  let H := Multiplicative (ZMod 2)
  let φ : Finset (Fin m) → (G →* H) := fun S =>
    { toFun := fun x => ∏ i ∈ S, x i
      map_one' := Finset.prod_eq_one fun _ _ => rfl
      map_mul' := fun x y => Finset.prod_mul_distrib }
  have hφ_inj : Function.Injective (fun S => (φ S : G → H)) := by
    intro S₁ S₂ hEq
    ext i
    let e : G := fun j => if j = i then Multiplicative.ofAdd (1 : ZMod 2) else 1
    have hi := congrFun hEq e
    change (∏ j ∈ S₁, e j) = (∏ j ∈ S₂, e j) at hi
    have hval : ∀ S : Finset (Fin m), (∏ j ∈ S, e j) =
        if i ∈ S then Multiplicative.ofAdd (1 : ZMod 2) else 1 := by
      intro S
      by_cases h : i ∈ S
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ← Finset.mul_prod_erase S _ h]
        have hrest : ∏ j ∈ S.erase i, e j = 1 :=
          Finset.prod_eq_one fun j hj => by simp [e, (Finset.mem_erase.mp hj).1]
        simp [e, hrest]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        exact Finset.prod_eq_one fun j hj => by simp [e, show j ≠ i from fun he => h (he ▸ hj)]
    rw [hval S₁, hval S₂] at hi
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
    · exact iff_of_true h1 h2
    · simp only [h1, h2, ite_true, ite_false] at hi
      exact absurd hi (by decide)
    · simp only [h1, h2, ite_true, ite_false] at hi
      exact absurd hi (by decide)
    · exact iff_of_false h1 h2
  have hsub : Set.range (fun S : Finset (Fin m) => (φ S : G → H)) ⊆
      codeListAgr (homCode G H) (fun _ => 1) (1 / 2) := by
    rintro _ ⟨S, rfl⟩
    refine ⟨⟨φ S, rfl⟩, ?_⟩
    have hker : equalizer (φ S : G → H) (fun _ => 1) = ((φ S).ker : Set G) := rfl
    rw [agreement_eq_density_equalizer, hker, density_subgroup]
    have hidx : (φ S).ker.index ≤ 2 := by
      have e := QuotientGroup.quotientKerEquivRange (φ S)
      have h1 : (φ S).ker.index = Nat.card (φ S).range := Nat.card_congr e.toEquiv
      rw [h1]
      have h2 := Nat.card_le_card_of_injective (Subtype.val : (φ S).range → H)
        Subtype.val_injective
      simpa [Nat.card_eq_fintype_card, H] using h2
    have hpos : (0 : ℝ) < (φ S).ker.index := by
      have hmul := Subgroup.index_mul_card (φ S).ker
      by_contra hle
      have h0 : (φ S).ker.index = 0 := Nat.eq_zero_of_le_zero (not_lt.mp (by exact_mod_cast hle))
      rw [h0, zero_mul] at hmul
      exact Fintype.card_ne_zero (Nat.card_eq_fintype_card.symm.trans hmul.symm)
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hidx)
  have hcard :
      (Set.range (fun S : Finset (Fin m) => (φ S : G → H))).encard = ((2 ^ m : ℕ) : ℕ∞) := by
    rw [← Set.image_univ, hφ_inj.encard_image, Set.encard_univ]
    simp
  exact hcard ▸ Set.encard_le_encard hsub

end PaperLib.Coding
