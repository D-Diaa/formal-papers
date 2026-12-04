module

public import PaperLib.NumberTheory.DirichletCharacter.Decomposition
public import Mathlib.NumberTheory.JacobiSum.Basic

import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.JacobiSum.Basic

/-!
# Composite-Modulus Jacobi Sums and Gauss–Jacobi Factorization

This module develops the theory of Jacobi sums
$J(\chi, \psi) = \sum_{x \in \mathbb{Z}/N\mathbb{Z}} \chi(x)\,\psi(1 - x)$
for Dirichlet characters modulo an arbitrary positive integer $N$ (`[NeZero N]`):

1. **Chinese Remainder multiplicativity and unit-inversion symmetry**: across coprime moduli $m$
   and $n$, `jacobiSum` factors multiplicatively under `DirichletCharacter.chineseRemainderProd`
   and splits along exact divisors $Q \parallel N$ into its `exactDivisorFst` and `exactDivisorSnd`
   components; for every $\chi \in \mathcal{X}(R, N)$, $J(\chi, \chi^{-1}) = \chi(-1)\,J(1,
   \chi^{-1})$.
2. **Principal Jacobi sum and Nagell's simultaneous-unit totient**: $J(1, 1)$ counts residues
   $x \in \mathbb{Z}/N\mathbb{Z}$ such that both $x$ and $1 - x$ are units, evaluates at prime
   powers $p^k$ ($k \ge 1$) to $p^{k - 1}(p - 2)$, factors over $p \in N.\mathrm{primeFactors}$ as
   $\prod_{p \mid N} p^{v_p(N) - 1}(p - 2)$, and vanishes in characteristic zero if and only if $N$
   is even.
3. **Composite-modulus Gauss–Jacobi factorization, Möbius evaluations, and norm**: over any
   integral domain $R$, when $\chi \psi$ is primitive modulo $N$, the additive convolution
   $\sum_{x \in \mathbb{Z}/N\mathbb{Z}} \chi(x)\,\psi(t - x)$ vanishes at every non-unit $t \notin
   (\mathbb{Z}/N\mathbb{Z})^\times$, yielding $g(\chi \psi, e)\,J(\chi, \psi) = g(\chi, e)\,
   g(\psi, e)$ for every additive character $e$. Consequently, for primitive $\chi$,
   $J(1, \chi) = \mu(N)$ and $J(\chi, \chi^{-1}) = \chi(-1)\,\mu(N)$; when $\chi$, $\psi$, and
   $\chi \psi$ are all primitive modulo $N$, $J(\chi, \psi)\,J(\chi^{-1}, \psi^{-1}) = N$ and (over
   $\mathbb{C}$) $\lVert J(\chi, \psi) \rVert = \sqrt{N}$, witnessed at composite moduli $N = 9$,
   $12$, $15$, and $35$.

## Main declarations

- `DirichletCharacter.jacobiSum_eq_sum_units`,
  `DirichletCharacter.jacobiSum_chineseRemainderProd`,
  `DirichletCharacter.jacobiSum_eq_exactDivisorFst_mul_snd`: unit-group expansion, Chinese Remainder
  multiplicativity, and exact-divisor splitting of Jacobi sums.
- `DirichletCharacter.jacobiSum_inv_right`, `DirichletCharacter.jacobiSum_inv_left`: universal
  unit-inversion symmetry $J(\chi, \chi^{-1}) = \chi(-1)\,J(1, \chi^{-1})$.
- `DirichletCharacter.jacobiSum_one_one_eq_card_filter`,
  `DirichletCharacter.jacobiSum_one_one_prime_pow`,
  `DirichletCharacter.card_isUnit_and_isUnit_one_sub`,
  `DirichletCharacter.jacobiSum_one_one`, `DirichletCharacter.jacobiSum_one_one_int`,
  `DirichletCharacter.jacobiSum_one_one_eq_zero_iff`,
  `DirichletCharacter.jacobiSum_one_one_int_eq_zero_iff`: counting characterization, prime-power
  evaluation, prime-factor product formula, and parity vanishing criterion for $J(1, 1)$.
- `DirichletCharacter.sum_mul_sub_of_isUnit`,
  `DirichletCharacter.sum_mul_sub_eq_zero_of_isPrimitive_mul`,
  `DirichletCharacter.gaussSum_mul_jacobiSum_of_isPrimitive_mul`,
  `DirichletCharacter.jacobiSum_eq_gaussSum_mul_gaussSum_div_of_isPrimitive_mul`: unit-fiber
  scaling, non-unit convolution vanishing, and composite-modulus Gauss–Jacobi factorization.
- `DirichletCharacter.IsPrimitive.jacobiSum_one_right`,
  `DirichletCharacter.jacobiSum_one_right_of_isPrimitive`,
  `DirichletCharacter.jacobiSum_inv_right_of_isPrimitive`: Möbius evaluations $J(1, \chi) = \mu(N)$
  and $J(\chi, \chi^{-1}) = \chi(-1)\,\mu(N)$ for primitive characters.
- `DirichletCharacter.jacobiSum_mul_jacobiSum_inv_of_isPrimitive_addChar`,
  `DirichletCharacter.jacobiSum_mul_jacobiSum_inv_of_isPrimitive`,
  `DirichletCharacter.star_jacobiSum`, `DirichletCharacter.conj_jacobiSum`,
  `DirichletCharacter.norm_jacobiSum_sq_of_isPrimitive`,
  `DirichletCharacter.norm_jacobiSum_of_isPrimitive`: inverse product, complex conjugation, and
  $\sqrt{N}$ norm evaluation when $\chi$, $\psi$, and $\chi \psi$ are primitive, together with
  composite-modulus witnesses at $N = 9, 12, 15, 35$.
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius TauCeti.ExactDivisor

namespace DirichletCharacter

/-! ### Chinese Remainder multiplicativity and unit-inversion symmetry -/

section CRTAndSymmetry

variable {R : Type*} [CommRing R]

/-- Expands the Jacobi sum of two Dirichlet characters modulo $N \ge 1$ over the unit group
$(\mathbb{Z}/N\mathbb{Z})^\times$, since non-units contribute zero. -/
theorem jacobiSum_eq_sum_units {N : ℕ} [NeZero N] (χ ψ : DirichletCharacter R N) :
    jacobiSum χ ψ = ∑ u : (ZMod N)ˣ, χ u * ψ (1 - (u : ZMod N)) := by
  classical
  rw [jacobiSum, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter IsUnit))]
  · symm
    refine Finset.sum_bij (fun (u : (ZMod N)ˣ) hmem ↦ (u : ZMod N)) ?_ ?_ ?_ fun u hmem ↦ rfl
    · exact fun u hmem ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ (u : ZMod N), u.isUnit⟩
    · exact fun u₁ hm₁ u₂ hm₂ h ↦ Units.ext h
    · intro x hx
      obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hx).2
      exact ⟨u, Finset.mem_univ u, rfl⟩
  · intro x hmem hx
    rw [Finset.mem_filter, not_and] at hx
    rw [χ.map_nonunit (hx hmem), zero_mul]

/-- **Chinese Remainder multiplicativity of Jacobi sums**: for coprime moduli $m, n \ge 1$, the
Jacobi sum of Chinese Remainder character products equals the product of the component Jacobi
sums. -/
theorem jacobiSum_chineseRemainderProd {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (χ₁ ψ₁ : DirichletCharacter R m) (χ₂ ψ₂ : DirichletCharacter R n) :
    jacobiSum (chineseRemainderProd h χ₁ χ₂) (chineseRemainderProd h ψ₁ ψ₂) =
      jacobiSum χ₁ ψ₁ * jacobiSum χ₂ ψ₂ := by
  let e : ZMod m × ZMod n ≃+* ZMod (m * n) := (ZMod.chineseRemainder h).symm
  rw [jacobiSum, ← e.toEquiv.sum_comp, Fintype.sum_prod_type, jacobiSum, jacobiSum,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  have hsub : 1 - e (a, b) = e (1 - a, 1 - b) := by
    rw [← map_one e, ← map_sub]; rfl
  dsimp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [hsub, chineseRemainderProd_chineseRemainder_symm, chineseRemainderProd_chineseRemainder_symm]
  ring

/-- Along an exact divisor $Q \parallel N$ ($N \ge 1$), the Jacobi sum modulo $N$ splits as the
product of the Jacobi sums of the $Q$-components and the $(N / Q)$-components. -/
theorem jacobiSum_eq_exactDivisorFst_mul_snd {Q N : ℕ} [NeZero N] [NeZero Q] [NeZero (N / Q)]
    (h : Q ∥ N) (χ ψ : DirichletCharacter R N) :
    jacobiSum χ ψ =
      jacobiSum (exactDivisorFst h χ) (exactDivisorFst h ψ) *
        jacobiSum (exactDivisorSnd h χ) (exactDivisorSnd h ψ) := by
  let e : ZMod N ≃+* ZMod (Q * (N / Q)) :=
    h.ringEquivProd.trans (ZMod.chineseRemainder h.coprime).symm
  have he : ∀ (φ : DirichletCharacter R N) (x : ZMod N),
      (RingHom.id R) (φ x) =
        chineseRemainderProd h.coprime (exactDivisorFst h φ) (exactDivisorSnd h φ) (e x) := by
    intro φ x
    rw [RingHom.id_apply]
    change φ x = chineseRemainderProd h.coprime (exactDivisorFst h φ) (exactDivisorSnd h φ)
      ((ZMod.chineseRemainder h.coprime).symm (h.ringEquivProd x))
    rw [chineseRemainderProd_chineseRemainder_symm]
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      have h1 : (h.ringEquivProd u).1 = (ZMod.unitsMap h.dvd u : ZMod Q) := by
        simp only [h.ringEquivProd_apply, ZMod.castHom_apply, ZMod.unitsMap_val]
      have h2 : (h.ringEquivProd u).2 =
          (ZMod.unitsMap (Nat.div_dvd_of_dvd h.dvd) u : ZMod (N / Q)) := by
        simp only [h.ringEquivProd_apply, ZMod.castHom_apply, ZMod.unitsMap_val]
      rw [h1, h2]
      conv_lhs => rw [eq_changeLevel_exactDivisorFst_mul_snd h φ]
      rw [MulChar.mul_apply, ← MulChar.coe_toUnitHom (changeLevel _ _),
        ← MulChar.coe_toUnitHom (changeLevel _ _), changeLevel_toUnitHom, changeLevel_toUnitHom,
        MonoidHom.comp_apply, MonoidHom.comp_apply, MulChar.coe_toUnitHom, MulChar.coe_toUnitHom]
    · rw [φ.map_nonunit hx]
      have hprod : ¬ IsUnit (h.ringEquivProd x) := fun hu ↦ hx <| by
        simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.symm_apply_apply] using
          (h.ringEquivProd.symm : ZMod Q × ZMod (N / Q) →+* ZMod N).isUnit_map hu
      have hnot : ¬ (IsUnit (h.ringEquivProd x).1 ∧ IsUnit (h.ringEquivProd x).2) :=
        mt Prod.isUnit_iff.mpr hprod
      by_cases h1 : IsUnit (h.ringEquivProd x).1
      · rw [(exactDivisorSnd h φ).map_nonunit (fun h2 ↦ hnot ⟨h1, h2⟩), mul_zero]
      · rw [(exactDivisorFst h φ).map_nonunit h1, zero_mul]
  rw [← RingHom.id_apply (α := R) (jacobiSum χ ψ),
    TauCeti.map_jacobiSum (e := e) (he χ) (he ψ), jacobiSum_chineseRemainderProd]

private lemma inv_apply_neg_one {N : ℕ} (χ : DirichletCharacter R N) :
    χ⁻¹ (-1) = χ (-1) := by
  have hself : χ (-1) * χ (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h1 : χ (-1) * χ⁻¹ (-1) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply isUnit_one.neg]
  calc
    χ⁻¹ (-1) = (χ (-1) * χ (-1)) * χ⁻¹ (-1) := by rw [hself, one_mul]
    _ = χ (-1) * (χ (-1) * χ⁻¹ (-1)) := by ring
    _ = χ (-1) := by rw [h1, mul_one]

/-- **Unit-inversion symmetry** (right inverse): for every $N \ge 1$ and every Dirichlet character
$\chi \in \mathcal{X}(R, N)$, $J(\chi, \chi^{-1}) = \chi(-1)\,J(1, \chi^{-1})$. -/
theorem jacobiSum_inv_right {N : ℕ} [NeZero N] (χ : DirichletCharacter R N) :
    jacobiSum χ χ⁻¹ = χ (-1) * jacobiSum 1 χ⁻¹ := by
  rw [jacobiSum_eq_sum_units, jacobiSum_eq_sum_units,
    ← Equiv.sum_comp (Equiv.inv (ZMod N)ˣ)
      (fun v : (ZMod N)ˣ ↦ (1 : DirichletCharacter R N) v * χ⁻¹ (1 - (v : ZMod N))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hsub : (1 : ZMod N) - (u : ZMod N) =
      (-1 : ZMod N) * (u : ZMod N) * (1 - ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
    rw [mul_sub, mul_one, neg_one_mul, neg_mul, sub_neg_eq_add, Units.mul_inv, add_comm,
      sub_eq_add_neg]
  have hu1 : χ u * χ⁻¹ u = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply_coe]
  rw [hsub, map_mul, map_mul, inv_apply_neg_one, Equiv.inv_apply, MulChar.one_apply_coe, one_mul]
  calc
    χ u * (χ (-1) * χ⁻¹ u * χ⁻¹ (1 - ((u⁻¹ : (ZMod N)ˣ) : ZMod N))) =
        χ (-1) * (χ u * χ⁻¹ u) * χ⁻¹ (1 - ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) := by ring
    _ = χ (-1) * χ⁻¹ (1 - ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) := by rw [hu1, mul_one]

/-- **Unit-inversion symmetry** (left inverse): for every $N \ge 1$ and every Dirichlet character
$\chi \in \mathcal{X}(R, N)$, $J(\chi^{-1}, \chi) = \chi(-1)\,J(1, \chi)$. -/
theorem jacobiSum_inv_left {N : ℕ} [NeZero N] (χ : DirichletCharacter R N) :
    jacobiSum χ⁻¹ χ = χ (-1) * jacobiSum 1 χ := by
  simpa only [inv_inv, inv_apply_neg_one] using jacobiSum_inv_right χ⁻¹

end CRTAndSymmetry

/-! ### Principal Jacobi sum and Nagell's simultaneous-unit totient -/

section PrincipalJacobiSum

/-- The principal Jacobi sum $J(1, 1)$ modulo $N \ge 1$ equals the number of residues
$x \in \mathbb{Z}/N\mathbb{Z}$ such that both $x$ and $1 - x$ are units modulo $N$. -/
theorem jacobiSum_one_one_eq_card_filter (R : Type*) [CommRing R] (N : ℕ) [NeZero N] :
    jacobiSum (1 : DirichletCharacter R N) 1 =
      (#({x : ZMod N | IsUnit x ∧ IsUnit (1 - x)}) : R) := by
  rw [jacobiSum, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx_univ ↦ ?_
  by_cases hx : IsUnit x ∧ IsUnit (1 - x)
  · rw [ite_eq_left hx, MulChar.one_apply hx.1, MulChar.one_apply hx.2, one_mul]
  · rw [ite_eq_right hx]
    by_cases hx1 : IsUnit x
    · rw [MulChar.map_nonunit _ (fun hx2 ↦ hx ⟨hx1, hx2⟩), mul_zero]
    · rw [MulChar.map_nonunit _ hx1, zero_mul]

private lemma isUnit_zmod_prime_pow_iff {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 1 ≤ k)
    (x : ZMod (p ^ k)) :
    IsUnit x ↔ IsUnit (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun hx ↦ hx.map _, fun hx ↦ ?_⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.isUnit_iff_coprime] at hx
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  exact hx.pow_right k

private lemma card_isUnit_and_isUnit_one_sub_prime_pow {p k : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hk : 1 ≤ k) :
    #({x : ZMod (p ^ k) | IsUnit x ∧ IsUnit (1 - x)}) = p ^ (k - 1) * (p - 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom hdvd (ZMod p)
  have hfilter :
      Finset.univ.filter (fun x : ZMod (p ^ k) ↦ IsUnit x ∧ IsUnit (1 - x)) =
        Finset.univ.filter
          (fun x : ZMod (p ^ k) ↦ IsUnit (x.val : ZMod p) ∧ IsUnit (1 - (x.val : ZMod p))) := by
    ext x
    have hval : π x = (x.val : ZMod p) := by rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    have hval1 : π (1 - x) = 1 - (x.val : ZMod p) := by rw [map_sub, map_one, hval]
    rw [Finset.mem_filter, Finset.mem_filter, isUnit_zmod_prime_pow_iff hp hk x,
      isUnit_zmod_prime_pow_iff hp hk (1 - x), hval, hval1]
  have hp_card : #({y : ZMod p | IsUnit y ∧ IsUnit (1 - y)}) = p - 2 := by
    have hsdiff :
        Finset.univ.filter (fun y : ZMod p ↦ IsUnit y ∧ IsUnit (1 - y)) = Finset.univ \ {0, 1} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or, isUnit_iff_ne_zero, sub_ne_zero]
      exact and_congr_right' ne_comm
    rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      Finset.card_pair zero_ne_one]
  have hmul := ZMod.mul_card_filter_natCast_val hdvd
    (fun y : ZMod p ↦ IsUnit y ∧ IsUnit (1 - y))
  rw [← hfilter, hp_card] at hmul
  have hpow : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hmul' : p * #({x : ZMod (p ^ k) | IsUnit x ∧ IsUnit (1 - x)}) =
      p * (p ^ (k - 1) * (p - 2)) := by
    rw [hmul, hpow, mul_assoc]
  exact Nat.mul_left_cancel hp.pos hmul'

/-- At a prime power $p^k$ ($k \ge 1$), the principal Jacobi sum evaluates to
$p^{k - 1}(p - 2)$. -/
theorem jacobiSum_one_one_prime_pow (R : Type*) [CommRing R] {p k : ℕ} [NeZero (p ^ k)]
    (hp : p.Prime) (hk : 1 ≤ k) :
    jacobiSum (1 : DirichletCharacter R (p ^ k)) 1 = ((p ^ (k - 1) * (p - 2) : ℕ) : R) := by
  rw [jacobiSum_one_one_eq_card_filter, card_isUnit_and_isUnit_one_sub_prime_pow hp hk]

/-- **Nagell's simultaneous-unit totient formula**: for every $N \ge 1$, the number of residues
$x \in \mathbb{Z}/N\mathbb{Z}$ with both $x$ and $1 - x$ units modulo $N$ equals
$\prod_{p \in N.\mathrm{primeFactors}} p^{v_p(N) - 1}(p - 2)$. -/
theorem card_isUnit_and_isUnit_one_sub (N : ℕ) [NeZero N] :
    #({x : ZMod N | IsUnit x ∧ IsUnit (1 - x)}) =
      ∏ p ∈ N.primeFactors, p ^ (N.factorization p - 1) * (p - 2) := by
  suffices hmain : ∀ M : ℕ, ∀ [NeZero M],
      #({x : ZMod M | IsUnit x ∧ IsUnit (1 - x)}) =
        ∏ p ∈ M.primeFactors, p ^ (M.factorization p - 1) * (p - 2) from hmain N
  intro M
  refine Nat.recOnPosPrimePosCoprime (motive := fun M ↦ ∀ [NeZero M],
    #({x : ZMod M | IsUnit x ∧ IsUnit (1 - x)}) =
      ∏ p ∈ M.primeFactors, p ^ (M.factorization p - 1) * (p - 2)) ?_ ?_ ?_ ?_ M
  · intro p k hp hk instM
    rw [card_isUnit_and_isUnit_one_sub_prime_pow hp hk, Nat.primeFactors_prime_pow hk.ne' hp,
      Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]
  · intro inst0
    exact absurd rfl (NeZero.ne 0)
  · intro inst1
    have huniv :
        Finset.univ.filter (fun x : ZMod 1 ↦ IsUnit x ∧ IsUnit (1 - x)) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro ⟨by rw [Subsingleton.elim x 1]; exact isUnit_one,
        by rw [Subsingleton.elim (1 - x) 1]; exact isUnit_one⟩
    rw [huniv, Finset.card_univ, ZMod.card, Nat.primeFactors_one, Finset.prod_empty]
  · intro m n hm hn hcop ihm ihn instMN
    have hm0 : NeZero m := ⟨(zero_lt_one.trans hm).ne'⟩
    have hn0 : NeZero n := ⟨(zero_lt_one.trans hn).ne'⟩
    have hcrt : (#({x : ZMod (m * n) | IsUnit x ∧ IsUnit (1 - x)}) : ℤ) =
        (#({x : ZMod m | IsUnit x ∧ IsUnit (1 - x)}) : ℤ) *
          (#({x : ZMod n | IsUnit x ∧ IsUnit (1 - x)}) : ℤ) := by
      rw [← jacobiSum_one_one_eq_card_filter ℤ (m * n),
        ← jacobiSum_one_one_eq_card_filter ℤ m,
        ← jacobiSum_one_one_eq_card_filter ℤ n,
        ← chineseRemainderProd_one_one (R := ℤ) hcop,
        jacobiSum_chineseRemainderProd]
    have hcard_mul : #({x : ZMod (m * n) | IsUnit x ∧ IsUnit (1 - x)}) =
        #({x : ZMod m | IsUnit x ∧ IsUnit (1 - x)}) *
          #({x : ZMod n | IsUnit x ∧ IsUnit (1 - x)}) := by
      exact_mod_cast hcrt
    rw [hcard_mul, ihm, ihn, hcop.primeFactors_mul,
      Finset.prod_union hcop.disjoint_primeFactors]
    congr 1
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpn : n.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
          Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, hn0.out⟩)
      rw [Nat.factorization_mul hm0.out hn0.out, Finsupp.add_apply, hpn, add_zero]
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpm : m.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
          Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, hm0.out⟩)
      rw [Nat.factorization_mul hm0.out hn0.out, Finsupp.add_apply, hpm, zero_add]

/-- Closed-form prime-factor product evaluation of the principal Jacobi sum $J(1, 1)$ over an
arbitrary commutative ring $R$. -/
theorem jacobiSum_one_one (R : Type*) [CommRing R] (N : ℕ) [NeZero N] :
    jacobiSum (1 : DirichletCharacter R N) 1 =
      ((∏ p ∈ N.primeFactors, p ^ (N.factorization p - 1) * (p - 2) : ℕ) : R) := by
  rw [jacobiSum_one_one_eq_card_filter, card_isUnit_and_isUnit_one_sub]

/-- Closed-form prime-factor product evaluation of the integer-valued principal Jacobi sum
$J(1, 1) \in \mathbb{Z}$. -/
theorem jacobiSum_one_one_int (N : ℕ) [NeZero N] :
    jacobiSum (1 : DirichletCharacter ℤ N) 1 =
      ∏ p ∈ N.primeFactors, (p : ℤ) ^ (N.factorization p - 1) * ((p : ℤ) - 2) := by
  rw [jacobiSum_one_one ℤ N, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  rw [Nat.cast_mul, Nat.cast_pow, Int.ofNat_sub hp2, Nat.cast_two]

/-- Over a characteristic-zero commutative ring $R$, the principal Jacobi sum $J(1, 1)$ modulo
$N \ge 1$ vanishes if and only if $N$ is even. -/
theorem jacobiSum_one_one_eq_zero_iff (R : Type*) [CommRing R] [CharZero R] (N : ℕ) [NeZero N] :
    jacobiSum (1 : DirichletCharacter R N) 1 = 0 ↔ _root_.Even N := by
  rw [jacobiSum_one_one, Nat.cast_eq_zero, Finset.prod_eq_zero_iff, even_iff_two_dvd]
  refine ⟨fun ⟨p, hp, hzero⟩ ↦ ?_, fun h2 ↦ ?_⟩
  · have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpow_ne : p ^ (N.factorization p - 1) ≠ 0 := pow_ne_zero _ hprime.ne_zero
    have hp_sub : p - 2 = 0 := (mul_eq_zero.mp hzero).resolve_left hpow_ne
    have hp_eq : p = 2 := by
      have h2le : 2 ≤ p := hprime.two_le
      omega
    exact hp_eq ▸ Nat.dvd_of_mem_primeFactors hp
  · refine ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, NeZero.ne N⟩, ?_⟩
    simp

/-- The integer-valued principal Jacobi sum $J(1, 1)$ modulo $N \ge 1$ vanishes if and only if $N$
is even. -/
theorem jacobiSum_one_one_int_eq_zero_iff (N : ℕ) [NeZero N] :
    jacobiSum (1 : DirichletCharacter ℤ N) 1 = 0 ↔ _root_.Even N :=
  jacobiSum_one_one_eq_zero_iff ℤ N

end PrincipalJacobiSum

/-! ### Non-unit convolution vanishing and composite-modulus Gauss–Jacobi factorization -/

section GaussJacobiFactorization

/-- For any unit residue $t \in (\mathbb{Z}/N\mathbb{Z})^\times$, the additive character
convolution $\sum_{x \in \mathbb{Z}/N\mathbb{Z}} \chi(x)\,\psi(t - x)$ equals
$(\chi \psi)(t)\,J(\chi, \psi)$. -/
theorem sum_mul_sub_of_isUnit {R : Type*} [CommRing R] {N : ℕ} [NeZero N]
    {χ ψ : DirichletCharacter R N} {t : ZMod N} (ht : IsUnit t) :
    ∑ x : ZMod N, χ x * ψ (t - x) = (χ * ψ) t * jacobiSum χ ψ := by
  obtain ⟨u, rfl⟩ := ht
  rw [← Fintype.sum_bijective _ u.mulLeft_bijective _ _ (fun y ↦ rfl), jacobiSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hsub : (u : ZMod N) - (u : ZMod N) * y = (u : ZMod N) * (1 - y) := by ring
  rw [hsub, map_mul, map_mul, MulChar.mul_apply]
  ring

/-- **Non-unit convolution vanishing**: over an integral domain $R$, if $\chi \psi$ is primitive
modulo $N \ge 1$, then $\sum_{x \in \mathbb{Z}/N\mathbb{Z}} \chi(x)\,\psi(t - x) = 0$ for every
non-unit residue $t \in \mathbb{Z}/N\mathbb{Z} \setminus (\mathbb{Z}/N\mathbb{Z})^\times$. -/
theorem sum_mul_sub_eq_zero_of_isPrimitive_mul {R : Type*} [CommRing R] [IsDomain R]
    {N : ℕ} [NeZero N] {χ ψ : DirichletCharacter R N} (hχψ : (χ * ψ).IsPrimitive)
    {t : ZMod N} (ht : ¬ IsUnit t) :
    ∑ x : ZMod N, χ x * ψ (t - x) = 0 := by
  have hcop : t.val.gcd N ≠ 1 := fun hc ↦
    ht (by rwa [← ZMod.natCast_zmod_val t, ZMod.isUnit_iff_coprime])
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hcop
  have hp_t : p ∣ t.val := hpg.trans (Nat.gcd_dvd_left t.val N)
  have hp_N : p ∣ N := hpg.trans (Nat.gcd_dvd_right t.val N)
  set d := N / p
  have hd_dvd : d ∣ N := Nat.div_dvd_of_dvd hp_N
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hp_N) hp.pos
  have hd_lt : d < N := Nat.div_lt_self (NeZero.pos N) hp.one_lt
  have hnot_fac : ¬ (χ * ψ).FactorsThrough d := fun hfac ↦ by
    have hdvd := conductor_dvd_of_mem_conductorSet (χ * ψ) hfac
    rw [(isPrimitive_def _).mp hχψ] at hdvd
    exact (Nat.le_of_dvd hd_pos hdvd).not_gt hd_lt
  obtain ⟨u, hu_ker, hu_ne⟩ := exists_alt_unit_in_coset_with_char_separation hd_dvd hnot_fac 1
  rw [map_one] at hu_ker hu_ne
  have hχψ_ne : (χ * ψ) (u : ZMod N) ≠ 1 := by
    intro h1
    apply hu_ne
    ext
    simpa only [MulChar.coe_toUnitHom, Units.val_one] using h1
  have hut : (u : ZMod N) * t = t := by
    have hu_cast : (((1 : ℤ) : ZMod d)) = (((u : ZMod N).val : ℤ) : ZMod d) := by
      have hval := congrArg Units.val hu_ker
      rw [ZMod.unitsMap_val, Units.val_one, ← ZMod.natCast_zmod_val (u : ZMod N),
        ZMod.cast_natCast hd_dvd] at hval
      exact_mod_cast hval.symm
    have hd_sub : (d : ℤ) ∣ ((u : ZMod N).val : ℤ) - 1 :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub 1 ((u : ZMod N).val : ℤ) d).mp hu_cast
    have hN_dvd : (N : ℤ) ∣ (((u : ZMod N).val : ℤ) - 1) * (t.val : ℤ) := by
      have hmul := mul_dvd_mul hd_sub (Int.ofNat_dvd.mpr hp_t)
      rwa [← Int.natCast_mul, Nat.div_mul_cancel hp_N] at hmul
    have hz : (((((u : ZMod N).val : ℤ) - 1) * (t.val : ℤ) : ℤ) : ZMod N) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hN_dvd
    push_cast at hz
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_mul, one_mul, sub_eq_zero] at hz
    exact hz
  set S : R := ∑ x : ZMod N, χ x * ψ (t - x)
  have hS : S = (χ * ψ) (u : ZMod N) * S := by
    dsimp only [S]
    conv_lhs => rw [← Fintype.sum_bijective _ u.mulLeft_bijective _ _ (fun x ↦ rfl)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsub : t - (u : ZMod N) * x = (u : ZMod N) * (t - x) := by
      conv_lhs => rw [← hut]
      ring
    rw [hsub, map_mul, map_mul, MulChar.mul_apply]
    ring
  have hzero : ((χ * ψ) (u : ZMod N) - 1) * S = 0 := by linear_combination -hS
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hχψ_ne)

/-- **Composite-modulus Gauss–Jacobi factorization**: over any integral domain $R$, if
$\chi, \psi \in \mathcal{X}(R, N)$ satisfy that $\chi \psi$ is primitive modulo $N \ge 1$, then
$g(\chi \psi, e)\,J(\chi, \psi) = g(\chi, e)\,g(\psi, e)$ for every additive character $e$ of
$\mathbb{Z}/N\mathbb{Z}$. -/
theorem gaussSum_mul_jacobiSum_of_isPrimitive_mul {R : Type*} [CommRing R] [IsDomain R]
    {N : ℕ} [NeZero N] {χ ψ : DirichletCharacter R N} (hχψ : (χ * ψ).IsPrimitive)
    (e : AddChar (ZMod N) R) :
    gaussSum (χ * ψ) e * jacobiSum χ ψ = gaussSum χ e * gaussSum ψ e := by
  symm
  rw [gaussSum_mul χ ψ e, gaussSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht_univ ↦ ?_
  rw [← Finset.sum_mul]
  by_cases ht : IsUnit t
  · rw [sum_mul_sub_of_isUnit ht]
    ring
  · rw [sum_mul_sub_eq_zero_of_isPrimitive_mul hχψ ht, MulChar.map_nonunit (χ * ψ) ht, zero_mul,
      zero_mul]

/-- Division form of the composite-modulus Gauss–Jacobi factorization over a field $F$ when the
additive character $e$ is primitive. -/
theorem jacobiSum_eq_gaussSum_mul_gaussSum_div_of_isPrimitive_mul {F : Type*} [Field F]
    {N : ℕ} [NeZero N] {χ ψ : DirichletCharacter F N} (hχψ : (χ * ψ).IsPrimitive)
    {e : AddChar (ZMod N) F} (he : e.IsPrimitive) :
    jacobiSum χ ψ = gaussSum χ e * gaussSum ψ e / gaussSum (χ * ψ) e := by
  rw [eq_div_iff (gaussSum_ne_zero_of_isPrimitive hχψ he), mul_comm]
  exact gaussSum_mul_jacobiSum_of_isPrimitive_mul hχψ e

end GaussJacobiFactorization

/-! ### Möbius evaluations, inverse product, conjugation, and norm evaluation -/

section MoebiusAndNorm

private lemma jacobiSum_one_right_prime_pow_of_isPrimitive {R : Type*} [CommRing R] [IsDomain R]
    {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hk : 1 ≤ k)
    {χ : DirichletCharacter R (p ^ k)} (hχ : χ.IsPrimitive) :
    jacobiSum 1 χ = μ (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hpow1 : ∀ (K : ℕ) (hK : K = p) [NeZero K] (φ : DirichletCharacter R K),
        φ.IsPrimitive → jacobiSum 1 φ = (μ K : R) := by
      rintro K rfl instK φ hφ
      have hne : φ ≠ 1 := mt hφ.eq_one_iff.mp hp.ne_one
      rw [jacobiSum_one_nontrivial hne, ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg,
        Int.cast_one]
    exact hpow1 (p ^ 1) (pow_one p) χ hχ
  · have hmu : μ (p ^ k) = 0 := by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
    rw [hmu, Int.cast_zero, jacobiSum_comm]
    set d := p ^ (k - 1)
    have hd_dvd : d ∣ p ^ k := pow_dvd_pow p (by omega)
    have hd_pos : 0 < d := pow_pos hp.pos (k - 1)
    have hd_lt : d < p ^ k := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)
    have hnot_fac : ¬ χ.FactorsThrough d := fun hfac ↦ by
      have hdvd := conductor_dvd_of_mem_conductorSet χ hfac
      rw [(isPrimitive_def _).mp hχ] at hdvd
      exact (Nat.le_of_dvd hd_pos hdvd).not_gt hd_lt
    obtain ⟨u, hu_ker, hu_ne⟩ := exists_alt_unit_in_coset_with_char_separation hd_dvd hnot_fac 1
    rw [map_one] at hu_ker hu_ne
    have hχu_ne : χ (u : ZMod (p ^ k)) ≠ 1 := by
      intro h1
      apply hu_ne
      ext
      simpa only [MulChar.coe_toUnitHom, Units.val_one] using h1
    have hp_d : p ∣ d := dvd_pow_self p (by omega)
    have hu_mod_p : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (u : ZMod (p ^ k)) = 1 := by
      have hval := congrArg Units.val hu_ker
      rw [ZMod.unitsMap_val, Units.val_one, ← ZMod.castHom_apply (h := hd_dvd)] at hval
      have hcomp : (ZMod.castHom hp_d (ZMod p)).comp (ZMod.castHom hd_dvd (ZMod d)) =
          ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) := ZMod.castHom_comp hp_d hd_dvd
      have happ := congr($hcomp (u : ZMod (p ^ k)))
      simpa only [RingHom.comp_apply, hval, map_one] using happ.symm
    set J := jacobiSum χ (1 : DirichletCharacter R (p ^ k))
    have hJ : J = χ (u : ZMod (p ^ k)) * J := by
      dsimp only [J]
      rw [jacobiSum]
      conv_lhs => rw [← Fintype.sum_bijective _ u.mulLeft_bijective _ _ (fun y ↦ rfl)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy_univ ↦ ?_
      have hunit_iff : IsUnit (1 - (u : ZMod (p ^ k)) * y) ↔ IsUnit (1 - y) := by
        rw [isUnit_zmod_prime_pow_iff hp hk, isUnit_zmod_prime_pow_iff hp hk]
        simp only [map_sub, map_one, map_mul, hu_mod_p, one_mul]
      have hone_eq : (1 : DirichletCharacter R (p ^ k)) (1 - (u : ZMod (p ^ k)) * y) =
          (1 : DirichletCharacter R (p ^ k)) (1 - y) := by
        by_cases hy : IsUnit (1 - y)
        · rw [MulChar.one_apply (hunit_iff.mpr hy), MulChar.one_apply hy]
        · rw [MulChar.map_nonunit _ (mt hunit_iff.mp hy), MulChar.map_nonunit _ hy]
      rw [map_mul, hone_eq, mul_assoc]
    have hzero : (χ (u : ZMod (p ^ k)) - 1) * J = 0 := by linear_combination -hJ
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hχu_ne)

/-- Over any integral domain $R$, if $\chi \in \mathcal{X}(R, N)$ is primitive modulo $N \ge 1$,
then $J(1, \chi) = \mu(N)$. -/
theorem IsPrimitive.jacobiSum_one_right {R : Type*} [CommRing R] [IsDomain R]
    {N : ℕ} [NeZero N] {χ : DirichletCharacter R N} (hχ : χ.IsPrimitive) :
    jacobiSum 1 χ = μ N := by
  suffices hmain : ∀ M : ℕ, ∀ [NeZero M] (φ : DirichletCharacter R M),
      φ.IsPrimitive → jacobiSum 1 φ = (μ M : R) from hmain N χ hχ
  intro M
  refine Nat.recOnPosPrimePosCoprime
    (motive := fun M ↦ ∀ [NeZero M] (φ : DirichletCharacter R M),
      φ.IsPrimitive → jacobiSum 1 φ = (μ M : R)) ?_ ?_ ?_ ?_ M
  · intro p k hp hk instM φ hφ
    exact jacobiSum_one_right_prime_pow_of_isPrimitive hp hk hφ
  · intro inst0
    exact absurd rfl (NeZero.ne 0)
  · intro inst1 φ hφ
    rw [eq_one_iff_conductor_eq_one.mpr ((isPrimitive_def φ).mp hφ),
      ArithmeticFunction.moebius_apply_one, Int.cast_one, jacobiSum,
      Fintype.sum_subsingleton _ 0, sub_zero, map_one]
    have h01 : (0 : ZMod 1) = 1 := Subsingleton.elim 0 1
    rw [h01, map_one, one_mul]
  · intro m n hm hn hcop ihm ihn instMN φ hφ
    have hm0 : NeZero m := ⟨(zero_lt_one.trans hm).ne'⟩
    have hn0 : NeZero n := ⟨(zero_lt_one.trans hn).ne'⟩
    have hexact : m ∥ m * n :=
      ⟨Nat.dvd_mul_right m n, by rwa [Nat.mul_div_cancel_left n hm0.pos]⟩
    have hdiv_eq : m * n / m = n := Nat.mul_div_cancel_left n hm0.pos
    have : NeZero (m * n / m) := ⟨by rw [hdiv_eq]; exact hn0.out⟩
    obtain ⟨hφ1, hφ2⟩ := (isPrimitive_iff_exactDivisor hexact φ).mp hφ
    rw [jacobiSum_eq_exactDivisorFst_mul_snd hexact 1 φ, exactDivisorFst_one,
      exactDivisorSnd_one, ihm (exactDivisorFst hexact φ) hφ1,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul]
    congr 1
    have hcast : ∀ (K : ℕ) (hK : K = n) [NeZero K] (ψ : DirichletCharacter R K),
        ψ.IsPrimitive → jacobiSum 1 ψ = (μ n : R) := by
      rintro K rfl instK ψ hψ; exact ihn ψ hψ
    exact hcast (m * n / m) hdiv_eq (exactDivisorSnd hexact φ) hφ2

/-- Over any integral domain $R$, if $\chi \in \mathcal{X}(R, N)$ is primitive modulo $N \ge 1$,
then $J(\chi, 1) = \mu(N)$. -/
theorem IsPrimitive.jacobiSum_one_left {R : Type*} [CommRing R] [IsDomain R]
    {N : ℕ} [NeZero N] {χ : DirichletCharacter R N} (hχ : χ.IsPrimitive) :
    jacobiSum χ 1 = μ N := by
  rw [jacobiSum_comm, hχ.jacobiSum_one_right]

/-- Over any integral domain $R$, if $\chi \in \mathcal{X}(R, N)$ is primitive modulo $N \ge 1$,
then $J(\chi, \chi^{-1}) = \chi(-1)\,\mu(N)$. -/
theorem IsPrimitive.jacobiSum_inv_right {R : Type*} [CommRing R] [IsDomain R]
    {N : ℕ} [NeZero N] {χ : DirichletCharacter R N} (hχ : χ.IsPrimitive) :
    jacobiSum χ χ⁻¹ = χ (-1) * μ N := by
  rw [DirichletCharacter.jacobiSum_inv_right, hχ.inv.jacobiSum_one_right]

/-- Over any integral domain $R$, if $\chi \in \mathcal{X}(R, N)$ is primitive modulo $N \ge 1$,
then $J(\chi^{-1}, \chi) = \chi(-1)\,\mu(N)$. -/
theorem IsPrimitive.jacobiSum_inv_left {R : Type*} [CommRing R] [IsDomain R]
    {N : ℕ} [NeZero N] {χ : DirichletCharacter R N} (hχ : χ.IsPrimitive) :
    jacobiSum χ⁻¹ χ = χ (-1) * μ N := by
  rw [DirichletCharacter.jacobiSum_inv_left, hχ.jacobiSum_one_right]

/-- For a primitive complex Dirichlet character $\chi$ modulo $N \ge 1$, $J(1, \chi) = \mu(N)$,
deduced directly from the Gauss–Jacobi factorization against `ZMod.stdAddChar` and
`DirichletCharacter.gaussSum_one_stdAddChar`. -/
theorem jacobiSum_one_right_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) :
    jacobiSum 1 χ = μ N := by
  have hfac := gaussSum_mul_jacobiSum_of_isPrimitive_mul (χ := 1) (ψ := χ)
    (by rwa [one_mul]) ZMod.stdAddChar
  rw [one_mul, gaussSum_one_stdAddChar, mul_comm (μ N : ℂ)] at hfac
  exact mul_left_cancel₀ (gaussSum_ne_zero_of_isPrimitive hχ (ZMod.isPrimitive_stdAddChar N)) hfac

/-- For a primitive complex Dirichlet character $\chi$ modulo $N \ge 1$, $J(\chi, 1) = \mu(N)$. -/
theorem jacobiSum_one_left_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) :
    jacobiSum χ 1 = μ N := by
  rw [jacobiSum_comm, jacobiSum_one_right_of_isPrimitive hχ]

/-- For a primitive complex Dirichlet character $\chi$ modulo $N \ge 1$,
$J(\chi, \chi^{-1}) = \chi(-1)\,\mu(N)$. -/
theorem jacobiSum_inv_right_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) :
    jacobiSum χ χ⁻¹ = χ (-1) * μ N := by
  rw [jacobiSum_inv_right, jacobiSum_one_right_of_isPrimitive hχ.inv]

/-- For a primitive complex Dirichlet character $\chi$ modulo $N \ge 1$,
$J(\chi^{-1}, \chi) = \chi(-1)\,\mu(N)$. -/
theorem jacobiSum_inv_left_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) :
    jacobiSum χ⁻¹ χ = χ (-1) * μ N := by
  rw [jacobiSum_inv_left, jacobiSum_one_right_of_isPrimitive hχ]

/-- Over an integral domain $R$ admitting a primitive additive character $e$ of
$\mathbb{Z}/N\mathbb{Z}$, if $\chi$, $\psi$, and $\chi \psi$ are all primitive modulo $N \ge 1$,
then $J(\chi, \psi)\,J(\chi^{-1}, \psi^{-1}) = N$. -/
theorem jacobiSum_mul_jacobiSum_inv_of_isPrimitive_addChar {R : Type*} [CommRing R] [IsDomain R]
    {N : ℕ} [NeZero N] {χ ψ : DirichletCharacter R N} (hχ : χ.IsPrimitive)
    (hψ : ψ.IsPrimitive) (hχψ : (χ * ψ).IsPrimitive) {e : AddChar (ZMod N) R}
    (he : e.IsPrimitive) :
    jacobiSum χ ψ * jacobiSum χ⁻¹ ψ⁻¹ = N := by
  have h1 := gaussSum_mul_jacobiSum_of_isPrimitive_mul hχψ e
  have h2 := gaussSum_mul_jacobiSum_of_isPrimitive_mul (χ := χ⁻¹) (ψ := ψ⁻¹)
    (by rw [← mul_inv]; exact hχψ.inv) e⁻¹
  rw [← mul_inv] at h2
  have gχ := gaussSum_mul_gaussSum_inv_eq_card_of_isPrimitive hχ he
  have gψ := gaussSum_mul_gaussSum_inv_eq_card_of_isPrimitive hψ he
  have gχψ := gaussSum_mul_gaussSum_inv_eq_card_of_isPrimitive hχψ he
  rw [ZMod.card] at gχ gψ gχψ
  have hprod :
      (gaussSum (χ * ψ) e * gaussSum (χ * ψ)⁻¹ e⁻¹) * (jacobiSum χ ψ * jacobiSum χ⁻¹ ψ⁻¹) =
        (gaussSum χ e * gaussSum χ⁻¹ e⁻¹) * (gaussSum ψ e * gaussSum ψ⁻¹ e⁻¹) := by
    linear_combination gaussSum (χ * ψ)⁻¹ e⁻¹ * jacobiSum χ⁻¹ ψ⁻¹ * h1 +
      gaussSum χ e * gaussSum ψ e * h2
  rw [gχψ, gχ, gψ] at hprod
  exact mul_left_cancel₀ he.natCast_ne_zero hprod

/-- If $\chi$, $\psi$, and $\chi \psi$ are primitive complex Dirichlet characters modulo $N \ge 1$,
then $J(\chi, \psi)\,J(\chi^{-1}, \psi^{-1}) = N$. -/
theorem jacobiSum_mul_jacobiSum_inv_of_isPrimitive {N : ℕ} [NeZero N]
    {χ ψ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (hχψ : (χ * ψ).IsPrimitive) :
    jacobiSum χ ψ * jacobiSum χ⁻¹ ψ⁻¹ = N :=
  jacobiSum_mul_jacobiSum_inv_of_isPrimitive_addChar hχ hψ hχψ (ZMod.isPrimitive_stdAddChar N)

/-- Complex conjugation (`star`) on complex Dirichlet Jacobi sums inverts both characters. -/
theorem star_jacobiSum {N : ℕ} [NeZero N] (χ ψ : DirichletCharacter ℂ N) :
    star (jacobiSum χ ψ) = jacobiSum χ⁻¹ ψ⁻¹ := by
  rw [← starRingEnd_apply]
  exact TauCeti.map_jacobiSum (e := RingEquiv.refl (ZMod N))
    (fun a ↦ by rw [starRingEnd_apply, MulChar.star_apply']; rfl)
    (fun a ↦ by rw [starRingEnd_apply, MulChar.star_apply']; rfl)

/-- Complex conjugation (`starRingEnd ℂ`) on complex Dirichlet Jacobi sums inverts both
characters. -/
theorem conj_jacobiSum {N : ℕ} [NeZero N] (χ ψ : DirichletCharacter ℂ N) :
    starRingEnd ℂ (jacobiSum χ ψ) = jacobiSum χ⁻¹ ψ⁻¹ := by
  rw [starRingEnd_apply, star_jacobiSum]

/-- If $\chi$, $\psi$, and $\chi \psi$ are primitive complex Dirichlet characters modulo $N \ge 1$,
then $\lVert J(\chi, \psi) \rVert^2 = N$. -/
theorem norm_jacobiSum_sq_of_isPrimitive {N : ℕ} [NeZero N] {χ ψ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hχψ : (χ * ψ).IsPrimitive) :
    ‖jacobiSum χ ψ‖ ^ 2 = N := by
  have hprod := jacobiSum_mul_jacobiSum_inv_of_isPrimitive hχ hψ hχψ
  rw [← conj_jacobiSum, Complex.mul_conj'] at hprod
  exact_mod_cast hprod

/-- If $\chi$, $\psi$, and $\chi \psi$ are primitive complex Dirichlet characters modulo $N \ge 1$,
then $\lVert J(\chi, \psi) \rVert = \sqrt{N}$. -/
theorem norm_jacobiSum_of_isPrimitive {N : ℕ} [NeZero N] {χ ψ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hχψ : (χ * ψ).IsPrimitive) :
    ‖jacobiSum χ ψ‖ = Real.sqrt N := by
  rw [← Real.sqrt_sq (norm_nonneg (jacobiSum χ ψ)),
    norm_jacobiSum_sq_of_isPrimitive hχ hψ hχψ]

end MoebiusAndNorm

/-! ### Explicit composite-modulus evaluations and non-vacuity witnesses -/

section CompositeWitnesses

/-- At the even composite modulus $N = 12$, the principal Jacobi sum $J(1, 1)$ vanishes. -/
theorem jacobiSum_one_one_int_twelve : jacobiSum (1 : DirichletCharacter ℤ 12) 1 = 0 :=
  (jacobiSum_one_one_int_eq_zero_iff 12).mpr (by decide)

/-- At the odd composite modulus $N = 15 = 3 \cdot 5$, the principal Jacobi sum $J(1, 1)$ evaluates
to $(3 - 2)(5 - 2) = 3$. -/
theorem jacobiSum_one_one_int_fifteen : jacobiSum (1 : DirichletCharacter ℤ 15) 1 = 3 := by
  have hcop : (3 : ℕ).Coprime 5 := by decide
  change jacobiSum (1 : DirichletCharacter ℤ (3 * 5)) 1 = 3
  rw [← chineseRemainderProd_one_one (R := ℤ) hcop, jacobiSum_chineseRemainderProd]
  have h3 : jacobiSum (1 : DirichletCharacter ℤ 3) 1 = 1 := by
    simpa using jacobiSum_one_one_prime_pow ℤ (p := 3) (k := 1) Nat.prime_three le_rfl
  have h5 : jacobiSum (1 : DirichletCharacter ℤ 5) 1 = 3 := by
    simpa using jacobiSum_one_one_prime_pow ℤ (p := 5) (k := 1) Nat.prime_five le_rfl
  rw [h3, h5]
  norm_num

private def logThreeNine : (ZMod 9)ˣ →* Multiplicative (ZMod 3) where
  toFun u := Multiplicative.ofAdd
    (if (u : ZMod 9) = 1 ∨ (u : ZMod 9) = 8 then 0
      else if (u : ZMod 9) = 2 ∨ (u : ZMod 9) = 7 then 1
      else 2)
  map_one' := by decide
  map_mul' := by decide

private noncomputable def cubicRootUnit : ℂˣ :=
  (Complex.isPrimitiveRoot_exp 3 (by decide)).isUnit (by decide) |>.unit

private lemma cubicRootUnit_pow_three : cubicRootUnit ^ 3 = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, cubicRootUnit, IsUnit.unit_spec]
  exact (Complex.isPrimitiveRoot_exp 3 (by decide)).pow_eq_one

private lemma cubicRootUnit_val_ne_one : (cubicRootUnit : ℂ) ≠ 1 := by
  rw [cubicRootUnit, IsUnit.unit_spec]
  exact (Complex.isPrimitiveRoot_exp 3 (by decide)).ne_one (by decide)

private lemma cubicRootUnit_sq_val_ne_one : ((cubicRootUnit ^ 2 : ℂˣ) : ℂ) ≠ 1 := by
  rw [Units.val_pow_eq_pow_val, cubicRootUnit, IsUnit.unit_spec]
  intro h
  have hdvd := (Complex.isPrimitiveRoot_exp 3 (by decide)).dvd_of_pow_eq_one 2 h
  omega

private noncomputable def powCubicUnit : Multiplicative (ZMod 3) →* ℂˣ where
  toFun x := cubicRootUnit ^ (Multiplicative.toAdd x).val
  map_one' := rfl
  map_mul' x y := by
    rw [toAdd_mul, ZMod.val_add]
    conv_rhs =>
      rw [← pow_add, ← Nat.div_add_mod ((Multiplicative.toAdd x).val +
        (Multiplicative.toAdd y).val) 3, pow_add, pow_mul, cubicRootUnit_pow_three, one_pow,
        one_mul]

private noncomputable def cubicCharNine : DirichletCharacter ℂ 9 :=
  MulChar.ofUnitHom (powCubicUnit.comp logThreeNine)

private lemma cubicCharNine_four : cubicCharNine (4 : ZMod 9) = ((cubicRootUnit ^ 2 : ℂˣ) : ℂ) := by
  let u₄ : (ZMod 9)ˣ := ZMod.unitOfCoprime 4 (by decide)
  have hu₄ : (u₄ : ZMod 9) = 4 := rfl
  rw [← hu₄, cubicCharNine, MulChar.ofUnitHom_coe, MonoidHom.comp_apply]
  have hlog : logThreeNine u₄ = Multiplicative.ofAdd (2 : ZMod 3) := by decide
  rw [hlog]
  change (cubicRootUnit ^ (2 : ZMod 3).val : ℂ) = _
  rw [show (2 : ZMod 3).val = 2 by decide, Units.val_pow_eq_pow_val]

private lemma isPrimitive_cubicCharNine : cubicCharNine.IsPrimitive := by
  rw [isPrimitive_def]
  have hc := conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 3) (k := 2)
    Nat.prime_three cubicCharNine (a := 1) (b := 4) isCoprime_one_left ⟨-2, 1, by decide⟩
    (by decide) ?_
  · simpa using hc
  · rw [Int.cast_one, cubicCharNine.map_one]
    change (1 : ℂ) ≠ cubicCharNine (4 : ZMod 9)
    rw [cubicCharNine_four]
    exact cubicRootUnit_sq_val_ne_one.symm

private lemma isPrimitive_cubicCharNine_sq : (cubicCharNine * cubicCharNine).IsPrimitive := by
  rw [isPrimitive_def]
  have hc := conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 3) (k := 2)
    Nat.prime_three (cubicCharNine * cubicCharNine) (a := 1) (b := 4) isCoprime_one_left
    ⟨-2, 1, by decide⟩ (by decide) ?_
  · simpa using hc
  · rw [Int.cast_one, (cubicCharNine * cubicCharNine).map_one]
    change (1 : ℂ) ≠ (cubicCharNine * cubicCharNine) (4 : ZMod 9)
    rw [MulChar.mul_apply, cubicCharNine_four, ← Units.val_mul, ← pow_add]
    have hpow4 : cubicRootUnit ^ (2 + 2) = cubicRootUnit := by
      rw [show 2 + 2 = 3 + 1 from rfl, pow_add, cubicRootUnit_pow_three, one_mul, pow_one]
    rw [hpow4]
    exact cubicRootUnit_val_ne_one.symm

/-- Non-vacuity witness at the non-squarefree composite modulus $N = 9 = 3^2$: there exist complex
Dirichlet characters $\chi, \psi$ modulo $9$ such that $\chi$, $\psi$, and $\chi \psi$ are all
primitive modulo $9$, $J(1, \chi) = \mu(9) = 0$, and $\lVert J(\chi, \psi) \rVert = \sqrt{9} =
3$. -/
theorem exists_isPrimitive_mul_and_norm_jacobiSum_nine :
    ¬ Nat.Prime 9 ∧ ¬ Squarefree (9 : ℕ) ∧
      ∃ χ ψ : DirichletCharacter ℂ 9,
        χ.IsPrimitive ∧ ψ.IsPrimitive ∧ (χ * ψ).IsPrimitive ∧
          jacobiSum 1 χ = 0 ∧ ‖jacobiSum χ ψ‖ = Real.sqrt 9 := by
  have hnsq : ¬ Squarefree (9 : ℕ) := fun h ↦ absurd (h 3 ⟨1, rfl⟩) (by decide)
  refine ⟨by decide, hnsq, cubicCharNine, cubicCharNine, isPrimitive_cubicCharNine,
    isPrimitive_cubicCharNine, isPrimitive_cubicCharNine_sq, ?_,
    norm_jacobiSum_of_isPrimitive isPrimitive_cubicCharNine isPrimitive_cubicCharNine
      isPrimitive_cubicCharNine_sq⟩
  rw [jacobiSum_one_right_of_isPrimitive isPrimitive_cubicCharNine,
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero]

private def logFourFive : (ZMod 5)ˣ →* Multiplicative (ZMod 4) where
  toFun u := Multiplicative.ofAdd
    (if (u : ZMod 5) = 1 then 0 else if (u : ZMod 5) = 2 then 1
      else if (u : ZMod 5) = 4 then 2 else 3)
  map_one' := by decide
  map_mul' := by decide

private def unitI : ℂˣ := ⟨Complex.I, -Complex.I, by simp, by simp⟩

private def powFourUnitI : Multiplicative (ZMod 4) →* ℂˣ where
  toFun x := unitI ^ (Multiplicative.toAdd x).val
  map_one' := rfl
  map_mul' x y := by
    have h4 : unitI ^ 4 = 1 := Units.ext (by simp [unitI, pow_succ])
    rw [toAdd_mul, ZMod.val_add]
    conv_rhs =>
      rw [← pow_add, ← Nat.div_add_mod ((Multiplicative.toAdd x).val +
        (Multiplicative.toAdd y).val) 4, pow_add, pow_mul, h4, one_pow, one_mul]

private noncomputable def quarticCharModFive : DirichletCharacter ℂ 5 :=
  MulChar.ofUnitHom (powFourUnitI.comp logFourFive)

private lemma quarticCharModFive_two : quarticCharModFive (2 : ZMod 5) = Complex.I := by
  let u₂ : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hu₂ : (u₂ : ZMod 5) = 2 := rfl
  rw [← hu₂, quarticCharModFive, MulChar.ofUnitHom_coe, MonoidHom.comp_apply]
  have hlog : logFourFive u₂ = Multiplicative.ofAdd (1 : ZMod 4) := by decide
  rw [hlog]
  change (unitI ^ (1 : ZMod 4).val : ℂ) = Complex.I
  rw [show (1 : ZMod 4).val = 1 by decide, pow_one]; rfl

private lemma isPrimitive_quarticCharModFive : quarticCharModFive.IsPrimitive := by
  rw [isPrimitive_def]
  have hc := conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 5) (k := 1)
    Nat.prime_five quarticCharModFive (a := 1) (b := 2) isCoprime_one_left ⟨-2, 1, by decide⟩
    (by decide) ?_
  · simpa only [pow_one] using hc
  · rw [Int.cast_one, quarticCharModFive.map_one]
    change (1 : ℂ) ≠ quarticCharModFive (2 : ZMod 5)
    rw [quarticCharModFive_two]
    exact fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrArg Complex.re h)

private lemma isPrimitive_quarticCharModFive_sq :
    (quarticCharModFive * quarticCharModFive).IsPrimitive := by
  rw [isPrimitive_def]
  have hc := conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 5) (k := 1)
    Nat.prime_five (quarticCharModFive * quarticCharModFive) (a := 1) (b := 2)
    isCoprime_one_left ⟨-2, 1, by decide⟩ (by decide) ?_
  · simpa only [pow_one] using hc
  · rw [Int.cast_one, (quarticCharModFive * quarticCharModFive).map_one]
    change (1 : ℂ) ≠ (quarticCharModFive * quarticCharModFive) (2 : ZMod 5)
    rw [MulChar.mul_apply, quarticCharModFive_two, Complex.I_mul_I]
    norm_num

private def logThreeSeven : (ZMod 7)ˣ →* Multiplicative (ZMod 3) where
  toFun u := Multiplicative.ofAdd
    (if (u : ZMod 7) = 1 ∨ (u : ZMod 7) = 6 then 0
      else if (u : ZMod 7) = 3 ∨ (u : ZMod 7) = 4 then 1
      else 2)
  map_one' := by decide
  map_mul' := by decide

private noncomputable def cubicCharSeven : DirichletCharacter ℂ 7 :=
  MulChar.ofUnitHom (powCubicUnit.comp logThreeSeven)

private lemma cubicCharSeven_three : cubicCharSeven (3 : ZMod 7) = (cubicRootUnit : ℂ) := by
  let u₃ : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by decide)
  have hu₃ : (u₃ : ZMod 7) = 3 := rfl
  rw [← hu₃, cubicCharSeven, MulChar.ofUnitHom_coe, MonoidHom.comp_apply]
  have hlog : logThreeSeven u₃ = Multiplicative.ofAdd (1 : ZMod 3) := by decide
  rw [hlog]
  change (cubicRootUnit ^ (1 : ZMod 3).val : ℂ) = _
  rw [show (1 : ZMod 3).val = 1 by decide, pow_one]

private lemma isPrimitive_cubicCharSeven : cubicCharSeven.IsPrimitive := by
  rw [isPrimitive_def]
  have hc := conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 7) (k := 1)
    Nat.prime_seven cubicCharSeven (a := 1) (b := 3) isCoprime_one_left ⟨-2, 1, by decide⟩
    (by decide) ?_
  · simpa only [pow_one] using hc
  · rw [Int.cast_one, cubicCharSeven.map_one]
    change (1 : ℂ) ≠ cubicCharSeven (3 : ZMod 7)
    rw [cubicCharSeven_three]
    exact cubicRootUnit_val_ne_one.symm

private lemma isPrimitive_cubicCharSeven_sq : (cubicCharSeven * cubicCharSeven).IsPrimitive := by
  rw [isPrimitive_def]
  have hc := conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 7) (k := 1)
    Nat.prime_seven (cubicCharSeven * cubicCharSeven) (a := 1) (b := 3) isCoprime_one_left
    ⟨-2, 1, by decide⟩ (by decide) ?_
  · simpa only [pow_one] using hc
  · rw [Int.cast_one, (cubicCharSeven * cubicCharSeven).map_one]
    change (1 : ℂ) ≠ (cubicCharSeven * cubicCharSeven) (3 : ZMod 7)
    rw [MulChar.mul_apply, cubicCharSeven_three, ← Units.val_mul, ← sq]
    exact cubicRootUnit_sq_val_ne_one.symm

/-- Non-vacuity witness at the squarefree composite modulus $N = 35 = 5 \cdot 7$: via
`chineseRemainderProd`, there exist complex Dirichlet characters $\chi, \psi$ modulo $35$ such that
$\chi$, $\psi$, and $\chi \psi$ are all primitive modulo $35$, $J(1, \chi) = \mu(35) = 1$, and
$\lVert J(\chi, \psi) \rVert = \sqrt{35}$. -/
theorem exists_isPrimitive_mul_and_norm_jacobiSum_thirtyFive :
    ¬ Nat.Prime 35 ∧ Squarefree (35 : ℕ) ∧
      ∃ χ ψ : DirichletCharacter ℂ 35,
        χ.IsPrimitive ∧ ψ.IsPrimitive ∧ (χ * ψ).IsPrimitive ∧
          jacobiSum 1 χ = 1 ∧ ‖jacobiSum χ ψ‖ = Real.sqrt 35 := by
  have hcop : (5 : ℕ).Coprime 7 := by decide
  have hsq : Squarefree (35 : ℕ) :=
    (Nat.squarefree_mul hcop).mpr ⟨Nat.prime_five.squarefree, Nat.prime_seven.squarefree⟩
  let χ : DirichletCharacter ℂ (5 * 7) :=
    chineseRemainderProd hcop quarticCharModFive cubicCharSeven
  have hχ : χ.IsPrimitive :=
    (isPrimitive_chineseRemainderProd_iff hcop quarticCharModFive cubicCharSeven).mpr
      ⟨isPrimitive_quarticCharModFive, isPrimitive_cubicCharSeven⟩
  have hχ_sq : (χ * χ).IsPrimitive := by
    rw [← chineseRemainderProd_mul]
    exact (isPrimitive_chineseRemainderProd_iff hcop _ _).mpr
      ⟨isPrimitive_quarticCharModFive_sq, isPrimitive_cubicCharSeven_sq⟩
  have hmu35 : μ 35 = 1 := by
    rw [show (35 : ℕ) = 5 * 7 from rfl,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime Nat.prime_five,
      ArithmeticFunction.moebius_apply_prime Nat.prime_seven]
    norm_num
  refine ⟨by decide, hsq, χ, χ, hχ, hχ, hχ_sq, ?_,
    norm_jacobiSum_of_isPrimitive hχ hχ hχ_sq⟩
  rw [jacobiSum_one_right_of_isPrimitive hχ, hmu35, Int.cast_one]

end CompositeWitnesses

end DirichletCharacter
