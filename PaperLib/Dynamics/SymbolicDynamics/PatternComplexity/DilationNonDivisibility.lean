module

public import PaperLib.Dynamics.SymbolicDynamics.PatternComplexity.Annihilator
public import PaperLib.Dynamics.SymbolicDynamics.PatternComplexity.LaurentAlgebra

import PaperLib.Dynamics.SymbolicDynamics.PatternComplexity.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Power Dilations, Frobenius Annihilator Lifting, and Newton-Edge Non-Divisibility

Foundational results, proved under standard Lean axioms, for the power-dilation endomorphism
$f(X, Y) \mapsto f(X^p, Y^p)$ on bivariate Laurent polynomial rings $R[X^{\pm 1}, Y^{\pm 1}]$:

1. **Frobenius dilation annihilator lifting**: for every uniformly bounded integer configuration
   $c : \mathbb{Z}^2 \to \mathbb{Z}$ annihilated by $f \in \mathbb{Z}[X^{\pm 1}, Y^{\pm 1}]$ and
   every prime $p > (\sum_{m \in \mathrm{supp}(f)} |f_m|) \sup_x |c_x|$, the dilated polynomial
   $f(X^p, Y^p)$ also annihilates $c$.
2. **Newton-edge dilation non-divisibility**: for every irreducible Laurent polynomial
   $q \in \mathbb{Q}[X^{\pm 1}, Y^{\pm 1}]$ that is not a line polynomial and every integer
   $p \ge 2$, $q(X, Y)$ does not divide $q(X^p, Y^p)$ in $\mathbb{Q}[X^{\pm 1}, Y^{\pm 1}]$.
   The proof unimodularly rotates a primitive outer edge of $\mathrm{supp}(q)$ onto the $Y$-axis
   and contrasts an elementary complex root-modulus bound near a root of $q(0, Y)$ against the
   tropical dominant-term balance along $(x^{p^k}, y^{p^k})$.

## Main declarations

- `PaperLib.SymbolicDynamics.dilateBivariateLaurent`: the dilation ring endomorphism
  $f(X, Y) \mapsto f(X^p, Y^p)$ of $R[X^{\pm 1}, Y^{\pm 1}]$.
- `PaperLib.SymbolicDynamics.dilateBivariateLaurent_bivMonomial`,
  `PaperLib.SymbolicDynamics.dilateBivariateLaurent_bivUnitMonomial`,
  `PaperLib.SymbolicDynamics.dilateBivariateLaurent_eq_sum`,
  `PaperLib.SymbolicDynamics.mapBivariateLaurent_dilateBivariateLaurent`,
  `PaperLib.SymbolicDynamics.dilateBivariateLaurent_injective`: generator, finite-sum
  expansion, functoriality, and injectivity API for `dilateBivariateLaurent`.
- `PaperLib.SymbolicDynamics.dilateBivariateLaurent_mem_configAnnihilator_of_prime_gt`:
  Frobenius dilation annihilator lifting for bounded integer configurations and sufficiently large
  primes $p$.
- `PaperLib.SymbolicDynamics.not_dvd_dilateBivariateLaurent_of_irreducible_not_line`:
  non-divisibility $q(X, Y) \nmid q(X^p, Y^p)$ for irreducible non-line
  $q \in \mathbb{Q}[X^{\pm 1}, Y^{\pm 1}]$ and $p \ge 2$.
-/

public section

open scoped BigOperators

namespace PaperLib.SymbolicDynamics

/-! ### 1. Dilation Endomorphism and Frobenius Annihilator Lifting -/

section DilationAndFrobenius

private def z2ScaleAddMonoidHom (p : ℕ) : (ℤ × ℤ) →+ (ℤ × ℤ) where
  toFun m := ((p : ℤ) * m.1, (p : ℤ) * m.2)
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp [mul_add]

/-- The $p$-th power dilation ring endomorphism $f(X, Y) \mapsto f(X^p, Y^p)$ on
$R[X^{\pm 1}, Y^{\pm 1}]$. -/
noncomputable def dilateBivariateLaurent {R : Type*} [CommSemiring R] (p : ℕ) :
    BivariateLaurent R →+* BivariateLaurent R :=
  AddMonoidAlgebra.mapDomainRingHom R (z2ScaleAddMonoidHom p)

/-- `dilateBivariateLaurent p` sends $a X^{m_1} Y^{m_2}$ to $a X^{p m_1} Y^{p m_2}$. -/
@[simp]
theorem dilateBivariateLaurent_bivMonomial {R : Type*} [CommSemiring R] (p : ℕ)
    (m : ℤ × ℤ) (a : R) :
    dilateBivariateLaurent p (bivMonomial R m a) =
      bivMonomial R ((p : ℤ) * m.1, (p : ℤ) * m.2) a := by
  simp [dilateBivariateLaurent, bivMonomial_def, z2ScaleAddMonoidHom]

/-- `dilateBivariateLaurent p` sends $X^{m_1} Y^{m_2}$ to $X^{p m_1} Y^{p m_2}$. -/
@[simp]
theorem dilateBivariateLaurent_bivUnitMonomial {R : Type*} [CommSemiring R] (p : ℕ)
    (m : ℤ × ℤ) :
    dilateBivariateLaurent p (bivUnitMonomial R m) =
      bivUnitMonomial R ((p : ℤ) * m.1, (p : ℤ) * m.2) := by
  simp [bivUnitMonomial_def]

/-- `dilateBivariateLaurent p` commutes with coefficient-ring homomorphisms. -/
@[simp]
theorem mapBivariateLaurent_dilateBivariateLaurent {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : ℕ) (f : BivariateLaurent R) :
    mapBivariateLaurent φ (dilateBivariateLaurent p f) =
      dilateBivariateLaurent p (mapBivariateLaurent φ f) := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro g h hg hh
    simp [map_add, hg, hh]
  · intro m a
    change mapBivariateLaurent φ (dilateBivariateLaurent p (bivMonomial R m a)) =
      dilateBivariateLaurent p (mapBivariateLaurent φ (bivMonomial R m a))
    simp

private theorem z2ScaleAddMonoidHom_injective {p : ℕ} (hp : p ≠ 0) :
    Function.Injective (z2ScaleAddMonoidHom p) := by
  intro x y hxy
  have hpz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp
  have h1 := congr_arg Prod.fst hxy
  have h2 := congr_arg Prod.snd hxy
  simp only [z2ScaleAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1 h2
  exact Prod.ext (mul_left_cancel₀ hpz h1) (mul_left_cancel₀ hpz h2)

/-- For $p \ne 0$, the dilation map $f(X, Y) \mapsto f(X^p, Y^p)$ is injective. -/
theorem dilateBivariateLaurent_injective {R : Type*} [CommSemiring R] {p : ℕ} (hp : p ≠ 0) :
    Function.Injective (dilateBivariateLaurent (R := R) p) :=
  AddMonoidAlgebra.mapDomain_injective (z2ScaleAddMonoidHom_injective hp)

private theorem bivLaurent_eq_sum_support {R : Type*} [CommSemiring R] (f : BivariateLaurent R) :
    f = ∑ m ∈ f.coeff.support, bivMonomial R m (f.coeff m) := by
  apply AddMonoidAlgebra.ext
  rw [AddMonoidAlgebra.coeff_sum]
  simpa [bivMonomial_def, Finsupp.sum] using (Finsupp.sum_single f.coeff).symm

/-- Expansion of `dilateBivariateLaurent p f` as a finite sum over `f.coeff.support`. -/
theorem dilateBivariateLaurent_eq_sum {R : Type*} [CommSemiring R] (p : ℕ)
    (f : BivariateLaurent R) :
    dilateBivariateLaurent p f =
      ∑ m ∈ f.coeff.support, bivMonomial R ((p : ℤ) * m.1, (p : ℤ) * m.2) (f.coeff m) := by
  conv_lhs => rw [bivLaurent_eq_sum_support f, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact dilateBivariateLaurent_bivMonomial p m (f.coeff m)

private theorem groupAlgAction_dilateBivariateLaurent_apply {R : Type*} [CommSemiring R]
    (p : ℕ) (f : BivariateLaurent R) (c : ℤ × ℤ → R) (n : ℤ × ℤ) :
    groupAlgAction (dilateBivariateLaurent p f) c n =
      ∑ m ∈ f.coeff.support, f.coeff m * c (n - ((p : ℤ) * m.1, (p : ℤ) * m.2)) := by
  conv_lhs => rw [bivLaurent_eq_sum_support f, map_sum]
  rw [groupAlgAction_finset_sum]
  simp only [Finset.sum_apply, dilateBivariateLaurent_bivMonomial, groupAlgAction_bivMonomial_apply]

private theorem natCast_bivariateLaurent {R : Type*} [CommSemiring R] (n : ℕ) :
    (n : BivariateLaurent R) = bivMonomial R (0, 0) (n : R) := by
  induction n with
  | zero => simp [bivMonomial_def]
  | succ k ih =>
    rw [Nat.cast_succ, ih, Nat.cast_succ]
    change bivMonomial R (0, 0) (k : R) + bivMonomial R (0, 0) 1 = _
    rw [← bivMonomial_add]

private theorem charP_bivariateLaurent_zmod (p : ℕ) : CharP (BivariateLaurent (ZMod p)) p := by
  refine ⟨fun n ↦ ?_⟩
  constructor
  · intro h0
    have hc := congr_arg (fun g : BivariateLaurent (ZMod p) ↦ g.coeff (0, 0)) h0
    rw [natCast_bivariateLaurent, coeff_bivMonomial, ite_eq_left rfl,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact (ZMod.natCast_eq_zero_iff n p).mp hc
  · intro hdvd
    rw [natCast_bivariateLaurent, (ZMod.natCast_eq_zero_iff n p).mpr hdvd, bivMonomial_zero]

private theorem mapBivariateLaurent_dilateBivariateLaurent_eq_pow {p : ℕ} [Fact p.Prime]
    (f : BivariateLaurent ℤ) :
    mapBivariateLaurent (Int.castRingHom (ZMod p)) (dilateBivariateLaurent p f) =
      (mapBivariateLaurent (Int.castRingHom (ZMod p)) f) ^ p := by
  let _ : CharP (BivariateLaurent (ZMod p)) p := charP_bivariateLaurent_zmod p
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  · intro g h hg hh
    rw [map_add, map_add, map_add, add_pow_char, hg, hh]
  · intro m a
    change mapBivariateLaurent (Int.castRingHom (ZMod p))
        (dilateBivariateLaurent p (bivMonomial ℤ m a)) =
      (mapBivariateLaurent (Int.castRingHom (ZMod p)) (bivMonomial ℤ m a)) ^ p
    rw [dilateBivariateLaurent_bivMonomial, mapBivariateLaurent_bivMonomial,
      mapBivariateLaurent_bivMonomial]
    have hpow :
        (bivMonomial (ZMod p) m ((Int.castRingHom (ZMod p)) a)) ^ p =
          bivMonomial (ZMod p) (p • m) (((Int.castRingHom (ZMod p)) a) ^ p) := by
      simp [bivMonomial_def]
    rw [hpow, ZMod.pow_card]
    congr 1

private theorem int_dvd_groupAlgAction_dilateBivariateLaurent {p : ℕ} (hp : p.Prime)
    {f : BivariateLaurent ℤ} {c : ℤ × ℤ → ℤ} (hf : f ∈ configAnnihilator ℤ c) (n : ℤ × ℤ) :
    (p : ℤ) ∣ groupAlgAction (dilateBivariateLaurent p f) c n := by
  have : Fact p.Prime := ⟨hp⟩
  let g : BivariateLaurent ℤ := dilateBivariateLaurent p f - f ^ p
  have hg_mod : mapBivariateLaurent (Int.castRingHom (ZMod p)) g = 0 := by
    simp only [g, map_sub, map_pow, mapBivariateLaurent_dilateBivariateLaurent_eq_pow, sub_self]
  have hcoeff_dvd : ∀ m : ℤ × ℤ, (p : ℤ) ∣ g.coeff m := by
    intro m
    have hm := congr_arg (fun q : BivariateLaurent (ZMod p) ↦ q.coeff m) hg_mod
    rw [coeff_mapBivariateLaurent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hm
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (g.coeff m) p).mp hm
  let q : BivariateLaurent ℤ :=
    ∑ m ∈ g.coeff.support, bivMonomial ℤ m (g.coeff m / (p : ℤ))
  have hgq : g = bivMonomial ℤ (0, 0) (p : ℤ) * q := by
    dsimp only [q]
    rw [Finset.mul_sum]
    conv_lhs => rw [bivLaurent_eq_sum_support g]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [bivMonomial_mul, ← Prod.zero_eq_mk, zero_add, Int.mul_ediv_cancel' (hcoeff_dvd m)]
  have hfp_ann : f ^ p ∈ configAnnihilator ℤ c := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    rw [← Nat.sub_add_cancel hp1, pow_succ]
    exact Ideal.mul_mem_left _ _ hf
  have hact_eq : groupAlgAction (dilateBivariateLaurent p f) c n =
      (p : ℤ) * groupAlgAction q c n := by
    have hdil : dilateBivariateLaurent p f = f ^ p + bivMonomial ℤ (0, 0) (p : ℤ) * q := by
      rw [← hgq]
      simp [g]
    rw [hdil, groupAlgAction_add_left, Pi.add_apply, mem_configAnnihilator_iff.mp hfp_ann,
      Pi.zero_apply, zero_add, groupAlgAction_mul, groupAlgAction_bivMonomial_apply,
      ← Prod.zero_eq_mk, sub_zero]
  exact ⟨groupAlgAction q c n, hact_eq⟩

private theorem natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (F : ι → ℤ) :
    (∑ i ∈ s, F i).natAbs ≤ ∑ i ∈ s, (F i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- **Frobenius dilation annihilator lifting**: if $c : \mathbb{Z}^2 \to \mathbb{Z}$ is uniformly
bounded by $B$ and annihilated by $f \in \mathbb{Z}[X^{\pm 1}, Y^{\pm 1}]$, then for every prime
$p > (\sum_{m \in \mathrm{supp}(f)} |f_m|) B$, the dilated polynomial $f(X^p, Y^p)$ also
annihilates $c$. -/
theorem dilateBivariateLaurent_mem_configAnnihilator_of_prime_gt {c : ℤ × ℤ → ℤ} {B : ℕ}
    (hB : ∀ x : ℤ × ℤ, (c x).natAbs ≤ B) {f : BivariateLaurent ℤ}
    (hf : f ∈ configAnnihilator ℤ c) {p : ℕ} (hp : p.Prime)
    (hlt : (∑ m ∈ f.coeff.support, (f.coeff m).natAbs) * B < p) :
    dilateBivariateLaurent p f ∈ configAnnihilator ℤ c := by
  rw [mem_configAnnihilator_iff]
  ext n
  rw [Pi.zero_apply]
  have hdvd : (p : ℤ) ∣ groupAlgAction (dilateBivariateLaurent p f) c n :=
    int_dvd_groupAlgAction_dilateBivariateLaurent hp hf n
  have hnat_le : (groupAlgAction (dilateBivariateLaurent p f) c n).natAbs ≤
      (∑ m ∈ f.coeff.support, (f.coeff m).natAbs) * B := by
    rw [groupAlgAction_dilateBivariateLaurent_apply]
    calc (∑ m ∈ f.coeff.support, f.coeff m * c (n - ((p : ℤ) * m.1, (p : ℤ) * m.2))).natAbs
        ≤ ∑ m ∈ f.coeff.support,
            (f.coeff m * c (n - ((p : ℤ) * m.1, (p : ℤ) * m.2))).natAbs :=
          natAbs_finset_sum_le _ _
      _ = ∑ m ∈ f.coeff.support,
            (f.coeff m).natAbs * (c (n - ((p : ℤ) * m.1, (p : ℤ) * m.2))).natAbs := by
          refine Finset.sum_congr rfl fun m _ ↦ Int.natAbs_mul _ _
      _ ≤ ∑ m ∈ f.coeff.support, (f.coeff m).natAbs * B :=
          Finset.sum_le_sum fun m _ ↦ Nat.mul_le_mul_left _ (hB _)
      _ = (∑ m ∈ f.coeff.support, (f.coeff m).natAbs) * B := (Finset.sum_mul _ _ _).symm
  have hnat_lt : (groupAlgAction (dilateBivariateLaurent p f) c n).natAbs < p :=
    lt_of_le_of_lt hnat_le hlt
  rcases hdvd with ⟨k, hk⟩
  have hk_nat : (groupAlgAction (dilateBivariateLaurent p f) c n).natAbs = p * k.natAbs := by
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
  have hk0 : k.natAbs = 0 := by
    by_contra hk_ne
    have hge : p ≤ p * k.natAbs := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hk_ne)
    omega
  have hkz : k = 0 := Int.natAbs_eq_zero.mp hk0
  rw [hk, hkz, mul_zero]

end DilationAndFrobenius

/-! ### 2. Complex Root Bound, Tropical Balance, and Dilation Non-Divisibility -/

section ComplexRootAndNonDivisibility

private theorem norm_coeff_prod_one_sub_C_mul_X_le (S : Multiset ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ w ∈ S, ‖w‖ ≤ B) :
    ∀ k : ℕ, ‖((S.map fun w ↦ (1 : Polynomial ℂ) - Polynomial.C w * Polynomial.X).prod).coeff k‖ ≤
      (S.card.choose k : ℝ) * B ^ k := by
  induction S using Multiset.induction_on with
  | empty =>
    intro k
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_one]
  | cons w T ih =>
    intro k
    have hw : ‖w‖ ≤ B := hS w (Multiset.mem_cons_self w T)
    have hT : ∀ z ∈ T, ‖z‖ ≤ B := fun z hz ↦ hS z (Multiset.mem_cons_of_mem hz)
    set Q : Polynomial ℂ :=
      (T.map fun z ↦ (1 : Polynomial ℂ) - Polynomial.C z * Polynomial.X).prod
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hmul : ((1 : Polynomial ℂ) - Polynomial.C w * Polynomial.X) * Q =
        Q - Polynomial.C w * (Polynomial.X * Q) := by
      ring
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases k with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero, mul_zero, sub_zero, Nat.choose_zero_right,
        Nat.cast_one, pow_zero, mul_one]
      simpa using ih hT 0
    | succ k =>
      rw [Polynomial.coeff_X_mul]
      have h1 : ‖Q.coeff (k + 1)‖ ≤ (T.card.choose (k + 1) : ℝ) * B ^ (k + 1) := ih hT (k + 1)
      have h2 : ‖Q.coeff k‖ ≤ (T.card.choose k : ℝ) * B ^ k := ih hT k
      calc ‖Q.coeff (k + 1) - w * Q.coeff k‖
          ≤ ‖Q.coeff (k + 1)‖ + ‖w * Q.coeff k‖ := norm_sub_le _ _
        _ = ‖Q.coeff (k + 1)‖ + ‖w‖ * ‖Q.coeff k‖ := by rw [norm_mul]
        _ ≤ (T.card.choose (k + 1) : ℝ) * B ^ (k + 1) +
              B * ((T.card.choose k : ℝ) * B ^ k) := by
            gcongr
        _ = ((T.card.choose k + T.card.choose (k + 1) : ℕ) : ℝ) * B ^ (k + 1) := by
            push_cast
            ring
        _ = ((T.card + 1).choose (k + 1) : ℝ) * B ^ (k + 1) := by
            rw [Nat.choose_succ_succ]

private theorem prod_X_sub_C_eq_C_mul_prod_one_sub (S : Multiset ℂ) (h0 : ∀ r ∈ S, r ≠ 0) :
    (S.map fun r ↦ Polynomial.X - Polynomial.C r).prod =
      Polynomial.C ((S.map fun r ↦ -r).prod) *
        ((S.map fun r ↦ r⁻¹).map fun w ↦
          (1 : Polynomial ℂ) - Polynomial.C w * Polynomial.X).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons r T ih =>
    have hr : r ≠ 0 := h0 r (Multiset.mem_cons_self r T)
    have hT : ∀ z ∈ T, z ≠ 0 := fun z hz ↦ h0 z (Multiset.mem_cons_of_mem hz)
    simp only [Multiset.map_cons, Multiset.prod_cons, ih hT, map_mul]
    have hlin : Polynomial.X - Polynomial.C r =
        Polynomial.C (-r) * ((1 : Polynomial ℂ) - Polynomial.C r⁻¹ * Polynomial.X) := by
      have hmul : (-r) * r⁻¹ = -1 := by rw [neg_mul, mul_inv_cancel₀ hr]
      have hCmul : Polynomial.C (-r) * Polynomial.C r⁻¹ = -1 := by
        rw [← map_mul, hmul, map_neg, map_one]
      calc Polynomial.X - Polynomial.C r
          = Polynomial.C (-r) - (Polynomial.C (-r) * Polynomial.C r⁻¹) * Polynomial.X := by
            rw [hCmul, map_neg]
            ring
        _ = Polynomial.C (-r) * ((1 : Polynomial ℂ) - Polynomial.C r⁻¹ * Polynomial.X) := by
            ring
    rw [hlin]
    ring

private theorem exists_root_norm_lt_of_coeff_bound {P : Polynomial ℂ} {m j : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hdeg : P.natDegree ≤ m) (h0 : P.coeff 0 ≠ 0)
    (hbound : (m.choose j : ℝ) * ‖P.coeff 0‖ < ‖P.coeff j‖ * ε ^ j) :
    ∃ r : ℂ, P.IsRoot r ∧ r ≠ 0 ∧ ‖r‖ < ε := by
  have hP0 : P ≠ 0 := by
    intro h
    exact h0 (by simp [h])
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hroots_ne0 : ∀ r ∈ P.roots, r ≠ 0 := by
    intro r hr hrz
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, hrz, ← Polynomial.coeff_zero_eq_eval_zero]
      at hr
    exact h0 hr
  have hP_fac : P = Polynomial.C P.leadingCoeff *
      (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
  have hP_rewrite :
      P = Polynomial.C (P.coeff 0) *
        ((P.roots.map fun r ↦ r⁻¹).map fun w ↦
          (1 : Polynomial ℂ) - Polynomial.C w * Polynomial.X).prod := by
    have hfac2 := prod_X_sub_C_eq_C_mul_prod_one_sub P.roots hroots_ne0
    have hconst : P.coeff 0 = P.leadingCoeff * (P.roots.map fun r ↦ -r).prod := by
      have hev := congr_arg (Polynomial.eval 0) hP_fac
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_multiset_prod, Multiset.map_map] at hev
      simpa [Function.comp_def] using hev
    calc P = Polynomial.C P.leadingCoeff *
            (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := hP_fac
      _ = Polynomial.C P.leadingCoeff *
            (Polynomial.C ((P.roots.map fun r ↦ -r).prod) *
              ((P.roots.map fun r ↦ r⁻¹).map fun w ↦
                (1 : Polynomial ℂ) - Polynomial.C w * Polynomial.X).prod) := by rw [hfac2]
      _ = Polynomial.C (P.leadingCoeff * (P.roots.map fun r ↦ -r).prod) *
            ((P.roots.map fun r ↦ r⁻¹).map fun w ↦
              (1 : Polynomial ℂ) - Polynomial.C w * Polynomial.X).prod := by
          rw [map_mul, mul_assoc]
      _ = Polynomial.C (P.coeff 0) *
            ((P.roots.map fun r ↦ r⁻¹).map fun w ↦
              (1 : Polynomial ℂ) - Polynomial.C w * Polynomial.X).prod := by rw [← hconst]
  by_contra hno
  push Not at hno
  have hinv_le : ∀ w ∈ P.roots.map (fun r ↦ r⁻¹), ‖w‖ ≤ ε⁻¹ := by
    intro w hw
    rcases Multiset.mem_map.mp hw with ⟨r, hr, rfl⟩
    have hr_root : P.IsRoot r := (Polynomial.mem_roots hP0).mp hr
    have hr_ne0 : r ≠ 0 := hroots_ne0 r hr
    have hge : ε ≤ ‖r‖ := hno r hr_root hr_ne0
    rw [norm_inv]
    exact inv_anti₀ hε hge
  have hcoeff_j := norm_coeff_prod_one_sub_C_mul_X_le (P.roots.map fun r ↦ r⁻¹)
    (inv_nonneg.mpr hε.le) hinv_le j
  rw [Multiset.card_map, hcard] at hcoeff_j
  have hchoose_le : (P.natDegree.choose j : ℝ) ≤ (m.choose j : ℝ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose j hdeg)
  have hnorm_j : ‖P.coeff j‖ ≤ (m.choose j : ℝ) * ‖P.coeff 0‖ * (ε⁻¹) ^ j := by
    have hj_eq : P.coeff j = P.coeff 0 *
        (((P.roots.map fun r ↦ r⁻¹).map fun w ↦
          (1 : Polynomial ℂ) - Polynomial.C w * Polynomial.X).prod).coeff j := by
      conv_lhs => rw [hP_rewrite]
      exact Polynomial.coeff_C_mul _
    rw [hj_eq, norm_mul]
    calc ‖P.coeff 0‖ *
          ‖(((P.roots.map fun r ↦ r⁻¹).map fun w ↦
            (1 : Polynomial ℂ) - Polynomial.C w * Polynomial.X).prod).coeff j‖
        ≤ ‖P.coeff 0‖ * ((P.natDegree.choose j : ℝ) * (ε⁻¹) ^ j) := by gcongr
      _ ≤ ‖P.coeff 0‖ * ((m.choose j : ℝ) * (ε⁻¹) ^ j) := by gcongr
      _ = (m.choose j : ℝ) * ‖P.coeff 0‖ * (ε⁻¹) ^ j := by ring
  have hmul_eps : ‖P.coeff j‖ * ε ^ j ≤ (m.choose j : ℝ) * ‖P.coeff 0‖ := by
    have hpow_pos : 0 < ε ^ j := pow_pos hε j
    have h1 := mul_le_mul_of_nonneg_right hnorm_j hpow_pos.le
    have hinv_cancel : (ε⁻¹) ^ j * ε ^ j = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]
    calc ‖P.coeff j‖ * ε ^ j
        ≤ (m.choose j : ℝ) * ‖P.coeff 0‖ * (ε⁻¹) ^ j * ε ^ j := h1
      _ = (m.choose j : ℝ) * ‖P.coeff 0‖ * ((ε⁻¹) ^ j * ε ^ j) := by ring
      _ = (m.choose j : ℝ) * ‖P.coeff 0‖ := by rw [hinv_cancel, mul_one]
  linarith

private noncomputable def z2ZpowHom (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    Multiplicative (ℤ × ℤ) →* ℂ where
  toFun m := x ^ (Multiplicative.toAdd m).1 * y ^ (Multiplicative.toAdd m).2
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add₀ hx, zpow_add₀ hy]
    ring

private noncomputable def evalBivLaurentComplex (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    BivariateLaurent ℚ →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Rat.castHom ℂ) (z2ZpowHom x y hx hy)
    (fun _ _ ↦ Commute.all _ _)

private theorem evalBivLaurentComplex_bivMonomial (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (m : ℤ × ℤ) (a : ℚ) :
    evalBivLaurentComplex x y hx hy (bivMonomial ℚ m a) = (a : ℂ) * (x ^ m.1 * y ^ m.2) := by
  simp [evalBivLaurentComplex, bivMonomial_def, z2ZpowHom]

private theorem evalBivLaurentComplex_apply (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (f : BivariateLaurent ℚ) :
    evalBivLaurentComplex x y hx hy f =
      ∑ m ∈ f.coeff.support, (f.coeff m : ℂ) * (x ^ m.1 * y ^ m.2) := by
  conv_lhs => rw [bivLaurent_eq_sum_support f, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact evalBivLaurentComplex_bivMonomial x y hx hy m (f.coeff m)

private theorem evalBivLaurentComplex_dilate (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (p : ℕ) (f : BivariateLaurent ℚ) :
    evalBivLaurentComplex x y hx hy (dilateBivariateLaurent p f) =
      evalBivLaurentComplex (x ^ p) (y ^ p) (pow_ne_zero p hx) (pow_ne_zero p hy) f := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro g h hg hh
    simp [map_add, hg, hh]
  · intro m a
    change evalBivLaurentComplex x y hx hy (dilateBivariateLaurent p (bivMonomial ℚ m a)) =
      evalBivLaurentComplex (x ^ p) (y ^ p) (pow_ne_zero p hx) (pow_ne_zero p hy)
        (bivMonomial ℚ m a)
    rw [dilateBivariateLaurent_bivMonomial, evalBivLaurentComplex_bivMonomial,
      evalBivLaurentComplex_bivMonomial]
    have hxpow : (x ^ p) ^ m.1 = x ^ ((p : ℤ) * m.1) := by
      rw [← zpow_natCast x p, ← zpow_mul]
    have hypow : (y ^ p) ^ m.2 = y ^ ((p : ℤ) * m.2) := by
      rw [← zpow_natCast y p, ← zpow_mul]
    rw [hxpow, hypow]

private theorem evalBivLaurentComplex_polyXY (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (F : Polynomial (Polynomial ℚ)) :
    evalBivLaurentComplex x y hx hy (polyXYToBivariateLaurent ℚ F) =
      (F.map (Polynomial.eval₂RingHom (Rat.castHom ℂ) y)).eval x := by
  induction F using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp [map_add, Polynomial.map_add, Polynomial.eval_add, hP, hQ]
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, map_add, map_add, Polynomial.map_add, Polynomial.eval_add, ha, hb]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, polyXYToBivariateLaurent_X, polyXYToBivariateLaurent_C_X,
        polyXYToBivariateLaurent_C_C, bivX_def, bivY_def, bivUnitMonomial_def,
        evalBivLaurentComplex_bivMonomial, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X]
      simp

private theorem exists_two_equal_log_dot_of_forall_pow_eval_zero
    {f : BivariateLaurent ℚ} (hf : f ≠ 0) {p : ℕ} (hp : 2 ≤ p)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hzero : ∀ k : ℕ,
      evalBivLaurentComplex (x ^ p ^ k) (y ^ p ^ k)
        (pow_ne_zero _ hx) (pow_ne_zero _ hy) f = 0) :
    ∃ m₁ ∈ f.coeff.support, ∃ m₂ ∈ f.coeff.support, m₁ ≠ m₂ ∧
      (m₁.1 : ℝ) * Real.log ‖x‖ + (m₁.2 : ℝ) * Real.log ‖y‖ =
        (m₂.1 : ℝ) * Real.log ‖x‖ + (m₂.2 : ℝ) * Real.log ‖y‖ := by
  classical
  set S := f.coeff.support
  have hS : S.Nonempty := Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hf)
  let L : ℤ × ℤ → ℝ := fun m ↦ (m.1 : ℝ) * Real.log ‖x‖ + (m.2 : ℝ) * Real.log ‖y‖
  obtain ⟨m₁, hm₁, hm₁_max⟩ := S.exists_max_image L hS
  by_contra hno
  push Not at hno
  have hstrict : ∀ m ∈ S.erase m₁, L m < L m₁ := by
    intro m hm
    rcases Finset.mem_erase.mp hm with ⟨hne, hmS⟩
    have hle : L m ≤ L m₁ := hm₁_max m hmS
    have hneq : L m ≠ L m₁ := fun heq ↦ hno m₁ hm₁ m hmS hne.symm heq.symm
    exact lt_of_le_of_ne hle hneq
  have hnorm_term : ∀ (k : ℕ) (m : ℤ × ℤ),
      ‖(f.coeff m : ℂ) * ((x ^ p ^ k) ^ m.1 * (y ^ p ^ k) ^ m.2)‖ =
        ‖(f.coeff m : ℂ)‖ * Real.exp ((p ^ k : ℝ) * L m) := by
    intro k m
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_pow, norm_pow]
    have h1 : (‖x‖ ^ p ^ k) ^ m.1 = Real.exp ((p ^ k : ℝ) * ((m.1 : ℝ) * Real.log ‖x‖)) := by
      have hpos : 0 < ‖x‖ ^ p ^ k := pow_pos hxpos _
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hpos, Real.log_pow]
      congr 1
      push_cast
      ring
    have h2 : (‖y‖ ^ p ^ k) ^ m.2 = Real.exp ((p ^ k : ℝ) * ((m.2 : ℝ) * Real.log ‖y‖)) := by
      have hpos : 0 < ‖y‖ ^ p ^ k := pow_pos hypos _
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hpos, Real.log_pow]
      congr 1
      push_cast
      ring
    rw [h1, h2, ← Real.exp_add]
    congr 2
    dsimp only [L]
    ring
  have hm₁_pos : 0 < ‖(f.coeff m₁ : ℂ)‖ := by
    have hne : f.coeff m₁ ≠ 0 := Finsupp.mem_support_iff.mp hm₁
    exact norm_pos_iff.mpr (Rat.cast_ne_zero.mpr hne)
  by_cases her : (S.erase m₁).Nonempty
  · obtain ⟨m₂, hm₂, hm₂_max⟩ := (S.erase m₁).exists_max_image L her
    set δ : ℝ := L m₁ - L m₂
    have hδ : 0 < δ := sub_pos.mpr (hstrict m₂ hm₂)
    set C : ℝ := ∑ m ∈ S.erase m₁, ‖(f.coeff m : ℂ)‖
    have hbound_k : ∀ k : ℕ, ‖(f.coeff m₁ : ℂ)‖ ≤ C * Real.exp (-((p ^ k : ℝ) * δ)) := by
      intro k
      have hsum0 : ∑ m ∈ S, (f.coeff m : ℂ) * ((x ^ p ^ k) ^ m.1 * (y ^ p ^ k) ^ m.2) = 0 := by
        simpa [evalBivLaurentComplex_apply, S] using hzero k
      have hiso : (f.coeff m₁ : ℂ) * ((x ^ p ^ k) ^ m₁.1 * (y ^ p ^ k) ^ m₁.2) =
          -(∑ m ∈ S.erase m₁, (f.coeff m : ℂ) * ((x ^ p ^ k) ^ m.1 * (y ^ p ^ k) ^ m.2)) := by
        have hsp := Finset.add_sum_erase S
          (fun m ↦ (f.coeff m : ℂ) * ((x ^ p ^ k) ^ m.1 * (y ^ p ^ k) ^ m.2)) hm₁
        rw [hsum0] at hsp
        exact eq_neg_of_add_eq_zero_left hsp
      have hle_sum : ‖(f.coeff m₁ : ℂ)‖ * Real.exp ((p ^ k : ℝ) * L m₁) ≤
          C * Real.exp ((p ^ k : ℝ) * L m₂) := by
        rw [← hnorm_term k m₁, hiso, norm_neg]
        calc ‖∑ m ∈ S.erase m₁, (f.coeff m : ℂ) * ((x ^ p ^ k) ^ m.1 * (y ^ p ^ k) ^ m.2)‖
            ≤ ∑ m ∈ S.erase m₁,
                ‖(f.coeff m : ℂ) * ((x ^ p ^ k) ^ m.1 * (y ^ p ^ k) ^ m.2)‖ :=
              norm_sum_le _ _
          _ = ∑ m ∈ S.erase m₁, ‖(f.coeff m : ℂ)‖ * Real.exp ((p ^ k : ℝ) * L m) := by
              refine Finset.sum_congr rfl fun m _ ↦ hnorm_term k m
          _ ≤ ∑ m ∈ S.erase m₁, ‖(f.coeff m : ℂ)‖ * Real.exp ((p ^ k : ℝ) * L m₂) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hpk_nonneg : (0 : ℝ) ≤ (p ^ k : ℝ) := by positivity
              have hexp_le : Real.exp ((p ^ k : ℝ) * L m) ≤ Real.exp ((p ^ k : ℝ) * L m₂) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm₂_max m hm) hpk_nonneg)
              exact mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
          _ = C * Real.exp ((p ^ k : ℝ) * L m₂) := (Finset.sum_mul _ _ _).symm
      have hdiv := mul_le_mul_of_nonneg_right hle_sum (Real.exp_pos (-((p ^ k : ℝ) * L m₁))).le
      calc ‖(f.coeff m₁ : ℂ)‖
          = ‖(f.coeff m₁ : ℂ)‖ * (Real.exp ((p ^ k : ℝ) * L m₁) *
              Real.exp (-((p ^ k : ℝ) * L m₁))) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ = (‖(f.coeff m₁ : ℂ)‖ * Real.exp ((p ^ k : ℝ) * L m₁)) *
              Real.exp (-((p ^ k : ℝ) * L m₁)) := by ring
        _ ≤ (C * Real.exp ((p ^ k : ℝ) * L m₂)) * Real.exp (-((p ^ k : ℝ) * L m₁)) := hdiv
        _ = C * Real.exp (-((p ^ k : ℝ) * δ)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            dsimp only [δ]
            ring
    obtain ⟨k, hk⟩ := exists_nat_gt (C / (‖(f.coeff m₁ : ℂ)‖ * δ))
    have hpk_ge : (k : ℝ) ≤ (p ^ k : ℝ) := by
      have hnat : k ≤ p ^ k := le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hp k)
      exact_mod_cast hnat
    have hexp_ge : (k : ℝ) * δ < Real.exp ((p ^ k : ℝ) * δ) := by
      have h1 : (p ^ k : ℝ) * δ + 1 ≤ Real.exp ((p ^ k : ℝ) * δ) := Real.add_one_le_exp _
      have h2 : (k : ℝ) * δ ≤ (p ^ k : ℝ) * δ := mul_le_mul_of_nonneg_right hpk_ge hδ.le
      linarith
    have hbound_nat := hbound_k k
    have hmul_pos := mul_le_mul_of_nonneg_right hbound_nat (Real.exp_pos ((p ^ k : ℝ) * δ)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul_pos
    have hC_lt : C < ‖(f.coeff m₁ : ℂ)‖ * ((k : ℝ) * δ) := by
      have hden : 0 < ‖(f.coeff m₁ : ℂ)‖ * δ := mul_pos hm₁_pos hδ
      have hlt := (div_lt_iff₀ hden).mp hk
      linarith
    have hmid : ‖(f.coeff m₁ : ℂ)‖ * ((k : ℝ) * δ) <
        ‖(f.coeff m₁ : ℂ)‖ * Real.exp ((p ^ k : ℝ) * δ) :=
      mul_lt_mul_of_pos_left hexp_ge hm₁_pos
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at her
    have hsum0 : ∑ m ∈ S, (f.coeff m : ℂ) * ((x ^ p ^ 0) ^ m.1 * (y ^ p ^ 0) ^ m.2) = 0 := by
      simpa [evalBivLaurentComplex_apply, S] using hzero 0
    have hsp := Finset.add_sum_erase S
      (fun m ↦ (f.coeff m : ℂ) * ((x ^ p ^ 0) ^ m.1 * (y ^ p ^ 0) ^ m.2)) hm₁
    rw [her, Finset.sum_empty, add_zero, hsum0] at hsp
    have hnorm0 := congr_arg norm hsp
    rw [hnorm_term 0 m₁, norm_zero] at hnorm0
    have hpos : 0 < ‖(f.coeff m₁ : ℂ)‖ * Real.exp ((p ^ 0 : ℝ) * L m₁) :=
      mul_pos hm₁_pos (Real.exp_pos _)
    linarith

private theorem exists_nonzero_complex_root_of_two_le_support {q : Polynomial ℚ}
    (hcard : 2 ≤ q.support.card) :
    ∃ y₀ : ℂ, y₀ ≠ 0 ∧ q.eval₂ (Rat.castHom ℂ) y₀ = 0 := by
  classical
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, Polynomial.support_zero, Finset.card_empty] at hcard
    omega
  set d := q.natTrailingDegree
  have hd_dvd : Polynomial.X ^ d ∣ q :=
    Polynomial.X_pow_dvd_iff.mpr fun n hn ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hn
  rcases hd_dvd with ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro h0
    exact hq0 (by rw [hr, h0, mul_zero])
  have hr_const : r.coeff 0 ≠ 0 := by
    intro hc0
    have hq_d : q.coeff d = 0 := by
      rw [hr, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, hc0]
    exact Polynomial.trailingCoeff_ne_zero.mpr hq0 hq_d
  have hr_deg : 0 < r.natDegree := by
    by_contra hdeg0
    have hrdeg : r.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hrdeg] at hr
    have hsupp_sub : q.support ⊆ {d} := by
      intro k hk
      rw [Finset.mem_singleton]
      rw [Polynomial.mem_support_iff, hr, mul_comm, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial_apply] at hk
      by_contra hkd
      exact hk (ite_eq_right fun h ↦ (hkd h.symm).elim)
    have hle : q.support.card ≤ 1 := (Finset.card_le_card hsupp_sub).trans (by simp)
    omega
  have hrC_deg : (r.map (Rat.castHom ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective Rat.cast_injective,
      Polynomial.degree_eq_natDegree hr0]
    exact_mod_cast hr_deg.ne'
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root (r.map (Rat.castHom ℂ)) hrC_deg
  have hy₀_ne : y₀ ≠ 0 := by
    rintro rfl
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hy₀
    exact hr_const (by simpa using hy₀)
  refine ⟨y₀, hy₀_ne, ?_⟩
  rw [hr, Polynomial.eval₂_mul, Polynomial.eval₂_eq_eval_map (f := Rat.castHom ℂ) (p := r),
    Polynomial.IsRoot.def.mp hy₀, mul_zero]

private theorem exists_pos_idx_eval_ne_zero_of_irreducible_not_line
    {F : Polynomial (Polynomial ℚ)} (hirr : Irreducible (polyXYToBivariateLaurent ℚ F))
    (hnotline : ¬ IsLinePolynomial (polyXYToBivariateLaurent ℚ F))
    {y₀ : ℂ} (hy₀_ne : y₀ ≠ 0) (h0 : (F.coeff 0).eval₂ (Rat.castHom ℂ) y₀ = 0)
    (hcard : 2 ≤ (F.coeff 0).support.card) :
    ∃ j : ℕ, 1 ≤ j ∧ (F.coeff j).eval₂ (Rat.castHom ℂ) y₀ ≠ 0 := by
  by_contra hall
  push Not at hall
  have hq0 : F.coeff 0 ≠ 0 := by
    intro h
    rw [h, Polynomial.support_zero, Finset.card_empty] at hcard
    omega
  have hint : IsIntegral ℚ y₀ := by
    refine ⟨Polynomial.C ((F.coeff 0).leadingCoeff)⁻¹ * (F.coeff 0), ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq0)]
    · rw [Polynomial.eval₂_mul]
      have hring : algebraMap ℚ ℂ = Rat.castHom ℂ := RingHom.ext fun _ ↦ rfl
      rw [hring, h0, mul_zero]
  let μ : Polynomial ℚ := minpoly ℚ y₀
  have hμ_ne : μ ≠ 0 := minpoly.ne_zero hint
  have hμ_dvd_all : ∀ j : ℕ, μ ∣ F.coeff j := by
    intro j
    apply minpoly.dvd ℚ y₀
    rw [Polynomial.aeval_def]
    have hring : algebraMap ℚ ℂ = Rat.castHom ℂ := RingHom.ext fun _ ↦ rfl
    rw [hring]
    by_cases hj : j = 0
    · subst hj
      exact h0
    · exact hall j (Nat.pos_of_ne_zero hj)
  have hCμ_dvd : Polynomial.C μ ∣ F := (Polynomial.C_dvd_iff_dvd_coeff μ F).mpr hμ_dvd_all
  have hμ_card : 2 ≤ μ.support.card := by
    by_contra hlt
    have hμ_pos : 0 < μ.support.card := Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hμ_ne)
    have hμ_one : μ.support.card = 1 := by omega
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hμ_one
    have hμ_eq : μ = Polynomial.monomial k (μ.coeff k) := by
      ext n
      rw [Polynomial.coeff_monomial_apply]
      by_cases hnk : k = n
      · subst hnk; simp
      · rw [ite_eq_right fun h ↦ (hnk h).elim]
        have hn : n ∉ μ.support := by
          rw [hk, Finset.mem_singleton]
          exact Ne.symm hnk
        exact Polynomial.notMem_support_iff.mp hn
    have hcoeff_ne : μ.coeff k ≠ 0 := by
      have hk_mem : k ∈ μ.support := by rw [hk]; exact Finset.mem_singleton_self k
      exact Polynomial.mem_support_iff.mp hk_mem
    have haeval0 : Polynomial.aeval y₀ μ = 0 := minpoly.aeval ℚ y₀
    rw [hμ_eq, Polynomial.aeval_monomial] at haeval0
    have hmul0 : (μ.coeff k : ℂ) * y₀ ^ k = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using haeval0
    rcases mul_eq_zero.mp hmul0 with hc0 | hyk0
    · exact hcoeff_ne (by simpa using hc0)
    · exact pow_ne_zero k hy₀_ne hyk0
  have hline_Cμ : IsLinePolynomialInDir (0, 1) (polyXYToBivariateLaurent ℚ (Polynomial.C μ)) := by
    rw [isLinePolynomialInDir_iff_z2Dot_z2Perp]
    have hsupp : (polyXYToBivariateLaurent ℚ (Polynomial.C μ)).coeff.support =
        μ.support.image (fun k : ℕ ↦ ((0 : ℤ), (k : ℤ))) := by
      ext p
      rw [Finsupp.mem_support_iff, coeff_polyXYToBivariateLaurent, Finset.mem_image]
      constructor
      · intro hp
        split_ifs at hp with hnonneg
        · have hp1 : p.1 = 0 := by
            by_contra h1
            have h1pos : 0 < p.1.toNat := by omega
            simp [Polynomial.coeff_C, h1pos.ne'] at hp
          refine ⟨p.2.toNat, ?_, ?_⟩
          · rw [Polynomial.mem_support_iff]
            simpa [hp1] using hp
          · ext <;> omega
        · exact (hp rfl).elim
      · rintro ⟨k, hk, rfl⟩
        rw [ite_eq_left ⟨le_rfl, Int.natCast_nonneg k⟩]
        simpa [Polynomial.mem_support_iff] using hk
    have hcard_eq : (polyXYToBivariateLaurent ℚ (Polynomial.C μ)).coeff.support.card =
        μ.support.card := by
      rw [hsupp, Finset.card_image_of_injective]
      intro a b hab
      exact Int.ofNat.inj (congr_arg Prod.snd hab)
    refine ⟨by decide, hcard_eq ▸ hμ_card, (0, 0), fun x hx ↦ ?_⟩
    rw [hsupp, Finset.mem_image] at hx
    rcases hx with ⟨k, _, rfl⟩
    simp [z2Dot_def, z2Perp_def]
  have hdvd_laurent :
      polyXYToBivariateLaurent ℚ (Polynomial.C μ) ∣ polyXYToBivariateLaurent ℚ F :=
    map_dvd (polyXYToBivariateLaurent ℚ) hCμ_dvd
  rcases hdvd_laurent with ⟨g, hg⟩
  rcases hirr.isUnit_or_isUnit hg with hunit | hg_unit
  · have hcard1 : (polyXYToBivariateLaurent ℚ (Polynomial.C μ)).coeff.support.card = 1 :=
      isUnit_bivariateLaurent_iff_card_support_eq_one.mp hunit
    have hcard2 : 2 ≤ (polyXYToBivariateLaurent ℚ (Polynomial.C μ)).coeff.support.card :=
      hline_Cμ.2.1
    omega
  · rcases isUnit_bivariateLaurent_iff.mp hg_unit with ⟨pos, ua, hg_eq⟩
    rw [hg, hg_eq, mul_comm] at hnotline
    exact hnotline ⟨(0, 1), hline_Cμ.mul_bivMonomial ua.ne_zero⟩

private theorem not_dvd_dilate_of_polyXY_left_edge {F : Polynomial (Polynomial ℚ)}
    (hirr : Irreducible (polyXYToBivariateLaurent ℚ F))
    (hnotline : ¬ IsLinePolynomial (polyXYToBivariateLaurent ℚ F))
    (hcard : 2 ≤ (F.coeff 0).support.card) {p : ℕ} (hp : 2 ≤ p) :
    ¬ (polyXYToBivariateLaurent ℚ F ∣
        dilateBivariateLaurent p (polyXYToBivariateLaurent ℚ F)) := by
  classical
  intro hdvd
  set f : BivariateLaurent ℚ := polyXYToBivariateLaurent ℚ F
  have hf_ne : f ≠ 0 := hirr.ne_zero
  obtain ⟨y₀, hy₀_ne, hy₀_root⟩ := exists_nonzero_complex_root_of_two_le_support hcard
  obtain ⟨j, _, hj_ne⟩ :=
    exists_pos_idx_eval_ne_zero_of_irreducible_not_line hirr hnotline hy₀_ne hy₀_root hcard
  let M : ℕ := f.coeff.support.sup fun m ↦ (m.2).natAbs
  let Bslope : ℝ := (2 * M : ℕ) * (|Real.log ‖y₀‖| + Real.log 2) + 1
  let ε : ℝ := Real.exp (-Bslope)
  have hε_pos : 0 < ε := Real.exp_pos _
  let c0 : Polynomial ℂ := (F.coeff 0).map (Rat.castHom ℂ)
  let cj : Polynomial ℂ := (F.coeff j).map (Rat.castHom ℂ)
  have hc0_ne : c0 ≠ 0 := by
    intro h0
    have hq0 : F.coeff 0 = 0 :=
      Polynomial.map_injective _ Rat.cast_injective (h0.trans (Polynomial.map_zero _).symm)
    rw [hq0, Polynomial.support_zero, Finset.card_empty] at hcard
    omega
  have hc0_y0 : c0.eval y₀ = 0 := by
    simpa [c0, Polynomial.eval_map] using hy₀_root
  have hcj_y0 : cj.eval y₀ ≠ 0 := by
    simpa [cj, Polynomial.eval_map] using hj_ne
  let yn : ℕ → ℂ := fun n ↦ y₀ * (1 + ((n + 1 : ℕ) : ℂ)⁻¹)
  have hyn_tendsto : Filter.Tendsto yn Filter.atTop (nhds y₀) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) Filter.atTop (nhds 0) := by
      have hreal : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
      have hfun : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) =
          Complex.ofReal ∘ (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := by
        ext n
        simp
      rw [hfun]
      simpa using hcomp
    have hadd : Filter.Tendsto (fun n : ℕ ↦ (1 : ℂ) + ((n + 1 : ℕ) : ℂ)⁻¹)
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hinv
    have hmul := (tendsto_const_nhds (x := y₀)).mul hadd
    simpa [yn] using hmul
  have hyn_inj : Function.Injective yn := by
    intro a b hab
    have h1 := mul_left_cancel₀ hy₀_ne hab
    have h2 : (((a + 1 : ℕ) : ℂ)⁻¹) = (((b + 1 : ℕ) : ℂ)⁻¹) := add_left_cancel h1
    have h3 : ((a + 1 : ℕ) : ℂ) = ((b + 1 : ℕ) : ℂ) := inv_injective h2
    exact Nat.succ.inj (Nat.cast_injective h3)
  have hev_c0_ne : ∀ᶠ n in Filter.atTop, c0.eval (yn n) ≠ 0 := by
    have hfin : {n : ℕ | c0.eval (yn n) = 0}.Finite := by
      refine (c0.roots.toFinset.finite_toSet.preimage hyn_inj.injOn).subset ?_
      intro n hn
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hc0_ne, Polynomial.IsRoot.def]
      exact hn
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := hfin.bddAbove
    exact ⟨N + 1, fun n hn h0 ↦ by have := hN h0; omega⟩
  have hev_norm_ne1 : ∀ᶠ n in Filter.atTop, ‖yn n‖ ≠ 1 := by
    have hnorm_yn : ∀ n : ℕ, ‖yn n‖ = ‖y₀‖ * (1 + ((n + 1 : ℕ) : ℝ)⁻¹) := by
      intro n
      have hpos : 0 ≤ (1 : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have hcast : (1 : ℂ) + ((n + 1 : ℕ) : ℂ)⁻¹ = ((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [show yn n = y₀ * (1 + ((n + 1 : ℕ) : ℂ)⁻¹) from rfl, norm_mul, hcast,
        Complex.norm_real, Real.norm_of_nonneg hpos]
    by_cases hge : 1 ≤ ‖y₀‖
    · refine Filter.Eventually.of_forall fun n ↦ ?_
      rw [hnorm_yn n]
      have hinv_pos : 0 < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      nlinarith
    · push Not at hge
      have ht : Filter.Tendsto (fun n ↦ ‖yn n‖) Filter.atTop (nhds ‖y₀‖) :=
        (continuous_norm.tendsto y₀).comp hyn_tendsto
      exact (ht.eventually (gt_mem_nhds hge)).mono fun n hn ↦ ne_of_lt hn
  have hev_bound : ∀ᶠ n in Filter.atTop,
      ((F.natDegree.choose j : ℝ) * ‖c0.eval (yn n)‖ < ‖cj.eval (yn n)‖ * ε ^ j) := by
    have ht0 : Filter.Tendsto (fun n ↦ (F.natDegree.choose j : ℝ) * ‖c0.eval (yn n)‖)
        Filter.atTop (nhds 0) := by
      have h1 := ((c0.continuous.tendsto y₀).comp hyn_tendsto).norm
      rw [hc0_y0, norm_zero] at h1
      simpa using (tendsto_const_nhds (x := (F.natDegree.choose j : ℝ))).mul h1
    have htj : Filter.Tendsto (fun n ↦ ‖cj.eval (yn n)‖ * ε ^ j)
        Filter.atTop (nhds (‖cj.eval y₀‖ * ε ^ j)) :=
      (((cj.continuous.tendsto y₀).comp hyn_tendsto).norm).mul tendsto_const_nhds
    have hpos : 0 < ‖cj.eval y₀‖ * ε ^ j :=
      mul_pos (norm_pos_iff.mpr hcj_y0) (pow_pos hε_pos j)
    have hsub := htj.sub ht0
    rw [sub_zero] at hsub
    exact (hsub.eventually (lt_mem_nhds hpos)).mono fun n hn ↦ sub_pos.mp hn
  obtain ⟨n, hc0_n, hnorm_n_ne1, hbound_n⟩ := (hev_c0_ne.and (hev_norm_ne1.and hev_bound)).exists
  set y : ℂ := yn n
  have hy_ne0 : y ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    have hne : (1 : ℂ) + ((n + 1 : ℕ) : ℂ)⁻¹ ≠ 0 := by
      intro h0
      have hcast : ((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) = 0 := by simpa using h0
      have hreal : (1 : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹ = 0 := Complex.ofReal_eq_zero.mp hcast
      linarith
    exact mul_ne_zero hy₀_ne hne
  let P : Polynomial ℂ := F.map (Polynomial.eval₂RingHom (Rat.castHom ℂ) y)
  have hP_deg : P.natDegree ≤ F.natDegree := Polynomial.natDegree_map_le
  have hP_c0 : P.coeff 0 = c0.eval y := by
    simp [P, c0, Polynomial.coeff_map, Polynomial.eval_map]
  have hP_cj : P.coeff j = cj.eval y := by
    simp [P, cj, Polynomial.coeff_map, Polynomial.eval_map]
  rw [← hP_c0] at hc0_n hbound_n
  rw [← hP_cj] at hbound_n
  obtain ⟨x, hx_root, hx_ne0, hx_norm_lt⟩ :=
    exists_root_norm_lt_of_coeff_bound hε_pos hP_deg hc0_n hbound_n
  have hf_eval0 : evalBivLaurentComplex x y hx_ne0 hy_ne0 f = 0 := by
    rw [evalBivLaurentComplex_polyXY]
    exact Polynomial.IsRoot.def.mp hx_root
  have hforall_k : ∀ k : ℕ,
      evalBivLaurentComplex (x ^ p ^ k) (y ^ p ^ k)
        (pow_ne_zero _ hx_ne0) (pow_ne_zero _ hy_ne0) f = 0 := by
    intro k
    induction k with
    | zero => simpa using hf_eval0
    | succ k ih =>
      rcases hdvd with ⟨h, hh⟩
      have hstep :
          evalBivLaurentComplex (x ^ p ^ (k + 1)) (y ^ p ^ (k + 1))
            (pow_ne_zero _ hx_ne0) (pow_ne_zero _ hy_ne0) f =
          evalBivLaurentComplex ((x ^ p ^ k) ^ p) ((y ^ p ^ k) ^ p)
            (pow_ne_zero _ (pow_ne_zero _ hx_ne0)) (pow_ne_zero _ (pow_ne_zero _ hy_ne0)) f := by
        simp only [pow_succ, pow_mul]
      rw [hstep,
        ← evalBivLaurentComplex_dilate (x ^ p ^ k) (y ^ p ^ k)
          (pow_ne_zero _ hx_ne0) (pow_ne_zero _ hy_ne0) p f,
        hh, map_mul, ih, zero_mul]
  obtain ⟨m₁, hm₁, m₂, hm₂, hne, hlog_eq⟩ :=
    exists_two_equal_log_dot_of_forall_pow_eval_zero hf_ne hp hx_ne0 hy_ne0 hforall_k
  have hlog_y_ne0 : Real.log ‖y‖ ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.mp h0 with h | h | h
    · exact (norm_pos_iff.mpr hy_ne0).ne' h
    · exact hnorm_n_ne1 h
    · linarith [norm_nonneg y]
  have hdiff_fst : m₁.1 ≠ m₂.1 := by
    intro heq
    have hmul0 : ((m₁.2 - m₂.2 : ℤ) : ℝ) * Real.log ‖y‖ = 0 := by
      push_cast
      rw [heq] at hlog_eq
      linarith
    rcases mul_eq_zero.mp hmul0 with hm2 | hylog
    · have : m₁.2 = m₂.2 := sub_eq_zero.mp (Int.cast_eq_zero.mp hm2)
      exact hne (Prod.ext heq this)
    · exact hlog_y_ne0 hylog
  have hnorm_y_le : |Real.log ‖y‖| ≤ |Real.log ‖y₀‖| + Real.log 2 := by
    have hpos : 0 < (1 : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    have hle2 : (1 : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 2 := by
      have h1 : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
      linarith
    have hge1 : (1 : ℝ) ≤ 1 + ((n + 1 : ℕ) : ℝ)⁻¹ := by
      have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    have hnorm_eq : ‖y‖ = ‖y₀‖ * (1 + ((n + 1 : ℕ) : ℝ)⁻¹) := by
      have hcast : (1 : ℂ) + ((n + 1 : ℕ) : ℂ)⁻¹ = ((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [show y = y₀ * (1 + ((n + 1 : ℕ) : ℂ)⁻¹) from rfl, norm_mul, hcast,
        Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [hnorm_eq, Real.log_mul (norm_ne_zero_iff.mpr hy₀_ne) hpos.ne']
    have hlog_nonneg : 0 ≤ Real.log (1 + ((n + 1 : ℕ) : ℝ)⁻¹) := Real.log_nonneg hge1
    have hlog_le2 : Real.log (1 + ((n + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log 2 :=
      Real.log_le_log hpos hle2
    calc |Real.log ‖y₀‖ + Real.log (1 + ((n + 1 : ℕ) : ℝ)⁻¹)|
        ≤ |Real.log ‖y₀‖| + |Real.log (1 + ((n + 1 : ℕ) : ℝ)⁻¹)| := abs_add_le _ _
      _ = |Real.log ‖y₀‖| + Real.log (1 + ((n + 1 : ℕ) : ℝ)⁻¹) := by
          rw [abs_of_nonneg hlog_nonneg]
      _ ≤ |Real.log ‖y₀‖| + Real.log 2 := by linarith
  have hlog_x_abs : |Real.log ‖x‖| ≤ ((2 * M : ℕ) : ℝ) * |Real.log ‖y‖| := by
    have h1 : ((m₁.1 - m₂.1 : ℤ) : ℝ) * Real.log ‖x‖ =
        ((m₂.2 - m₁.2 : ℤ) : ℝ) * Real.log ‖y‖ := by
      push_cast
      linarith
    have habs := congr_arg abs h1
    rw [abs_mul, abs_mul] at habs
    have hge1 : (1 : ℝ) ≤ |((m₁.1 - m₂.1 : ℤ) : ℝ)| := by
      have hne0 : (m₁.1 - m₂.1 : ℤ) ≠ 0 := sub_ne_zero.mpr hdiff_fst
      have hnat : 1 ≤ (m₁.1 - m₂.1).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne0)
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast hnat
    have hle2M : |((m₂.2 - m₁.2 : ℤ) : ℝ)| ≤ ((2 * M : ℕ) : ℝ) := by
      have hm1M : m₁.2.natAbs ≤ M := Finset.le_sup (f := fun m : ℤ × ℤ ↦ m.2.natAbs) hm₁
      have hm2M : m₂.2.natAbs ≤ M := Finset.le_sup (f := fun m : ℤ × ℤ ↦ m.2.natAbs) hm₂
      have hsub_le : (m₂.2 - m₁.2).natAbs ≤ 2 * M := by
        have htri : (m₂.2 - m₁.2).natAbs ≤ m₂.2.natAbs + m₁.2.natAbs := by
          simpa [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le m₂.2 (-m₁.2)
        omega
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast hsub_le
    calc |Real.log ‖x‖|
        = 1 * |Real.log ‖x‖| := (one_mul _).symm
      _ ≤ |((m₁.1 - m₂.1 : ℤ) : ℝ)| * |Real.log ‖x‖| :=
          mul_le_mul_of_nonneg_right hge1 (abs_nonneg _)
      _ = |((m₂.2 - m₁.2 : ℤ) : ℝ)| * |Real.log ‖y‖| := habs
      _ ≤ ((2 * M : ℕ) : ℝ) * |Real.log ‖y‖| :=
          mul_le_mul_of_nonneg_right hle2M (abs_nonneg _)
  have hlog_x_lt : Real.log ‖x‖ < -Bslope := by
    have h1 := Real.log_lt_log (norm_pos_iff.mpr hx_ne0) hx_norm_lt
    rwa [Real.log_exp] at h1
  have hBslope_lt : Bslope < |Real.log ‖x‖| := by
    have hneg : -Real.log ‖x‖ ≤ |Real.log ‖x‖| := neg_le_abs _
    linarith
  have hcomb : |Real.log ‖x‖| ≤ ((2 * M : ℕ) : ℝ) * (|Real.log ‖y₀‖| + Real.log 2) :=
    hlog_x_abs.trans (mul_le_mul_of_nonneg_left hnorm_y_le (Nat.cast_nonneg _))
  dsimp only [Bslope] at hBslope_lt
  linarith

private theorem exists_primitive_outer_edge {S : Finset (ℤ × ℤ)} (hcard : 2 ≤ S.card) :
    ∃ (v : ℤ × ℤ) (x₀ x₁ : ℤ × ℤ),
      Int.gcd v.1 v.2 = 1 ∧ x₀ ∈ S ∧ x₁ ∈ S ∧ x₀ ≠ x₁ ∧
        (∀ y ∈ S, z2Dot x₀ v ≤ z2Dot y v) ∧ z2Dot x₁ v = z2Dot x₀ v := by
  classical
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨m₁, hm₁_mem, hm₁_min⟩ := S.exists_min_image Prod.fst hS
  set B := S.filter fun p ↦ p.1 = m₁.1
  have hB : B.Nonempty := ⟨m₁, Finset.mem_filter.mpr ⟨hm₁_mem, rfl⟩⟩
  obtain ⟨x₀, hx₀B, _⟩ := B.exists_min_image Prod.snd hB
  rcases Finset.mem_filter.mp hx₀B with ⟨hx₀S, hx₀_fst⟩
  have hmin_fst : ∀ y ∈ S, x₀.1 ≤ y.1 := fun y hy ↦ hx₀_fst.symm ▸ hm₁_min y hy
  set S' := S.erase x₀
  have hS' : S'.Nonempty := by
    have hpos : 0 < S'.card := by
      rw [Finset.card_erase_of_mem hx₀S]
      omega
    exact Finset.card_pos.mp hpos
  by_cases hvert : ∃ x₁ ∈ S', x₁.1 = x₀.1
  · rcases hvert with ⟨x₁, hx₁S', hx₁_fst⟩
    rcases Finset.mem_erase.mp hx₁S' with ⟨hne, hx₁S⟩
    refine ⟨(1, 0), x₀, x₁, by decide, hx₀S, hx₁S, hne.symm, fun y hy ↦ ?_, ?_⟩
    · simp only [z2Dot_def, mul_one, mul_zero, add_zero]
      exact hmin_fst y hy
    · simp [z2Dot_def, hx₁_fst]
  · push Not at hvert
    have hgt : ∀ y ∈ S', x₀.1 < y.1 := fun y hy ↦
      lt_of_le_of_ne (hmin_fst y (Finset.mem_erase.mp hy).2) (Ne.symm (hvert y hy))
    let slope : ℤ × ℤ → ℚ := fun y ↦ ((y.2 - x₀.2 : ℤ) : ℚ) / ((y.1 - x₀.1 : ℤ) : ℚ)
    obtain ⟨x₁, hx₁S', hx₁_min⟩ := S'.exists_min_image slope hS'
    rcases Finset.mem_erase.mp hx₁S' with ⟨hne, hx₁S⟩
    have hx₁_gt : x₀.1 < x₁.1 := hgt x₁ hx₁S'
    set w₁ : ℤ := x₁.1 - x₀.1
    set w₂ : ℤ := x₁.2 - x₀.2
    have hw₁_pos : 0 < w₁ := sub_pos.mpr hx₁_gt
    set d : ℕ := Int.gcd (-w₂) w₁
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (by
      intro h0
      have hw10 : w₁ = 0 := (Int.gcd_eq_zero_iff.mp h0).2
      omega)
    set v : ℤ × ℤ := (-w₂ / (d : ℤ), w₁ / (d : ℤ))
    have hd_dvd1 : (d : ℤ) ∣ -w₂ := Int.gcd_dvd_left (-w₂) w₁
    have hd_dvd2 : (d : ℤ) ∣ w₁ := Int.gcd_dvd_right (-w₂) w₁
    have hv_gcd : Int.gcd v.1 v.2 = 1 := by
      have hmul : d * Int.gcd v.1 v.2 = d := by
        have h1 : (d : ℤ) * v.1 = -w₂ := Int.mul_ediv_cancel' hd_dvd1
        have h2 : (d : ℤ) * v.2 = w₁ := Int.mul_ediv_cancel' hd_dvd2
        calc d * Int.gcd v.1 v.2
            = Int.gcd ((d : ℤ) * v.1) ((d : ℤ) * v.2) := by
              rw [Int.gcd_mul_left, Int.natAbs_natCast]
          _ = d := by rw [h1, h2]
      have hcancel : d * Int.gcd v.1 v.2 = d * 1 := by simpa using hmul
      exact Nat.eq_of_mul_eq_mul_left hd_pos hcancel
    have hdot_mul : ∀ y : ℤ × ℤ,
        (d : ℤ) * (z2Dot y v - z2Dot x₀ v) = -(y.1 - x₀.1) * w₂ + (y.2 - x₀.2) * w₁ := by
      intro y
      have h1 : (d : ℤ) * v.1 = -w₂ := Int.mul_ediv_cancel' hd_dvd1
      have h2 : (d : ℤ) * v.2 = w₁ := Int.mul_ediv_cancel' hd_dvd2
      calc (d : ℤ) * (z2Dot y v - z2Dot x₀ v)
          = (y.1 - x₀.1) * ((d : ℤ) * v.1) + (y.2 - x₀.2) * ((d : ℤ) * v.2) := by
            simp only [z2Dot_def]; ring
        _ = -(y.1 - x₀.1) * w₂ + (y.2 - x₀.2) * w₁ := by rw [h1, h2]; ring
    refine ⟨v, x₀, x₁, hv_gcd, hx₀S, hx₁S, hne.symm, fun y hy ↦ ?_, ?_⟩
    · by_cases hyx : y = x₀
      · subst hyx; exact le_rfl
      · have hyS' : y ∈ S' := Finset.mem_erase.mpr ⟨hyx, hy⟩
        have hy_gt : 0 < y.1 - x₀.1 := sub_pos.mpr (hgt y hyS')
        have hslope_le : slope x₁ ≤ slope y := hx₁_min y hyS'
        have hcross : w₂ * (y.1 - x₀.1) ≤ (y.2 - x₀.2) * w₁ := by
          have hq1 : (0 : ℚ) < (w₁ : ℚ) := by exact_mod_cast hw₁_pos
          have hq2 : (0 : ℚ) < ((y.1 - x₀.1 : ℤ) : ℚ) := by exact_mod_cast hy_gt
          have hq_le : (w₂ : ℚ) / (w₁ : ℚ) ≤ ((y.2 - x₀.2 : ℤ) : ℚ) / ((y.1 - x₀.1 : ℤ) : ℚ) :=
            hslope_le
          have hq_mul : (w₂ : ℚ) * ((y.1 - x₀.1 : ℤ) : ℚ) ≤
              ((y.2 - x₀.2 : ℤ) : ℚ) * (w₁ : ℚ) :=
            (div_le_div_iff₀ hq1 hq2).mp hq_le
          exact_mod_cast hq_mul
        have hdmul : 0 ≤ (d : ℤ) * (z2Dot y v - z2Dot x₀ v) := by
          rw [hdot_mul y]
          linarith
        have hsub : 0 ≤ z2Dot y v - z2Dot x₀ v :=
          nonneg_of_mul_nonneg_right hdmul (by exact_mod_cast hd_pos)
        linarith
    · have h0 : (d : ℤ) * (z2Dot x₁ v - z2Dot x₀ v) = 0 := by
        rw [hdot_mul x₁]
        dsimp only [w₁, w₂]
        ring
      have hsub0 : z2Dot x₁ v - z2Dot x₀ v = 0 :=
        (mul_eq_zero.mp h0).resolve_left (Int.natCast_ne_zero.mpr hd_pos.ne')
      linarith

private def unimodularAddEquiv (v : ℤ × ℤ) (a b : ℤ) (hdet : a * v.1 + b * v.2 = 1) :
    (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (v.1 * p.1 + v.2 * p.2, -b * p.1 + a * p.2)
  invFun q := (a * q.1 - v.2 * q.2, b * q.1 + v.1 * q.2)
  left_inv p := by
    ext
    · dsimp only; linear_combination p.1 * hdet
    · dsimp only; linear_combination p.2 * hdet
  right_inv q := by
    ext
    · dsimp only; linear_combination q.1 * hdet
    · dsimp only; linear_combination q.2 * hdet
  map_add' p₁ p₂ := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

private noncomputable def bivLaurentDomRingEquiv (R : Type*) [CommSemiring R]
    (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) : BivariateLaurent R ≃+* BivariateLaurent R :=
  { AddMonoidAlgebra.mapDomainRingHom R e.toAddMonoidHom with
    invFun := AddMonoidAlgebra.mapDomainRingHom R e.symm.toAddMonoidHom
    left_inv := fun f ↦ by
      change AddMonoidAlgebra.mapDomain e.symm (AddMonoidAlgebra.mapDomain e f) = f
      refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
      · simp
      · intro g h hg hh; simp [AddMonoidAlgebra.mapDomain_add, hg, hh]
      · intro m a; simp [AddMonoidAlgebra.mapDomain_single]
    right_inv := fun f ↦ by
      change AddMonoidAlgebra.mapDomain e (AddMonoidAlgebra.mapDomain e.symm f) = f
      refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
      · simp
      · intro g h hg hh; simp [AddMonoidAlgebra.mapDomain_add, hg, hh]
      · intro m a; simp [AddMonoidAlgebra.mapDomain_single] }

private theorem coeff_bivLaurentDomRingEquiv {R : Type*} [CommSemiring R]
    (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (f : BivariateLaurent R) (y : ℤ × ℤ) :
    (bivLaurentDomRingEquiv R e f).coeff (e y) = f.coeff y := by
  classical
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro g h hg hh
    simp [map_add, hg, hh]
  · intro m a
    change (AddMonoidAlgebra.mapDomain e (AddMonoidAlgebra.single m a)).coeff (e y) =
      (AddMonoidAlgebra.single m a).coeff y
    rw [AddMonoidAlgebra.mapDomain_single]
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, e.injective.eq_iff]

private theorem bivLaurentDomRingEquiv_comm_dilate {R : Type*} [CommSemiring R]
    (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (p : ℕ) (f : BivariateLaurent R) :
    bivLaurentDomRingEquiv R e (dilateBivariateLaurent p f) =
      dilateBivariateLaurent p (bivLaurentDomRingEquiv R e f) := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro g h hg hh
    simp [map_add, hg, hh]
  · intro m a
    change AddMonoidAlgebra.mapDomain e (dilateBivariateLaurent p (bivMonomial R m a)) =
      dilateBivariateLaurent p (AddMonoidAlgebra.mapDomain e (bivMonomial R m a))
    rw [dilateBivariateLaurent_bivMonomial]
    simp only [bivMonomial_def, AddMonoidAlgebra.mapDomain_single]
    change AddMonoidAlgebra.single (e ((p : ℤ) * m.1, (p : ℤ) * m.2)) a =
      dilateBivariateLaurent p (bivMonomial R (e m) a)
    rw [dilateBivariateLaurent_bivMonomial, bivMonomial_def]
    congr 1
    have hsmul : ((p : ℤ) * m.1, (p : ℤ) * m.2) = (p : ℤ) • m := by ext <;> simp
    have hsmul2 : ((p : ℤ) * (e m).1, (p : ℤ) * (e m).2) = (p : ℤ) • e m := by ext <;> simp
    rw [hsmul, map_zsmul, hsmul2]

private theorem isLinePolynomial_bivLaurentDomRingEquiv_iff {R : Type*} [CommRing R]
    (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (f : BivariateLaurent R) :
    IsLinePolynomial (bivLaurentDomRingEquiv R e f) ↔ IsLinePolynomial f := by
  classical
  have hdir : ∀ (e' : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (g : BivariateLaurent R),
      IsLinePolynomial g → IsLinePolynomial (bivLaurentDomRingEquiv R e' g) := by
    rintro e' g ⟨u, hu_ne, hcard, n₀, hsub⟩
    refine ⟨e' u, by simpa using hu_ne, ?_, e' n₀, fun y hy ↦ ?_⟩
    · have hsupp : (bivLaurentDomRingEquiv R e' g).coeff.support =
          g.coeff.support.image e' := by
        ext z
        simp only [Finsupp.mem_support_iff, Finset.mem_image]
        constructor
        · intro hz
          refine ⟨e'.symm z, ?_, e'.apply_symm_apply z⟩
          have heq := coeff_bivLaurentDomRingEquiv e' g (e'.symm z)
          rw [e'.apply_symm_apply] at heq
          rwa [← heq]
        · rintro ⟨a, ha, rfl⟩
          rwa [coeff_bivLaurentDomRingEquiv]
      rw [hsupp, Finset.card_image_of_injective _ e'.injective]
      exact hcard
    · have hy_pre : e'.symm y ∈ g.coeff.support := by
        rw [Finsupp.mem_support_iff] at hy ⊢
        have heq := coeff_bivLaurentDomRingEquiv e' g (e'.symm y)
        rw [e'.apply_symm_apply] at heq
        rwa [← heq]
      obtain ⟨r, hr1, hr2⟩ := hsub (e'.symm y) hy_pre
      refine ⟨r, ?_, ?_⟩
      · have hlin : ∀ z : ℤ × ℤ, ((e' z).1 : ℚ) =
            ((e' (1, 0)).1 : ℚ) * (z.1 : ℚ) + ((e' (0, 1)).1 : ℚ) * (z.2 : ℚ) := by
          intro z
          have hz : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
          conv_lhs => rw [hz, map_add, map_zsmul, map_zsmul]
          simp [mul_comm]
        have h1 : (y.1 : ℚ) = ((e' (e'.symm y)).1 : ℚ) := by simp
        rw [h1, hlin (e'.symm y), hr1, hr2, hlin n₀, hlin u]
        ring
      · have hlin : ∀ z : ℤ × ℤ, ((e' z).2 : ℚ) =
            ((e' (1, 0)).2 : ℚ) * (z.1 : ℚ) + ((e' (0, 1)).2 : ℚ) * (z.2 : ℚ) := by
          intro z
          have hz : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
          conv_lhs => rw [hz, map_add, map_zsmul, map_zsmul]
          simp [mul_comm]
        have h2 : (y.2 : ℚ) = ((e' (e'.symm y)).2 : ℚ) := by simp
        rw [h2, hlin (e'.symm y), hr1, hr2, hlin n₀, hlin u]
        ring
  refine ⟨fun h ↦ ?_, hdir e f⟩
  have h' := hdir e.symm (bivLaurentDomRingEquiv R e f) h
  have hinv : bivLaurentDomRingEquiv R e.symm (bivLaurentDomRingEquiv R e f) = f := by
    change (bivLaurentDomRingEquiv R e).symm (bivLaurentDomRingEquiv R e f) = f
    exact (bivLaurentDomRingEquiv R e).symm_apply_apply f
  rwa [hinv] at h'

/-- **Dilation non-divisibility for irreducible non-line Laurent polynomials**: for every
irreducible Laurent polynomial $q \in \mathbb{Q}[X^{\pm 1}, Y^{\pm 1}]$ that is not a line
polynomial and every integer $p \ge 2$, $q(X, Y)$ does not divide $q(X^p, Y^p)$ in
$\mathbb{Q}[X^{\pm 1}, Y^{\pm 1}]$. -/
theorem not_dvd_dilateBivariateLaurent_of_irreducible_not_line
    {q : BivariateLaurent ℚ} (hq_irr : Irreducible q) (hnotline : ¬ IsLinePolynomial q)
    {p : ℕ} (hp : 2 ≤ p) :
    ¬ (q ∣ dilateBivariateLaurent p q) := by
  classical
  have hq_ne : q ≠ 0 := hq_irr.ne_zero
  have hcard_ge2 : 2 ≤ q.coeff.support.card := by
    by_contra hlt
    have hpos : 0 < q.coeff.support.card :=
      Finset.card_pos.mpr
        (Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hq_ne))
    have hcard1 : q.coeff.support.card = 1 := by omega
    exact hq_irr.not_isUnit (isUnit_bivariateLaurent_iff_card_support_eq_one.mpr hcard1)
  obtain ⟨v, x₀, x₁, hv_gcd, hx₀, hx₁, hx_ne, hmin, heq_dot⟩ :=
    exists_primitive_outer_edge hcard_ge2
  let a : ℤ := Int.gcdA v.1 v.2
  let b : ℤ := Int.gcdB v.1 v.2
  have hdet : a * v.1 + b * v.2 = 1 := by
    have hbez := Int.gcd_eq_gcd_ab v.1 v.2
    rw [hv_gcd] at hbez
    dsimp only [a, b]
    linear_combination -hbez
  let e := unimodularAddEquiv v a b hdet
  let Φ : BivariateLaurent ℚ ≃+* BivariateLaurent ℚ := bivLaurentDomRingEquiv ℚ e
  let q' : BivariateLaurent ℚ := Φ q
  have hq'_irr : Irreducible q' := (MulEquiv.irreducible_iff Φ.toMulEquiv).mpr hq_irr
  have hq'_notline : ¬ IsLinePolynomial q' := by
    rwa [isLinePolynomial_bivLaurentDomRingEquiv_iff]
  obtain ⟨m, F, _, hF_eq, hXF, _⟩ :=
    exists_polyXY_mul_bivUnitMonomial_of_ne_zero hq'_irr.ne_zero
  have hF_irr : Irreducible (polyXYToBivariateLaurent ℚ F) := by
    rw [hF_eq]
    exact (associated_unit_mul_left q' _ (isUnit_bivUnitMonomial ℚ m)).irreducible_iff.mpr hq'_irr
  have hF_notline : ¬ IsLinePolynomial (polyXYToBivariateLaurent ℚ F) := by
    rw [hF_eq]
    rintro ⟨u, hu⟩
    have hline_q' : IsLinePolynomialInDir u q' := by
      have hmul : bivUnitMonomial ℚ (-m) * (bivUnitMonomial ℚ m * q') = q' := by
        rw [← mul_assoc, bivUnitMonomial_neg_mul, one_mul]
      rw [← hmul, bivUnitMonomial_def]
      exact hu.mul_bivMonomial one_ne_zero
    exact hq'_notline ⟨u, hline_q'⟩
  have hcoeff_q' : ∀ y : ℤ × ℤ, q'.coeff (e y) = q.coeff y :=
    coeff_bivLaurentDomRingEquiv e q
  have hF_c0_card : 2 ≤ (F.coeff 0).support.card := by
    have hmem_F :
        ∀ y ∈ q.coeff.support, m + e y ∈ (polyXYToBivariateLaurent ℚ F).coeff.support := by
      intro y hy
      rw [hF_eq, Finsupp.mem_support_iff, coeff_bivUnitMonomial_mul, add_sub_cancel_left,
        hcoeff_q' y]
      exact Finsupp.mem_support_iff.mp hy
    have hF_nonneg : ∀ y ∈ q.coeff.support, 0 ≤ (m + e y).1 := by
      intro y hy
      have hne0 := Finsupp.mem_support_iff.mp (hmem_F y hy)
      by_contra hneg
      rw [coeff_polyXYToBivariateLaurent_of_neg ℚ F (Or.inl (by omega))] at hne0
      exact hne0 rfl
    have he_fst : ∀ y : ℤ × ℤ, (e y).1 = z2Dot y v := by
      intro y
      simp [e, unimodularAddEquiv, z2Dot_def, mul_comm]
    have hm1_eq : m.1 + (e x₀).1 = 0 := by
      have hle0 : 0 ≤ m.1 + (e x₀).1 := hF_nonneg x₀ hx₀
      have hF0_ne : F.coeff 0 ≠ 0 := fun h0 ↦ hXF (Polynomial.X_dvd_iff.mpr h0)
      obtain ⟨j₀, hj₀⟩ := Polynomial.support_nonempty.mpr hF0_ne
      have hne0 : (polyXYToBivariateLaurent ℚ F).coeff (0, (j₀ : ℤ)) ≠ 0 := by
        rw [coeff_polyXYToBivariateLaurent, ite_eq_left ⟨le_rfl, Int.natCast_nonneg j₀⟩]
        simpa [Polynomial.mem_support_iff] using hj₀
      rw [hF_eq, coeff_bivUnitMonomial_mul] at hne0
      set z : ℤ × ℤ := e.symm ((0, (j₀ : ℤ)) - m)
      have hz_mem : z ∈ q.coeff.support := by
        rw [Finsupp.mem_support_iff, ← hcoeff_q' z]
        simpa [z] using hne0
      have hdot_le : z2Dot x₀ v ≤ z2Dot z v := hmin z hz_mem
      have hz_fst : (e z).1 = -m.1 := by
        have hze : e z = (0, (j₀ : ℤ)) - m := e.apply_symm_apply _
        rw [hze]
        simp
      rw [← he_fst x₀, ← he_fst z, hz_fst] at hdot_le
      omega
    have hm1_x1 : m.1 + (e x₁).1 = 0 := by
      have h1 : (e x₁).1 = (e x₀).1 := by rw [he_fst, he_fst, heq_dot]
      omega
    have hnonneg_y0 : 0 ≤ m.2 + (e x₀).2 := by
      have hne0 := Finsupp.mem_support_iff.mp (hmem_F x₀ hx₀)
      by_contra hneg
      rw [coeff_polyXYToBivariateLaurent_of_neg ℚ F
        (Or.inr (by simp only [Prod.snd_add]; omega))] at hne0
      exact hne0 rfl
    have hnonneg_y1 : 0 ≤ m.2 + (e x₁).2 := by
      have hne0 := Finsupp.mem_support_iff.mp (hmem_F x₁ hx₁)
      by_contra hneg
      rw [coeff_polyXYToBivariateLaurent_of_neg ℚ F
        (Or.inr (by simp only [Prod.snd_add]; omega))] at hne0
      exact hne0 rfl
    set k₀ : ℕ := (m.2 + (e x₀).2).toNat
    set k₁ : ℕ := (m.2 + (e x₁).2).toNat
    have hk₀_mem : k₀ ∈ (F.coeff 0).support := by
      have hne0 := Finsupp.mem_support_iff.mp (hmem_F x₀ hx₀)
      rw [coeff_polyXYToBivariateLaurent,
        ite_eq_left ⟨by simp [hm1_eq], by simp [hnonneg_y0]⟩] at hne0
      have hfst0 : (m + e x₀).1.toNat = 0 := by
        change (m.1 + (e x₀).1).toNat = 0
        rw [hm1_eq]; rfl
      rw [hfst0] at hne0
      exact Polynomial.mem_support_iff.mpr hne0
    have hk₁_mem : k₁ ∈ (F.coeff 0).support := by
      have hne0 := Finsupp.mem_support_iff.mp (hmem_F x₁ hx₁)
      rw [coeff_polyXYToBivariateLaurent,
        ite_eq_left ⟨by simp [hm1_x1], by simp [hnonneg_y1]⟩] at hne0
      have hfst0 : (m + e x₁).1.toNat = 0 := by
        change (m.1 + (e x₁).1).toNat = 0
        rw [hm1_x1]; rfl
      rw [hfst0] at hne0
      exact Polynomial.mem_support_iff.mpr hne0
    have hk_ne : k₀ ≠ k₁ := by
      intro heq
      have h2 : (e x₀).2 = (e x₁).2 := by omega
      have h1 : (e x₀).1 = (e x₁).1 := by omega
      exact hx_ne (e.injective (Prod.ext h1 h2))
    have hpair_sub : ({k₀, k₁} : Finset ℕ) ⊆ (F.coeff 0).support := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hk₀_mem
      · exact hk₁_mem
    have hpair_card : ({k₀, k₁} : Finset ℕ).card = 2 := Finset.card_pair hk_ne
    exact hpair_card ▸ Finset.card_le_card hpair_sub
  intro hdvd
  apply not_dvd_dilate_of_polyXY_left_edge hF_irr hF_notline hF_c0_card hp
  have hdvd_q' : q' ∣ dilateBivariateLaurent p q' := by
    rcases hdvd with ⟨h, hh⟩
    refine ⟨Φ h, ?_⟩
    have hmap := congr_arg Φ hh
    rw [map_mul] at hmap
    dsimp only [Φ] at hmap
    rw [bivLaurentDomRingEquiv_comm_dilate] at hmap
    exact hmap
  rcases hdvd_q' with ⟨h, hh⟩
  refine ⟨bivUnitMonomial ℚ ((p : ℤ) * m.1 - m.1, (p : ℤ) * m.2 - m.2) * h, ?_⟩
  rw [hF_eq, map_mul, dilateBivariateLaurent_bivUnitMonomial, hh]
  calc bivUnitMonomial ℚ ((p : ℤ) * m.1, (p : ℤ) * m.2) * (q' * h)
      = (bivUnitMonomial ℚ m *
          bivUnitMonomial ℚ ((p : ℤ) * m.1 - m.1, (p : ℤ) * m.2 - m.2)) * (q' * h) := by
        rw [bivUnitMonomial_mul]
        congr 2
        ext <;> simp
    _ = bivUnitMonomial ℚ m * q' *
          (bivUnitMonomial ℚ ((p : ℤ) * m.1 - m.1, (p : ℤ) * m.2 - m.2) * h) := by
        ring

end ComplexRootAndNonDivisibility

end PaperLib.SymbolicDynamics
