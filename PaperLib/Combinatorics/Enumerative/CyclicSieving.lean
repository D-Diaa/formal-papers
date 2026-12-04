module

public import Mathlib.Algebra.Group.Action.TransferInstance
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring

/-!
# The Cyclic Sieving Phenomenon, Orbit-Sum Polynomials, and the Alexandersson–Amini Criterion

This module develops, under standard Lean axioms, the foundational algebra and enumerative
characterization of the **cyclic sieving phenomenon** introduced by Reiner, Stanton, and White
(2004) together with the orbit-sum Möbius inversion criterion of Alexandersson and Amini (2019):

1. **Cyclic sieving phenomenon**: `CyclicSieving.ExhibitsCSP X C f` states that every `c : C` has
   fixed-point cardinality equal to `f(exp(2πi / orderOf c))`, invariant under bijections and
   group isomorphisms.
2. **Orbit-sum polynomials modulo $m$**: `CyclicSieving.orbitSumPoly m d` is the cyclotomic
   quotient $\sum_{r = 0}^{d - 1} q^{r (m / d)} = (q^m - 1) / (q^{m / d} - 1)$ in $\mathbb{Z}[q]$,
   equipped with root-of-unity evaluations, composition, and multiplicative congruence modulo
   $q^m - 1$.
3. **Remainder and orbit-sum coefficients**: `CyclicSieving.remCoeff` and
   `CyclicSieving.orbitCoeff` extract unique expansion coefficients modulo $q^m - 1$ against the
   orbit-sum basis via Möbius inversion over $\mathbb{Z}$.
4. **Root-of-unity integrality and the Alexandersson–Amini criterion**: integer evaluations at
   $\omega^j$ ($j \mid m$) force an integral orbit-sum expansion modulo $q^m - 1$, and a finite
   type $X$ of cardinality $f(1)$ admits a cyclic sieving action of a cyclic group $C$ of order
   $m$ if and only if all divisor Möbius sums of its root-of-unity evaluations are nonnegative.

## Main declarations

* `CyclicSieving.ExhibitsCSP`, `CyclicSieving.exhibitsCSP_def`, `CyclicSieving.exhibitsCSP_iff`,
  `CyclicSieving.exhibitsCSP_of_equiv`, `CyclicSieving.exhibitsCSP_of_mulEquiv`,
  `CyclicSieving.exhibitsCSP_const_one`.
* `CyclicSieving.orbitSumPoly`, `CyclicSieving.orbitSumPoly_mul_sub_one`,
  `CyclicSieving.orbitSumPoly_comp_X_pow`, `CyclicSieving.aeval_orbitSumPoly_primitiveRoot`,
  `CyclicSieving.X_pow_sub_one_dvd_iff_aeval_primitiveRoot`, `CyclicSieving.orbitSumPoly_mul_modEq`.
* `CyclicSieving.remCoeff`, `CyclicSieving.orbitCoeff`, `CyclicSieving.orbitCoeff_of_dvd_sub_sum`,
  `CyclicSieving.orbitCoeff_orbitSumPoly`, `CyclicSieving.orbitCoeff_top_nonneg_of_coeff_nonneg`.
* `CyclicSieving.exists_orbitSum_expansion_of_aeval_int`,
  `CyclicSieving.aeval_primitiveRoot_of_dvd_sub_orbitSum`,
  `CyclicSieving.moebius_sum_aeval_eq_mul_orbitCoeff`,
  `CyclicSieving.exists_mulAction_zmod_exhibitsCSP_iff`,
  `CyclicSieving.exists_mulAction_exhibitsCSP_iff`,
  `CyclicSieving.alexandersson_amini_witness`.
-/

public section

namespace CyclicSieving

open Polynomial Finset
open scoped ArithmeticFunction.Moebius

/-! ### Definition of the Cyclic Sieving Phenomenon -/

section Definition

/-- A triple `(X, C, f)` consisting of a type `X`, a group `C` acting on `X`, and a polynomial
`f : ℕ[X]` exhibits the **cyclic sieving phenomenon** if for every `c : C`, the cardinality of
the fixed-point set of `c` in `X` equals `f(exp(2 * π * I / orderOf c))`. -/
def ExhibitsCSP (X : Type*) (C : Type*) [Group C] [MulAction C X] (f : ℕ[X]) : Prop :=
  ∀ c : C,
    (Nat.card (MulAction.fixedBy X c) : ℂ) =
      Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (orderOf c : ℂ))) f

/-- Definitional expansion of `CyclicSieving.ExhibitsCSP`. -/
theorem exhibitsCSP_def (X : Type*) (C : Type*) [Group C] [MulAction C X] (f : ℕ[X]) :
    ExhibitsCSP X C f =
      ∀ c : C,
        (Nat.card (MulAction.fixedBy X c) : ℂ) =
          Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (orderOf c : ℂ))) f := by
  rfl

/-- Characterization of `CyclicSieving.ExhibitsCSP` at every group element. -/
@[simp, grind =]
theorem exhibitsCSP_iff {X : Type*} {C : Type*} [Group C] [MulAction C X] {f : ℕ[X]} :
    ExhibitsCSP X C f ↔
      ∀ c : C,
        (Nat.card (MulAction.fixedBy X c) : ℂ) =
          Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (orderOf c : ℂ))) f :=
  Iff.rfl

/-- Transporting a `C`-action along a bijection `e : X ≃ Y` preserves `ExhibitsCSP`. -/
theorem exhibitsCSP_of_equiv {X Y : Type*} {C : Type*} [Group C] [MulAction C X] {f : ℕ[X]}
    (e : X ≃ Y) (h : ExhibitsCSP X C f) :
    @ExhibitsCSP Y C _ (e.symm.mulAction C) f := by
  let _ : MulAction C Y := e.symm.mulAction C
  rw [exhibitsCSP_iff] at h ⊢
  intro c
  have hcard : Nat.card (@MulAction.fixedBy C Y _ (e.symm.mulAction C) c) =
      Nat.card (MulAction.fixedBy X c) := by
    refine Nat.card_congr
      { toFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, e.injective (by rw [e.apply_symm_apply]; exact hy)⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨e x, ?_⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _) }
    change e (c • e.symm (e x)) = e x
    rw [e.symm_apply_apply, hx]
  rw [hcard]
  exact h c

/-- Transporting a `MulAction` along a group isomorphism `φ : C₁ ≃* C₂` preserves `ExhibitsCSP`. -/
theorem exhibitsCSP_of_mulEquiv {X : Type*} {C₁ C₂ : Type*} [Group C₁] [Group C₂]
    [MulAction C₁ X] {f : ℕ[X]} (φ : C₁ ≃* C₂) (h : ExhibitsCSP X C₁ f) :
    @ExhibitsCSP X C₂ _ (MulAction.compHom X φ.symm.toMonoidHom) f := by
  let _ : MulAction C₂ X := MulAction.compHom X φ.symm.toMonoidHom
  rw [exhibitsCSP_iff] at h ⊢
  intro c
  have hord : orderOf c = orderOf (φ.symm c) := (MulEquiv.orderOf_eq φ.symm c).symm
  have hcard :
      Nat.card (@MulAction.fixedBy C₂ X _ (MulAction.compHom X φ.symm.toMonoidHom) c) =
        Nat.card (MulAction.fixedBy X (φ.symm c)) :=
    Nat.card_congr (Equiv.refl _)
  rw [hcard, hord]
  exact h (φ.symm c)

/-- Any group action on a singleton type exhibits the cyclic sieving phenomenon with `1`. -/
theorem exhibitsCSP_const_one (X : Type*) [Unique X] (C : Type*) [Group C]
    [MulAction C X] : ExhibitsCSP X C 1 := by
  rw [exhibitsCSP_iff]
  intro c
  let _ : Unique (MulAction.fixedBy X c) :=
    { default := ⟨default, Subsingleton.elim _ _⟩
      uniq := fun ⟨x, _⟩ ↦ Subtype.ext (Subsingleton.elim x default) }
  rw [Nat.card_unique]
  simp

end Definition

/-! ### Orbit-Sum Polynomials Modulo $m$ -/

section OrbitSumPoly

/-- The orbit-sum polynomial $\frac{q^m - 1}{q^{m / d} - 1} = \sum_{r = 0}^{d - 1} q^{r (m / d)}$
in $\mathbb{Z}[q]$. For $d \mid m$ and $m > 0$, this is the exact quotient of $q^m - 1$ by
$q^{m / d} - 1$. -/
noncomputable def orbitSumPoly (m d : ℕ) : ℤ[X] :=
  ∑ r ∈ Finset.range d, Polynomial.X ^ (r * (m / d))

/-- Definitional expansion of `CyclicSieving.orbitSumPoly`. -/
theorem orbitSumPoly_def (m d : ℕ) :
    orbitSumPoly m d = ∑ r ∈ Finset.range d, Polynomial.X ^ (r * (m / d)) := by
  rfl

/-- At $d = 1$, `orbitSumPoly m 1 = 1`. -/
@[simp, grind =]
theorem orbitSumPoly_one (m : ℕ) : orbitSumPoly m 1 = 1 := by
  simp [orbitSumPoly_def]

/-- At $d = 0$, `orbitSumPoly m 0 = 0`. -/
@[simp, grind =]
theorem orbitSumPoly_zero (m : ℕ) : orbitSumPoly m 0 = 0 := by
  simp [orbitSumPoly_def]

/-- Clearing the denominator: for $d \mid m$,
`orbitSumPoly m d * (X ^ (m / d) - 1) = X ^ m - 1` in $\mathbb{Z}[X]$. -/
theorem orbitSumPoly_mul_sub_one {m d : ℕ} (hd : d ∣ m) :
    orbitSumPoly m d * (Polynomial.X ^ (m / d) - 1) = Polynomial.X ^ m - 1 := by
  have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd
  have hsum : orbitSumPoly m d = ∑ r ∈ Finset.range d, (Polynomial.X ^ (m / d) : ℤ[X]) ^ r := by
    rw [orbitSumPoly_def]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
  rw [hsum, mul_comm, mul_geom_sum, ← pow_mul, mul_comm, hmul]

/-- Substitution law: if $d \mid m$ and $e \mid d$, then
`(orbitSumPoly d e).comp (X ^ (m / d)) = orbitSumPoly m e`. -/
theorem orbitSumPoly_comp_X_pow {m d e : ℕ} (hd : d ∣ m) (he : e ∣ d) :
    (orbitSumPoly d e).comp (Polynomial.X ^ (m / d)) = orbitSumPoly m e := by
  simp only [orbitSumPoly_def, Polynomial.sum_comp, Polynomial.X_pow_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← pow_mul]
  congr 1
  rcases eq_or_ne e 0 with rfl | he0
  · obtain rfl : d = 0 := zero_dvd_iff.mp he
    obtain rfl : m = 0 := zero_dvd_iff.mp hd
    simp
  · have hm_eq : m = (m / d) * (d / e) * e := by
      calc
        m = (m / d) * d := (Nat.div_mul_cancel hd).symm
        _ = (m / d) * ((d / e) * e) := by rw [Nat.div_mul_cancel he]
        _ = (m / d) * (d / e) * e := by ring
    have hdiv : m / e = (m / d) * (d / e) := by
      rw [congrArg (· / e) hm_eq, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero he0)]
    rw [hdiv]
    ring

/-- Evaluation of `orbitSumPoly m d` at $\omega^j$, where $\omega \in \mathbb{C}$ is a primitive
$m$-th root of unity ($m > 0$, $d \mid m$): it equals $d$ if $d \mid j$ and $0$ otherwise. -/
theorem aeval_orbitSumPoly_primitiveRoot {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) {ω : ℂ}
    (hω : IsPrimitiveRoot ω m) (j : ℕ) :
    Polynomial.aeval (ω ^ j) (orbitSumPoly m d) = if d ∣ j then (d : ℂ) else 0 := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd) hd_pos
  have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd
  split_ifs with hdj
  · rw [orbitSumPoly_def, map_sum]
    have hterm : ∀ r ∈ Finset.range d,
        Polynomial.aeval (ω ^ j) (Polynomial.X ^ (r * (m / d)) : ℤ[X]) = 1 := by
      intro r _
      rw [map_pow, Polynomial.aeval_X, ← pow_mul]
      obtain ⟨q, rfl⟩ := hdj
      have hm_eq : d * q * (r * (m / d)) = m * (q * r) := by
        calc
          d * q * (r * (m / d)) = (d * (m / d)) * (q * r) := by ring
          _ = m * (q * r) := by rw [hmul]
      rw [hm_eq, pow_mul, hω.pow_eq_one, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hne : (ω ^ j) ^ (m / d) - 1 ≠ 0 := fun hzero ↦ by
      have hpow : ω ^ (j * (m / d)) = 1 := by rw [pow_mul]; exact sub_eq_zero.mp hzero
      exact hdj ((Nat.mul_dvd_mul_iff_right hmd_pos).mp (hmul.symm ▸ hω.dvd_of_pow_eq_one _ hpow))
    have h := congrArg (Polynomial.aeval (ω ^ j)) (orbitSumPoly_mul_sub_one hd)
    simp only [map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X] at h
    have hj : (ω ^ j) ^ m - 1 = 0 := by
      rw [← pow_mul, mul_comm j m, pow_mul, hω.pow_eq_one, one_pow, sub_self]
    rw [hj] at h
    exact (mul_eq_zero.mp h).resolve_right hne

/-- The degree of `orbitSumPoly m d` is strictly less than `m` whenever `0 < m` and `d ∣ m`. -/
theorem natDegree_orbitSumPoly_lt {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) :
    (orbitSumPoly m d).natDegree < m := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd
  have hle : (orbitSumPoly m d).natDegree ≤ (d - 1) * (m / d) := by
    rw [orbitSumPoly_def]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r hr ↦ ?_)
    exact (Polynomial.natDegree_X_pow_le _).trans
      (Nat.mul_le_mul_right (m / d) (Nat.le_sub_one_of_lt (Finset.mem_range.mp hr)))
  have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd) hd_pos
  exact hle.trans_lt ((Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hd_pos Nat.zero_lt_one)
    hmd_pos).trans_eq hmul)

/-- Coefficient of `orbitSumPoly m d` at index `k`: when `0 < m` and `d ∣ m`, it is `1` if
`k < m` and `(m / d) ∣ k`, and `0` otherwise. -/
theorem coeff_orbitSumPoly {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) (k : ℕ) :
    (orbitSumPoly m d).coeff k = if k < m ∧ (m / d) ∣ k then 1 else 0 := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hmd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd) hd_pos
  have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd
  rw [orbitSumPoly_def]
  have hcsum : (∑ r ∈ Finset.range d, (Polynomial.X ^ (r * (m / d)) : ℤ[X])).coeff k =
      ∑ r ∈ Finset.range d, (Polynomial.X ^ (r * (m / d)) : ℤ[X]).coeff k := by
    induction Finset.range d using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha]
  rw [hcsum]
  simp only [Polynomial.coeff_X_pow]
  split_ifs with hk
  · obtain ⟨hkm, ⟨q, rfl⟩⟩ := hk
    have hq_lt : q < d := by
      by_contra hge
      push Not at hge
      have := (mul_comm d (m / d) ▸ hmul.symm).trans_le (Nat.mul_le_mul_left (m / d) hge)
      omega
    rw [Finset.sum_eq_single q]
    · simp [mul_comm]
    · intro r _ hrne
      exact ite_eq_right_iff.mpr fun heq ↦
        absurd (Nat.eq_of_mul_eq_mul_right hmd_pos (by linarith)) hrne
    · intro hnot; exact absurd (Finset.mem_range.mpr hq_lt) hnot
  · refine Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun heq ↦ absurd ⟨?_, ?_⟩ hk
    · rw [heq]
      exact (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hr) hmd_pos).trans_eq hmul
    · exact ⟨r, by rw [heq, mul_comm]⟩

/-- In `ℤ[X]`, divisibility by `X ^ m - 1` holds if and only if evaluation vanishes at every
power `ω ^ r` (`r < m`) of a primitive `m`-th root of unity `ω : ℂ`. -/
theorem X_pow_sub_one_dvd_iff_aeval_primitiveRoot {m : ℕ} (hm : 0 < m) {ω : ℂ}
    (hω : IsPrimitiveRoot ω m) (p : ℤ[X]) :
    (Polynomial.X ^ m - 1 : ℤ[X]) ∣ p ↔ ∀ r < m, Polynomial.aeval (ω ^ r) p = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ r _
    simp only [map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X]
    rw [← pow_mul, mul_comm r m, pow_mul, hω.pow_eq_one, one_pow, sub_self, zero_mul]
  · intro hroots
    have hmonic : (Polynomial.X ^ m - 1 : ℤ[X]).Monic := Polynomial.monic_X_pow_sub_C 1 hm.ne'
    let rem : ℤ[X] := p %ₘ (Polynomial.X ^ m - 1)
    have hdiv : p = (Polynomial.X ^ m - 1) * (p /ₘ (Polynomial.X ^ m - 1)) + rem := by
      rw [add_comm]
      exact (Polynomial.modByMonic_add_div p (Polynomial.X ^ m - 1)).symm
    have hrem_zero : rem = 0 := by
      have hdeg_lt : rem.degree < (m : WithBot ℕ) := by
        have h := Polynomial.degree_modByMonic_lt p hmonic
        rwa [← Polynomial.C_1, Polynomial.degree_X_pow_sub_C hm] at h
      have hmap_deg : (rem.map (Int.castRingHom ℂ)).degree < (m : WithBot ℕ) :=
        Polynomial.degree_map_le.trans_lt hdeg_lt
      have hroots_rem : ∀ r ∈ Finset.range m, (rem.map (Int.castRingHom ℂ)).IsRoot (ω ^ r) := by
        intro r hr
        rw [Polynomial.IsRoot.def, Polynomial.eval_map]
        have hsub : Polynomial.aeval (ω ^ r) (Polynomial.X ^ m - 1 : ℤ[X]) = 0 := by
          simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]
          rw [← pow_mul, mul_comm r m, pow_mul, hω.pow_eq_one, one_pow, sub_self]
        have h2 := congrArg (Polynomial.aeval (ω ^ r)) hdiv
        rw [map_add, map_mul, hsub, zero_mul, zero_add, hroots r (Finset.mem_range.mp hr)] at h2
        exact h2.symm
      by_contra hne
      have hmap_ne : rem.map (Int.castRingHom ℂ) ≠ 0 := fun h0 ↦
        hne (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h0))
      have hinj : Set.InjOn (fun r : ℕ ↦ ω ^ r) ↑(Finset.range m) := fun _ hr₁ _ hr₂ heq ↦
        hω.injOn_pow hr₁ hr₂ heq
      have hsub_roots :
          (Finset.range m).image (fun r ↦ ω ^ r) ⊆
            (rem.map (Int.castRingHom ℂ)).roots.toFinset := by
        intro z hz
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmap_ne).mpr (hroots_rem r hr))
      have hle_roots : m ≤ (rem.map (Int.castRingHom ℂ)).roots.card :=
        (by rw [Finset.card_image_of_injOn hinj, Finset.card_range] :
          m ≤ ((Finset.range m).image (fun r ↦ ω ^ r)).card).trans
          ((Finset.card_le_card hsub_roots).trans (Multiset.toFinset_card_le _))
      have hle_deg := Polynomial.card_roots' (rem.map (Int.castRingHom ℂ))
      have hnatdeg_lt := (Polynomial.natDegree_lt_iff_degree_lt hmap_ne).mpr hmap_deg
      omega
    exact ⟨p /ₘ (Polynomial.X ^ m - 1), by rwa [hrem_zero, add_zero] at hdiv⟩

/-- **Multiplicative congruence rule for orbit-sum polynomials**: for $d_1, d_2 \mid m$ ($m > 0$),
$\frac{q^m - 1}{q^{m / d_1} - 1} \cdot \frac{q^m - 1}{q^{m / d_2} - 1} \equiv
\gcd(d_1, d_2) \frac{q^m - 1}{q^{m / \mathrm{lcm}(d_1, d_2)} - 1} \pmod{q^m - 1}$. -/
theorem orbitSumPoly_mul_modEq {m d₁ d₂ : ℕ} (hm : 0 < m) (hd₁ : d₁ ∣ m) (hd₂ : d₂ ∣ m) :
    (Polynomial.X ^ m - 1 : ℤ[X]) ∣
      (orbitSumPoly m d₁ * orbitSumPoly m d₂ -
        Polynomial.C ((Nat.gcd d₁ d₂ : ℕ) : ℤ) * orbitSumPoly m (Nat.lcm d₁ d₂)) := by
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) m :=
    Complex.isPrimitiveRoot_exp m hm.ne'
  have hlcm : Nat.lcm d₁ d₂ ∣ m := Nat.lcm_dvd hd₁ hd₂
  rw [X_pow_sub_one_dvd_iff_aeval_primitiveRoot hm hω]
  intro r _
  simp only [map_sub, map_mul, map_natCast, aeval_orbitSumPoly_primitiveRoot hm hd₁ hω,
    aeval_orbitSumPoly_primitiveRoot hm hd₂ hω, aeval_orbitSumPoly_primitiveRoot hm hlcm hω]
  by_cases h1 : d₁ ∣ r
  · by_cases h2 : d₂ ∣ r
    · have hl : Nat.lcm d₁ d₂ ∣ r := Nat.lcm_dvd h1 h2
      simp only [h1, h2, hl, ↓reduceIte]
      have hglC : (Nat.gcd d₁ d₂ : ℂ) * (Nat.lcm d₁ d₂ : ℂ) = (d₁ : ℂ) * (d₂ : ℂ) := by
        exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
      rw [hglC, sub_self]
    · have hl : ¬ Nat.lcm d₁ d₂ ∣ r := fun h ↦ h2 ((Nat.dvd_lcm_right d₁ d₂).trans h)
      simp [h1, h2, hl]
  · have hl : ¬ Nat.lcm d₁ d₂ ∣ r := fun h ↦ h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
    simp [h1, hl]

end OrbitSumPoly

/-! ### Remainder and Orbit-Sum Coefficient Functionals -/

section OrbitCoeff

/-- The coefficient of $q^r$ in $f(q) \bmod (q^m - 1)$: the sum of coefficients of $f$ at indices
congruent to $r \pmod{m}$. -/
noncomputable def remCoeff (m : ℕ) (f : ℤ[X]) (r : ℕ) : ℤ :=
  ∑ i ∈ f.support.filter (fun i ↦ i % m = r), f.coeff i

/-- Definitional expansion of `CyclicSieving.remCoeff`. -/
theorem remCoeff_def (m : ℕ) (f : ℤ[X]) (r : ℕ) :
    remCoeff m f r = ∑ i ∈ f.support.filter (fun i ↦ i % m = r), f.coeff i := by
  rfl

/-- `remCoeff` of the zero polynomial vanishes. -/
@[simp, grind =]
theorem remCoeff_zero (m r : ℕ) : remCoeff m 0 r = 0 := by
  simp [remCoeff_def]

/-- Alternative expression of `remCoeff` summing over any `Finset.range N` containing
`f.support`. -/
theorem remCoeff_eq_sum_range {m N : ℕ} {f : ℤ[X]} (hN : ∀ i ∈ f.support, i < N) (r : ℕ) :
    remCoeff m f r = ∑ i ∈ (Finset.range N).filter (fun i ↦ i % m = r), f.coeff i := by
  rw [remCoeff_def]
  refine Finset.sum_subset (fun i hi ↦ ?_) fun i hi hnot ↦ ?_
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_range.mpr (hN i hi.1), hi.2⟩
  · rw [Finset.mem_filter] at hi hnot
    exact Polynomial.notMem_support_iff.mp fun hs ↦ hnot ⟨hs, hi.2⟩

/-- Additivity of `remCoeff` in the polynomial argument. -/
theorem remCoeff_add (m : ℕ) (f g : ℤ[X]) (r : ℕ) :
    remCoeff m (f + g) r = remCoeff m f r + remCoeff m g r := by
  let N := max (f.natDegree + 1) (g.natDegree + 1)
  have hf : ∀ i ∈ f.support, i < N := fun i hi ↦
    ((Polynomial.le_natDegree_of_mem_supp i hi).trans_lt (Nat.lt_succ_self _)).trans_le
      (le_max_left _ _)
  have hg : ∀ i ∈ g.support, i < N := fun i hi ↦
    ((Polynomial.le_natDegree_of_mem_supp i hi).trans_lt (Nat.lt_succ_self _)).trans_le
      (le_max_right _ _)
  have hfg : ∀ i ∈ (f + g).support, i < N := fun i hi ↦
    (Finset.mem_union.mp (Polynomial.support_add hi)).elim (hf i) (hg i)
  rw [remCoeff_eq_sum_range hfg, remCoeff_eq_sum_range hf, remCoeff_eq_sum_range hg,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Polynomial.coeff_add f g i

/-- Negation linearity of `remCoeff`. -/
theorem remCoeff_neg (m : ℕ) (f : ℤ[X]) (r : ℕ) :
    remCoeff m (-f) r = -remCoeff m f r := by
  have h := remCoeff_add m f (-f) r
  rw [add_neg_cancel, remCoeff_zero] at h
  linarith

/-- Subtraction linearity of `remCoeff`. -/
theorem remCoeff_sub (m : ℕ) (f g : ℤ[X]) (r : ℕ) :
    remCoeff m (f - g) r = remCoeff m f r - remCoeff m g r := by
  rw [sub_eq_add_neg, remCoeff_add, remCoeff_neg, sub_eq_add_neg]

/-- Scalar linearity of `remCoeff`. -/
theorem remCoeff_C_mul (m : ℕ) (c : ℤ) (f : ℤ[X]) (r : ℕ) :
    remCoeff m (Polynomial.C c * f) r = c * remCoeff m f r := by
  have hf : ∀ i ∈ f.support, i < f.natDegree + 1 := fun i hi ↦
    (Polynomial.le_natDegree_of_mem_supp i hi).trans_lt (Nat.lt_succ_self _)
  have hcf : ∀ i ∈ (Polynomial.C c * f).support, i < f.natDegree + 1 := fun i hi ↦
    hf i (Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul
      (Polynomial.coeff_C_mul f ▸ Polynomial.mem_support_iff.mp hi)))
  rw [remCoeff_eq_sum_range hcf, remCoeff_eq_sum_range hf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Polynomial.coeff_C_mul f

/-- Finite-sum linearity of `remCoeff`. -/
theorem remCoeff_sum {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → ℤ[X]) (r : ℕ) :
    remCoeff m (∑ i ∈ s, f i) r = ∑ i ∈ s, remCoeff m (f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, remCoeff_add, ih]

private theorem remCoeff_X_pow_mul (m : ℕ) (f : ℤ[X]) (r : ℕ) :
    remCoeff m (Polynomial.X ^ m * f) r = remCoeff m f r := by
  refine Polynomial.induction_on' f (fun p q hp hq ↦ ?_) fun n a ↦ ?_
  · rw [mul_add, remCoeff_add, remCoeff_add, hp, hq]
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have hmul : (Polynomial.X ^ m : ℤ[X]) * Polynomial.monomial n a =
          Polynomial.monomial (n + m) a := by
        rw [← Polynomial.monomial_one_right_eq_X_pow, Polynomial.monomial_mul_monomial, one_mul,
          add_comm]
      rw [hmul, remCoeff_def, remCoeff_def, Polynomial.support_monomial _ ha,
        Polynomial.support_monomial _ ha]
      simp only [Finset.filter_singleton, Nat.add_mod_right]
      split_ifs <;> simp [Polynomial.coeff_monomial]

/-- Multiples of `X ^ m - 1` have zero `remCoeff`. -/
theorem remCoeff_X_pow_sub_one_mul (m : ℕ) (q : ℤ[X]) (r : ℕ) :
    remCoeff m ((Polynomial.X ^ m - 1) * q) r = 0 := by
  rw [sub_mul, one_mul, remCoeff_sub, remCoeff_X_pow_mul, sub_self]

/-- `remCoeff m f r` is invariant under congruence modulo `X ^ m - 1`. -/
theorem remCoeff_eq_of_dvd_sub {m : ℕ} {f g : ℤ[X]}
    (h : (Polynomial.X ^ m - 1 : ℤ[X]) ∣ (f - g)) (r : ℕ) :
    remCoeff m f r = remCoeff m g r := by
  obtain ⟨q, hq⟩ := h
  have hsub : remCoeff m (f - g) r = 0 := by rw [hq, remCoeff_X_pow_sub_one_mul]
  rw [remCoeff_sub] at hsub
  linarith

/-- For a polynomial of degree `< m` and `r < m`, `remCoeff m f r = f.coeff r`. -/
theorem remCoeff_of_natDegree_lt {m : ℕ} {f : ℤ[X]} (hdeg : f.natDegree < m) {r : ℕ}
    (hr : r < m) : remCoeff m f r = f.coeff r := by
  have hN : ∀ i ∈ f.support, i < m := fun i hi ↦
    (Polynomial.le_natDegree_of_mem_supp i hi).trans_lt hdeg
  rw [remCoeff_eq_sum_range hN]
  have hfilt : (Finset.range m).filter (fun i ↦ i % m = r) = {r} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun ⟨hi, hmod⟩ ↦ by rwa [Nat.mod_eq_of_lt hi] at hmod,
      fun h ↦ by subst h; exact ⟨hr, Nat.mod_eq_of_lt hr⟩⟩
  rw [hfilt, Finset.sum_singleton]

/-- Remainder coefficient of `orbitSumPoly m b` at `e % m` (for `0 < m` and `b ∣ m`): equals `1`
if `(m / b) ∣ e` and `0` otherwise. -/
theorem remCoeff_orbitSumPoly {m b : ℕ} (hm : 0 < m) (hb : b ∣ m) (e : ℕ) :
    remCoeff m (orbitSumPoly m b) (e % m) = if (m / b) ∣ e then 1 else 0 := by
  have hlt : e % m < m := Nat.mod_lt e hm
  have hmd : m / b ∣ m := Nat.div_dvd_of_dvd hb
  rw [remCoeff_of_natDegree_lt (natDegree_orbitSumPoly_lt hm hb) hlt,
    coeff_orbitSumPoly hm hb (e % m)]
  have hiff : (e % m < m ∧ (m / b) ∣ e % m) ↔ (m / b) ∣ e :=
    ⟨fun ⟨_, hdvd⟩ ↦ (Nat.div_add_mod e m) ▸ dvd_add (dvd_mul_of_dvd_left hmd _) hdvd,
      fun hdvd ↦ ⟨hlt, (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hmd (e / m))).mpr
        ((Nat.mod_add_div e m).symm ▸ hdvd)⟩⟩
  simp [hiff]

/-- The canonical orbit-sum coefficient of $\frac{q^m - 1}{q^{m / d} - 1}$ in
$f(q) \bmod (q^m - 1)$, defined over $\mathbb{Z}$ via Möbius inversion modulo $q^m - 1$. -/
noncomputable def orbitCoeff (m d : ℕ) (f : ℤ[X]) : ℤ :=
  if d ∣ m then
    ∑ x ∈ (m / d).divisorsAntidiagonal, (μ x.1 : ℤ) * remCoeff m f (x.2 % m)
  else 0

/-- Definitional expansion of `CyclicSieving.orbitCoeff`. -/
theorem orbitCoeff_def (m d : ℕ) (f : ℤ[X]) :
    orbitCoeff m d f =
      if d ∣ m then
        ∑ x ∈ (m / d).divisorsAntidiagonal, (μ x.1 : ℤ) * remCoeff m f (x.2 % m)
      else 0 := by
  rfl

/-- `orbitCoeff` of the zero polynomial vanishes. -/
@[simp, grind =]
theorem orbitCoeff_zero (m d : ℕ) : orbitCoeff m d 0 = 0 := by
  simp [orbitCoeff_def]

/-- Additivity of `orbitCoeff`. -/
theorem orbitCoeff_add (m d : ℕ) (f g : ℤ[X]) :
    orbitCoeff m d (f + g) = orbitCoeff m d f + orbitCoeff m d g := by
  simp only [orbitCoeff_def]
  split_ifs
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [remCoeff_add, mul_add]
  · simp

/-- Negation linearity of `orbitCoeff`. -/
theorem orbitCoeff_neg (m d : ℕ) (f : ℤ[X]) :
    orbitCoeff m d (-f) = -orbitCoeff m d f := by
  simp only [orbitCoeff_def]
  split_ifs
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [remCoeff_neg, mul_neg]
  · simp

/-- Subtraction linearity of `orbitCoeff`. -/
theorem orbitCoeff_sub (m d : ℕ) (f g : ℤ[X]) :
    orbitCoeff m d (f - g) = orbitCoeff m d f - orbitCoeff m d g := by
  rw [sub_eq_add_neg, orbitCoeff_add, orbitCoeff_neg, sub_eq_add_neg]

/-- Scalar linearity of `orbitCoeff`. -/
theorem orbitCoeff_C_mul (m d : ℕ) (c : ℤ) (f : ℤ[X]) :
    orbitCoeff m d (Polynomial.C c * f) = c * orbitCoeff m d f := by
  simp only [orbitCoeff_def]
  split_ifs
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [remCoeff_C_mul]; ring
  · simp

/-- Finite-sum linearity of `orbitCoeff`. -/
theorem orbitCoeff_sum {ι : Type*} (s : Finset ι) (m d : ℕ) (f : ι → ℤ[X]) :
    orbitCoeff m d (∑ i ∈ s, f i) = ∑ i ∈ s, orbitCoeff m d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, orbitCoeff_add, ih]

/-- `orbitCoeff m d` is invariant modulo `X ^ m - 1`. -/
theorem orbitCoeff_eq_of_dvd_sub {m d : ℕ} {f g : ℤ[X]}
    (h : (Polynomial.X ^ m - 1 : ℤ[X]) ∣ (f - g)) :
    orbitCoeff m d f = orbitCoeff m d g := by
  simp only [orbitCoeff_def]
  split_ifs
  · exact Finset.sum_congr rfl fun x _ ↦ by rw [remCoeff_eq_of_dvd_sub h]
  · rfl

/-- On any representation
$f \equiv \sum_{b \mid m} a_b \frac{q^m - 1}{q^{m / b} - 1} \pmod{q^m - 1}$,
`orbitCoeff m d f` recovers the unique coefficient $a_d$ for every $d \mid m$. -/
theorem orbitCoeff_of_dvd_sub_sum {m : ℕ} (hm : 0 < m) {f : ℤ[X]} {a : ℕ → ℤ}
    (h : (Polynomial.X ^ m - 1 : ℤ[X]) ∣
      (f - ∑ b ∈ m.divisors, Polynomial.C (a b) * orbitSumPoly m b))
    {d : ℕ} (hd : d ∣ m) :
    orbitCoeff m d f = a d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hg_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd) hd_pos
  have hmob := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (R := ℤ)
    (f := fun u ↦ a (m / u)) (g := fun e ↦ remCoeff m f (e % m))
    {e | e ∣ m} (fun _ _ hmn hn ↦ hmn.trans hn)).mp
  have hsum : ∀ e > 0, e ∣ m → ∑ u ∈ e.divisors, a (m / u) = remCoeff m f (e % m) := by
    intro e _ he
    rw [remCoeff_eq_of_dvd_sub h, remCoeff_sum]
    have h1 :
        ∑ b ∈ m.divisors, remCoeff m (Polynomial.C (a b) * orbitSumPoly m b) (e % m) =
          ∑ b ∈ m.divisors.filter (fun b ↦ (m / b) ∣ e), a b := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [remCoeff_C_mul, remCoeff_orbitSumPoly hm (Nat.dvd_of_mem_divisors hb) e]
      split_ifs <;> simp
    rw [h1]
    refine Finset.sum_bij (fun u _ ↦ m / u) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro u hu
      have hu_dvd_m : u ∣ m := (Nat.dvd_of_mem_divisors hu).trans he
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hu_dvd_m, hm.ne'⟩,
        by rw [Nat.div_div_self hu_dvd_m hm.ne']; exact Nat.dvd_of_mem_divisors hu⟩
    · intro u₁ hu₁ u₂ hu₂ hdiv
      have h1' : u₁ ∣ m := (Nat.dvd_of_mem_divisors hu₁).trans he
      have h2' : u₂ ∣ m := (Nat.dvd_of_mem_divisors hu₂).trans he
      have h3 : m / (m / u₁) = m / (m / u₂) := congrArg (m / ·) hdiv
      rwa [Nat.div_div_self h1' hm.ne', Nat.div_div_self h2' hm.ne'] at h3
    · intro b hb
      rw [Finset.mem_filter, Nat.mem_divisors] at hb
      exact ⟨m / b, Nat.mem_divisors.mpr ⟨hb.2, (Nat.pos_of_dvd_of_pos he hm).ne'⟩,
        Nat.div_div_self hb.1.1 hm.ne'⟩
  have hres := hmob hsum (m / d) hg_pos (Nat.div_dvd_of_dvd hd)
  rw [Nat.div_div_self hd hm.ne'] at hres
  rw [orbitCoeff_def, ite_eq_left_iff.mpr fun h0 ↦ absurd hd h0]
  simpa using hres

/-- Kronecker-delta evaluation of `orbitCoeff` on the orbit-sum basis. -/
theorem orbitCoeff_orbitSumPoly {m b d : ℕ} (hm : 0 < m) (hb : b ∣ m) (hd : d ∣ m) :
    orbitCoeff m d (orbitSumPoly m b) = if d = b then 1 else 0 := by
  have hrep : (Polynomial.X ^ m - 1 : ℤ[X]) ∣
      (orbitSumPoly m b -
        ∑ t ∈ m.divisors, Polynomial.C (if t = b then (1 : ℤ) else 0) * orbitSumPoly m t) := by
    have hsum :
        ∑ t ∈ m.divisors, Polynomial.C (if t = b then (1 : ℤ) else 0) * orbitSumPoly m t =
          orbitSumPoly m b := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro t _ ht; simp [ht]
      · intro hnot; exact absurd (Nat.mem_divisors.mpr ⟨hb, hm.ne'⟩) hnot
    rw [hsum, sub_self]
    exact dvd_zero _
  exact orbitCoeff_of_dvd_sub_sum hm hrep hd

/-- Orbit-sum coefficient of a constant polynomial `Polynomial.C c`: equals `c` at `d = 1` and `0`
for `d > 1`. -/
theorem orbitCoeff_C {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) (c : ℤ) :
    orbitCoeff m d (Polynomial.C c) = if d = 1 then c else 0 := by
  have h1 : Polynomial.C c = Polynomial.C c * orbitSumPoly m 1 := by simp
  rw [h1, orbitCoeff_C_mul, orbitCoeff_orbitSumPoly hm (one_dvd m) hd]
  split_ifs <;> ring

/-- **Top coefficient nonnegativity**: if $f \in \mathbb{Z}[q]$ has all coefficients nonnegative
and $m > 0$, then `0 ≤ orbitCoeff m m f`. -/
theorem orbitCoeff_top_nonneg_of_coeff_nonneg {m : ℕ} (hm : 0 < m) {f : ℤ[X]}
    (hcoeff : ∀ n : ℕ, 0 ≤ f.coeff n) :
    0 ≤ orbitCoeff m m f := by
  rw [orbitCoeff_def, ite_eq_left_iff.mpr fun h0 ↦ absurd dvd_rfl h0, Nat.div_self hm]
  simp only [Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
    ArithmeticFunction.moebius_apply_one, one_mul, remCoeff_def]
  exact Finset.sum_nonneg fun i _ ↦ hcoeff i

end OrbitCoeff

/-! ### Root-of-Unity Integrality, Möbius Inversion, and the Alexandersson–Amini Criterion -/

section AlexanderssonAmini

private lemma aeval_map_intCast_rat (p : ℤ[X]) (z : ℂ) :
    Polynomial.aeval z (p.map (Int.castRingHom ℚ)) = Polynomial.aeval z p := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_map]; congr 1

private lemma aeval_map_natCast_int (p : ℕ[X]) (z : ℂ) :
    Polynomial.aeval z (p.map (Nat.castRingHom ℤ)) = Polynomial.aeval z p := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_map]; congr 1

private theorem aeval_pow_eq_aeval_gcd_of_rat {m : ℕ} (hm : 0 < m) {ω : ℂ}
    (hω : IsPrimitiveRoot ω m) (f : ℤ[X]) (k : ℕ) {q : ℚ}
    (hq : Polynomial.aeval (ω ^ Nat.gcd m k) f = (q : ℂ)) :
    Polynomial.aeval (ω ^ k) f = (q : ℂ) := by
  set g := Nat.gcd m k
  set r := m / g
  have hg_dvd : g ∣ m := Nat.gcd_dvd_left m k
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd hm
  have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hm hg_dvd) hg_pos
  have hprim_g : IsPrimitiveRoot (ω ^ g) r := hω.pow hm (Nat.mul_div_cancel' hg_dvd).symm
  have hcop : Nat.Coprime (k / g) r := by
    have hgcd_pos : 0 < k.gcd m := by rw [Nat.gcd_comm]; exact hg_pos
    simpa [Nat.gcd_comm k m] using Nat.coprime_div_gcd_div_gcd (m := k) (n := m) hgcd_pos
  have hprim_k : IsPrimitiveRoot (ω ^ k) r := by
    rw [(Nat.mul_div_cancel' (Nat.gcd_dvd_right m k)).symm, pow_mul]
    exact hprim_g.pow_of_coprime (k / g) hcop
  let P : ℚ[X] := f.map (Int.castRingHom ℚ) - Polynomial.C q
  have hP_root_g : Polynomial.aeval (ω ^ g) P = 0 := by
    simp only [P, map_sub, aeval_map_intCast_rat, Polynomial.aeval_C, hq]
    change (q : ℂ) - (algebraMap ℚ ℂ) q = 0; simp
  have hdvd : Polynomial.cyclotomic r ℚ ∣ P :=
    Polynomial.cyclotomic_eq_minpoly_rat hprim_g hr_pos ▸ minpoly.dvd ℚ (ω ^ g) hP_root_g
  obtain ⟨Q, hQ⟩ := hdvd
  have hP_root_k : Polynomial.aeval (ω ^ k) P = 0 := by
    have hcyc : Polynomial.aeval (ω ^ k) (Polynomial.cyclotomic r ℚ) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hprim_k.isRoot_cyclotomic hr_pos
    rw [hQ, map_mul, hcyc, zero_mul]
  simp only [P, map_sub, aeval_map_intCast_rat, Polynomial.aeval_C] at hP_root_k
  simpa using sub_eq_zero.mp hP_root_k

/-- Any integer polynomial $f \in \mathbb{Z}[q]$ taking integer values at $\omega^j$ for every
$j \mid m$ (where $\omega \in \mathbb{C}$ is a primitive $m$-th root of unity, $m > 0$) is
congruent modulo $q^m - 1$ to its canonical integer orbit-sum expansion. -/
theorem exists_orbitSum_expansion_of_aeval_int {m : ℕ} (hm : 0 < m) {ω : ℂ}
    (hω : IsPrimitiveRoot ω m) {f : ℤ[X]}
    (hval : ∀ j ∈ m.divisors, ∃ n : ℤ, Polynomial.aeval (ω ^ j) f = (n : ℂ)) :
    (Polynomial.X ^ m - 1 : ℤ[X]) ∣
      (f - ∑ d ∈ m.divisors, Polynomial.C (orbitCoeff m d f) * orbitSumPoly m d) := by
  classical
  let N : ℕ → ℤ := fun j ↦ if hj : j ∈ m.divisors then (hval j hj).choose else 0
  have hN : ∀ j ∈ m.divisors, Polynomial.aeval (ω ^ j) f = (N j : ℂ) := fun j hj ↦ by
    dsimp only [N]
    rw [dite_eq_left hj]
    exact (hval j hj).choose_spec
  let b : ℕ → ℤ := fun d ↦
    ((m / d : ℕ) : ℤ) * ∑ x ∈ d.divisorsAntidiagonal, (μ x.1 : ℤ) * N x.2
  have hsum_b : ∀ j ∈ m.divisors, ∑ d ∈ j.divisors, (d : ℤ) * b d = (m : ℤ) * N j := by
    have hmob := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (R := ℤ)
      (f := fun d ↦ (d : ℤ) * b d) (g := fun j ↦ (m : ℤ) * N j)
      {j | j ∣ m} (fun _ _ hmn hn ↦ hmn.trans hn)).mpr
    refine fun j hj ↦ hmob (fun d _ hd ↦ ?_) j
      (Nat.pos_of_mem_divisors hj) (Nat.dvd_of_mem_divisors hj)
    have hmul : (d : ℤ) * ((m / d : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hd
    simp only [b, ← mul_assoc, hmul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [Int.cast_id]; ring
  let G : ℤ[X] := ∑ d ∈ m.divisors, Polynomial.C (b d) * orbitSumPoly m d
  have hdvd_m : (Polynomial.X ^ m - 1 : ℤ[X]) ∣ (Polynomial.C (m : ℤ) * f - G) := by
    rw [X_pow_sub_one_dvd_iff_aeval_primitiveRoot hm hω]
    intro k _
    have hgcd_mem : Nat.gcd m k ∈ m.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m k, hm.ne'⟩
    have hf_k : Polynomial.aeval (ω ^ k) f = (N (Nat.gcd m k) : ℂ) :=
      aeval_pow_eq_aeval_gcd_of_rat hm hω f k (q := (N (Nat.gcd m k) : ℚ))
        (by simpa using hN _ hgcd_mem)
    have hG_k : Polynomial.aeval (ω ^ k) G = ((m : ℤ) * N (Nat.gcd m k) : ℂ) := by
      simp only [G, map_sum, map_mul, Polynomial.aeval_C]
      have halg : ∀ z : ℤ, algebraMap ℤ ℂ z = (z : ℂ) := fun _ ↦ rfl
      simp only [halg]
      have hterm : ∀ d ∈ m.divisors,
          (b d : ℂ) * Polynomial.aeval (ω ^ k) (orbitSumPoly m d) =
            if d ∣ k then ((d : ℤ) * b d : ℂ) else 0 := fun d hd ↦ by
        rw [aeval_orbitSumPoly_primitiveRoot hm (Nat.dvd_of_mem_divisors hd) hω]
        split_ifs <;> push_cast <;> ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : m.divisors.filter (fun d ↦ d ∣ k) = (Nat.gcd m k).divisors := by
        ext d
        have hne : Nat.gcd m k ≠ 0 := fun h0 ↦ hm.ne' (Nat.eq_zero_of_gcd_eq_zero_left h0)
        simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hne, hm.ne']
      rw [hfilt]
      simp_rw [← Int.cast_mul]
      rw [← Int.cast_sum, hsum_b _ hgcd_mem]
    simp [map_sub, map_mul, hf_k, hG_k]
  have hG_eq : G = Polynomial.C (m : ℤ) *
      ∑ d ∈ m.divisors, Polynomial.C (orbitCoeff m d f) * orbitSumPoly m d := by
    simp only [G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hb_eq := (orbitCoeff_C_mul m d m f).symm.trans
      (orbitCoeff_of_dvd_sub_sum hm hdvd_m (Nat.dvd_of_mem_divisors hd))
    rw [← hb_eq, map_mul, mul_assoc]
  rw [hG_eq, ← mul_sub, X_pow_sub_one_dvd_iff_aeval_primitiveRoot hm hω] at hdvd_m
  rw [X_pow_sub_one_dvd_iff_aeval_primitiveRoot hm hω]
  intro r hr
  have h0 := hdvd_m r hr
  rw [map_mul, Polynomial.aeval_C] at h0
  have hmC : algebraMap ℤ ℂ (m : ℤ) = (m : ℂ) := rfl
  rw [hmC] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

/-- Evaluation at $\omega^j$ ($\omega$ a primitive $m$-th root of unity) of a polynomial congruent
modulo $q^m - 1$ to its orbit-sum expansion:
$f(\omega^j) = \sum_{b \mid \gcd(m, j)} b \cdot \mathrm{orbitCoeff}(m, b, f)$. -/
theorem aeval_primitiveRoot_of_dvd_sub_orbitSum {m : ℕ} (hm : 0 < m) {f : ℤ[X]}
    (hf : (Polynomial.X ^ m - 1 : ℤ[X]) ∣
      (f - ∑ d ∈ m.divisors, Polynomial.C (orbitCoeff m d f) * orbitSumPoly m d))
    {ω : ℂ} (hω : IsPrimitiveRoot ω m) (j : ℕ) :
    Polynomial.aeval (ω ^ j) f =
      ∑ b ∈ (Nat.gcd m j).divisors, (b : ℂ) * (orbitCoeff m b f : ℂ) := by
  obtain ⟨q, hq⟩ := hf
  have h1 := congrArg (Polynomial.aeval (ω ^ j)) hq
  simp only [map_sub, map_sum, map_mul, map_pow, map_one, Polynomial.aeval_X, eq_intCast] at h1
  rw [← pow_mul, mul_comm j m, pow_mul, hω.pow_eq_one, one_pow, sub_self, zero_mul] at h1
  rw [sub_eq_zero.mp h1]
  have hfilt :
      ∑ x ∈ m.divisors, Polynomial.aeval (ω ^ j) (Polynomial.C (orbitCoeff m x f)) *
          Polynomial.aeval (ω ^ j) (orbitSumPoly m x) =
        ∑ b ∈ m.divisors.filter (fun b ↦ b ∣ j), (b : ℂ) * (orbitCoeff m b f : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Polynomial.aeval_C, eq_intCast,
      aeval_orbitSumPoly_primitiveRoot hm (Nat.dvd_of_mem_divisors hb) hω]
    split_ifs <;> ring
  change ∑ x ∈ m.divisors, Polynomial.aeval (ω ^ j) (Polynomial.C (orbitCoeff m x f)) *
      Polynomial.aeval (ω ^ j) (orbitSumPoly m x) = _
  rw [hfilt]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext b
  have hgcd_ne : Nat.gcd m j ≠ 0 := fun h0 ↦ hm.ne' (Nat.eq_zero_of_gcd_eq_zero_left h0)
  simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hgcd_ne, hm.ne']

/-- **Möbius inversion for orbit-sum coefficients**: for $f \in \mathbb{Z}[q]$ congruent modulo
$q^m - 1$ ($m > 0$) to its orbit-sum expansion, any primitive $m$-th root of unity
$\omega \in \mathbb{C}$, and any divisor $d \mid m$,
$\sum_{j \mid d} \mu(d / j) f(\omega^j) = d \cdot \mathrm{orbitCoeff}(m, d, f)$. -/
theorem moebius_sum_aeval_eq_mul_orbitCoeff {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) {f : ℤ[X]}
    (hf : (Polynomial.X ^ m - 1 : ℤ[X]) ∣
      (f - ∑ b ∈ m.divisors, Polynomial.C (orbitCoeff m b f) * orbitSumPoly m b))
    {ω : ℂ} (hω : IsPrimitiveRoot ω m) :
    ∑ j ∈ d.divisors, ((μ (d / j) : ℤ) : ℂ) * Polynomial.aeval (ω ^ j) f =
      (d : ℂ) * (orbitCoeff m d f : ℂ) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hmob := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (R := ℂ)
    (f := fun b ↦ (b : ℂ) * (orbitCoeff m b f : ℂ))
    (g := fun j ↦ Polynomial.aeval (ω ^ j) f)
    {j | j ∣ m} (fun _ _ hmn hn ↦ hmn.trans hn)).mp
  have hsum : ∀ j > 0, j ∣ m →
      ∑ b ∈ j.divisors, (b : ℂ) * (orbitCoeff m b f : ℂ) = Polynomial.aeval (ω ^ j) f :=
    fun j _ hj ↦ by rw [aeval_primitiveRoot_of_dvd_sub_orbitSum hm hf hω j, Nat.gcd_eq_right hj]
  have hres := hmob hsum d hd_pos hd
  rwa [Nat.sum_divisorsAntidiagonal'
    (f := fun x y ↦ ((μ x : ℤ) : ℂ) * Polynomial.aeval (ω ^ y) f)] at hres

private instance instNeZeroMemDivisors {m : ℕ} (d : m.divisors) : NeZero d.1 :=
  ⟨(Nat.pos_of_mem_divisors d.2).ne'⟩

private abbrev OrbitModel (m : ℕ) (a : ℕ → ℕ) : Type :=
  Σ d : m.divisors, Fin (a d.1) × ZMod d.1

private instance instMulActionOrbitModel (m : ℕ) (a : ℕ → ℕ) :
    MulAction (Multiplicative (ZMod m)) (OrbitModel m a) where
  smul c x := ⟨x.1, x.2.1,
    ZMod.castHom (Nat.dvd_of_mem_divisors x.1.2) (ZMod x.1.1) (Multiplicative.toAdd c) + x.2.2⟩
  one_smul x := by
    rcases x with ⟨d, i, z⟩
    change (⟨d, i, ZMod.castHom (Nat.dvd_of_mem_divisors d.2) (ZMod d.1) 0 + z⟩ :
      OrbitModel m a) = ⟨d, i, z⟩
    simp only [map_zero, zero_add]
  mul_smul c₁ c₂ x := by
    rcases x with ⟨d, i, z⟩
    change (⟨d, i, ZMod.castHom (Nat.dvd_of_mem_divisors d.2) (ZMod d.1)
      (Multiplicative.toAdd (c₁ * c₂)) + z⟩ : OrbitModel m a) =
      ⟨d, i, ZMod.castHom (Nat.dvd_of_mem_divisors d.2) (ZMod d.1) (Multiplicative.toAdd c₁) +
        (ZMod.castHom (Nat.dvd_of_mem_divisors d.2) (ZMod d.1) (Multiplicative.toAdd c₂) + z)⟩
    simp only [toAdd_mul, map_add, add_assoc]

private theorem card_orbitModel (m : ℕ) (a : ℕ → ℕ) :
    Fintype.card (OrbitModel m a) = ∑ d ∈ m.divisors, a d * d := by
  rw [Fintype.card_sigma, ← Finset.sum_attach m.divisors (fun d ↦ a d * d)]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]

private theorem card_fixedBy_orbitModel {m : ℕ} (hm : 0 < m) (a : ℕ → ℕ)
    (c : Multiplicative (ZMod m)) :
    Nat.card (MulAction.fixedBy (OrbitModel m a) c) =
      ∑ d ∈ (Nat.gcd m (Multiplicative.toAdd c).val).divisors, a d * d := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let k : ℕ := (Multiplicative.toAdd c).val
  have hmem_fix : ∀ x : OrbitModel m a, c • x = x ↔ x.1.1 ∣ k := by
    rintro ⟨d, i, z⟩
    change (⟨d, i, ZMod.castHom (Nat.dvd_of_mem_divisors d.2) (ZMod d.1)
      (Multiplicative.toAdd c) + z⟩ : OrbitModel m a) = ⟨d, i, z⟩ ↔ d.1 ∣ k
    have hc : Multiplicative.toAdd c = (k : ZMod m) := (ZMod.natCast_zmod_val _).symm
    rw [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, eq_self_iff_true, true_and,
      eq_self_iff_true, true_and, add_eq_right, hc, map_natCast, ZMod.natCast_eq_zero_iff]
  let hbij : MulAction.fixedBy (OrbitModel m a) c ≃
      Σ d : {d : ℕ // d ∈ m.divisors.filter (fun d ↦ d ∣ k)}, Fin (a d.1) × ZMod d.1 :=
    { toFun := fun ⟨⟨d, p⟩, hfix⟩ ↦
        ⟨⟨d.1, Finset.mem_filter.mpr ⟨d.2, (hmem_fix ⟨d, p⟩).mp hfix⟩⟩, p⟩
      invFun := fun ⟨⟨d, hdk⟩, p⟩ ↦
        ⟨⟨⟨d, (Finset.mem_filter.mp hdk).1⟩, p⟩,
          (hmem_fix ⟨⟨d, (Finset.mem_filter.mp hdk).1⟩, p⟩).mpr (Finset.mem_filter.mp hdk).2⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let _ : ∀ d : {d : ℕ // d ∈ m.divisors.filter (fun d ↦ d ∣ k)}, NeZero d.1 :=
    fun d ↦ ⟨(Nat.pos_of_mem_divisors (Finset.mem_filter.mp d.2).1).ne'⟩
  rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum1 :
      (∑ d : {d : ℕ // d ∈ m.divisors.filter (fun d ↦ d ∣ k)},
          Fintype.card (Fin (a d.1) × ZMod d.1)) =
        ∑ d : {d : ℕ // d ∈ m.divisors.filter (fun d ↦ d ∣ k)}, a d.1 * d.1 := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  rw [hsum1, Finset.sum_coe_sort (m.divisors.filter (fun d ↦ d ∣ k)) (fun d ↦ a d * d)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext d
  have hgcd_ne : Nat.gcd m k ≠ 0 := fun h0 ↦ hm.ne' (Nat.eq_zero_of_gcd_eq_zero_left h0)
  simp [k, Nat.mem_divisors, Nat.dvd_gcd_iff, hgcd_ne, hm.ne']

private theorem orderOf_multiplicative_zmod {m : ℕ} (hm : 0 < m) (c : Multiplicative (ZMod m)) :
    orderOf c = m / Nat.gcd m (Multiplicative.toAdd c).val := by
  let _ : NeZero m := ⟨hm.ne'⟩
  change addOrderOf (Multiplicative.toAdd c) = _
  conv_lhs => rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd c)]
  exact ZMod.addOrderOf_coe _ hm.ne'

private theorem exp_div_div_gcd_eq_pow {m g : ℕ} (hm : 0 < m) (hg : g ∣ m) :
    Complex.exp (2 * Real.pi * Complex.I / ((m / g : ℕ) : ℂ)) =
      (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) ^ g := by
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg hm
  rw [← Complex.exp_nat_mul]
  congr 1
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmdC : ((m / g : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hm hg) hg_pos).ne'
  have hmulC : ((m / g : ℕ) : ℂ) * (g : ℂ) = (m : ℂ) := by exact_mod_cast Nat.div_mul_cancel hg
  field_simp
  exact hmulC.symm

/-- **Alexandersson–Amini cyclic sieving criterion** (for `Multiplicative (ZMod m)`): let $m > 0$,
let $f \in \mathbb{N}[q]$ satisfy $f(\omega^j) = N(j) \in \mathbb{N}$ for every
$j \in \{1, \dots, m\}$ where $\omega \in \mathbb{C}$ is a primitive $m$-th root of unity, and let
$X$ be a finite type of cardinality $f(1)$. Then there exists an action of
`Multiplicative (ZMod m)` on $X$ exhibiting the cyclic sieving phenomenon with $f$ if and only if
$\sum_{j \mid d} \mu(d / j) N(j) \ge 0$ for every $d \mid m$. -/
theorem exists_mulAction_zmod_exhibitsCSP_iff {m : ℕ} (hm : 0 < m) {ω : ℂ}
    (hω : IsPrimitiveRoot ω m) {f : ℕ[X]} {N : ℕ → ℕ}
    (hN : ∀ j ∈ Finset.Icc 1 m, Polynomial.aeval (ω ^ j) f = (N j : ℂ))
    {X : Type*} [Finite X] (hcard : Nat.card X = f.eval 1) :
    (∃ (_ : MulAction (Multiplicative (ZMod m)) X),
      ExhibitsCSP X (Multiplicative (ZMod m)) f) ↔
      ∀ d ∈ m.divisors, (0 : ℤ) ≤ ∑ j ∈ d.divisors, (μ (d / j) : ℤ) * (N j : ℤ) := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : Fintype X := Fintype.ofFinite X
  have hcard' : Fintype.card X = f.eval 1 := by rwa [← Nat.card_eq_fintype_card]
  set fZ : ℤ[X] := f.map (Nat.castRingHom ℤ)
  have hfZ_aeval : ∀ z : ℂ, Polynomial.aeval z fZ = Polynomial.aeval z f :=
    aeval_map_natCast_int f
  have hval_div : ∀ j ∈ m.divisors, ∃ n : ℤ, Polynomial.aeval (ω ^ j) fZ = (n : ℂ) :=
    fun j hj ↦ ⟨(N j : ℤ), by
      rw [hfZ_aeval, hN j (Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hj, Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hj)⟩)]
      simp⟩
  have hexp := exists_orbitSum_expansion_of_aeval_int hm hω hval_div
  have hmob_eq : ∀ d ∈ m.divisors,
      (∑ j ∈ d.divisors, (μ (d / j) : ℤ) * (N j : ℤ)) = (d : ℤ) * orbitCoeff m d fZ := by
    intro d hd
    have hC := moebius_sum_aeval_eq_mul_orbitCoeff hm (Nat.dvd_of_mem_divisors hd) hexp hω
    have hterm :
        ∑ j ∈ d.divisors, ((μ (d / j) : ℤ) : ℂ) * Polynomial.aeval (ω ^ j) fZ =
          (((∑ j ∈ d.divisors, (μ (d / j) : ℤ) * (N j : ℤ)) : ℤ) : ℂ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_dvd := (Nat.dvd_of_mem_divisors hj).trans (Nat.dvd_of_mem_divisors hd)
      rw [hfZ_aeval,
        hN j (Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hj, Nat.le_of_dvd hm hj_dvd⟩)]
      push_cast; rfl
    rw [hterm] at hC
    exact_mod_cast hC
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) m :=
    Complex.isPrimitiveRoot_exp m hm.ne'
  constructor
  · rintro ⟨instAct, hCSP⟩ d hd
    let g : Multiplicative (ZMod m) := Multiplicative.ofAdd (1 : ZMod m)
    have hg_fix : ∀ j ∈ m.divisors, Nat.card (MulAction.fixedBy X (g ^ j)) = N j := by
      intro j hj
      have hj_dvd : j ∣ m := Nat.dvd_of_mem_divisors hj
      have hord : orderOf (g ^ j) = m / j := by
        have h1 : (Multiplicative.toAdd (g ^ j)).val = j % m := by
          change ((j : ℕ) • (1 : ZMod m)).val = j % m
          rw [nsmul_eq_mul, mul_one, ZMod.val_natCast]
        rw [orderOf_multiplicative_zmod hm, h1]
        rcases eq_or_ne j m with rfl | hjm
        · simp
        · rw [Nat.mod_eq_of_lt (lt_of_le_of_ne (Nat.le_of_dvd hm hj_dvd) hjm),
            Nat.gcd_eq_right hj_dvd]
      have hval_c := (exhibitsCSP_iff.mp hCSP) (g ^ j)
      rw [hord, exp_div_div_gcd_eq_pow hm hj_dvd, ← hfZ_aeval,
        aeval_primitiveRoot_of_dvd_sub_orbitSum hm hexp hζ j,
        ← aeval_primitiveRoot_of_dvd_sub_orbitSum hm hexp hω j, hfZ_aeval,
        hN j (Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hj, Nat.le_of_dvd hm hj_dvd⟩)] at hval_c
      exact_mod_cast hval_c
    let per : X → ℕ := fun x ↦ Function.minimalPeriod (g • ·) x
    have hfix_iff : ∀ (j : ℕ) (x : X), g ^ j • x = x ↔ per x ∣ j := fun j x ↦ by
      rw [← smul_iterate_apply]; exact Function.isPeriodicPt_iff_minimalPeriod_dvd
    let cnt : ℕ → ℤ := fun b ↦ ((Finset.univ.filter (fun x : X ↦ per x = b)).card : ℤ)
    have hsum_cnt : ∀ j > 0, j ∣ m → ∑ b ∈ j.divisors, cnt b = (N j : ℤ) := by
      intro j hj_pos hj_dvd
      rw [← hg_fix j (Nat.mem_divisors.mpr ⟨hj_dvd, hm.ne'⟩), Nat.card_eq_fintype_card,
        Fintype.card_subtype, ← Nat.cast_sum]
      congr 1
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_fixedBy,
          Finset.mem_biUnion, Nat.mem_divisors, hfix_iff]
        exact ⟨fun ⟨_, ⟨hbd, _⟩, h⟩ ↦ by subst h; exact hbd,
          fun h ↦ ⟨per x, ⟨h, hj_pos.ne'⟩, rfl⟩⟩
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    have hres := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (R := ℤ)
      (f := cnt) (g := fun j ↦ (N j : ℤ))
      {j | j ∣ m} (fun _ _ hmn hn ↦ hmn.trans hn)).mp hsum_cnt
      d (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd)
    have hres' : ∑ j ∈ d.divisors, μ (d / j) * (N j : ℤ) = cnt d := by
      have h' : ∑ x ∈ d.divisorsAntidiagonal, μ x.1 * (N x.2 : ℤ) = cnt d := by simpa using hres
      rwa [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ μ x * (N y : ℤ))] at h'
    rw [hres']
    exact Nat.cast_nonneg _
  · intro hnonneg
    have hcsp_nonneg : ∀ d ∈ m.divisors, 0 ≤ orbitCoeff m d fZ := fun d hd ↦ by
      have h1 := hmob_eq d hd ▸ hnonneg d hd
      have hd_pos : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
      nlinarith
    let a : ℕ → ℕ := fun d ↦ (orbitCoeff m d fZ).toNat
    have ha_cast : ∀ d ∈ m.divisors, (a d : ℤ) = orbitCoeff m d fZ := fun d hd ↦
      Int.toNat_of_nonneg (hcsp_nonneg d hd)
    have hcard_model : Fintype.card (OrbitModel m a) = f.eval 1 := by
      rw [card_orbitModel m a]
      have hf1 : Polynomial.aeval (ω ^ m) fZ = ((f.eval 1 : ℕ) : ℂ) := by
        rw [hω.pow_eq_one, hfZ_aeval]; simp [Polynomial.aeval_def, Polynomial.eval_eq_sum_range]
      have hsum := aeval_primitiveRoot_of_dvd_sub_orbitSum hm hexp hω m
      rw [hf1, Nat.gcd_self] at hsum
      have hsum_nat :
          (∑ b ∈ m.divisors, (b : ℂ) * (orbitCoeff m b fZ : ℂ)) =
            ((∑ b ∈ m.divisors, a b * b : ℕ) : ℂ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Nat.cast_mul, ← Int.cast_natCast (a b), ha_cast b hb, mul_comm]
      exact_mod_cast (hsum.trans hsum_nat).symm
    have hCSP_model : ExhibitsCSP (OrbitModel m a) (Multiplicative (ZMod m)) f := by
      rw [exhibitsCSP_iff]
      intro c
      rw [card_fixedBy_orbitModel hm a c, orderOf_multiplicative_zmod hm c]
      set g := Nat.gcd m (Multiplicative.toAdd c).val
      have hg_dvd : g ∣ m := Nat.gcd_dvd_left m _
      rw [exp_div_div_gcd_eq_pow hm hg_dvd, ← hfZ_aeval,
        aeval_primitiveRoot_of_dvd_sub_orbitSum hm hexp hζ g, Nat.gcd_eq_right hg_dvd, Nat.cast_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb_m := Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hb).trans hg_dvd, hm.ne'⟩
      rw [Nat.cast_mul, ← Int.cast_natCast (a b), ha_cast b hb_m, mul_comm]
    let e : OrbitModel m a ≃ X := Fintype.equivOfCardEq (hcard_model.trans hcard'.symm)
    exact ⟨e.symm.mulAction (Multiplicative (ZMod m)), exhibitsCSP_of_equiv e hCSP_model⟩

/-- **Alexandersson–Amini cyclic sieving criterion** (general cyclic group form): let $m > 0$, let
$f \in \mathbb{N}[q]$ satisfy $f(\omega^j) = N(j) \in \mathbb{N}$ for every $j \in \{1, \dots, m\}$
where $\omega \in \mathbb{C}$ is a primitive $m$-th root of unity, let $X$ be a finite type of
cardinality $f(1)$, and let $C$ be any cyclic group of cardinality $m$. Then there exists an action
of $C$ on $X$ exhibiting the cyclic sieving phenomenon with $f$ if and only if
$\sum_{j \mid d} \mu(d / j) N(j) \ge 0$ for every $d \mid m$. -/
theorem exists_mulAction_exhibitsCSP_iff {m : ℕ} (hm : 0 < m) {ω : ℂ}
    (hω : IsPrimitiveRoot ω m) {f : ℕ[X]} {N : ℕ → ℕ}
    (hN : ∀ j ∈ Finset.Icc 1 m, Polynomial.aeval (ω ^ j) f = (N j : ℂ))
    {X : Type*} [Finite X] (hcard : Nat.card X = f.eval 1)
    (C : Type*) [Group C] [IsCyclic C] (hC : Nat.card C = m) :
    (∃ (_ : MulAction C X), ExhibitsCSP X C f) ↔
      ∀ d ∈ m.divisors, (0 : ℤ) ≤ ∑ j ∈ d.divisors, (μ (d / j) : ℤ) * (N j : ℤ) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hcardZ : Nat.card (Multiplicative (ZMod m)) = m := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  let eC : Multiplicative (ZMod m) ≃* C := mulEquivOfCyclicCardEq (hcardZ.trans hC.symm)
  refine Iff.trans ⟨fun ⟨instC, hCSP⟩ ↦ ?_, fun ⟨instZ, hCSZ⟩ ↦ ?_⟩
    (exists_mulAction_zmod_exhibitsCSP_iff hm hω hN hcard)
  · exact ⟨MulAction.compHom X eC.symm.symm.toMonoidHom,
      @exhibitsCSP_of_mulEquiv X C (Multiplicative (ZMod m)) _ _ instC f eC.symm hCSP⟩
  · exact ⟨MulAction.compHom X eC.symm.toMonoidHom,
      @exhibitsCSP_of_mulEquiv X (Multiplicative (ZMod m)) C _ _ instZ f eC hCSZ⟩

/-- Concrete positive and negative non-vacuity witness at $m = 4$: both
$f(q) = 4 + q + 3 q^2 + q^3$ and $h(q) = 4 + 2 q + q^2 + 2 q^3$ lie in $\mathbb{N}[q]$, satisfy
$f(1) = h(1) = 9 = |\mathrm{Fin}\,9|$, and take positive natural-number values at all fourth roots
of unity, yet $f$ admits a cyclic sieving action of `Multiplicative (ZMod 4)` on `Fin 9` while $h$
has `orbitCoeff 4 2 = -1 < 0` and admits no cyclic sieving action on `Fin 9`. -/
theorem alexandersson_amini_witness :
    let f : ℕ[X] := Polynomial.C 4 + Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2 +
      Polynomial.X ^ 3
    let h : ℕ[X] := Polynomial.C 4 + Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2 +
      Polynomial.C 2 * Polynomial.X ^ 3
    (∃ (_ : MulAction (Multiplicative (ZMod 4)) (Fin 9)),
      ExhibitsCSP (Fin 9) (Multiplicative (ZMod 4)) f) ∧
    orbitCoeff 4 2 (h.map (Nat.castRingHom ℤ)) = -1 ∧
    ¬ ∃ (_ : MulAction (Multiplicative (ZMod 4)) (Fin 9)),
      ExhibitsCSP (Fin 9) (Multiplicative (ZMod 4)) h := by
  dsimp only
  set f : ℕ[X] := Polynomial.C 4 + Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2 +
    Polynomial.X ^ 3
  set h : ℕ[X] := Polynomial.C 4 + Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2 +
    Polynomial.C 2 * Polynomial.X ^ 3
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (4 : ℂ))) 4 :=
    Complex.isPrimitiveRoot_exp 4 (by norm_num)
  have hfZ : f.map (Nat.castRingHom ℤ) =
      orbitSumPoly 4 4 + Polynomial.C 2 * orbitSumPoly 4 2 + orbitSumPoly 4 1 := by
    simp only [f, orbitSumPoly_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_pow]
    norm_num; ring
  have hhZ : h.map (Nat.castRingHom ℤ) =
      Polynomial.C 2 * orbitSumPoly 4 4 - orbitSumPoly 4 2 + Polynomial.C 3 * orbitSumPoly 4 1 := by
    simp only [h, orbitSumPoly_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_pow]
    norm_num; ring
  have hh_coeff2 : orbitCoeff 4 2 (h.map (Nat.castRingHom ℤ)) = -1 := by
    rw [hhZ]
    simp only [orbitCoeff_add, orbitCoeff_sub, orbitCoeff_C_mul,
      orbitCoeff_orbitSumPoly (by norm_num : 0 < 4) (by norm_num : 4 ∣ 4) (by norm_num : 2 ∣ 4),
      orbitCoeff_orbitSumPoly (by norm_num : 0 < 4) (by norm_num : 2 ∣ 4) (by norm_num : 2 ∣ 4),
      orbitCoeff_orbitSumPoly (by norm_num : 0 < 4) (by norm_num : 1 ∣ 4) (by norm_num : 2 ∣ 4)]
    norm_num
  have halg : ∀ z : ℤ, algebraMap ℤ ℂ z = (z : ℂ) := fun _ ↦ rfl
  let Nf : ℕ → ℕ := fun j ↦ if j = 4 then 9 else if j = 2 then 5 else 1
  have hNf : ∀ j ∈ Finset.Icc 1 4,
      Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (4 : ℂ)) ^ j) f = (Nf j : ℂ) := by
    intro j hj
    rw [← aeval_map_natCast_int, hfZ]
    simp only [map_add, map_mul, Polynomial.aeval_C, halg,
      aeval_orbitSumPoly_primitiveRoot (by norm_num : 0 < 4) (by norm_num : 4 ∣ 4) hω,
      aeval_orbitSumPoly_primitiveRoot (by norm_num : 0 < 4) (by norm_num : 2 ∣ 4) hω,
      aeval_orbitSumPoly_primitiveRoot (by norm_num : 0 < 4) (by norm_num : 1 ∣ 4) hω]
    have hj' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by rw [Finset.mem_Icc] at hj; omega
    rcases hj' with rfl | rfl | rfl | rfl
    · simp [Nf]
    · simp [Nf]; norm_num
    · simp [Nf]
    · simp [Nf]; norm_num
  let Nh : ℕ → ℕ := fun j ↦ if j = 4 then 9 else if j = 2 then 1 else 3
  have hNh : ∀ j ∈ Finset.Icc 1 4,
      Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (4 : ℂ)) ^ j) h = (Nh j : ℂ) := by
    intro j hj
    rw [← aeval_map_natCast_int, hhZ]
    simp only [map_add, map_sub, map_mul, Polynomial.aeval_C, halg,
      aeval_orbitSumPoly_primitiveRoot (by norm_num : 0 < 4) (by norm_num : 4 ∣ 4) hω,
      aeval_orbitSumPoly_primitiveRoot (by norm_num : 0 < 4) (by norm_num : 2 ∣ 4) hω,
      aeval_orbitSumPoly_primitiveRoot (by norm_num : 0 < 4) (by norm_num : 1 ∣ 4) hω]
    have hj' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by rw [Finset.mem_Icc] at hj; omega
    rcases hj' with rfl | rfl | rfl | rfl
    · simp [Nh]
    · simp [Nh]; norm_num
    · simp [Nh]
    · simp [Nh]; norm_num
  have hf_card : Nat.card (Fin 9) = f.eval 1 := by simp [f]
  have hh_card : Nat.card (Fin 9) = h.eval 1 := by simp [h]
  have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
  have hdiv4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
  have hmu2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hmu4 : μ 4 = 0 :=
    ArithmeticFunction.moebius_apply_prime_pow (p := 2) (k := 2) Nat.prime_two (by decide)
  refine ⟨(exists_mulAction_zmod_exhibitsCSP_iff (by norm_num) hω hNf hf_card).mpr ?_,
    hh_coeff2, fun hact ↦ ?_⟩
  · intro d hd
    rw [hdiv4] at hd
    rcases Finset.mem_insert.mp hd with rfl | hd2
    · simp [Nf]
    · rcases Finset.mem_insert.mp hd2 with rfl | hd4
      · rw [hdiv2]; simp [Nf, hmu2]
      · obtain rfl : d = 4 := Finset.mem_singleton.mp hd4
        rw [hdiv4]; simp [Nf, hmu2, hmu4]
  · have hmob := (exists_mulAction_zmod_exhibitsCSP_iff (by norm_num) hω hNh hh_card).mp hact 2
      (by decide)
    rw [hdiv2] at hmob
    simp [Nh, hmu2] at hmob

end AlexanderssonAmini

end CyclicSieving
