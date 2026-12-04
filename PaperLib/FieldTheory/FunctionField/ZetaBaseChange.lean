module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import PaperLib.FieldTheory.FunctionField.ZetaSeries
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.Place.Equiv

/-!
# Constant-Field Base Change, Euler Product, F. K. Schmidt's Theorem, and Trace Identity

This module develops the base-change and Euler-product theory of Hasse–Weil zeta functions of
algebraic function fields $F/k$ over finite exact constant fields $k$ of cardinality $q = |k|$:

1. **Finite constant-field extensions of arbitrary degree $m \ge 1$**: splitting $X^{q^m} - X$
   inside `AlgebraicClosure F` produces a degree-$m$ normal separable constant extension $F_m / k_m$
   with $|k_m| = q^m$ and exact constant field $k_m$.
2. **Exact place splitting formula**: every place $P$ of $F/k$ splits into $\gcd(m, \deg P)$ places
   of $F_m/k_m$, each of degree $\deg P / \gcd(m, \deg P)$. Consequently
   $\#\{P' \text{ of } F_m/k_m \mid \deg P' = 1\} = \sum_{\deg P \mid m} \deg P$.
3. **Finite-truncation Euler product**: the formal zeta series $Z_{F/k}(T)$ agrees up to degree $N$
   with $\prod_{\deg P \le N} (1 - T^{\deg P})^{-1}$ in $\mathbb{Z}\llbracket T \rrbracket$.
4. **F. K. Schmidt's theorem**: comparing the degree-$\delta$ constant extension
   $Z_{F_\delta/k_\delta}(U) = \tilde{Z}_{F/k}(U)^\delta$ with generalized Riemann–Roch rationality
   at $U = 1$ proves that the minimal positive divisor degree $\delta$ equals $1$.
5. **Logarithmic-derivative trace identity**: differentiating the Euler product yields
   $L_{F/k}(T) \cdot \sum_{m \ge 1} (q^m + 1 - N_1(F_m)) T^m = -T L'_{F/k}(T)$ in
   $\mathbb{C}\llbracket T \rrbracket$.

## Main definitions

- `PaperLib.FunctionField.invOneSubXPow`: the formal power series
  $(1 - X^d)^{-1} = \sum_{d \mid n} X^n$.
- `PaperLib.FunctionField.finite_places_degree_le`: finiteness of the set of places of degree
  $\le N$ over a finite constant field.
- `PaperLib.FunctionField.rationalPlaceCountOver`: the arithmetic sum
  $N_m(F/k) = \sum_{\deg P \mid m} \deg P$ counting rational places over the degree-$m$ constant
  extension.

## Main results

- `PaperLib.FunctionField.exists_place_of_isFunctionField`: every algebraic function field admits
  at least one place.
- `PaperLib.FunctionField.exists_constantExtension_of_finrank`: existence of a degree-$m$ constant
  extension $F_m / k_m$ inside `AlgebraicClosure F` with $|k_m| = q^m$ and exact constant field
  $k_m$.
- `PaperLib.FunctionField.degree_eq_div_gcd_of_constantCompositum_eq_top`: exact residue degree
  $\deg P' = \deg P / \gcd([k':k], \deg P)$ over a finite constant extension.
- `PaperLib.FunctionField.ncard_restrict_eq_gcd_of_constantCompositum_eq_top`: exact splitting
  number $\#\{P' \mid P' \cap F = P\} = \gcd([k':k], \deg P)$.
- `PaperLib.FunctionField.natCard_rationalPlaces_constantExtension`: exact rational-place count
  $\#\{P' \text{ of } F'/k' \mid \deg P' = 1\} = N_m(F/k)$.
- `PaperLib.FunctionField.exists_divisor_degree_eq_one`: **F. K. Schmidt's theorem** — every
  algebraic function field over a finite exact constant field admits a divisor of degree $1$.
- `PaperLib.FunctionField.zetaPolynomial_mul_traceSeries_eq_neg_X_mul_derivative`: the
  logarithmic-derivative trace identity in $\mathbb{C}\llbracket T \rrbracket$.

## References

- F. K. Schmidt, *Analytische Zahlentheorie in Körpern der Charakteristik $p$*, Math. Z. 33 (1931),
  1–32.
- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer, 2009, Chapter 5 (Section 5.1, Corollary 5.1.11, Theorem 5.1.15).
-/

public section

open Polynomial PowerSeries TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField LinearAlgebra.Projectivization

namespace PaperLib.FunctionField

section FiniteFieldFrobenius

/-- Every algebraic function field $F/k$ admits at least one place. -/
theorem exists_place_of_isFunctionField {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) : Nonempty (TauCeti.Place k F) := by
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  let e : RatFunc k ≃ₐ[k] k⟮x⟯ := RatFunc.algEquivOfTranscendental x hx
  let P₀ : TauCeti.Place k k⟮x⟯ :=
    TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ e.commutes c)
      (TauCeti.Place.infty k)
  obtain ⟨P, _⟩ := TauCeti.Place.restrict_surjective (k := k) (F := k⟮x⟯) hF P₀
  exact ⟨P⟩

/-- Over a finite field $k$, raising to the power $|k|^m$ preserves addition and negation in any
$k$-algebra field $K$. -/
private theorem add_pow_card_pow {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    (m : ℕ) (a b : K) :
    (a + b) ^ (Nat.card k ^ m) = a ^ (Nat.card k ^ m) + b ^ (Nat.card k ^ m) := by
  have : Fintype k := Fintype.ofFinite k
  let p := ringChar k
  have hp_prime : p.Prime := CharP.char_is_prime k p
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP k p := ringChar.charP k
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨r, _, hr⟩ := FiniteField.card k p
  let φ : K →+* K := iterateFrobenius K p ((r : ℕ) * m)
  have hφ : ∀ x : K, φ x = x ^ (Nat.card k ^ m) := fun x ↦ by
    rw [iterateFrobenius_def, pow_mul, ← hr, Nat.card_eq_fintype_card]
  rw [← hφ, map_add, hφ, hφ]

/-- Over a finite field $k$, the fixed points of $x \mapsto x^{|k|^m}$ in any $k$-algebra field
$K$ form an intermediate field of $K/k$. -/
private noncomputable def frobeniusFixedField (k K : Type*) [Field k] [Finite k] [Field K]
    [Algebra k K] (m : ℕ) : IntermediateField k K where
  carrier := {x : K | x ^ (Nat.card k ^ m) = x}
  mul_mem' {a b} ha hb := by
    change (a * b) ^ (Nat.card k ^ m) = a * b
    rw [mul_pow, ha, hb]
  one_mem' := one_pow _
  add_mem' {a b} ha hb := by
    change (a + b) ^ (Nat.card k ^ m) = a + b
    rw [add_pow_card_pow, ha, hb]
  zero_mem' := by
    change (0 : K) ^ (Nat.card k ^ m) = 0
    exact zero_pow (pow_ne_zero m Finite.card_pos.ne')
  inv_mem' {a} ha := by
    change a⁻¹ ^ (Nat.card k ^ m) = a⁻¹
    rw [inv_pow, ha]
  algebraMap_mem' c := by
    have : Fintype k := Fintype.ofFinite k
    change (algebraMap k K c) ^ (Nat.card k ^ m) = algebraMap k K c
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]

private theorem mem_frobeniusFixedField_iff {k K : Type*} [Field k] [Finite k] [Field K]
    [Algebra k K] {m : ℕ} {x : K} :
    x ∈ frobeniusFixedField k K m ↔ x ^ (Nat.card k ^ m) = x :=
  Iff.rfl

/-- Over a finite field $k$, the polynomial $X^{|k|^m} - X \in k[X]$ is separable for every
$m \ge 1$. -/
private theorem separable_X_pow_card_pow_sub_X (k : Type*) [Field k] [Finite k] {m : ℕ}
    (hm : 1 ≤ m) :
    (Polynomial.X ^ (Nat.card k ^ m) - Polynomial.X : k[X]).Separable := by
  classical
  have : Fintype k := Fintype.ofFinite k
  let p := ringChar k
  have : CharP k p := ringChar.charP k
  obtain ⟨r, _, hr⟩ := FiniteField.card k p
  have hp_dvd : p ∣ Nat.card k ^ m := by
    rw [Nat.card_eq_fintype_card, hr, ← pow_mul]
    exact dvd_pow_self p (Nat.mul_ne_zero r.pos.ne' (by omega))
  have hcast : ((Nat.card k ^ m : ℕ) : k) = 0 := (CharP.cast_eq_zero_iff k p _).mpr hp_dvd
  have hderiv : Polynomial.derivative (Polynomial.X ^ (Nat.card k ^ m) - Polynomial.X : k[X]) =
      -1 := by
    rw [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X, hcast, map_zero, zero_mul,
      zero_sub]
  rw [Polynomial.Separable, hderiv]
  exact ⟨0, -1, by ring⟩

/-- **Existence of a degree-$m$ finite constant extension** inside `AlgebraicClosure F`:
for every algebraic function field $F/k$ over a finite exact constant field $k$ and every $m \ge 1$,
there exist intermediate fields $F'/F$ and $k'/k$ in `AlgebraicClosure F` such that $k'/k$ is
normal, separable, of degree $m$ and cardinality $|k|^m$, $F' = F \cdot k'$, $F'/k'$ is a function
field, and $k'$ is the exact constant field of $F'$. -/
theorem exists_constantExtension_of_finrank (k F : Type*) [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ (F' : IntermediateField F (AlgebraicClosure F)) (k' : IntermediateField k F'),
      FiniteDimensional k k' ∧ Normal k k' ∧ Algebra.IsSeparable k k' ∧
        Module.finrank k k' = m ∧ Nat.card k' = Nat.card k ^ m ∧
        TauCeti.constantCompositum F k' F' = ⊤ ∧
        TauCeti.IsFunctionField k' F' ∧ IsIntegrallyClosedIn k' F' := by
  classical
  have : Fintype k := Fintype.ofFinite k
  let q : ℕ := Nat.card k
  have hq_gt : 1 < q := Finite.one_lt_card
  have hqm_gt : 1 < q ^ m := one_lt_pow₀ hq_gt (by omega)
  let f : k[X] := Polynomial.X ^ (q ^ m) - Polynomial.X
  have hf_sep : f.Separable := separable_X_pow_card_pow_sub_X k hm
  obtain ⟨F', k', hfin, hnorm, hsplit, hsf, hcomp⟩ :=
    TauCeti.exists_finiteDimensional_normal_splits_constantCompositum_eq_top F f
  have : FiniteDimensional k k' := hfin
  have : Normal k k' := hnorm
  have : Polynomial.IsSplittingField k k' f := hsf
  have : Algebra.IsSeparable k k' :=
    Algebra.isSeparable_of_separable_splitting_field k k' hf_sep
  have : Finite k' := Module.finite_of_finite k
  have : Fintype k' := Fintype.ofFinite k'
  have hfixed_top : frobeniusFixedField k k' m = ⊤ := by
    have htop : Algebra.adjoin k (f.rootSet k') = ⊤ :=
      Polynomial.IsSplittingField.adjoin_rootSet k' f
    rw [← IntermediateField.toSubalgebra_inj, IntermediateField.top_toSubalgebra, eq_top_iff,
      ← htop]
    refine Algebra.adjoin_le fun r hr ↦ ?_
    rw [Polynomial.mem_rootSet] at hr
    change r ^ (Nat.card k ^ m) = r
    have h0 := hr.2
    simp only [f, map_sub, map_pow, Polynomial.aeval_X] at h0
    exact sub_eq_zero.mp h0
  let fm : k'[X] := f.map (algebraMap k k')
  have hfm_eq : fm = Polynomial.X ^ (q ^ m) - Polynomial.X := by
    simp [fm, f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
  have hfm_deg : fm.natDegree = q ^ m := by
    rw [hfm_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow _
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hqm_gt
  have hfm_ne : fm ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [hfm_deg, Polynomial.natDegree_zero] at this
    omega
  have hnodup : fm.roots.Nodup :=
    Polynomial.nodup_roots (hf_sep.map (f := algebraMap k k'))
  have hroots_card : fm.roots.card = q ^ m := by
    rw [Polynomial.Splits.natDegree_eq_card_roots hsplit |>.symm, hfm_deg]
  have hall_mem : ∀ x : k', x ∈ fm.roots := fun x ↦ by
    rw [Polynomial.mem_roots hfm_ne, Polynomial.IsRoot, hfm_eq, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hx : x ∈ frobeniusFixedField k k' m := hfixed_top ▸ IntermediateField.mem_top
    exact sub_eq_zero.mpr (mem_frobeniusFixedField_iff.mp hx)
  have hcard_eq : Fintype.card k' = q ^ m := by
    have hset : fm.roots.toFinset = Finset.univ := by
      ext x; simp [hall_mem x]
    calc Fintype.card k' = (Finset.univ : Finset k').card := rfl
      _ = fm.roots.toFinset.card := by rw [hset]
      _ = fm.roots.card := Multiset.toFinset_card_of_nodup hnodup
      _ = q ^ m := hroots_card
  have hnatCard : Nat.card k' = q ^ m := by
    rw [Nat.card_eq_fintype_card, hcard_eq]
  have hfinrank : Module.finrank k k' = m := by
    have hpow : q ^ Module.finrank k k' = q ^ m := by
      calc q ^ Module.finrank k k'
          = Fintype.card k ^ Module.finrank k k' := by
              dsimp only [q]; rw [Nat.card_eq_fintype_card]
        _ = Fintype.card k' := (Module.card_eq_pow_finrank (K := k) (V := k')).symm
        _ = q ^ m := hcard_eq
    exact Nat.pow_right_injective hq_gt hpow
  exact ⟨F', k', hfin, hnorm, inferInstance, hfinrank, hnatCard, hcomp,
    hF.of_constantCompositum_eq_top hcomp,
    IsIntegrallyClosedIn.of_constantCompositum_eq_top hex hcomp⟩

end FiniteFieldFrobenius

/-! ### Exact Place Splitting under Finite Constant Extensions -/

section PlaceSplitting

variable {k F k' F' : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
variable [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- Over a finite constant field, the set of places of degree $\le N$ is finite. -/
theorem finite_places_degree_le (hF : TauCeti.IsFunctionField k F) (N : ℕ) :
    {P : TauCeti.Place k F | P.degree ≤ N}.Finite := by
  have hsub : (WeilDivisor.ofPoint : TauCeti.Place k F → TauCeti.Divisor k F) ''
      {P : TauCeti.Place k F | P.degree ≤ N} ⊆
      {D : TauCeti.Divisor k F | 0 ≤ D ∧ TauCeti.Divisor.degree D ≤ (N : ℤ)} := by
    rintro _ ⟨P, hP, rfl⟩
    refine ⟨WeilDivisor.ofPoint_nonneg P, ?_⟩
    rw [TauCeti.Divisor.degree_ofPoint]
    exact_mod_cast hP
  have hfin := (TauCeti.Divisor.finite_setOf_nonneg_degree_le hF N).subset hsub
  exact hfin.of_finite_image WeilDivisor.ofPoint_injective.injOn

/-- **Exact residue degree of a place in a finite constant extension**: if $k'/k$ is a finite
extension of degree $m$ of finite fields and $F' = F \cdot k'$ over an exact constant field $k$,
then every place $P'$ of $F'/k'$ lying over $P = P' \cap F$ satisfies
$$\deg_{k'}(P') = \frac{\deg_k(P)}{\gcd(m, \deg_k(P))}.$$ -/
theorem degree_eq_div_gcd_of_constantCompositum_eq_top [FiniteDimensional k k']
    [Algebra.IsSeparable k k'] [Algebra.IsAlgebraic F F'] (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hcomp : TauCeti.constantCompositum F k' F' = ⊤)
    (P' : TauCeti.Place k' F') :
    P'.degree =
      (P'.restrict k F).degree / Nat.gcd (Module.finrank k k') (P'.restrict k F).degree := by
  classical
  have hF' : TauCeti.IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  set P := P'.restrict k F
  set m := Module.finrank k k'
  set d := P.degree
  set L := Nat.lcm m d
  have hm_pos : 0 < m := Module.finrank_pos
  have hd_pos : 0 < d := P.one_le_degree_of_isFunctionField hF
  have hL_pos : 0 < L := Nat.lcm_pos hm_pos hd_pos
  have : Finite k' := Module.finite_of_finite k
  have : Fintype k := Fintype.ofFinite k
  have : Fintype k' := Fintype.ofFinite k'
  have : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
  have : FiniteDimensional k' P'.ResidueField := P'.finiteDimensional_residueField hF'
  have : Finite P.ResidueField := Module.finite_of_finite k
  have : Fintype P.ResidueField := Fintype.ofFinite P.ResidueField
  have : Finite P'.ResidueField := Module.finite_of_finite k'
  have : Fintype P'.ResidueField := Fintype.ofFinite P'.ResidueField
  let : Algebra k P'.ResidueField :=
    ((algebraMap k' P'.ResidueField).comp (algebraMap k k')).toAlgebra
  have : IsScalarTower k k' P'.ResidueField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k P.ResidueField P'.ResidueField :=
    .of_algebraMap_eq fun c ↦ (TauCeti.Place.algebraMap_residueField_algebraMap P' c).symm
  have : FiniteDimensional k P'.ResidueField :=
    Module.Finite.trans k' (R := k) (M := P'.ResidueField)
  have hdeg_tower : m * P'.degree = Module.finrank k P'.ResidueField := by
    rw [TauCeti.Place.degree_eq_finrank]
    exact Module.finrank_mul_finrank k k' P'.ResidueField
  have hP_tower : d * Module.finrank P.ResidueField P'.ResidueField =
      Module.finrank k P'.ResidueField := by
    rw [show d = Module.finrank k P.ResidueField from TauCeti.Place.degree_eq_finrank P]
    exact Module.finrank_mul_finrank k P.ResidueField P'.ResidueField
  have hL_dvd : L ∣ Module.finrank k P'.ResidueField :=
    Nat.lcm_dvd ⟨P'.degree, hdeg_tower.symm⟩
      ⟨Module.finrank P.ResidueField P'.ResidueField, hP_tower.symm⟩
  have hcard_k' : Fintype.card k' = Nat.card k ^ m := by
    rw [Module.card_eq_pow_finrank (K := k), Nat.card_eq_fintype_card]
  have hcard_FP : Fintype.card P.ResidueField = Nat.card k ^ d := by
    rw [Module.card_eq_pow_finrank (K := k), Nat.card_eq_fintype_card,
      ← TauCeti.Place.degree_eq_finrank]
  have hfix_k' : ∀ c : k', algebraMap k' P'.ResidueField c ∈
      frobeniusFixedField k P'.ResidueField L := fun c ↦ by
    rw [mem_frobeniusFixedField_iff, ← map_pow]
    obtain ⟨t, ht⟩ := Nat.dvd_lcm_left m d
    have hpow : Nat.card k ^ L = Fintype.card k' ^ t := by
      dsimp only [L]
      rw [hcard_k', ← pow_mul, ht]
    rw [hpow, FiniteField.pow_card_pow]
  have hfix_FP : ∀ y : P.ResidueField, algebraMap P.ResidueField P'.ResidueField y ∈
      frobeniusFixedField k P'.ResidueField L := fun y ↦ by
    rw [mem_frobeniusFixedField_iff, ← map_pow]
    obtain ⟨t, ht⟩ := Nat.dvd_lcm_right m d
    have hpow : Nat.card k ^ L = Fintype.card P.ResidueField ^ t := by
      dsimp only [L]
      rw [hcard_FP, ← pow_mul, ht]
    rw [hpow, FiniteField.pow_card_pow]
  have hall_fix : ∀ z : P'.ResidueField, z ^ (Nat.card k ^ L) = z := by
    let E : IntermediateField P.ResidueField P'.ResidueField :=
      (frobeniusFixedField k P'.ResidueField L).toSubfield.toIntermediateField hfix_FP
    have hE_top : E = ⊤ := by
      rw [eq_top_iff,
        ← TauCeti.Place.adjoin_range_algebraMap_residueField_eq_top_of_constantCompositum_eq_top
          hF hex hcomp P']
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨c, rfl⟩
      exact hfix_k' c
    intro z
    have hz : z ∈ E := hE_top ▸ IntermediateField.mem_top
    exact mem_frobeniusFixedField_iff.mp hz
  have hq_gt : 1 < Nat.card k := Finite.one_lt_card
  have hqL_gt : 1 < Nat.card k ^ L := one_lt_pow₀ hq_gt hL_pos.ne'
  have hcard_le : Fintype.card P'.ResidueField ≤ Nat.card k ^ L := by
    let g : P'.ResidueField[X] := Polynomial.X ^ (Nat.card k ^ L) - Polynomial.X
    have hg_deg : g.natDegree = Nat.card k ^ L := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow _
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hqL_gt
    have hg_ne : g ≠ 0 := by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hg_deg, Polynomial.natDegree_zero] at this
      omega
    have hsub : (Finset.univ : Finset P'.ResidueField) ⊆ g.roots.toFinset := fun z _ ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot]
      simp only [g, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hall_fix z,
        sub_self]
    calc Fintype.card P'.ResidueField = (Finset.univ : Finset P'.ResidueField).card := rfl
      _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ g.roots.card := Multiset.toFinset_card_le g.roots
      _ ≤ g.natDegree := Polynomial.card_roots' g
      _ = Nat.card k ^ L := hg_deg
  have hfinrank_le : Module.finrank k P'.ResidueField ≤ L := by
    have hpow_le : Nat.card k ^ Module.finrank k P'.ResidueField ≤ Nat.card k ^ L := by
      calc Nat.card k ^ Module.finrank k P'.ResidueField
          = Fintype.card k ^ Module.finrank k P'.ResidueField := by rw [Nat.card_eq_fintype_card]
        _ = Fintype.card P'.ResidueField := (Module.card_eq_pow_finrank (K := k)).symm
        _ ≤ Nat.card k ^ L := hcard_le
    exact (Nat.pow_le_pow_iff_right hq_gt).mp hpow_le
  have hfinrank_eq : Module.finrank k P'.ResidueField = L :=
    le_antisymm hfinrank_le (Nat.le_of_dvd Module.finrank_pos hL_dvd)
  have hmul : m * P'.degree = m * (d / Nat.gcd m d) := by
    rw [hdeg_tower, hfinrank_eq]
    dsimp only [L]
    rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right m d)]
  exact Nat.eq_of_mul_eq_mul_left hm_pos hmul

/-- **Exact splitting number of a place in a finite constant extension**: under the hypotheses of
`degree_eq_div_gcd_of_constantCompositum_eq_top`, the number of places $P'$ of $F'/k'$ lying over
$P$ equals $\gcd([k':k], \deg P)$. -/
theorem ncard_restrict_eq_gcd_of_constantCompositum_eq_top [FiniteDimensional k k']
    [Algebra.IsSeparable k k'] [Algebra.IsAlgebraic F F'] (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hcomp : TauCeti.constantCompositum F k' F' = ⊤)
    (P : TauCeti.Place k F) :
    {P' : TauCeti.Place k' F' | P'.restrict k F = P}.ncard =
      Nat.gcd (Module.finrank k k') P.degree := by
  have hfin := TauCeti.Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P
  have hsum := TauCeti.Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top
    hF hex hcomp P
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum
  have hconst : ∀ P' ∈ hfin.toFinset, P'.degree =
      P.degree / Nat.gcd (Module.finrank k k') P.degree := fun P' hP' ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP'
    have hdeg := degree_eq_div_gcd_of_constantCompositum_eq_top hF hex hcomp P'
    rwa [hP'] at hdeg
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ hfin] at hsum
  have hd_pos : 0 < P.degree := P.one_le_degree_of_isFunctionField hF
  have hq_pos : 0 < P.degree / Nat.gcd (Module.finrank k k') P.degree :=
    Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_right _ hd_pos)
  have hprod : Nat.gcd (Module.finrank k k') P.degree *
      (P.degree / Nat.gcd (Module.finrank k k') P.degree) = P.degree :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  exact Nat.eq_of_mul_eq_mul_right hq_pos (hsum.trans hprod.symm)

/-- The arithmetic sum $N_m(F/k) = \sum_{\deg P \mid m} \deg P$ counting rational places of the
degree-$m$ constant extension of $F/k$. -/
noncomputable def rationalPlaceCountOver (hF : TauCeti.IsFunctionField k F) (m : ℕ) : ℕ :=
  ∑ P ∈ (finite_places_degree_le hF m).toFinset, if P.degree ∣ m then P.degree else 0

/-- **Rational-place count in a degree-$m$ constant extension**:
$\#\{P' \text{ of } F'/k' \mid \deg P' = 1\} = \sum_{\deg P \mid m} \deg P$. -/
theorem natCard_rationalPlaces_constantExtension [FiniteDimensional k k']
    [Algebra.IsSeparable k k'] (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : TauCeti.constantCompositum F k' F' = ⊤) :
    Nat.card {P' : TauCeti.Place k' F' // P'.degree = 1} =
      rationalPlaceCountOver hF (Module.finrank k k') := by
  classical
  let := TauCeti.isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  have hF' : TauCeti.IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have : Finite k' := Module.finite_of_finite k
  set m := Module.finrank k k'
  have hm_pos : 0 < m := Module.finrank_pos
  have hdeg1_iff : ∀ P' : TauCeti.Place k' F', P'.degree = 1 ↔ (P'.restrict k F).degree ∣ m := by
    intro P'
    set d := (P'.restrict k F).degree
    have hd_pos : 0 < d := (P'.restrict k F).one_le_degree_of_isFunctionField hF
    rw [degree_eq_div_gcd_of_constantCompositum_eq_top hF hex hcomp P']
    have hmul : Nat.gcd m d * (d / Nat.gcd m d) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right m d)
    constructor
    · intro h1
      rw [h1, mul_one] at hmul
      exact hmul ▸ Nat.gcd_dvd_left m d
    · intro hdvd
      rw [Nat.gcd_eq_right hdvd, Nat.div_self hd_pos]
  let S : Finset (TauCeti.Place k F) := (finite_places_degree_le hF m).toFinset
  let T : Finset (TauCeti.Place k' F') :=
    ((finite_places_degree_le hF' 1).subset (t := {P' | P'.degree = 1})
      fun P' hP' ↦ le_of_eq hP').toFinset
  have hT_mem : ∀ P' : TauCeti.Place k' F', P' ∈ T ↔ P'.degree = 1 := fun P' ↦ by
    simp [T]
  have hcardT : Nat.card {P' : TauCeti.Place k' F' // P'.degree = 1} = T.card := by
    have heq : {P' : TauCeti.Place k' F' // P'.degree = 1} ≃ ↥T :=
      Equiv.subtypeEquivRight fun P' ↦ (hT_mem P').symm
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcardT, rationalPlaceCountOver]
  have hmaps : ∀ P' ∈ T, P'.restrict k F ∈ S := fun P' hP' ↦ by
    have hdvd : (P'.restrict k F).degree ∣ m := (hdeg1_iff P').mp ((hT_mem P').mp hP')
    rw [Set.Finite.mem_toFinset]
    exact Nat.le_of_dvd hm_pos hdvd
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  by_cases hdvd : P.degree ∣ m
  · simp only [hdvd, ↓reduceIte]
    have hfin := TauCeti.Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P
    have hfib_eq : {P' ∈ T | P'.restrict k F = P} = hfin.toFinset := by
      ext P'
      simp only [Finset.mem_filter, hT_mem, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hdeg1_iff P').mpr (h.symm ▸ hdvd), h⟩⟩
    rw [hfib_eq, ← Set.ncard_eq_toFinset_card _ hfin,
      ncard_restrict_eq_gcd_of_constantCompositum_eq_top hF hex hcomp P, Nat.gcd_eq_right hdvd]
  · simp only [hdvd, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P' hP' hres
    exact hdvd (hres ▸ (hdeg1_iff P').mp ((hT_mem P').mp hP'))

end PlaceSplitting

/-! ### Finite-Truncation Euler Product in Formal Power Series -/

section EulerProduct

/-- The formal power series $(1 - X^d)^{-1} = \sum_{d \mid n} X^n$ in `PowerSeries R`. -/
def invOneSubXPow {R : Type*} [CommRing R] (d : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if d ∣ n then 1 else 0

@[simp]
theorem coeff_invOneSubXPow {R : Type*} [CommRing R] (d n : ℕ) :
    PowerSeries.coeff n (invOneSubXPow (R := R) d) = if d ∣ n then 1 else 0 := by
  simp [invOneSubXPow]

/-- Fundamental geometric-series identity $(1 - X^d) \cdot (1 - X^d)^{-1} = 1$ for $d \ge 1$. -/
theorem one_sub_X_pow_mul_invOneSubXPow {R : Type*} [CommRing R] {d : ℕ} (hd : 0 < d) :
    (1 - PowerSeries.X ^ d) * invOneSubXPow (R := R) d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, coeff_invOneSubXPow,
    mul_comm (PowerSeries.X ^ d), PowerSeries.coeff_mul_X_pow']
  by_cases hn : d ≤ n
  · simp only [hn, ↓reduceIte, coeff_invOneSubXPow]
    have hne : n ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hiff : d ∣ n - d ↔ d ∣ n := Nat.dvd_sub_iff_left hn dvd_rfl
    by_cases hdvd : d ∣ n
    · simp [hdvd, hiff.mpr hdvd]
    · simp [hdvd, mt hiff.mp hdvd]
  · simp only [hn, ↓reduceIte, sub_zero]
    by_cases h0 : n = 0
    · subst h0; simp
    · have hndvd : ¬(d ∣ n) := fun h ↦ hn (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h)
      simp [h0, hndvd]

/-- Coefficient extraction for a finite Euler product $\prod_{P \in T} (1 - X^{w(P)})^{-1}$:
the $n$-th coefficient counts effective divisors supported on $T$ with weighted degree $n$. -/
theorem coeff_prod_invOneSubXPow {k F : Type*} [Field k] [Field F] [Algebra k F]
    (T : Finset (TauCeti.Place k F)) (w : TauCeti.Place k F → ℕ) (hw : ∀ P ∈ T, 0 < w P) (n : ℕ) :
    PowerSeries.coeff n (∏ P ∈ T, invOneSubXPow (R := ℤ) (w P)) =
      (Nat.card {D : TauCeti.Divisor k F //
        0 ≤ D ∧ D.support ⊆ T ∧ ∑ P ∈ T, (D P).toNat * w P = n} : ℤ) := by
  classical
  induction T using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty, PowerSeries.coeff_one, Finset.subset_empty, Finset.sum_empty]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte]
      have : Unique {D : TauCeti.Divisor k F // 0 ≤ D ∧ D.support = ∅ ∧ True} :=
        { default := ⟨0, le_rfl, by simp, trivial⟩
          uniq := fun ⟨D, _, hsupp, _⟩ ↦ Subtype.ext (Finsupp.support_eq_empty.mp hsupp) }
      rw [Nat.card_unique, Nat.cast_one]
    · simp only [hn, ↓reduceIte]
      have hempty : IsEmpty {D : TauCeti.Divisor k F //
          0 ≤ D ∧ D.support = ∅ ∧ (0 : ℕ) = n} :=
        ⟨fun ⟨_, _, _, h⟩ ↦ hn h.symm⟩
      have : Fintype {D : TauCeti.Divisor k F // 0 ≤ D ∧ D.support = ∅ ∧ (0 : ℕ) = n} :=
        Fintype.ofIsEmpty
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, Nat.cast_zero]
  | @insert P₀ T hP₀ ih =>
    rw [Finset.prod_insert hP₀, PowerSeries.coeff_mul]
    have hw₀ : 0 < w P₀ := hw P₀ (Finset.mem_insert_self P₀ T)
    have hwT : ∀ P ∈ T, 0 < w P := fun P hP ↦ hw P (Finset.mem_insert_of_mem hP)
    let K : Finset ℕ := Finset.range (n / w P₀ + 1)
    have hsum_eq :
        ∑ p ∈ Finset.antidiagonal n,
            PowerSeries.coeff p.1 (invOneSubXPow (R := ℤ) (w P₀)) *
              PowerSeries.coeff p.2 (∏ P ∈ T, invOneSubXPow (R := ℤ) (w P)) =
          ∑ m ∈ K,
            PowerSeries.coeff (n - m * w P₀) (∏ P ∈ T, invOneSubXPow (R := ℤ) (w P)) := by
      have hsplit :
          ∑ p ∈ Finset.antidiagonal n,
              PowerSeries.coeff p.1 (invOneSubXPow (R := ℤ) (w P₀)) *
                PowerSeries.coeff p.2 (∏ P ∈ T, invOneSubXPow (R := ℤ) (w P)) =
            ∑ p ∈ (Finset.antidiagonal n).filter (fun p ↦ w P₀ ∣ p.1),
              PowerSeries.coeff p.2 (∏ P ∈ T, invOneSubXPow (R := ℤ) (w P)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [coeff_invOneSubXPow]
        split_ifs <;> simp
      rw [hsplit]
      refine Finset.sum_nbij' (fun p ↦ p.1 / w P₀) (fun m ↦ (m * w P₀, n - m * w P₀))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        rw [Finset.mem_range]
        have hle : p.1 / w P₀ ≤ n / w P₀ := Nat.div_le_div_right (by omega)
        omega
      · intro m hm
        rw [Finset.mem_range] at hm
        have hkm : m * w P₀ ≤ n := by
          have : m ≤ n / w P₀ := by omega
          calc m * w P₀ ≤ (n / w P₀) * w P₀ := Nat.mul_le_mul_right _ this
            _ ≤ n := Nat.div_mul_le_self n (w P₀)
        rw [Finset.mem_filter, Finset.mem_antidiagonal]
        exact ⟨Nat.add_sub_of_le hkm, dvd_mul_left (w P₀) m⟩
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        have h1 : p.1 / w P₀ * w P₀ = p.1 := Nat.div_mul_cancel hp.2
        ext <;> dsimp <;> omega
      · intro m _
        exact Nat.mul_div_cancel m hw₀
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        have h1 : p.1 / w P₀ * w P₀ = p.1 := Nat.div_mul_cancel hp.2
        have h2 : p.2 = n - p.1 / w P₀ * w P₀ := by omega
        rw [h2]
    rw [hsum_eq]
    have hih_sum :
        ∑ m ∈ K, PowerSeries.coeff (n - m * w P₀) (∏ P ∈ T, invOneSubXPow (R := ℤ) (w P)) =
          ((∑ m ∈ K, Nat.card {D : TauCeti.Divisor k F //
            0 ≤ D ∧ D.support ⊆ T ∧ ∑ P ∈ T, (D P).toNat * w P = n - m * w P₀} : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun m _ ↦ ih hwT (n - m * w P₀)
    rw [hih_sum]
    congr 1
    let e : {D : TauCeti.Divisor k F //
        0 ≤ D ∧ D.support ⊆ insert P₀ T ∧ ∑ P ∈ insert P₀ T, (D P).toNat * w P = n} ≃
        Σ m : K, {D' : TauCeti.Divisor k F //
          0 ≤ D' ∧ D'.support ⊆ T ∧ ∑ P ∈ T, (D' P).toNat * w P = n - m.1 * w P₀} :=
      { toFun := fun ⟨D, hD0, hsupp, hdeg⟩ ↦
          let m := (D P₀).toNat
          have hm_eq : (m : ℤ) = D P₀ := Int.toNat_of_nonneg (hD0 P₀)
          have hdeg_split : m * w P₀ + ∑ P ∈ T, (D P).toNat * w P = n := by
            rwa [Finset.sum_insert hP₀] at hdeg
          have hm_mem : m ∈ K := by
            rw [Finset.mem_range]
            have hle : m * w P₀ ≤ n := by omega
            have hdiv : m ≤ n / w P₀ := (Nat.le_div_iff_mul_le hw₀).mpr hle
            omega
          let D' : TauCeti.Divisor k F := D - (m : ℤ) • WeilDivisor.ofPoint P₀
          have hD'_apply : ∀ P, D' P = if P = P₀ then 0 else D P := fun P ↦ by
            change WeilDivisor.coeff (D - (m : ℤ) • WeilDivisor.ofPoint P₀) P = _
            rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]
            by_cases hP : P = P₀
            · subst hP
              simp only [↓reduceIte, WeilDivisor.coeff_ofPoint_self, mul_one, hm_eq]
              exact sub_self (D P)
            · simp only [hP, ↓reduceIte, WeilDivisor.coeff_ofPoint_of_ne hP, mul_zero, sub_zero]
              rfl
          have hD'0 : 0 ≤ D' := fun P ↦ by
            change (0 : ℤ) ≤ D' P
            rw [hD'_apply]
            split_ifs
            · exact le_rfl
            · exact hD0 P
          have hD'supp : D'.support ⊆ T := fun P hP ↦ by
            rw [Finsupp.mem_support_iff] at hP
            have hne : P ≠ P₀ := fun heq ↦ hP (by simp [hD'_apply, heq])
            have hmem : P ∈ D.support := Finsupp.mem_support_iff.mpr (by
              simpa [hD'_apply, hne] using hP)
            exact (Finset.mem_insert.mp (hsupp hmem)).resolve_left hne
          have hD'deg : ∑ P ∈ T, (D' P).toNat * w P = n - m * w P₀ := by
            have hsum' : ∑ P ∈ T, (D' P).toNat * w P = ∑ P ∈ T, (D P).toNat * w P := by
              refine Finset.sum_congr rfl fun P hP ↦ ?_
              have hne : P ≠ P₀ := fun heq ↦ hP₀ (heq ▸ hP)
              simp [hD'_apply P, hne]
            rw [hsum']; omega
          ⟨⟨m, hm_mem⟩, ⟨D', hD'0, hD'supp, hD'deg⟩⟩
        invFun := fun ⟨⟨m, hm⟩, ⟨D', hD'0, hD'supp, hD'deg⟩⟩ ↦
          let D : TauCeti.Divisor k F := (m : ℤ) • WeilDivisor.ofPoint P₀ + D'
          have hD'P₀ : D' P₀ = 0 := by
            by_contra hne
            exact hP₀ (hD'supp (Finsupp.mem_support_iff.mpr hne))
          have hD_apply : ∀ P, D P = if P = P₀ then (m : ℤ) else D' P := fun P ↦ by
            change WeilDivisor.coeff ((m : ℤ) • WeilDivisor.ofPoint P₀ + D') P = _
            rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
            by_cases hP : P = P₀
            · subst hP
              simp only [↓reduceIte, WeilDivisor.coeff_ofPoint_self, mul_one]
              change (m : ℤ) + D' P = (m : ℤ)
              rw [hD'P₀, add_zero]
            · simp only [hP, ↓reduceIte, WeilDivisor.coeff_ofPoint_of_ne hP, mul_zero, zero_add]
              rfl
          have hD0 : 0 ≤ D := fun P ↦ by
            change (0 : ℤ) ≤ D P
            rw [hD_apply]
            split_ifs
            · exact Int.natCast_nonneg m
            · exact hD'0 P
          have hDsupp : D.support ⊆ insert P₀ T := fun P hP ↦ by
            by_cases hPP₀ : P = P₀
            · rw [hPP₀]; exact Finset.mem_insert_self P₀ T
            · rw [Finsupp.mem_support_iff, hD_apply] at hP
              simp only [hPP₀, ↓reduceIte] at hP
              exact Finset.mem_insert_of_mem (hD'supp (Finsupp.mem_support_iff.mpr hP))
          have hkm : m * w P₀ ≤ n := by
            rw [Finset.mem_range] at hm
            have : m ≤ n / w P₀ := by omega
            calc m * w P₀ ≤ (n / w P₀) * w P₀ := Nat.mul_le_mul_right _ this
              _ ≤ n := Nat.div_mul_le_self n (w P₀)
          have hDdeg : ∑ P ∈ insert P₀ T, (D P).toNat * w P = n := by
            rw [Finset.sum_insert hP₀, hD_apply P₀]
            simp only [↓reduceIte, Int.toNat_natCast]
            have hsum' : ∑ P ∈ T, (D P).toNat * w P = ∑ P ∈ T, (D' P).toNat * w P := by
              refine Finset.sum_congr rfl fun P hP ↦ ?_
              have hne : P ≠ P₀ := fun heq ↦ hP₀ (heq ▸ hP)
              simp [hD_apply P, hne]
            rw [hsum', hD'deg]
            exact Nat.add_sub_of_le hkm
          ⟨D, hD0, hDsupp, hDdeg⟩
        left_inv := fun ⟨D, _, _, _⟩ ↦ by
          apply Subtype.ext
          exact add_sub_cancel _ D
        right_inv := fun ⟨⟨m, _⟩, ⟨D', _, hD'supp, _⟩⟩ ↦ by
          have hD'P₀ : D' P₀ = 0 := by
            by_contra hne
            exact hP₀ (hD'supp (Finsupp.mem_support_iff.mpr hne))
          have hDP₀ : ((m : ℤ) • WeilDivisor.ofPoint P₀ + D') P₀ = (m : ℤ) := by
            change WeilDivisor.coeff ((m : ℤ) • WeilDivisor.ofPoint P₀ + D') P₀ = (m : ℤ)
            rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
              mul_one]
            change (m : ℤ) + D' P₀ = (m : ℤ)
            rw [hD'P₀, add_zero]
          refine Sigma.ext (Subtype.ext (by
            change (((m : ℤ) • WeilDivisor.ofPoint P₀ + D') P₀).toNat = m
            rw [hDP₀, Int.toNat_natCast])) ?_
          refine (Subtype.heq_iff_coe_eq (fun D ↦ by
            dsimp only
            have hm_eq : (((m : ℤ) • WeilDivisor.ofPoint P₀ + D') P₀).toNat = m := by
              rw [hDP₀, Int.toNat_natCast]
            rw [hm_eq])).mpr ?_
          change ((m : ℤ) • WeilDivisor.ofPoint P₀ + D') -
            ((((m : ℤ) • WeilDivisor.ofPoint P₀ + D') P₀).toNat : ℤ) • WeilDivisor.ofPoint P₀ = D'
          rw [hDP₀, Int.toNat_natCast, add_sub_cancel_left] }
    have hfin_fib : ∀ m : ℕ, Finite {D' : TauCeti.Divisor k F //
        0 ≤ D' ∧ D'.support ⊆ T ∧ ∑ P ∈ T, (D' P).toNat * w P = n - m * w P₀} := fun m ↦ by
      let emb : {D' : TauCeti.Divisor k F //
          0 ≤ D' ∧ D'.support ⊆ T ∧ ∑ P ∈ T, (D' P).toNat * w P = n - m * w P₀} →
          (T → Fin (n + 1)) := fun ⟨D', _, _, hD'deg⟩ ⟨P, hP⟩ ↦
        ⟨(D' P).toNat, by
          have hterm : (D' P).toNat * w P ≤ ∑ Q ∈ T, (D' Q).toNat * w Q :=
            Finset.single_le_sum (f := fun Q ↦ (D' Q).toNat * w Q) (fun Q _ ↦ Nat.zero_le _) hP
          have hwP : 1 ≤ w P := hwT P hP
          have : (D' P).toNat ≤ (D' P).toNat * w P := Nat.le_mul_of_pos_right _ hwP
          omega⟩
      have hemb_inj : Function.Injective emb := fun ⟨D₁, h10, h1s, _⟩ ⟨D₂, h20, h2s, _⟩ h ↦ by
        apply Subtype.ext
        ext P
        change D₁ P = D₂ P
        by_cases hP : P ∈ T
        · have hval := congrArg Fin.val (congrFun h ⟨P, hP⟩)
          dsimp only [emb] at hval
          have h1 := Int.toNat_of_nonneg (h10 P)
          have h2 := Int.toNat_of_nonneg (h20 P)
          omega
        · have h1 : D₁ P = 0 := by
            by_contra hne; exact hP (h1s (Finsupp.mem_support_iff.mpr hne))
          have h2 : D₂ P = 0 := by
            by_contra hne; exact hP (h2s (Finsupp.mem_support_iff.mpr hne))
          rw [h1, h2]
      exact Finite.of_injective emb hemb_inj
    have : ∀ m : K, Fintype {D' : TauCeti.Divisor k F //
        0 ≤ D' ∧ D'.support ⊆ T ∧ ∑ P ∈ T, (D' P).toNat * w P = n - m.1 * w P₀} :=
      fun m ↦ Fintype.ofFinite _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [← Finset.sum_coe_sort K, Nat.card_eq_fintype_card]

/-- **Finite-truncation Euler product for `zetaSeries`**: for every $n \le N$,
$[T^n] Z_{F/k}(T) = [T^n] \prod_{\deg P \le N} (1 - T^{\deg P})^{-1}$. -/
theorem coeff_zetaSeries_eq_coeff_eulerProd {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : TauCeti.IsFunctionField k F) {N n : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (zetaSeries k F) =
      PowerSeries.coeff n (∏ P ∈ (finite_places_degree_le hF N).toFinset,
        invOneSubXPow (R := ℤ) P.degree) := by
  let T := (finite_places_degree_le hF N).toFinset
  rw [coeff_zetaSeries,
    coeff_prod_invOneSubXPow T (fun P ↦ P.degree)
      (fun P _ ↦ P.one_le_degree_of_isFunctionField hF)]
  congr 1
  rw [effectiveDivisorCount_eq_natCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun D ↦ ?_)
  simp only [mem_effectiveDivisorsOfDegree_iff]
  constructor
  · rintro ⟨hD0, hDdeg⟩
    have hsupp : D.support ⊆ T := fun P hP ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      have hpos : 0 < D P := lt_of_le_of_ne (hD0 P) (Ne.symm (Finsupp.mem_support_iff.mp hP))
      have hterm : D P * (P.degree : ℤ) ≤ ∑ Q ∈ D.support, D Q * (Q.degree : ℤ) :=
        Finset.single_le_sum (fun Q _ ↦ mul_nonneg (hD0 Q) (Int.natCast_nonneg _)) hP
      rw [← TauCeti.Divisor.degree_eq_sum_support, hDdeg] at hterm
      have : (P.degree : ℤ) ≤ D P * (P.degree : ℤ) :=
        le_mul_of_one_le_left (Int.natCast_nonneg _) hpos
      omega
    refine ⟨hD0, hsupp, ?_⟩
    have hsum_int : ((∑ P ∈ T, (D P).toNat * P.degree : ℕ) : ℤ) = (n : ℤ) := by
      rw [← hDdeg, TauCeti.Divisor.degree_eq_sum_support, Nat.cast_sum]
      rw [← Finset.sum_subset hsupp fun P _ hP ↦ by simp [Finsupp.notMem_support_iff.mp hP]]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [Nat.cast_mul, Int.toNat_of_nonneg (hD0 P)]
    exact_mod_cast hsum_int
  · rintro ⟨hD0, hsupp, hsum⟩
    refine ⟨hD0, ?_⟩
    rw [TauCeti.Divisor.degree_eq_sum_support,
      Finset.sum_subset hsupp fun P _ hP ↦ by rw [Finsupp.notMem_support_iff.mp hP, zero_mul]]
    have hsum_int := congrArg (Nat.cast : ℕ → ℤ) hsum
    rw [Nat.cast_sum] at hsum_int
    rw [← hsum_int]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Nat.cast_mul, Int.toNat_of_nonneg (hD0 P)]

/-- **Scaled Euler product under divisibility**: if every place of $F/k$ has degree divisible by
$\delta \ge 1$, then for every $r \le N$,
$A_{r \delta} = [U^r] \prod_{\deg P \le \delta N} (1 - U^{\deg P / \delta})^{-1}$. -/
private theorem coeff_effectiveDivisorCount_mul_eq_coeff_scaledEulerProd {k F : Type*} [Field k]
    [Finite k] [Field F] [Algebra k F] (hF : TauCeti.IsFunctionField k F) {δ : ℕ} (hδ : 1 ≤ δ)
    (hdvd : ∀ P : TauCeti.Place k F, δ ∣ P.degree) {N r : ℕ} (hr : r ≤ N) :
    (effectiveDivisorCount k F (r * δ) : ℤ) =
      PowerSeries.coeff r (∏ P ∈ (finite_places_degree_le hF (δ * N)).toFinset,
        invOneSubXPow (R := ℤ) (P.degree / δ)) := by
  let T := (finite_places_degree_le hF (δ * N)).toFinset
  have hw_pos : ∀ P ∈ T, 0 < P.degree / δ := fun P _ ↦
    Nat.div_pos (Nat.le_of_dvd (P.one_le_degree_of_isFunctionField hF) (hdvd P)) (by omega)
  rw [coeff_prod_invOneSubXPow T (fun P ↦ P.degree / δ) hw_pos r]
  congr 1
  rw [effectiveDivisorCount_eq_natCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun D ↦ ?_)
  simp only [mem_effectiveDivisorsOfDegree_iff]
  constructor
  · rintro ⟨hD0, hDdeg⟩
    have hsupp : D.support ⊆ T := fun P hP ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      have hpos : 0 < D P := lt_of_le_of_ne (hD0 P) (Ne.symm (Finsupp.mem_support_iff.mp hP))
      have hterm : D P * (P.degree : ℤ) ≤ ∑ Q ∈ D.support, D Q * (Q.degree : ℤ) :=
        Finset.single_le_sum (fun Q _ ↦ mul_nonneg (hD0 Q) (Int.natCast_nonneg _)) hP
      rw [← TauCeti.Divisor.degree_eq_sum_support, hDdeg] at hterm
      have hle1 : (P.degree : ℤ) ≤ D P * (P.degree : ℤ) :=
        le_mul_of_one_le_left (Int.natCast_nonneg _) hpos
      have hle2 : r * δ ≤ δ * N := by rw [mul_comm r δ]; exact Nat.mul_le_mul_left δ hr
      omega
    refine ⟨hD0, hsupp, ?_⟩
    have hmul : (∑ P ∈ T, (D P).toNat * (P.degree / δ)) * δ = r * δ := by
      rw [Finset.sum_mul]
      have hsum_int : ((∑ P ∈ T, (D P).toNat * (P.degree / δ) * δ : ℕ) : ℤ) =
          ((r * δ : ℕ) : ℤ) := by
        rw [← hDdeg, TauCeti.Divisor.degree_eq_sum_support, Nat.cast_sum,
          ← Finset.sum_subset hsupp fun P _ hP ↦ by simp [Finsupp.notMem_support_iff.mp hP]]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [mul_assoc, Nat.div_mul_cancel (hdvd P), Nat.cast_mul, Int.toNat_of_nonneg (hD0 P)]
      exact_mod_cast hsum_int
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  · rintro ⟨hD0, hsupp, hsum⟩
    refine ⟨hD0, ?_⟩
    rw [TauCeti.Divisor.degree_eq_sum_support,
      Finset.sum_subset hsupp fun P _ hP ↦ by rw [Finsupp.notMem_support_iff.mp hP, zero_mul]]
    have hmul := congrArg (· * δ) hsum
    rw [Finset.sum_mul] at hmul
    have hsum_int := congrArg (Nat.cast : ℕ → ℤ) hmul
    rw [Nat.cast_sum] at hsum_int
    rw [← hsum_int]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [mul_assoc, Nat.div_mul_cancel (hdvd P), Nat.cast_mul, Int.toNat_of_nonneg (hD0 P)]

/-- **Base-change power identity for the zeta series**: if every place of $F/k$ has degree divisible
by $\delta \ge 1$ and $F_\delta / k_\delta$ is a degree-$\delta$ constant extension, then
$$Z_{F_\delta / k_\delta}(U) = \left(\sum_{r \ge 0} A_{r\delta}(F/k) U^r\right)^\delta$$
in $\mathbb{Z}\llbracket U \rrbracket$. -/
private theorem zetaSeries_constantExtension_eq_pow_scaled {k F k' F' : Type*} [Field k] [Finite k]
    [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F']
    [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional k k']
    [Algebra.IsSeparable k k'] (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hcomp : TauCeti.constantCompositum F k' F' = ⊤)
    (hdvd : ∀ P : TauCeti.Place k F, Module.finrank k k' ∣ P.degree) :
    zetaSeries k' F' =
      (PowerSeries.mk fun r ↦
        (effectiveDivisorCount k F (r * Module.finrank k k') : ℤ)) ^ Module.finrank k k' := by
  classical
  let := TauCeti.isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  have hF' : TauCeti.IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have : Finite k' := Module.finite_of_finite k
  set δ := Module.finrank k k'
  have hδ_pos : 1 ≤ δ := Module.finrank_pos
  have hpow_agree : ∀ (N m : ℕ) (f g : PowerSeries ℤ),
      (∀ r ≤ N, PowerSeries.coeff r f = PowerSeries.coeff r g) →
      ∀ r ≤ N, PowerSeries.coeff r (f ^ m) = PowerSeries.coeff r (g ^ m) := by
    intro N m f g hfg
    induction m with
    | zero => intro r _; rfl
    | succ m ih =>
      intro r hr
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [ih p.1 (by omega), hfg p.2 (by omega)]
  ext N
  rw [coeff_zetaSeries_eq_coeff_eulerProd hF' (le_refl N)]
  let S' : Finset (TauCeti.Place k' F') := (finite_places_degree_le hF' N).toFinset
  let S : Finset (TauCeti.Place k F) := (finite_places_degree_le hF (δ * N)).toFinset
  have hdeg_eq : ∀ P' : TauCeti.Place k' F', P'.degree = (P'.restrict k F).degree / δ := fun P' ↦ by
    rw [degree_eq_div_gcd_of_constantCompositum_eq_top hF hex hcomp P',
      Nat.gcd_eq_left (hdvd (P'.restrict k F))]
  have hmaps : ∀ P' ∈ S', P'.restrict k F ∈ S := fun P' hP' ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP' ⊢
    rw [hdeg_eq P'] at hP'
    calc (P'.restrict k F).degree
        = ((P'.restrict k F).degree / δ) * δ := (Nat.div_mul_cancel (hdvd _)).symm
      _ ≤ N * δ := Nat.mul_le_mul_right δ hP'
      _ = δ * N := mul_comm N δ
  have hprod_eq : ∏ P' ∈ S', invOneSubXPow (R := ℤ) P'.degree =
      (∏ P ∈ S, invOneSubXPow (R := ℤ) (P.degree / δ)) ^ δ := by
    rw [← Finset.prod_fiberwise_of_maps_to hmaps, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun P hP ↦ ?_
    have hfin := TauCeti.Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P
    have hfib_eq : {P' ∈ S' | P'.restrict k F = P} = hfin.toFinset := by
      ext P'
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S']
      constructor
      · exact fun h ↦ h.2
      · intro hres
        refine ⟨?_, hres⟩
        rw [hdeg_eq P', hres]
        rw [Set.Finite.mem_toFinset] at hP
        exact Nat.div_le_of_le_mul hP
    rw [hfib_eq]
    have hterm : ∀ P' ∈ hfin.toFinset,
        invOneSubXPow (R := ℤ) P'.degree = invOneSubXPow (R := ℤ) (P.degree / δ) :=
      fun P' hP' ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP'
        rw [hdeg_eq P', hP']
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, ← Set.ncard_eq_toFinset_card _ hfin,
      ncard_restrict_eq_gcd_of_constantCompositum_eq_top hF hex hcomp P,
      Nat.gcd_eq_left (hdvd P)]
  rw [hprod_eq]
  refine hpow_agree N δ _ _ (fun r hr ↦ ?_) N (le_refl N)
  rw [PowerSeries.coeff_mk]
  exact (coeff_effectiveDivisorCount_mul_eq_coeff_scaledEulerProd hF hδ_pos hdvd hr).symm

end EulerProduct

/-! ### F. K. Schmidt's Theorem -/

section FKSchmidt

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]

/-- **F. K. Schmidt's theorem**: every algebraic function field $F/k$ over a finite exact constant
field $k$ admits a divisor of degree $1$. -/
theorem exists_divisor_degree_eq_one (hF : TauCeti.IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    ∃ D₁ : TauCeti.Divisor k F, TauCeti.Divisor.degree D₁ = 1 := by
  classical
  have hex_pos :
      ∃ d : ℕ, 0 < d ∧ ∃ D : TauCeti.Divisor k F, TauCeti.Divisor.degree D = (d : ℤ) := by
    obtain ⟨P⟩ := exists_place_of_isFunctionField hF
    exact ⟨P.degree, P.one_le_degree_of_isFunctionField hF, WeilDivisor.ofPoint P,
      TauCeti.Divisor.degree_ofPoint P⟩
  let δ : ℕ := Nat.find hex_pos
  have hδ_spec := Nat.find_spec hex_pos
  have hδ_pos : 0 < δ := hδ_spec.1
  obtain ⟨D_δ, hD_δ⟩ := hδ_spec.2
  have hδ_dvd_all : ∀ D : TauCeti.Divisor k F, (δ : ℤ) ∣ TauCeti.Divisor.degree D := by
    intro D
    set r : ℤ := TauCeti.Divisor.degree D % (δ : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hr_lt : r < (δ : ℤ) := Int.emod_lt_of_pos _ (by omega)
    by_contra hndvd
    have hr_ne : r ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
    have hr_pos : 0 < r.toNat := by omega
    have hlt_δ : r.toNat < δ := by omega
    have hD_rem : TauCeti.Divisor.degree (D - (TauCeti.Divisor.degree D / (δ : ℤ)) • D_δ) =
        (r.toNat : ℤ) := by
      rw [map_sub, map_zsmul, hD_δ, smul_eq_mul, Int.toNat_of_nonneg hr_nonneg]
      have hdiv := Int.mul_ediv_add_emod (TauCeti.Divisor.degree D) (δ : ℤ)
      linarith
    exact Nat.find_min hex_pos hlt_δ ⟨hr_pos, _, hD_rem⟩
  have hδ_dvd_place : ∀ P : TauCeti.Place k F, δ ∣ P.degree := fun P ↦ by
    have h := hδ_dvd_all (WeilDivisor.ofPoint P)
    rw [TauCeti.Divisor.degree_ofPoint] at h
    exact_mod_cast h
  let q : ℕ := Nat.card k
  have hq_gt : 1 < q := Finite.one_lt_card
  have hq_pos : 1 ≤ q := Finite.card_pos
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  have hcard_fib : ∀ m : ℤ,
      (TauCeti.Divisor.finite_preimage_degreeClass_singleton hF
        (TauCeti.Divisor.finite_ker_degreeClass hF) (m * (δ : ℤ))).toFinset.card =
        TauCeti.Divisor.classNumber hF := fun m ↦ by
    let cδ := (TauCeti.Place.orderSystem hF).divisorClass D_δ
    have hcδ : TauCeti.Divisor.degreeClass hF cδ = (δ : ℤ) := by
      rw [TauCeti.Divisor.degreeClass_divisorClass, hD_δ]
    let e : ↥(TauCeti.Divisor.degreeClass hF).ker ≃
        ↥((TauCeti.Divisor.finite_preimage_degreeClass_singleton hF
          (TauCeti.Divisor.finite_ker_degreeClass hF) (m * (δ : ℤ))).toFinset) :=
      { toFun := fun ⟨c, hc⟩ ↦ ⟨c + m • cδ, by
          rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, map_add,
            AddMonoidHom.mem_ker.mp hc, zero_add, map_zsmul, hcδ, smul_eq_mul]⟩
        invFun := fun ⟨c, hc⟩ ↦ ⟨c - m • cδ, by
          rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, hcδ, smul_eq_mul]
          rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hc
          rw [hc, sub_self]⟩
        left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (add_sub_cancel_right c (m • cδ))
        right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (sub_add_cancel c (m • cδ)) }
    have : Finite ↥(TauCeti.Divisor.degreeClass hF).ker :=
      TauCeti.Divisor.finite_ker_degreeClass hF
    have : Fintype ↥(TauCeti.Divisor.degreeClass hF).ker := Fintype.ofFinite _
    rw [TauCeti.Divisor.classNumber_def, Nat.card_congr e, Nat.card_eq_fintype_card,
      Fintype.card_coe]
  obtain ⟨W, hW⟩ := TauCeti.exists_isRiemannRochDivisor hF hex
  have hdegW : TauCeti.Divisor.degree W = 2 * (TauCeti.genus k F : ℤ) - 2 := hW.degree_eq hF hex
  have hA_large : ∀ r : ℕ, 2 * (TauCeti.genus k F : ℤ) - 2 < ((r * δ : ℕ) : ℤ) →
      ((q : ℚ) - 1) * (effectiveDivisorCount k F (r * δ) : ℚ) +
          (TauCeti.Divisor.classNumber hF : ℚ) =
        (TauCeti.Divisor.classNumber hF : ℚ) *
          (q : ℚ) ^ (((r * δ : ℕ) : ℤ) + 1 - (TauCeti.genus k F : ℤ)) := fun r hr ↦ by
    have hnat := card_sub_one_mul_effectiveDivisorCount hF hex (r * δ)
    have hsum := congrArg (Nat.cast : ℕ → ℚ) hnat
    rw [Nat.cast_mul, Nat.cast_sub hq_pos, Nat.cast_one, Nat.cast_sum] at hsum
    have hterm : ∀ c ∈ (TauCeti.Divisor.finite_preimage_degreeClass_singleton hF
        (TauCeti.Divisor.finite_ker_degreeClass hF) ((r * δ : ℕ) : ℤ)).toFinset,
        ((Nat.card k ^ classDim hF c - 1 : ℕ) : ℚ) =
          (q : ℚ) ^ (((r * δ : ℕ) : ℤ) + 1 - (TauCeti.genus k F : ℤ)) - 1 := fun c hc ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hc
      obtain ⟨D, rfl⟩ := (TauCeti.Place.orderSystem hF).divisorClass_surjective c
      rw [TauCeti.Divisor.degreeClass_divisorClass] at hc
      rw [classDim_divisorClass]
      have hRR := TauCeti.Divisor.isRiemannRochDivisor_iff.mp hW D
      have hWD : TauCeti.Divisor.dim (W - D) = 0 :=
        TauCeti.Divisor.dim_eq_zero_of_degree_neg hF (by rw [map_sub, hdegW, hc]; omega)
      rw [hWD, Nat.cast_zero, add_zero, hc] at hRR
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hq_pos), Nat.cast_pow, Nat.cast_one, ← zpow_natCast, hRR]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one] at hsum
    have hcard_r := hcard_fib (r : ℤ)
    rw [← Nat.cast_mul] at hcard_r
    rw [hcard_r] at hsum
    linarith
  let Ztilde : PowerSeries ℤ := PowerSeries.mk fun r ↦ (effectiveDivisorCount k F (r * δ) : ℤ)
  let clearedTilde : PowerSeries ℤ :=
    (1 - PowerSeries.X) * (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X) * Ztilde
  have hcoeff_cleared : ∀ r : ℕ, PowerSeries.coeff r clearedTilde =
      match r with
      | 0 => (effectiveDivisorCount k F 0 : ℤ)
      | 1 => (effectiveDivisorCount k F (1 * δ) : ℤ) -
          ((q : ℤ) ^ δ + 1) * (effectiveDivisorCount k F 0 : ℤ)
      | s + 2 => (effectiveDivisorCount k F ((s + 2) * δ) : ℤ) -
          ((q : ℤ) ^ δ + 1) * (effectiveDivisorCount k F ((s + 1) * δ) : ℤ) +
          (q : ℤ) ^ δ * (effectiveDivisorCount k F (s * δ) : ℤ) := by
    have hexp : clearedTilde = Ztilde -
        PowerSeries.C ((q : ℤ) ^ δ + 1) * (PowerSeries.X * Ztilde) +
        PowerSeries.C ((q : ℤ) ^ δ) * (PowerSeries.X * (PowerSeries.X * Ztilde)) := by
      dsimp only [clearedTilde]
      have hC : PowerSeries.C ((q : ℤ) ^ δ + 1) = PowerSeries.C ((q : ℤ) ^ δ) + 1 := by
        rw [map_add, map_one]
      rw [hC]; ring
    intro r
    rw [hexp]
    cases r with
    | zero =>
      simp [Ztilde]
    | succ r' =>
      cases r' with
      | zero =>
        rw [map_add (PowerSeries.coeff 1), map_sub (PowerSeries.coeff 1)]
        simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk, Ztilde, mul_zero, add_zero,
          Nat.zero_mul]
      | succ s =>
        rw [map_add (PowerSeries.coeff _), map_sub (PowerSeries.coeff _)]
        simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mk, Ztilde]
  let N₀ : ℕ := 2 * TauCeti.genus k F + 2
  have hvanish : ∀ r : ℕ, N₀ < r → PowerSeries.coeff r clearedTilde = 0 := by
    intro r hr
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    rw [hcoeff_cleared]
    have hq_sub_ne : ((q : ℚ) - 1) ≠ 0 := by
      have : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq_gt
      linarith
    have hs0 : 2 * (TauCeti.genus k F : ℤ) - 2 < ((s * δ : ℕ) : ℤ) := by
      have : s ≤ s * δ := Nat.le_mul_of_pos_right s hδ_pos
      omega
    have hs1 : 2 * (TauCeti.genus k F : ℤ) - 2 < (((s + 1) * δ : ℕ) : ℤ) := by
      have : s * δ ≤ (s + 1) * δ := Nat.mul_le_mul_right δ (Nat.le_succ s)
      omega
    have hs2 : 2 * (TauCeti.genus k F : ℤ) - 2 < (((s + 2) * δ : ℕ) : ℤ) := by
      have : (s + 1) * δ ≤ (s + 2) * δ := Nat.mul_le_mul_right δ (Nat.le_succ (s + 1))
      omega
    have h0 := hA_large s hs0
    have h1 := hA_large (s + 1) hs1
    have h2 := hA_large (s + 2) hs2
    have he1 : (((s + 1) * δ : ℕ) : ℤ) + 1 - (TauCeti.genus k F : ℤ) =
        (((s * δ : ℕ) : ℤ) + 1 - (TauCeti.genus k F : ℤ)) + (δ : ℤ) := by push_cast; ring
    have he2 : (((s + 2) * δ : ℕ) : ℤ) + 1 - (TauCeti.genus k F : ℤ) =
        (((s * δ : ℕ) : ℤ) + 1 - (TauCeti.genus k F : ℤ)) + 2 * (δ : ℤ) := by push_cast; ring
    rw [he1, zpow_add₀ hq_ne, zpow_natCast] at h1
    rw [he2, zpow_add₀ hq_ne, show (2 : ℤ) * (δ : ℤ) = ((2 * δ : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, show 2 * δ = δ + δ by omega, pow_add] at h2
    suffices hQ : ((q : ℚ) - 1) *
        ((effectiveDivisorCount k F ((s + 2) * δ) : ℚ) -
          ((q : ℚ) ^ δ + 1) * (effectiveDivisorCount k F ((s + 1) * δ) : ℚ) +
          (q : ℚ) ^ δ * (effectiveDivisorCount k F (s * δ) : ℚ)) = 0 by
      have hz := (mul_eq_zero.mp hQ).resolve_left hq_sub_ne
      exact_mod_cast hz
    linear_combination h2 - ((q : ℚ) ^ δ + 1) * h1 + (q : ℚ) ^ δ * h0
  let Ltilde : ℤ[X] := ∑ r ∈ Finset.range (N₀ + 1),
    Polynomial.monomial r (PowerSeries.coeff r clearedTilde)
  have hLtilde_coe : (Ltilde : PowerSeries ℤ) = clearedTilde := by
    ext r
    rw [Polynomial.coeff_coe]
    change (Polynomial.lcoeff ℤ r) Ltilde = _
    dsimp only [Ltilde]
    rw [map_sum]
    have hterm : ∀ x : ℕ, (Polynomial.lcoeff ℤ r)
        (Polynomial.monomial x (PowerSeries.coeff x clearedTilde)) =
        if x = r then PowerSeries.coeff x clearedTilde else 0 := fun x ↦ by
      simp [Polynomial.coeff_monomial, Finsupp.single_apply]
    simp_rw [hterm]
    by_cases hr : r ≤ N₀
    · rw [Finset.sum_eq_single r
        (fun b _ hbr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hbr)
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [Finset.sum_eq_zero fun b hb ↦
        ite_eq_right_iff.mpr fun h ↦ by have := Finset.mem_range.mp hb; omega,
        hvanish r (by omega)]
  have hLtilde_one_ne : Ltilde.eval 1 ≠ 0 := by
    have htel : ∀ N : ℕ, ∑ r ∈ Finset.range (N + 1), PowerSeries.coeff r clearedTilde =
        (effectiveDivisorCount k F (N * δ) : ℤ) -
          (q : ℤ) ^ δ * (if N = 0 then 0 else (effectiveDivisorCount k F ((N - 1) * δ) : ℤ)) := by
      intro N
      induction N with
      | zero => simp [hcoeff_cleared]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, hcoeff_cleared]
        cases N with
        | zero => simp; ring
        | succ m => simp; ring
    have heval : Ltilde.eval 1 =
        ∑ r ∈ Finset.range (N₀ + 2), PowerSeries.coeff r clearedTilde := by
      rw [Finset.sum_range_succ, hvanish (N₀ + 1) (by omega), add_zero]
      change (Polynomial.evalRingHom (1 : ℤ)) Ltilde = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by simp [Polynomial.eval_monomial]
    rw [heval, htel (N₀ + 1)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := hA_large (N₀ + 1) (by
      have : N₀ + 1 ≤ (N₀ + 1) * δ := Nat.le_mul_of_pos_right _ hδ_pos; omega)
    have h0 := hA_large N₀ (by
      have : N₀ ≤ N₀ * δ := Nat.le_mul_of_pos_right _ hδ_pos; omega)
    have he : (((N₀ + 1) * δ : ℕ) : ℤ) + 1 - (TauCeti.genus k F : ℤ) =
        (((N₀ * δ : ℕ) : ℤ) + 1 - (TauCeti.genus k F : ℤ)) + (δ : ℤ) := by push_cast; ring
    rw [he, zpow_add₀ hq_ne, zpow_natCast] at h1
    have hrel : ((q : ℚ) - 1) * ((effectiveDivisorCount k F ((N₀ + 1) * δ) : ℚ) -
          (q : ℚ) ^ δ * (effectiveDivisorCount k F (N₀ * δ) : ℚ)) =
        (TauCeti.Divisor.classNumber hF : ℚ) * ((q : ℚ) ^ δ - 1) := by
      linear_combination h1 - (q : ℚ) ^ δ * h0
    have hh_pos : 0 < TauCeti.Divisor.classNumber hF := by
      have : Finite ↥(TauCeti.Divisor.degreeClass hF).ker :=
        TauCeti.Divisor.finite_ker_degreeClass hF
      rw [TauCeti.Divisor.classNumber_def]
      exact Nat.card_pos
    have hqδ_gt : (1 : ℚ) < (q : ℚ) ^ δ := one_lt_pow₀ (by exact_mod_cast hq_gt) hδ_pos.ne'
    have hrhs_pos : 0 < (TauCeti.Divisor.classNumber hF : ℚ) * ((q : ℚ) ^ δ - 1) :=
      mul_pos (by exact_mod_cast hh_pos) (by linarith)
    intro h0_val
    have h0Q : ((effectiveDivisorCount k F ((N₀ + 1) * δ) : ℚ) -
        (q : ℚ) ^ δ * (effectiveDivisorCount k F (N₀ * δ) : ℚ)) = 0 := by exact_mod_cast h0_val
    rw [h0Q, mul_zero] at hrel
    linarith
  obtain ⟨F', k', hfin, hnorm, hsep, hrank, hcard_k', hcomp, hF', hex'⟩ :=
    exists_constantExtension_of_finrank k F hF hex hδ_pos
  have : FiniteDimensional k k' := hfin
  have : Normal k k' := hnorm
  have : Algebra.IsSeparable k k' := hsep
  have : Finite k' := Module.finite_of_finite k
  let := TauCeti.isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  have hD₁' : ∃ D₁' : TauCeti.Divisor k' F', TauCeti.Divisor.degree D₁' = 1 := by
    choose lift hlift using TauCeti.Place.restrict_surjective (k := k) (F := F) hF'
    let D₁' : TauCeti.Divisor k' F' :=
      ∑ P ∈ D_δ.support, D_δ P • WeilDivisor.ofPoint (lift P)
    refine ⟨D₁', ?_⟩
    have hdeg_lift : ∀ P : TauCeti.Place k F, (lift P).degree = P.degree / δ := fun P ↦ by
      have hliftP : (lift P).restrict k F = P := hlift P
      rw [degree_eq_div_gcd_of_constantCompositum_eq_top hF hex hcomp (lift P), hliftP,
        hrank, Nat.gcd_eq_left (hδ_dvd_place P)]
    have hmul : TauCeti.Divisor.degree D₁' * (δ : ℤ) = 1 * (δ : ℤ) := by
      rw [map_sum, Finset.sum_mul]
      conv_rhs => rw [one_mul, ← hD_δ, TauCeti.Divisor.degree_eq_sum_support]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [map_zsmul, TauCeti.Divisor.degree_ofPoint, hdeg_lift P, smul_eq_mul, mul_assoc]
      congr 1
      exact_mod_cast Nat.div_mul_cancel (hδ_dvd_place P)
    exact mul_right_cancel₀ (by omega : (δ : ℤ) ≠ 0) hmul
  have hZ_pow : zetaSeries k' F' = Ztilde ^ δ := by
    have h := zetaSeries_constantExtension_eq_pow_scaled hF hex hcomp (hrank.symm ▸ hδ_dvd_place)
    simpa only [hrank, Ztilde] using h
  have hrat' : ((zetaPolynomial k' F' : ℤ[X]) : PowerSeries ℤ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X) *
        zetaSeries k' F' := by
    rw [coe_zetaPolynomial hF' hex' hD₁', clearedZetaSeries_def, hcard_k', Nat.cast_pow]
  have hpoly_ps :
      (((1 - Polynomial.X) ^ (δ - 1) *
          (1 - Polynomial.C ((q : ℤ) ^ δ) * Polynomial.X) ^ (δ - 1) *
            zetaPolynomial k' F' : ℤ[X]) : PowerSeries ℤ) =
        ((Ltilde ^ δ : ℤ[X]) : PowerSeries ℤ) := by
    rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow,
      Polynomial.coe_pow, hrat', hZ_pow, hLtilde_coe]
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_mul,
      Polynomial.coe_C, clearedTilde]
    calc (1 - PowerSeries.X) ^ (δ - 1) *
            (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X) ^ (δ - 1) *
            ((1 - PowerSeries.X) * (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X) *
              Ztilde ^ δ)
        = ((1 - PowerSeries.X) * (1 - PowerSeries.X) ^ (δ - 1)) *
          ((1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X) *
            (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X) ^ (δ - 1)) * Ztilde ^ δ := by ring
      _ = (1 - PowerSeries.X) ^ δ *
          (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X) ^ δ * Ztilde ^ δ := by
            rw [← pow_succ', ← pow_succ', show δ - 1 + 1 = δ by omega]
      _ = ((1 - PowerSeries.X) * (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X) * Ztilde) ^ δ :=
            by rw [mul_pow, mul_pow]
  have hpoly : (1 - Polynomial.X) ^ (δ - 1) *
      (1 - Polynomial.C ((q : ℤ) ^ δ) * Polynomial.X) ^ (δ - 1) * zetaPolynomial k' F' =
      Ltilde ^ δ := by
    ext n
    have h := congrArg (PowerSeries.coeff n) hpoly_ps
    rwa [Polynomial.coeff_coe, Polynomial.coeff_coe] at h
  have hδ_eq_one : δ = 1 := by
    by_contra hne
    have hev := congrArg (Polynomial.eval (1 : ℤ)) hpoly
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, sub_self, zero_pow (by omega : δ - 1 ≠ 0), zero_mul] at hev
    exact pow_ne_zero δ hLtilde_one_ne hev.symm
  exact ⟨D_δ, hD_δ.trans (by exact_mod_cast hδ_eq_one)⟩

end FKSchmidt

/-! ### Logarithmic-Derivative Trace Identity -/

section LogDerivTrace

/-- Exact derivative identity for a single Euler factor `u = invOneSubXPow d` in `PowerSeries ℂ`:
$X \cdot u' = u \cdot \sum_{m \ge 1,\, d \mid m} d X^m$. -/
private theorem X_mul_derivative_invOneSubXPow {d : ℕ} (hd : 0 < d) :
    PowerSeries.X * PowerSeries.derivative (invOneSubXPow (R := ℂ) d) =
      invOneSubXPow (R := ℂ) d *
        PowerSeries.mk (fun m ↦ if m ≠ 0 ∧ d ∣ m then (d : ℂ) else 0) := by
  let u : PowerSeries ℂ := invOneSubXPow (R := ℂ) d
  have hu : (1 - PowerSeries.X ^ d) * u = 1 := one_sub_X_pow_mul_invOneSubXPow hd
  have hdiff := congrArg (PowerSeries.derivative (R := ℂ)) hu
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub, Derivation.map_one_eq_zero,
    PowerSeries.derivative_X_pow, zero_sub] at hdiff
  simp only [smul_eq_mul] at hdiff
  have hstep : (1 - PowerSeries.X ^ d) * (PowerSeries.X * PowerSeries.derivative u) =
      PowerSeries.C (d : ℂ) * PowerSeries.X ^ d * u := by
    have hXd : PowerSeries.X * (PowerSeries.C (d : ℂ) * PowerSeries.X ^ (d - 1)) =
        PowerSeries.C (d : ℂ) * PowerSeries.X ^ d := by
      calc PowerSeries.X * (PowerSeries.C (d : ℂ) * PowerSeries.X ^ (d - 1))
          = PowerSeries.C (d : ℂ) * (PowerSeries.X * PowerSeries.X ^ (d - 1)) := by ring
        _ = PowerSeries.C (d : ℂ) * PowerSeries.X ^ d := by
            rw [← pow_succ', Nat.sub_add_cancel hd]
    calc (1 - PowerSeries.X ^ d) * (PowerSeries.X * PowerSeries.derivative u)
        = PowerSeries.X * ((1 - PowerSeries.X ^ d) * PowerSeries.derivative u) := by ring
      _ = PowerSeries.X * (PowerSeries.C (d : ℂ) * PowerSeries.X ^ (d - 1) * u) := by
            congr 1; linear_combination hdiff
      _ = PowerSeries.X * (PowerSeries.C (d : ℂ) * PowerSeries.X ^ (d - 1)) * u := by ring
      _ = PowerSeries.C (d : ℂ) * PowerSeries.X ^ d * u := by rw [hXd]
  have hmul_u := congrArg (u * ·) hstep
  rw [← mul_assoc, mul_comm u (1 - PowerSeries.X ^ d), hu, one_mul] at hmul_u
  rw [hmul_u]
  have hseries : PowerSeries.C (d : ℂ) * PowerSeries.X ^ d * u =
      PowerSeries.mk (fun m ↦ if m ≠ 0 ∧ d ∣ m then (d : ℂ) else 0) := by
    ext m
    rw [PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul, mul_comm (PowerSeries.X ^ d),
      PowerSeries.coeff_mul_X_pow']
    by_cases hm : d ≤ m
    · simp only [hm, ↓reduceIte]
      dsimp only [u]
      rw [coeff_invOneSubXPow]
      have hne : m ≠ 0 := by omega
      have hiff : d ∣ m - d ↔ d ∣ m := Nat.dvd_sub_iff_left hm dvd_rfl
      by_cases hdvd : d ∣ m
      · simp [hne, hdvd, hiff.mpr hdvd]
      · simp [hdvd, mt hiff.mp hdvd]
    · simp only [hm, ↓reduceIte, mul_zero]
      have hnot : ¬(m ≠ 0 ∧ d ∣ m) := fun ⟨hne, hdvd⟩ ↦
        hm (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd)
      simp [hnot]
  rw [hseries]

/-- Logarithmic derivative of a finite Euler product $\prod_{P \in T} (1 - X^{\deg P})^{-1}$. -/
private theorem X_mul_derivative_prod_invOneSubXPow {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (T : Finset (TauCeti.Place k F)) :
    PowerSeries.X * PowerSeries.derivative (∏ P ∈ T, invOneSubXPow (R := ℂ) P.degree) =
      (∏ P ∈ T, invOneSubXPow (R := ℂ) P.degree) *
        PowerSeries.mk (fun m ↦ if m = 0 then 0 else
          ∑ P ∈ T, if P.degree ∣ m then (P.degree : ℂ) else 0) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Derivation.map_one_eq_zero, mul_zero, one_mul, Finset.sum_empty,
      ite_self]
    ext m; simp
  | @insert P₀ T hP₀ ih =>
    rw [Finset.prod_insert hP₀, Derivation.leibniz]
    simp only [smul_eq_mul]
    have hsplit : PowerSeries.X *
        (invOneSubXPow (R := ℂ) P₀.degree *
            PowerSeries.derivative (∏ P ∈ T, invOneSubXPow (R := ℂ) P.degree) +
          (∏ P ∈ T, invOneSubXPow (R := ℂ) P.degree) *
            PowerSeries.derivative (invOneSubXPow (R := ℂ) P₀.degree)) =
        invOneSubXPow (R := ℂ) P₀.degree *
          (PowerSeries.X * PowerSeries.derivative (∏ P ∈ T, invOneSubXPow (R := ℂ) P.degree)) +
        (∏ P ∈ T, invOneSubXPow (R := ℂ) P.degree) *
          (PowerSeries.X * PowerSeries.derivative (invOneSubXPow (R := ℂ) P₀.degree)) := by ring
    rw [hsplit, ih, X_mul_derivative_invOneSubXPow (P₀.one_le_degree_of_isFunctionField hF)]
    have hadd :
        PowerSeries.mk (fun m ↦ if m = 0 then 0 else
            ∑ P ∈ T, if P.degree ∣ m then (P.degree : ℂ) else 0) +
          PowerSeries.mk (fun m ↦ if m ≠ 0 ∧ P₀.degree ∣ m then (P₀.degree : ℂ) else 0) =
        PowerSeries.mk (fun m ↦ if m = 0 then 0 else
            ∑ P ∈ insert P₀ T, if P.degree ∣ m then (P.degree : ℂ) else 0) := by
      ext m
      simp only [map_add, PowerSeries.coeff_mk]
      by_cases hm : m = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte, Finset.sum_insert hP₀]
        by_cases hdvd : P₀.degree ∣ m
        · simp [hm, hdvd, add_comm]
        · simp [hm, hdvd]
    rw [← hadd]; ring

/-- **Logarithmic-derivative trace identity for `zetaPolynomial k F`**: in
$\mathbb{C}\llbracket T \rrbracket$,
$$L_{F/k}(T) \cdot \sum_{m \ge 1} \bigl(q^m + 1 - N_m(F/k)\bigr) T^m = -T \cdot L'_{F/k}(T),$$
where $N_m(F/k) = \sum_{\deg P \mid m} \deg P$ is the rational-place count over the degree-$m$
constant extension. -/
theorem zetaPolynomial_mul_traceSeries_eq_neg_X_mul_derivative {k F : Type*} [Field k] [Finite k]
    [Field F] [Algebra k F] (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    (((zetaPolynomial k F).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) *
        PowerSeries.mk (fun m ↦ if m = 0 then 0 else
          ((Nat.card k : ℂ) ^ m + 1) - (rationalPlaceCountOver hF m : ℂ)) =
      -PowerSeries.X *
        ((Polynomial.derivative ((zetaPolynomial k F).map (Int.castRingHom ℂ)) : ℂ[X]) :
          PowerSeries ℂ) := by
  let q : ℂ := (Nat.card k : ℂ)
  let ZC : PowerSeries ℂ := PowerSeries.mk fun n ↦ (effectiveDivisorCount k F n : ℂ)
  let LC : ℂ[X] := (zetaPolynomial k F).map (Int.castRingHom ℂ)
  have hZ_logDeriv : PowerSeries.X * PowerSeries.derivative ZC =
      ZC * PowerSeries.mk (fun m ↦ if m = 0 then 0 else (rationalPlaceCountOver hF m : ℂ)) := by
    ext N
    let T := (finite_places_degree_le hF N).toFinset
    let PT : PowerSeries ℂ := ∏ P ∈ T, invOneSubXPow (R := ℂ) P.degree
    have hZC_eq_PT : ∀ n ≤ N, PowerSeries.coeff n ZC = PowerSeries.coeff n PT := fun n hn ↦ by
      have hZint := coeff_zetaSeries_eq_coeff_eulerProd hF hn
      rw [coeff_zetaSeries] at hZint
      have hmap : PowerSeries.map (Int.castRingHom ℂ)
          (∏ P ∈ T, invOneSubXPow (R := ℤ) P.degree) = PT := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun P _ ↦ ?_
        ext m; simp [PowerSeries.coeff_map, invOneSubXPow]
      rw [← hmap, PowerSeries.coeff_map, ← hZint]
      simp [ZC]
    have hderiv_agree : PowerSeries.coeff N (PowerSeries.X * PowerSeries.derivative ZC) =
        PowerSeries.coeff N (PowerSeries.X * PowerSeries.derivative PT) := by
      cases N with
      | zero => simp [PowerSeries.coeff_zero_X_mul]
      | succ M =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, hZC_eq_PT (M + 1) (le_refl _)]
    have hmul_agree : PowerSeries.coeff N
          (ZC * PowerSeries.mk (fun m ↦ if m = 0 then 0 else (rationalPlaceCountOver hF m : ℂ))) =
        PowerSeries.coeff N (PT * PowerSeries.mk (fun m ↦ if m = 0 then 0 else
            ∑ P ∈ T, if P.degree ∣ m then (P.degree : ℂ) else 0)) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [hZC_eq_PT p.1 (by omega), PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      congr 1
      by_cases hm : p.2 = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte, rationalPlaceCountOver, Nat.cast_sum]
        have hsub : (finite_places_degree_le hF p.2).toFinset ⊆ T := fun P hP ↦ by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hP ⊢
          omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun P _ ↦ by split_ifs <;> simp
        · intro P _ hPnot
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hPnot
          have hndvd : ¬(P.degree ∣ p.2) := fun hdvd ↦
            not_le_of_gt hPnot (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd)
          simp [hndvd]
    rw [hderiv_agree, hmul_agree, X_mul_derivative_prod_invOneSubXPow hF T]
  have hD₁ := exists_divisor_degree_eq_one hF hex
  have hLC_eq : (LC : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * ZC := by
    have hZmap : PowerSeries.map (Int.castRingHom ℂ) (zetaSeries k F) = ZC := by
      ext n; simp [ZC, PowerSeries.coeff_map]
    have hLmap : PowerSeries.map (Int.castRingHom ℂ) ((zetaPolynomial k F : ℤ[X]) : PowerSeries ℤ) =
        (LC : PowerSeries ℂ) := by
      ext n; simp [LC, PowerSeries.coeff_map, Polynomial.coeff_coe]
    have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (coe_zetaPolynomial hF hex hD₁)
    rw [hLmap, clearedZetaSeries_def, map_mul, map_mul, map_sub, map_sub, map_one, map_mul,
      PowerSeries.map_X, PowerSeries.map_C, hZmap] at h
    simpa [q] using h
  let s1 : PowerSeries ℂ := PowerSeries.mk fun m ↦ if m = 0 then 0 else 1
  let sq : PowerSeries ℂ := PowerSeries.mk fun m ↦ if m = 0 then 0 else q ^ m
  let sN : PowerSeries ℂ :=
    PowerSeries.mk fun m ↦ if m = 0 then 0 else (rationalPlaceCountOver hF m : ℂ)
  have hs1 : (1 - PowerSeries.X) * s1 = PowerSeries.X := by
    ext m
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X]
    cases m with
    | zero => simp [s1, PowerSeries.coeff_zero_X_mul]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul]
      cases m with
      | zero => simp [s1]
      | succ j => simp [s1]
  have hsq : (1 - PowerSeries.C q * PowerSeries.X) * sq = PowerSeries.C q * PowerSeries.X := by
    ext m
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X]
    cases m with
    | zero => simp [sq, PowerSeries.coeff_zero_X_mul]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul]
      cases m with
      | zero => simp [sq]
      | succ j => simp [sq, pow_succ']
  have htrace_split : PowerSeries.mk (fun m ↦ if m = 0 then 0 else
      ((Nat.card k : ℂ) ^ m + 1) - (rationalPlaceCountOver hF m : ℂ)) = sq + s1 - sN := by
    ext m
    simp only [map_sub, map_add, PowerSeries.coeff_mk, sq, s1, sN, q]
    by_cases hm : m = 0 <;> simp [hm]
  have hLC_deriv : PowerSeries.derivative (LC : PowerSeries ℂ) =
      -(1 - PowerSeries.C q * PowerSeries.X) * ZC -
        PowerSeries.C q * (1 - PowerSeries.X) * ZC +
        (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) *
          PowerSeries.derivative ZC := by
    rw [hLC_eq, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_sub, Derivation.map_one_eq_zero, PowerSeries.derivative_X,
      PowerSeries.derivative_C_mul_X]
    ring
  rw [htrace_split, ← PowerSeries.derivative_coe, hLC_deriv, hLC_eq]
  calc (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * ZC * (sq + s1 - sN)
      = (1 - PowerSeries.X) * ((1 - PowerSeries.C q * PowerSeries.X) * sq) * ZC +
        (1 - PowerSeries.C q * PowerSeries.X) * ((1 - PowerSeries.X) * s1) * ZC -
        (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * (ZC * sN) := by ring
    _ = (1 - PowerSeries.X) * (PowerSeries.C q * PowerSeries.X) * ZC +
        (1 - PowerSeries.C q * PowerSeries.X) * PowerSeries.X * ZC -
        (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) *
          (PowerSeries.X * PowerSeries.derivative ZC) := by rw [hsq, hs1, hZ_logDeriv]
    _ = -PowerSeries.X * (-(1 - PowerSeries.C q * PowerSeries.X) * ZC -
        PowerSeries.C q * (1 - PowerSeries.X) * ZC +
        (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) *
          PowerSeries.derivative ZC) := by ring

end LogDerivTrace

end PaperLib.FunctionField
