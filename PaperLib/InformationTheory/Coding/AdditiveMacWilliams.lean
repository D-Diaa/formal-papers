module

public import TauCeti.InformationTheory.Coding.Additive.WeightEnumerator
public import TauCeti.InformationTheory.Coding.Krawtchouk
public import TauCeti.LinearAlgebra.FiniteBilinearModule.CoordinatePower
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.RankTwo.Basic

import Mathlib.Tactic.FinCases
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Complement

/-!
# The MacWilliams Identity for Additive Codes over Finite Bilinear Modules

For an additive code `C : AdditiveCode A ι` over a nondegenerate finite bilinear module
`A : FiniteBilinearModule`, the MacWilliams identity relates the weight enumerator `W_C(X, Y)`
to that of its orthogonal complement `C⊥ = (A.coordinatePower ι).orthogonalComplement C`:

  `#C · W_{C⊥}(X, Y) = W_C(X + (#A - 1) Y, X - Y)`

in `ℤ[X, Y]`, and in Krawtchouk coefficient form

  `#C · A_w(C⊥) = ∑_{j = 0}^n A_j(C) · K_w(#A, n; j)`.

In particular, when `A` is the rank-two dyadic hyperbolic module `dyadicU 1` (`#A = 4`), this
applies directly to binary qubit stabilizer codes and shows that vanishing of the first `d - 1`
Krawtchouk sums yields `d ≤ hammingMinDist C⊥`.

## Main declarations

* `TauCeti.FiniteBilinearModule.IsNondegenerate.natCard_mul_weightEnumerator_orthogonalComplement`:
  the division-free additive MacWilliams identity in `ℤ[X, Y]`.
* `TauCeti.FiniteBilinearModule.IsNondegenerate.map_weightEnumerator_orthogonalComplement`:
  the normalized additive MacWilliams identity over a field of characteristic zero.
* `TauCeti.FiniteBilinearModule.IsNondegenerate.natCard_mul_weightDistribution_orthogonalComplement`
  gives the Krawtchouk form of the additive MacWilliams identity without division.
* `TauCeti.FiniteBilinearModule.IsNondegenerate.weightDistribution_orthogonalComplement_eq_sum_div`:
  the rational normalized Krawtchouk formula.
* `TauCeti.FiniteBilinearModule.IsNondegenerate.le_hammingMinDist_orthogonalComplement`:
  minimum-distance lower bound for `C⊥` from vanishing Krawtchouk transforms.
* `TauCeti.FiniteBilinearModule.IsLagrangian.natCard_mul_weightEnumerator`:
  MacWilliams identity for Lagrangian (self-dual) additive codes.
* `CodingTheory.dyadicUOneRepetitionCode`, `CodingTheory.dyadicUOneRepetitionCode_properties`:
  concrete length-2 Lagrangian additive code witness over `dyadicU 1` with `hammingMinDist = 2`.
-/

public section

open MvPolynomial Finset
open TauCeti

namespace TauCeti.FiniteBilinearModule

universe u v

private lemma sum_expCircle_pairing_eq_ite {A : FiniteBilinearModule.{u}}
    (hA : A.IsNondegenerate) [Fintype A] (b : A) [Decidable (b = 0)] :
    ∑ a : A, expCircle (A.pairing b a) = if b = 0 then (Nat.card A : ℂ) else 0 := by
  classical
  rw [CharacterModule.sum_expCircle (A.pairing b), Nat.card_eq_fintype_card]
  exact if_congr (map_eq_zero_iff A.pairing hA.injective) rfl rfl

private lemma sum_expCircle_pairing_subgroup_eq_ite {A : FiniteBilinearModule.{u}}
    {ι : Type v} [Fintype ι] (C : AdditiveCode A ι) [Fintype C] (y : ι → A)
    [Decidable (y ∈ (A.coordinatePower ι).orthogonalComplement C)] :
    ∑ c : C, expCircle ((A.coordinatePower ι).pairing (c : ι → A) y) =
      if y ∈ (A.coordinatePower ι).orthogonalComplement C then (Nat.card C : ℂ) else 0 := by
  classical
  let φ : CharacterModule C :=
    { toFun := fun c ↦ (A.coordinatePower ι).pairing y c
      map_zero' := (A.coordinatePower ι).pairing_zero_right y
      map_add' := fun u v ↦ (A.coordinatePower ι).pairing_add_right y (u : ι → A) (v : ι → A) }
  have hcomm : ∀ c : C, (A.coordinatePower ι).pairing (c : ι → A) y = φ c := fun c ↦
    (A.coordinatePower ι).pairing_comm (c : ι → A) y
  simp_rw [hcomm]
  have hker : φ = 0 ↔ y ∈ (A.coordinatePower ι).orthogonalComplement C := by
    rw [CharacterModule.ext_iff, (A.coordinatePower ι).mem_orthogonalComplement_iff]
    constructor
    · intro h c hc
      exact h ⟨c, hc⟩
    · intro h c
      exact h c.1 c.2
  rw [CharacterModule.sum_expCircle φ, Nat.card_eq_fintype_card]
  exact if_congr hker rfl rfl

private lemma expCircle_sum {κ : Type*} (s : Finset κ) (f : κ → AddCircle (1 : ℚ)) :
    expCircle (∑ i ∈ s, f i) = ∏ i ∈ s, expCircle (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has, AddChar.map_add_eq_mul, ih]

private lemma sum_expCircle_pairing_smul_weightMonomial {A : FiniteBilinearModule.{u}}
    (hA : A.IsNondegenerate) [Fintype A] {ι : Type v} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (x : ι → A) :
    ∑ y : ι → A, expCircle ((A.coordinatePower ι).pairing x y) •
        (X 0 ^ (Fintype.card ι - hammingNorm y) * X 1 ^ hammingNorm y : MvPolynomial (Fin 2) ℂ) =
      (X 0 + (Nat.card A - 1 : MvPolynomial (Fin 2) ℂ) * X 1) ^
          (Fintype.card ι - hammingNorm x) * (X 0 - X 1) ^ hammingNorm x := by
  classical
  have hcoord (b : A) :
      ∑ a : A, MvPolynomial.C (expCircle (A.pairing b a)) * (if a = 0 then X 0 else X 1) =
        if b = 0 then X 0 + (Nat.card A - 1 : MvPolynomial (Fin 2) ℂ) * X 1
        else X 0 - X 1 := by
    have hsplit (a : A) :
        MvPolynomial.C (expCircle (A.pairing b a)) *
            (if a = 0 then (X 0 : MvPolynomial (Fin 2) ℂ) else X 1) =
          MvPolynomial.C (expCircle (A.pairing b a)) * (X 1 : MvPolynomial (Fin 2) ℂ) +
            if a = 0 then X 0 - X 1 else 0 := by
      split_ifs with ha
      · subst ha
        simp only [pairing_zero_right, AddChar.map_zero_eq_one, map_one, one_mul]
        ring
      · simp
    rw [sum_congr rfl fun a _ ↦ hsplit a, sum_add_distrib, ← sum_mul, ← map_sum,
      sum_expCircle_pairing_eq_ite hA b]
    have hite : (∑ a : A, if a = 0 then (X 0 - X 1 : MvPolynomial (Fin 2) ℂ) else 0) =
        X 0 - X 1 := by
      simp [Finset.sum_ite_eq']
    rw [hite]
    split_ifs with hb
    · subst hb; simp only [map_natCast]; ring
    · simp only [map_zero, zero_mul, zero_add]
  have hdot (y : ι → A) :
      expCircle ((A.coordinatePower ι).pairing x y) =
        ∏ i : ι, expCircle (A.pairing (x i) (y i)) := by
    rw [coordinatePower_pairing]
    exact expCircle_sum univ fun i ↦ A.pairing (x i) (y i)
  simp_rw [smul_eq_C_mul, ← prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm, hdot, map_prod,
    ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun i a ↦ MvPolynomial.C (expCircle (A.pairing (x i) a)) *
    (if a = 0 then (X 0 : MvPolynomial (Fin 2) ℂ) else X 1)]
  simp_rw [hcoord]

/-- **The additive MacWilliams identity** for an additive code `C` over a nondegenerate finite
bilinear module `A`: `#C · W_{C⊥}(X, Y) = W_C(X + (#A - 1) Y, X - Y)` in `ℤ[X, Y]`. -/
theorem IsNondegenerate.natCard_mul_weightEnumerator_orthogonalComplement
    {A : FiniteBilinearModule.{u}} (hA : A.IsNondegenerate) {ι : Type v} [Fintype ι]
    [DecidableEq A] (C : AdditiveCode A ι) :
    (Nat.card C : MvPolynomial (Fin 2) ℤ) *
        (((A.coordinatePower ι).orthogonalComplement C : AddSubgroup (ι → A)) :
          Set (ι → A)).weightEnumerator =
      aeval ![X 0 + (Nat.card A - 1 : MvPolynomial (Fin 2) ℤ) * X 1, X 0 - X 1]
        (C : Set (ι → A)).weightEnumerator := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype ((A.coordinatePower ι).orthogonalComplement C) := Fintype.ofFinite _
  apply map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [Set.weightEnumerator_eq_sum
      ((A.coordinatePower ι).orthogonalComplement C : Set (ι → A)).toFinite,
    Set.weightEnumerator_eq_sum (C : Set (ι → A)).toFinite,
    sum_subtype (F := ‹Fintype ((A.coordinatePower ι).orthogonalComplement C)›) _
      fun _ ↦ Set.Finite.mem_toFinset _,
    sum_subtype (F := ‹Fintype C›) _ fun _ ↦ Set.Finite.mem_toFinset _]
  simp only [map_mul, map_natCast, map_sum, map_pow, map_add, map_sub, aeval_X, map_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_one]
  have hinner (y : ι → A) :
      MvPolynomial.C (∑ x : C, expCircle ((A.coordinatePower ι).pairing (x : ι → A) y)) =
        if y ∈ (A.coordinatePower ι).orthogonalComplement C then
          (Nat.card C : MvPolynomial (Fin 2) ℂ)
        else 0 := by
    rw [sum_expCircle_pairing_subgroup_eq_ite C y, apply_ite MvPolynomial.C]
    simp only [map_natCast, map_zero]
  conv_rhs =>
    arg 2; ext x
    rw [← sum_expCircle_pairing_smul_weightMonomial hA (x : ι → A)]
  rw [sum_comm]
  conv_rhs =>
    arg 2; ext y
    rw [← sum_smul, smul_eq_C_mul, hinner y, ite_mul, zero_mul]
  rw [← sum_filter, sum_subtype (Finset.univ.filter fun y : ι → A ↦
      y ∈ (A.coordinatePower ι).orthogonalComplement C)
    (fun y ↦ by rw [mem_filter, and_iff_right (mem_univ y)]), mul_sum]

/-- **The normalized additive MacWilliams identity**: for an additive code `C` over a nondegenerate
finite bilinear module `A`, `W_{C⊥}(X, Y) = (#C)⁻¹ W_C(X + (#A - 1) Y, X - Y)` over any field
`K` of characteristic zero. -/
theorem IsNondegenerate.map_weightEnumerator_orthogonalComplement
    {A : FiniteBilinearModule.{u}} (hA : A.IsNondegenerate) {ι : Type v} [Fintype ι]
    [DecidableEq A] (K : Type*) [Field K] [CharZero K] (C : AdditiveCode A ι) :
    MvPolynomial.map (Int.castRingHom K)
        (((A.coordinatePower ι).orthogonalComplement C : AddSubgroup (ι → A)) :
          Set (ι → A)).weightEnumerator =
      (Nat.card C : K)⁻¹ •
        aeval ![X 0 + (Nat.card A - 1 : MvPolynomial (Fin 2) K) * X 1, X 0 - X 1]
          (C : Set (ι → A)).weightEnumerator := by
  have hcast :
      aeval ![X 0 + (Nat.card A - 1 : MvPolynomial (Fin 2) K) * X 1, X 0 - X 1]
          (C : Set (ι → A)).weightEnumerator =
        MvPolynomial.map (Int.castRingHom K)
          (aeval ![X 0 + (Nat.card A - 1 : MvPolynomial (Fin 2) ℤ) * X 1, X 0 - X 1]
            (C : Set (ι → A)).weightEnumerator) := by
    rw [map_aeval, aeval_eq_eval₂Hom]
    congr 1
    refine ringHom_ext (fun r ↦ by simp) fun i ↦ ?_
    fin_cases i <;> simp
  rw [eq_inv_smul_iff₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), hcast,
    ← hA.natCard_mul_weightEnumerator_orthogonalComplement C, map_mul, map_natCast, smul_eq_C_mul,
    map_natCast]

/-- **The Krawtchouk form of the additive MacWilliams identity**, without division:
`#C · A_w(C⊥) = ∑ j ≤ n, A_j(C) · K_w(#A, n; j)`. -/
theorem IsNondegenerate.natCard_mul_weightDistribution_orthogonalComplement
    {A : FiniteBilinearModule.{u}} (hA : A.IsNondegenerate) {ι : Type v} [Fintype ι]
    [DecidableEq A] (C : AdditiveCode A ι) (w : ℕ) :
    (Nat.card C : ℤ) *
        (((A.coordinatePower ι).orthogonalComplement C : AddSubgroup (ι → A)) :
          Set (ι → A)).weightDistribution w =
      ∑ j ∈ range (Fintype.card ι + 1),
        ((C : Set (ι → A)).weightDistribution j : ℤ) *
          krawtchouk (Nat.card A) (Fintype.card ι) w j := by
  have h := congrArg (MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℤ)])
    (hA.natCard_mul_weightEnumerator_orthogonalComplement C)
  rw [map_mul, map_natCast, Set.aeval_weightEnumerator] at h
  have hvars : (fun i ↦ MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℤ)]
      (![X 0 + (Nat.card A - 1 : MvPolynomial (Fin 2) ℤ) * X 1, X 0 - X 1] i)) =
      ![1 + (Nat.card A - 1 : Polynomial ℤ) * Polynomial.X, 1 - Polynomial.X] := by
    funext i
    fin_cases i <;> simp
  rw [MvPolynomial.comp_aeval_apply, hvars, Set.weightEnumerator_def] at h
  simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff w) h
  simpa only [Polynomial.coeff_natCast_mul, Set.coeff_weightPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.algebraMap_eq, mul_assoc, Polynomial.coeff_C_mul, coeff_krawtchouk_generating]
    using hc

/-- **Rational normalized Krawtchouk formula** for the orthogonal complement of an additive code
over a nondegenerate finite bilinear module `A`. -/
theorem IsNondegenerate.weightDistribution_orthogonalComplement_eq_sum_div
    {A : FiniteBilinearModule.{u}} (hA : A.IsNondegenerate) {ι : Type v} [Fintype ι]
    [DecidableEq A] (C : AdditiveCode A ι) (w : ℕ) :
    ((((A.coordinatePower ι).orthogonalComplement C : AddSubgroup (ι → A)) :
        Set (ι → A)).weightDistribution w : ℚ) =
      (∑ j ∈ range (Fintype.card ι + 1),
        ((C : Set (ι → A)).weightDistribution j : ℚ) *
          (krawtchouk (Nat.card A) (Fintype.card ι) w j : ℚ)) / Nat.card C := by
  have hcard : (Nat.card C : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := C)).ne'
  apply (eq_div_iff hcard).mpr
  rw [mul_comm]
  exact_mod_cast hA.natCard_mul_weightDistribution_orthogonalComplement C w

/-- **Minimum distance lower bound via Krawtchouk vanishing**: if `(C⊥) ≠ ⊥` and the
Krawtchouk transform of `C` vanishes for all weights `1 ≤ w < d`, then `C⊥` has minimum Hamming
distance at least `d`. -/
theorem IsNondegenerate.le_hammingMinDist_orthogonalComplement
    {A : FiniteBilinearModule.{u}} (hA : A.IsNondegenerate) {ι : Type v} [Fintype ι]
    [DecidableEq A] {C : AdditiveCode A ι}
    (hne : ((A.coordinatePower ι).orthogonalComplement C : AddSubgroup (ι → A)) ≠ ⊥) {d : ℕ}
    (hvan : ∀ w : ℕ, 1 ≤ w → w < d →
      ∑ j ∈ range (Fintype.card ι + 1),
        ((C : Set (ι → A)).weightDistribution j : ℤ) *
          krawtchouk (Nat.card A) (Fintype.card ι) w j = 0) :
    d ≤ Set.hammingMinDist
      (((A.coordinatePower ι).orthogonalComplement C : AddSubgroup (ι → A)) : Set (ι → A)) := by
  rw [Set.le_hammingMinDist_iff_hammingNorm hne]
  intro x hx hx0
  by_contra hlt
  have hpos : 1 ≤ hammingNorm x := Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hx0)
  have hlt' : hammingNorm x < d := Nat.lt_of_not_le hlt
  have hkmul := hA.natCard_mul_weightDistribution_orthogonalComplement C (hammingNorm x)
  rw [hvan (hammingNorm x) hpos hlt', mul_eq_zero] at hkmul
  have hc0 : (Nat.card C : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.card_pos (α := C)).ne'
  have hwt0 :
      (((A.coordinatePower ι).orthogonalComplement C : AddSubgroup (ι → A)) :
        Set (ι → A)).weightDistribution (hammingNorm x) = 0 := by
    exact_mod_cast hkmul.resolve_left hc0
  have hne_wt :
      (((A.coordinatePower ι).orthogonalComplement C : AddSubgroup (ι → A)) :
        Set (ι → A)).weightDistribution (hammingNorm x) ≠ 0 :=
    (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨x, hx, rfl⟩
  exact hne_wt hwt0

/-- **MacWilliams identity for Lagrangian additive codes**: when `C = C⊥` over a nondegenerate
finite bilinear module `A`, `#C · W_C(X, Y) = W_C(X + (#A - 1) Y, X - Y)`. -/
theorem IsLagrangian.natCard_mul_weightEnumerator
    {A : FiniteBilinearModule.{u}} (hA : A.IsNondegenerate) {ι : Type v} [Fintype ι]
    [DecidableEq A] {C : AdditiveCode A ι}
    (hC : (A.coordinatePower ι).IsLagrangian C) :
    (Nat.card C : MvPolynomial (Fin 2) ℤ) * (C : Set (ι → A)).weightEnumerator =
      aeval ![X 0 + (Nat.card A - 1 : MvPolynomial (Fin 2) ℤ) * X 1, X 0 - X 1]
        (C : Set (ι → A)).weightEnumerator := by
  have heq : (A.coordinatePower ι).orthogonalComplement C = C :=
    ((A.coordinatePower ι).isLagrangian_def C).mp hC |>.symm
  simpa only [heq] using hA.natCard_mul_weightEnumerator_orthogonalComplement C

end TauCeti.FiniteBilinearModule

namespace CodingTheory

open TauCeti.FiniteBilinearModule

private def repGen10 :
    Fin 2 → (FiniteQuadraticModule.dyadicU 1).toFiniteBilinearModule :=
  fun _ ↦ ((1 : ZMod (2 ^ 1)), (0 : ZMod (2 ^ 1)))

private def repGen01 :
    Fin 2 → (FiniteQuadraticModule.dyadicU 1).toFiniteBilinearModule :=
  fun _ ↦ ((0 : ZMod (2 ^ 1)), (1 : ZMod (2 ^ 1)))

/-- Concrete non-degenerate Lagrangian length-2 repetition code witness over `dyadicU 1`, with
cardinality `4`, orthogonal complement equal to itself, and minimum Hamming distance `2`. -/
noncomputable def dyadicUOneRepetitionCode :
    AdditiveCode (FiniteQuadraticModule.dyadicU 1).toFiniteBilinearModule (Fin 2) :=
  AddSubgroup.closure {repGen10, repGen01}

private def diagFin2Hom (B : Type*) [AddCommGroup B] : B →+ (Fin 2 → B) where
  toFun b _ := b
  map_zero' := rfl
  map_add' _ _ := rfl

section DyadicUOneWitness

/-- Local decidable equality instance on `dyadicU 1` for the concrete witness theorem. -/
local instance instDecidableEqDyadicUOneAdditive :
    DecidableEq (FiniteQuadraticModule.dyadicU 1) :=
  inferInstanceAs (DecidableEq (ZMod (2 ^ 1) × ZMod (2 ^ 1)))

/-- The concrete witness `dyadicUOneRepetitionCode` is Lagrangian for `(dyadicU 1).coordinatePower`,
and its orthogonal complement has minimum Hamming distance `2`. -/
theorem dyadicUOneRepetitionCode_properties :
    let A := (FiniteQuadraticModule.dyadicU 1).toFiniteBilinearModule
    (A.coordinatePower (Fin 2)).IsLagrangian dyadicUOneRepetitionCode ∧
      Nat.card dyadicUOneRepetitionCode = 4 ∧
      Set.hammingMinDist
        (((A.coordinatePower (Fin 2)).orthogonalComplement dyadicUOneRepetitionCode :
          AddSubgroup (Fin 2 → A)) : Set (Fin 2 → A)) = 2 := by
  let A := (FiniteQuadraticModule.dyadicU 1).toFiniteBilinearModule
  have hA : A.IsNondegenerate := FiniteQuadraticModule.isNondegenerate_dyadicU 1
  have himg : dyadicUOneRepetitionCode = (diagFin2Hom A).range := by
    ext x
    rw [dyadicUOneRepetitionCode]
    simp only [AddSubgroup.mem_closure, AddMonoidHom.mem_range, diagFin2Hom,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    constructor
    · intro hx
      refine hx (diagFin2Hom A).range ?_
      intro y hy
      rcases hy with rfl | rfl
      · exact ⟨((1 : ZMod (2 ^ 1)), (0 : ZMod (2 ^ 1))), rfl⟩
      · exact ⟨((0 : ZMod (2 ^ 1)), (1 : ZMod (2 ^ 1))), rfl⟩
    · rintro ⟨⟨a, b⟩, rfl⟩ K hK
      have h10 : repGen10 ∈ K := hK (Set.mem_insert _ _)
      have h01 : repGen01 ∈ K := hK (Set.mem_insert_of_mem _ rfl)
      have hsub : (fun _ : Fin 2 ↦ ((a, b) : A)) =
          a.val • repGen10 + b.val • repGen01 := by
        funext i
        change ((a, b) : ZMod (2 ^ 1) × ZMod (2 ^ 1)) =
          a.val • ((1 : ZMod (2 ^ 1)), (0 : ZMod (2 ^ 1))) +
            b.val • ((0 : ZMod (2 ^ 1)), (1 : ZMod (2 ^ 1)))
        refine Prod.ext ?_ ?_ <;> simp
      rw [hsub]
      exact K.add_mem (K.nsmul_mem h10 _) (K.nsmul_mem h01 _)
  have hinj : Function.Injective (diagFin2Hom A) := fun x y hxy ↦ congrFun hxy 0
  have hcard : Nat.card dyadicUOneRepetitionCode = 4 := by
    rw [himg]
    change Nat.card (Set.range (diagFin2Hom A)) = 4
    rw [Nat.card_congr (Equiv.ofInjective (diagFin2Hom A) hinj).symm]
    exact FiniteQuadraticModule.natCard_dyadicU 1
  have hiso : (A.coordinatePower (Fin 2)).IsIsotropic dyadicUOneRepetitionCode := by
    rw [dyadicUOneRepetitionCode, isIsotropic_closure_iff]
    intro x hx y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rw [coordinatePower_pairing, Fin.sum_univ_two]
      simp only [A, repGen10, FiniteQuadraticModule.dyadicU_pairing, mul_zero, map_zero, add_zero]
    · rw [coordinatePower_pairing, Fin.sum_univ_two]
      simp only [A, repGen10, repGen01, FiniteQuadraticModule.dyadicU_pairing, mul_one, mul_zero,
        add_zero]
      rw [← map_add, show (1 : ZMod (2 ^ 1)) + 1 = 0 by decide, map_zero]
    · rw [coordinatePower_pairing, Fin.sum_univ_two]
      simp only [A, repGen10, repGen01, FiniteQuadraticModule.dyadicU_pairing, mul_zero, mul_one,
        zero_add]
      rw [← map_add, show (1 : ZMod (2 ^ 1)) + 1 = 0 by decide, map_zero]
    · rw [coordinatePower_pairing, Fin.sum_univ_two]
      simp only [A, repGen01, FiniteQuadraticModule.dyadicU_pairing, zero_mul, add_zero, map_zero]
  have hcard_sq :
      Nat.card dyadicUOneRepetitionCode ^ 2 = Nat.card (A.coordinatePower (Fin 2)) := by
    rw [hcard]
    change 4 ^ 2 = Nat.card (Fin 2 → FiniteQuadraticModule.dyadicU 1)
    rw [Nat.card_fun, FiniteQuadraticModule.natCard_dyadicU 1, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    norm_num
  have hlag : (A.coordinatePower (Fin 2)).IsLagrangian dyadicUOneRepetitionCode :=
    IsIsotropic.isLagrangian_of_card_sq_eq _ hiso (hA.coordinatePower (Fin 2)) hcard_sq
  have hmin : Set.hammingMinDist
      (((A.coordinatePower (Fin 2)).orthogonalComplement dyadicUOneRepetitionCode :
        AddSubgroup (Fin 2 → A)) : Set (Fin 2 → A)) = 2 := by
    have heq : (A.coordinatePower (Fin 2)).orthogonalComplement dyadicUOneRepetitionCode =
        dyadicUOneRepetitionCode :=
      ((A.coordinatePower (Fin 2)).isLagrangian_def _).mp hlag |>.symm
    rw [heq]
    have hmem : ∀ x ∈ dyadicUOneRepetitionCode, x ≠ 0 → hammingNorm x = 2 := by
      rw [himg]
      rintro _ ⟨a, rfl⟩ ha
      have ha0 : a ≠ 0 := fun h ↦ ha (by subst h; rfl)
      rw [hammingNorm, show (univ.filter fun i : Fin 2 ↦ diagFin2Hom A a i ≠ 0) = univ by
        ext i; simp [diagFin2Hom, ha0]]
      simp
    have hw_diag : repGen10 ∈ dyadicUOneRepetitionCode :=
      AddSubgroup.subset_closure (Set.mem_insert _ _)
    have hne : dyadicUOneRepetitionCode ≠ ⊥ := by
      intro hbot
      rw [hbot, AddSubgroup.mem_bot] at hw_diag
      have h0 := congrFun hw_diag 0
      exact absurd (congrArg Prod.fst h0) (by decide)
    refine le_antisymm ?_ ((Set.le_hammingMinDist_iff_hammingNorm hne).mpr fun x hx hx0 ↦
      (hmem x hx hx0).ge)
    exact (Set.hammingMinDist_le_card (C := (dyadicUOneRepetitionCode : Set (Fin 2 → A)))).trans
      (by simp)
  exact ⟨hlag, hcard, hmin⟩

end DyadicUOneWitness

end CodingTheory
