module

public import PaperLib.FieldTheory.GaloisGroups.DisjointCritWreath.GeometricTower

import TauCeti.FieldTheory.FunctionField.Place.Extension.Abhyankar

/-!
# Tameness at Infinity and Exact Tower Degrees for Polynomial Maps

Let $K$ be an algebraically closed field and $p \in K[X]$ a polynomial of degree $d \ge 2$ with
$(d : K) \ne 0$. Viewing $p$ as the rational map $(p, 1)$ of formal degree $d$, every finite
critical point $a \in K$ satisfies $p'(a) = 0$, while $\infty$ is always a fixed projective
critical point ($p^{[m]}(\infty) = \infty$) whose preimage ramification is completely tame:

1. **Hurwitz tame-at-$\infty$ rigidity**: over an algebraically closed constant field $K$, any
   finite separable extension $F / \mathrm{RatFunc}\,K$ unramified at all finite places and tamely
   ramified over $\infty$ ($\mathrm{char}(K) \nmid e(Q \mid P_\infty)$ for all $Q \mid P_\infty$)
   must have $[F : \mathrm{RatFunc}\,K] = 1$
   (`RatFunc.finrank_eq_one_of_forall_isUnramified_ne_infty_of_isTame`).
2. **Tame $\infty$-adic ramification in polynomial preimage splitting fields**: for every level
   $n \in \mathbb{N}$ and every place $Q$ of $M = (\mathrm{RatFunc}\,K)(F_n^{-1}(0))$ lying over
   $P_\infty$, $e(Q \mid P_\infty) \mid d^n$ by Newton-polygon valuation at $P_\infty$ and
   Abhyankar's lemma
   (`Polynomial.ramificationIdx_adjoin_rootSet_iteratedPreimagePoly_one_right_infty`).
3. **Exact geometric tower degree under disjoint affine critical orbits**: when $(d : K) \ne 0$
   and the affine critical orbits $\{f^{\circ m}(a) : p'(a) = 0,\, m \in \mathbb{N}\}$ are
   pairwise disjoint and injective, the depth-$n$ preimage splitting field satisfies
   $[E_n : \mathrm{RatFunc}\,K] = [E_1 : \mathrm{RatFunc}\,K]^{\sum_{k < n} d^k}$ for every
   $n \in \mathbb{N}$
   `Polynomial.finrank_adjoin_rootSet_iteratedPreimagePoly_one_right_of_disjoint_affineCritOrbits`.

## Main declarations

* `RatFunc.finrank_eq_one_of_forall_isUnramified_ne_infty_of_isTame`
* `Polynomial.ramificationIdx_adjoin_rootSet_iteratedPreimagePoly_one_right_infty`
* `Polynomial.finrank_adjoin_rootSet_iteratedPreimagePoly_one_right_of_disjoint_affineCritOrbits`
-/

@[expose] public section

open Polynomial IntermediateField Module

/-! ### 1. Genus-Zero Hurwitz Rigidity with Tame Ramification at Infinity -/

namespace RatFunc

section

open TauCeti

/-- **Hurwitz rigidity with tame ramification at $\infty$**: over an algebraically closed field $K$,
every finite separable extension $F / \mathrm{RatFunc}\,K$ that is unramified at all finite places
and satisfies $\mathrm{char}(K) \nmid e(Q \mid P_\infty)$ for every place $Q$ of $F$ lying over
`TauCeti.Place.infty K` has $[F : \mathrm{RatFunc}\,K] = 1$. -/
theorem finrank_eq_one_of_forall_isUnramified_ne_infty_of_isTame
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] [Algebra.IsSeparable (RatFunc K) F]
    (hunram_fin : ∀ P : Place K (RatFunc K), P ≠ Place.infty K → P.IsUnramified (k' := K) (F' := F))
    (htame_inf : ∀ Q : Place K F, Q.restrict K (RatFunc K) = Place.infty K →
      ((Place.ramificationIdx (RatFunc K) Q : ℕ) : K) ≠ 0) :
    Module.finrank (RatFunc K) F = 1 := by
  classical
  have hF : IsFunctionField K F := isFunctionField_iff_functionField.mpr inferInstance
  have hex : IsIntegrallyClosedIn K F := isIntegrallyClosedIn_of_isAlgClosed
  have htame_all : ∀ Q : Place K F, Place.IsTame K (RatFunc K) Q := by
    intro Q
    rw [Place.isTame_iff_isSeparable_residueField K (RatFunc K) Q]
    refine ⟨Polynomial.isSeparable_residueField_of_isAlgClosed (IsFunctionField.ratFunc K) Q, ?_⟩
    have he_ne_K : ((Place.ramificationIdx (RatFunc K) Q : ℕ) : K) ≠ 0 := by
      by_cases hQ : Q.restrict K (RatFunc K) = Place.infty K
      · exact htame_inf Q hQ
      · have hram1 : Place.ramificationIdx (RatFunc K) Q = 1 :=
          (((Place.isUnramified_iff _).mp (hunram_fin _ hQ)).2 Q rfl).1
        rw [hram1, Nat.cast_one]
        exact one_ne_zero
    intro he0
    apply he_ne_K
    apply (algebraMap K (Q.restrict K (RatFunc K)).ResidueField).injective
    rw [map_natCast, map_zero]
    exact he0
  have hhur :=
    (two_mul_genus_sub_two_eq_iff_forall_isTame (IsFunctionField.ratFunc K) hF
      inferInstance hex).mpr htame_all
  rw [geometricDegree_eq_finrank, genus_ratFunc] at hhur
  set D : Divisor K F := Divisor.tameDifferent K F (IsFunctionField.ratFunc K)
  set s : Finset (Place K F) :=
    (Place.finite_setOf_restrict_eq (k := K) (k' := K) (F := RatFunc K) (F' := F)
      (Place.infty K)).toFinset
  have hsupp_sub : D.support ⊆ s := by
    intro Q hQ
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    by_contra hQ_ne
    have hram1 : Place.ramificationIdx (RatFunc K) Q = 1 :=
      (((Place.isUnramified_iff _).mp (hunram_fin _ hQ_ne)).2 Q rfl).1
    have hcoeff0 : D Q = 0 := by
      change D.coeff Q = 0
      rw [Divisor.coeff_tameDifferent, hram1, Nat.cast_one, sub_self]
    exact (Finsupp.mem_support_iff.mp hQ) hcoeff0
  have hD_le_s : Divisor.degree D ≤ ∑ Q ∈ s, D Q * (Q.degree : ℤ) := by
    rw [Divisor.degree_eq_sum_support]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsupp_sub fun Q _ _ ↦ ?_
    have hpos := Place.ramificationIdx_pos (RatFunc K) Q
    have hcoeff_nn : 0 ≤ D Q := by
      change 0 ≤ D.coeff Q
      rw [Divisor.coeff_tameDifferent]
      omega
    exact mul_nonneg hcoeff_nn (Int.natCast_nonneg _)
  have hs_le : ∑ Q ∈ s, D Q * (Q.degree : ℤ) ≤
      (Module.finrank (RatFunc K) F : ℤ) - (s.card : ℤ) := by
    calc ∑ Q ∈ s, D Q * (Q.degree : ℤ)
        = ∑ Q ∈ s, ((Place.ramificationIdx (RatFunc K) Q : ℤ) - 1) := by
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          have hdeg : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
          change D.coeff Q * (Q.degree : ℤ) = _
          rw [Divisor.coeff_tameDifferent, hdeg, Nat.cast_one, mul_one]
      _ ≤ ∑ Q ∈ s,
            ((Place.ramificationIdx (RatFunc K) Q *
              Place.relativeDegree K (RatFunc K) Q : ℕ) : ℤ) - (s.card : ℤ) := by
          rw [show (s.card : ℤ) = ∑ _Q ∈ s, (1 : ℤ) from by simp, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun Q _ ↦ ?_
          have hrel := Place.one_le_relativeDegree K (RatFunc K) Q
          have hle : Place.ramificationIdx (RatFunc K) Q ≤
              Place.ramificationIdx (RatFunc K) Q * Place.relativeDegree K (RatFunc K) Q :=
            Nat.le_mul_of_pos_right _ hrel
          omega
      _ ≤ (Module.finrank (RatFunc K) F : ℤ) - (s.card : ℤ) := by
          have hfund := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank
            (k := K) (k' := K) (F := RatFunc K) (F' := F) (Place.infty K) s
            fun Q hQ ↦ (Set.Finite.mem_toFinset _).mp hQ
          have hfund_int : (∑ Q ∈ s, ((Place.ramificationIdx (RatFunc K) Q *
              Place.relativeDegree K (RatFunc K) Q : ℕ) : ℤ)) ≤
              (Module.finrank (RatFunc K) F : ℤ) := by
            exact_mod_cast hfund
          omega
  obtain ⟨Q₀, hQ₀⟩ :=
    Place.restrict_surjective_of_finiteDimensional (IsFunctionField.ratFunc K) hF (Place.infty K)
  have hs_ne : s.Nonempty := ⟨Q₀, (Set.Finite.mem_toFinset _).mpr hQ₀⟩
  have hs_pos : (1 : ℤ) ≤ s.card := by exact_mod_cast hs_ne.card_pos
  have hfin_pos : 1 ≤ Module.finrank (RatFunc K) F := Module.finrank_pos
  have hfin_le1 : Module.finrank (RatFunc K) F ≤ 1 := by
    have hg_nn : (0 : ℤ) ≤ genus K F := Int.natCast_nonneg _
    omega
  omega

end

end RatFunc

/-! ### 2. Tame Ramification at Infinity for Polynomial Maps -/

namespace Polynomial

section PolynomialTameInfty

variable {K : Type*} [Field K]

/-- For a polynomial $p \in K[X]$ of degree $d \ge 2$ with $(d : K) \ne 0$, $(p, 1)$ is a rational
map pair of formal degree $d$ with $p' \ne 0$ and $W(p, 1) \ne 0$. -/
private lemma isRationalMapPair_and_wronskian_one_right {d : ℕ} (hd : 2 ≤ d) {p : K[X]}
    (hp_deg : p.natDegree = d) (hd_cast : (d : K) ≠ 0) :
    IsRationalMapPair d p 1 ∧ wronskian p 1 ≠ 0 := by
  have hp_ne : p ≠ 0 := ne_zero_of_natDegree_gt (hp_deg ▸ (by omega : 0 < d))
  have hpair : IsRationalMapPair d p 1 :=
    ⟨Or.inr one_ne_zero, by simp [hp_deg], isCoprime_one_right⟩
  have hp'_ne : p.derivative ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun f : K[X] ↦ f.coeff (d - 1)) h0
    rw [coeff_zero, coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_add_cancel, mul_eq_zero]
      at hcoeff
    rcases hcoeff with hdc | hdlc
    · exact (leadingCoeff_ne_zero.mpr hp_ne) (by rw [leadingCoeff, hp_deg]; exact hdc)
    · exact hd_cast hdlc
  have hw_ne : wronskian p 1 ≠ 0 := by
    rw [show (1 : K[X]) = C 1 from C_1.symm, wronskian_C_right, C_1, one_mul, neg_ne_zero]
    exact hp'_ne
  exact ⟨hpair, hw_ne⟩

/-- Projective evaluation of a polynomial map $(p, 1)$ of degree $d \ge 1$ fixes `P1.infty`. -/
lemma evalP1_one_right_infty {L : Type*} [Field L] [Algebra K L] {d : ℕ} (hd : 1 ≤ d)
    {p : K[X]} :
    evalP1 L d p 1 P1.infty = P1.infty := by
  rw [evalP1_infty]
  have h1d : (1 : K[X]).coeff d = 0 := coeff_eq_zero_of_natDegree_lt (by simp; omega)
  rw [h1d, map_zero, P1.mkHom_zero_right]

/-- Iterated projective evaluation of a polynomial map $(p, 1)$ fixes `P1.infty` for every
iterate $m \in \mathbb{N}$. -/
lemma evalP1_iterate_one_right_infty {L : Type*} [Field L] [Algebra K L] {d : ℕ} (hd : 1 ≤ d)
    {p : K[X]} (m : ℕ) :
    (evalP1 L d p 1)^[m] P1.infty = P1.infty := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, evalP1_one_right_infty hd]

/-- Over a field $M / \mathrm{RatFunc}\,K$ in which `w` is a root of $p^{[n]}(X) - t$, the place
of `(RatFunc K)⟮w⟯` lying under `Q` over `Place.infty K` has ramification index $d^n$. -/
private lemma ramificationIdx_adjoin_simple_polyIterate_infty
    {M : Type*} [Field M] [Algebra K M] [Algebra (RatFunc K) M]
    [IsScalarTower K (RatFunc K) M] [FiniteDimensional (RatFunc K) M]
    {d : ℕ} (hd : 2 ≤ d) {p : K[X]} (hp_deg : p.natDegree = d) {n : ℕ}
    {w : M} (hw : w ∈ (iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)).rootSet M)
    (Q : TauCeti.Place K M) (hQ_inf : Q.restrict K (RatFunc K) = TauCeti.Place.infty K) :
    TauCeti.Place.ramificationIdx (RatFunc K)
      (Q.restrict K ((RatFunc K)⟮w⟯ : IntermediateField (RatFunc K) M)) = d ^ n := by
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  have hp_ne : p ≠ 0 := ne_zero_of_natDegree_gt (hp_deg ▸ (by omega : 0 < d))
  have hpair : IsRationalMapPair d p 1 :=
    ⟨Or.inr one_ne_zero, by simp [hp_deg], isCoprime_one_right⟩
  let Fn := iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)
  have hFn_ne : Fn ≠ 0 := iteratedPreimagePoly_ne_zero hpair n ht
  set Kw : IntermediateField (RatFunc K) M := (RatFunc K)⟮w⟯
  have _ : FiniteDimensional (RatFunc K) Kw :=
    IntermediateField.adjoin.finiteDimensional
      (IsAlgebraic.isIntegral ⟨Fn, hFn_ne, aeval_eq_zero_of_mem_rootSet hw⟩)
  have _ : FiniteDimensional Kw M := Module.Finite.of_restrictScalars_finite (RatFunc K) Kw M
  have _ : Algebra.IsIntegral (RatFunc K) Kw := Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsIntegral Kw M := Algebra.IsIntegral.of_finite _ _
  have _ : IsScalarTower K (RatFunc K) Kw :=
    IsScalarTower.of_algebraMap_eq fun c ↦
      Subtype.ext (IsScalarTower.algebraMap_apply K (RatFunc K) M c)
  have _ : IsScalarTower K Kw M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let Qw : TauCeti.Place K Kw := Q.restrict K Kw
  have hQw_inf : Qw.restrict K (RatFunc K) = TauCeti.Place.infty K := by
    rw [show Qw.restrict K (RatFunc K) = Q.restrict K (RatFunc K) from
      TauCeti.Place.restrict_restrict Q]
    exact hQ_inf
  let w1 : Kw := ⟨w, mem_adjoin_simple_self (RatFunc K) w⟩
  have hw1_root : aeval w1 Fn = 0 := by
    apply (algebraMap Kw M).injective
    rw [map_zero, ← aeval_algebraMap_apply]
    exact aeval_eq_zero_of_mem_rootSet hw
  have hX_eq_aeval : algebraMap (RatFunc K) Kw RatFunc.X = aeval w1 (p.polyIterate n) := by
    have heq := hw1_root
    change aeval w1 (iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)) = 0 at heq
    rw [iteratedPreimagePoly_one_right hp_deg.le, map_sub, aeval_C, aeval_map_algebraMap,
      sub_eq_zero] at heq
    exact heq.symm
  have hw1_ord_neg : Qw.ord w1 < 0 := by
    by_contra hge
    rw [not_lt] at hge
    have hw1_mem : w1 ∈ Qw.integers := Qw.mem_integers_iff_ord_nonneg.mpr hge
    have hX_mem : algebraMap (RatFunc K) Kw RatFunc.X ∈ Qw.integers := by
      rw [hX_eq_aeval, aeval_def, eval₂_eq_sum_range]
      exact sum_mem fun i _ ↦ mul_mem (Qw.algebraMap_mem_integers _) (pow_mem hw1_mem i)
    have hX_mem_RF : RatFunc.X ∈ (Qw.restrict K (RatFunc K)).integers :=
      (TauCeti.Place.mem_integers_restrict_iff K (RatFunc K) Qw RatFunc.X).mpr hX_mem
    rw [hQw_inf, TauCeti.Place.mem_integers_iff_ord_nonneg,
      TauCeti.Place.ord_infty, RatFunc.intDegree_X] at hX_mem_RF
    omega
  have hw1_ne : w1 ≠ 0 := fun h0 ↦ by rw [h0, TauCeti.Place.ord_zero] at hw1_ord_neg; omega
  set P := p.polyIterate n
  have hP_deg : P.natDegree = d ^ n := by rw [natDegree_polyIterate, hp_deg]
  have hP_pos : 1 ≤ d ^ n := one_le_pow₀ (by omega)
  have hP_ne : P ≠ 0 := ne_zero_of_natDegree_gt (hP_deg ▸ (by omega : 0 < d ^ n))
  have hP_coeff : P.coeff (d ^ n) ≠ 0 := by
    rw [← hP_deg]; exact leadingCoeff_ne_zero.mpr hP_ne
  let f : ℕ → Kw := fun i ↦ algebraMap K Kw (P.coeff i) * w1 ^ i
  have haeval_sum : aeval w1 P = ∑ i ∈ Finset.range (d ^ n + 1), f i := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, hP_deg]
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, f]
  have hfj_ne : f (d ^ n) ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (algebraMap K Kw).injective).mpr hP_coeff)
      (pow_ne_zero _ hw1_ne)
  have hord_fj : Qw.ord (f (d ^ n)) = (d ^ n : ℤ) * Qw.ord w1 := by
    rw [Qw.ord_mul ((map_ne_zero_iff _ (algebraMap K Kw).injective).mpr hP_coeff)
        (pow_ne_zero _ hw1_ne),
      Qw.ord_algebraMap, Qw.ord_pow, zero_add]
    push_cast; rfl
  have hord_lt : ∀ i ∈ Finset.range (d ^ n + 1), i ≠ d ^ n →
      Qw.ord (f (d ^ n)) < Qw.ord (f i) := by
    intro i hi hij
    have hi_lt : i < d ^ n := by rw [Finset.mem_range] at hi; omega
    by_cases hci : P.coeff i = 0
    · have hfi0 : f i = 0 := by simp [f, hci]
      rw [hfi0, Qw.ord_zero, hord_fj]
      have hdn_pos : (0 : ℤ) < d ^ n := by exact_mod_cast hP_pos
      nlinarith
    · have hfi_ne : f i ≠ 0 :=
        mul_ne_zero ((map_ne_zero_iff _ (algebraMap K Kw).injective).mpr hci) (pow_ne_zero _ hw1_ne)
      have hord_fi : Qw.ord (f i) = (i : ℤ) * Qw.ord w1 := by
        rw [Qw.ord_mul ((map_ne_zero_iff _ (algebraMap K Kw).injective).mpr hci)
            (pow_ne_zero _ hw1_ne),
          Qw.ord_algebraMap, Qw.ord_pow, zero_add]
      rw [hord_fj, hord_fi]
      have hi_lt_int : (i : ℤ) < (d ^ n : ℤ) := by exact_mod_cast hi_lt
      nlinarith
  have hord_aeval : Qw.ord (aeval w1 P) = (d ^ n : ℤ) * Qw.ord w1 := by
    rw [haeval_sum, Qw.ord_sum_eq_of_forall_lt (Finset.self_mem_range_succ (d ^ n))
      hfj_ne hord_lt, hord_fj]
  have hord_X : Qw.ord (algebraMap (RatFunc K) Kw RatFunc.X) =
      -(TauCeti.Place.ramificationIdx (RatFunc K) Qw : ℤ) := by
    rw [TauCeti.Place.ord_algebraMap_restrict K (RatFunc K) Qw RatFunc.X, hQw_inf,
      TauCeti.Place.ord_infty, RatFunc.intDegree_X]
    ring
  rw [← hX_eq_aeval, hord_X] at hord_aeval
  have hge_pow : d ^ n ≤ TauCeti.Place.ramificationIdx (RatFunc K) Qw := by
    have hneg_ge : (1 : ℤ) ≤ -Qw.ord w1 := by omega
    have h1 : (d ^ n : ℤ) ≤ (TauCeti.Place.ramificationIdx (RatFunc K) Qw : ℤ) := by
      calc (d ^ n : ℤ) = (d ^ n : ℤ) * 1 := (mul_one _).symm
        _ ≤ (d ^ n : ℤ) * (-Qw.ord w1) := mul_le_mul_of_nonneg_left hneg_ge (Int.natCast_nonneg _)
        _ = (TauCeti.Place.ramificationIdx (RatFunc K) Qw : ℤ) := by linarith
    exact_mod_cast h1
  have hle_fin : TauCeti.Place.ramificationIdx (RatFunc K) Qw ≤ Module.finrank (RatFunc K) Kw :=
    TauCeti.Place.ramificationIdx_le_finrank (RatFunc K) Qw
  have hfin_le : Module.finrank (RatFunc K) Kw ≤ d ^ n := by
    have hw_int : IsIntegral (RatFunc K) w :=
      IsAlgebraic.isIntegral ⟨Fn, hFn_ne, aeval_eq_zero_of_mem_rootSet hw⟩
    rw [show Kw = (RatFunc K)⟮w⟯ from rfl, IntermediateField.adjoin.finrank hw_int]
    exact (natDegree_le_of_dvd (minpoly.dvd (RatFunc K) w (aeval_eq_zero_of_mem_rootSet hw))
      hFn_ne).trans_eq (natDegree_iteratedPreimagePoly hpair n ht)
  exact le_antisymm (hle_fin.trans hfin_le) hge_pow

private lemma ramificationIdx_adjoin_finset_polyIterate_infty
    [PerfectField K]
    {d : ℕ} (hd : 2 ≤ d) {p : K[X]} (hp_deg : p.natDegree = d) (hd_cast : (d : K) ≠ 0)
    (n : ℕ) {M : Type*} [Field M] [Algebra K M] [Algebra (RatFunc K) M]
    [IsScalarTower K (RatFunc K) M] [FiniteDimensional (RatFunc K) M]
    [Algebra.IsSeparable (RatFunc K) M]
    (Q : TauCeti.Place K M) (hQ_inf : Q.restrict K (RatFunc K) = TauCeti.Place.infty K)
    (S : Finset M)
    (hS : (S : Set M) ⊆ (iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)).rootSet M) :
    TauCeti.Place.ramificationIdx (RatFunc K)
      (Q.restrict K (IntermediateField.adjoin (RatFunc K) (S : Set M))) ∣ d ^ n := by
  classical
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  obtain ⟨hpair, _⟩ := isRationalMapPair_and_wronskian_one_right hd hp_deg hd_cast
  have hFn_ne : iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K) ≠ 0 :=
    iteratedPreimagePoly_ne_zero hpair n ht
  have _ : PerfectField (Q.restrict K (RatFunc K)).ResidueField :=
    TauCeti.Place.perfectField_residueField _ (TauCeti.IsFunctionField.ratFunc K)
  induction S using Finset.induction with
  | empty =>
    have hbot : IntermediateField.adjoin (RatFunc K) ((∅ : Finset M) : Set M) = ⊥ := by simp
    have _ : FiniteDimensional (RatFunc K)
        (IntermediateField.adjoin (RatFunc K) ((∅ : Finset M) : Set M)) := by
      rw [hbot]; infer_instance
    have _ : FiniteDimensional
        (IntermediateField.adjoin (RatFunc K) ((∅ : Finset M) : Set M)) M :=
      Module.Finite.of_restrictScalars_finite (RatFunc K) _ M
    have _ : Algebra.IsIntegral
        (IntermediateField.adjoin (RatFunc K) ((∅ : Finset M) : Set M)) M :=
      Algebra.IsIntegral.of_finite _ _
    have hle1 : TauCeti.Place.ramificationIdx (RatFunc K)
        (Q.restrict K (IntermediateField.adjoin (RatFunc K) ((∅ : Finset M) : Set M))) ≤ 1 := by
      calc TauCeti.Place.ramificationIdx (RatFunc K)
            (Q.restrict K (IntermediateField.adjoin (RatFunc K) ((∅ : Finset M) : Set M)))
          ≤ Module.finrank (RatFunc K)
              (IntermediateField.adjoin (RatFunc K) ((∅ : Finset M) : Set M)) :=
            TauCeti.Place.ramificationIdx_le_finrank (RatFunc K) _
        _ = 1 := by rw [hbot, IntermediateField.finrank_bot]
    have hpos := TauCeti.Place.ramificationIdx_pos (RatFunc K)
      (Q.restrict K (IntermediateField.adjoin (RatFunc K) ((∅ : Finset M) : Set M)))
    have heq1 : TauCeti.Place.ramificationIdx (RatFunc K)
        (Q.restrict K (IntermediateField.adjoin (RatFunc K) ((∅ : Finset M) : Set M))) = 1 := by
      omega
    rw [heq1]; exact one_dvd _
  | insert w S _ ih =>
    have hw_root : w ∈ (iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)).rootSet M :=
      hS (by simp)
    have hS_sub : (S : Set M) ⊆
        (iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)).rootSet M :=
      fun x hx ↦ hS (by simp [hx])
    have hih := ih hS_sub
    let E₁ : IntermediateField (RatFunc K) M := (RatFunc K)⟮w⟯
    let E₂ : IntermediateField (RatFunc K) M := IntermediateField.adjoin (RatFunc K) (S : Set M)
    have hsup_eq : IntermediateField.adjoin (RatFunc K) ((insert w S : Finset M) : Set M) =
        E₁ ⊔ E₂ := by
      rw [Finset.coe_insert]
      apply le_antisymm
      · refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro x (rfl | hx)
        · exact (le_sup_left : E₁ ≤ E₁ ⊔ E₂)
            (IntermediateField.mem_adjoin_simple_self (RatFunc K) x)
        · exact (le_sup_right : E₂ ≤ E₁ ⊔ E₂)
            (IntermediateField.subset_adjoin (RatFunc K) (S : Set M) hx)
      · exact sup_le
          (IntermediateField.adjoin_simple_le_iff.mpr
            (IntermediateField.subset_adjoin (RatFunc K) _ (Set.mem_insert w _)))
          (IntermediateField.adjoin_le_iff.mpr fun x hx ↦
            IntermediateField.subset_adjoin (RatFunc K) _ (Set.mem_insert_of_mem w hx))
    have _ : FiniteDimensional (RatFunc K) E₁ :=
      IntermediateField.adjoin.finiteDimensional
        (IsAlgebraic.isIntegral ⟨_, hFn_ne, aeval_eq_zero_of_mem_rootSet hw_root⟩)
    have _ : FiniteDimensional E₁ M := Module.Finite.of_restrictScalars_finite (RatFunc K) E₁ M
    have _ : Algebra.IsIntegral E₁ M := Algebra.IsIntegral.of_finite _ _
    have _ : FiniteDimensional (RatFunc K) E₂ :=
      IntermediateField.finiteDimensional_adjoin fun x hx ↦
        IsAlgebraic.isIntegral ⟨_, hFn_ne, aeval_eq_zero_of_mem_rootSet (hS_sub hx)⟩
    have _ : FiniteDimensional E₂ M := Module.Finite.of_restrictScalars_finite (RatFunc K) E₂ M
    have _ : Algebra.IsIntegral E₂ M := Algebra.IsIntegral.of_finite _ _
    have _ : FiniteDimensional (RatFunc K) ↥(E₁ ⊔ E₂) := inferInstance
    have _ : FiniteDimensional ↥(E₁ ⊔ E₂) M :=
      Module.Finite.of_restrictScalars_finite (RatFunc K) _ M
    have _ : Algebra.IsIntegral ↥(E₁ ⊔ E₂) M := Algebra.IsIntegral.of_finite _ _
    have hE1_ram : TauCeti.Place.ramificationIdx (RatFunc K) (Q.restrict K E₁) = d ^ n :=
      ramificationIdx_adjoin_simple_polyIterate_infty hd hp_deg hw_root Q hQ_inf
    have hE1_ne :
        ((TauCeti.Place.ramificationIdx (RatFunc K) (Q.restrict K E₁) : ℕ) : K) ≠ 0 := by
      rw [hE1_ram, Nat.cast_pow]
      exact pow_ne_zero n hd_cast
    have hsup_ram := TauCeti.Place.ramificationIdx_restrict_sup
      (TauCeti.IsFunctionField.ratFunc K) Q E₁ E₂ hE1_ne
    have hdvd_sup :
        TauCeti.Place.ramificationIdx (RatFunc K) (Q.restrict K ↥(E₁ ⊔ E₂)) ∣ d ^ n := by
      rw [hsup_ram, hE1_ram]
      exact Nat.lcm_dvd dvd_rfl hih
    have hres_eq : TauCeti.Place.ramificationIdx (RatFunc K)
        (Q.restrict K (IntermediateField.adjoin (RatFunc K) ((insert w S : Finset M) : Set M))) =
        TauCeti.Place.ramificationIdx (RatFunc K) (Q.restrict K ↥(E₁ ⊔ E₂)) := by
      let eEq :
          (IntermediateField.adjoin (RatFunc K) ((insert w S : Finset M) : Set M)) ≃ₐ[RatFunc K]
            ↥(E₁ ⊔ E₂) := IntermediateField.equivOfEq hsup_eq
      have _ : FiniteDimensional (RatFunc K)
          (IntermediateField.adjoin (RatFunc K) ((insert w S : Finset M) : Set M)) :=
        Module.Finite.equiv eEq.symm.toLinearEquiv
      have _ : FiniteDimensional
          (IntermediateField.adjoin (RatFunc K) ((insert w S : Finset M) : Set M)) M :=
        Module.Finite.of_restrictScalars_finite (RatFunc K) _ M
      have _ : Algebra.IsIntegral
          (IntermediateField.adjoin (RatFunc K) ((insert w S : Finset M) : Set M)) M :=
        Algebra.IsIntegral.of_finite _ _
      let eEqK : (IntermediateField.adjoin (RatFunc K) ((insert w S : Finset M) : Set M)) ≃ₐ[K]
          ↥(E₁ ⊔ E₂) :=
        { eEq.toRingEquiv with commutes' := fun _ ↦ rfl }
      have hplace : (Q.restrict K
          (IntermediateField.adjoin (RatFunc K) ((insert w S : Finset M) : Set M))).map eEqK =
          Q.restrict K ↥(E₁ ⊔ E₂) := by
        apply TauCeti.Place.integers_injective
        ext x
        rw [TauCeti.Place.mem_integers_map_iff, TauCeti.Place.mem_integers_restrict_iff,
          TauCeti.Place.mem_integers_restrict_iff]
        rfl
      rw [← hplace]
      exact (TauCeti.Place.ramificationIdx_map eEqK (RingEquiv.refl (RatFunc K))
        (fun r ↦ by simp [eEqK, eEq]) _).symm
    rw [hres_eq]
    exact hdvd_sup

/-- **Tame ramification at $\infty$ for polynomial preimage splitting fields**: over a perfect
field $K$, for $p \in K[X]$ of degree $d \ge 2$ with $(d : K) \ne 0$, every place $Q$ of
`M = adjoin (RatFunc K) ((iteratedPreimagePoly d p 1 n RatFunc.X).rootSet E)` lying over
`TauCeti.Place.infty K` has ramification index dividing $d^n$. -/
theorem ramificationIdx_adjoin_rootSet_iteratedPreimagePoly_one_right_infty
    [PerfectField K] {d : ℕ} (hd : 2 ≤ d) {p : K[X]} (hp_deg : p.natDegree = d)
    (hd_cast : (d : K) ≠ 0) (n : ℕ) {E : Type*} [Field E] [Algebra K E]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    (hsplit : ((iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    let Fn := iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)
    let M := IntermediateField.adjoin (RatFunc K) (Fn.rootSet E)
    let _ : FiniteDimensional (RatFunc K) M :=
      let _ := IntermediateField.adjoin_rootSet_isSplittingField hsplit
      IsSplittingField.finiteDimensional M Fn
    ∀ Q : TauCeti.Place K M, Q.restrict K (RatFunc K) = TauCeti.Place.infty K →
      TauCeti.Place.ramificationIdx (RatFunc K) Q ∣ d ^ n := by
  intro Fn M _ Q hQ_inf
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  obtain ⟨hpair, hw_ne⟩ := isRationalMapPair_and_wronskian_one_right hd hp_deg hd_cast
  have hFn_ne : Fn ≠ 0 := iteratedPreimagePoly_ne_zero hpair n ht
  have hsfM : IsSplittingField (RatFunc K) M Fn :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have _ : FiniteDimensional (RatFunc K) M := IsSplittingField.finiteDimensional M Fn
  have hsep_n := separable_iteratedPreimagePoly_of_wronskian_ne_zero (by omega) hpair hw_ne n ht
  have _ : Algebra.IsSeparable (RatFunc K) M :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable (RatFunc K) E).mpr fun x hx ↦
      hsep_n.of_dvd (minpoly.dvd (RatFunc K) x (aeval_eq_zero_of_mem_rootSet hx))
  have hM_top : IntermediateField.adjoin (RatFunc K) (Fn.rootSet M) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨z, hz⟩ _
    have hsub : M ≤ (IntermediateField.adjoin (RatFunc K) (Fn.rootSet M)).map M.val := by
      refine IntermediateField.adjoin_le_iff.mpr fun w hw ↦ ?_
      have hw_mem : w ∈ M := IntermediateField.subset_adjoin (RatFunc K) (Fn.rootSet E) hw
      have hwM : (⟨w, hw_mem⟩ : M) ∈ Fn.rootSet M :=
        (mem_rootSet_of_ne hFn_ne).mpr <| by
          apply M.val.injective
          change M.val (aeval (⟨w, hw_mem⟩ : M) Fn) = 0
          rw [← aeval_algHom_apply M.val]
          exact aeval_eq_zero_of_mem_rootSet hw
      exact ⟨⟨w, hw_mem⟩, IntermediateField.subset_adjoin (RatFunc K) (Fn.rootSet M) hwM, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hsub hz
    exact (Subtype.ext hyz : y = ⟨z, hz⟩) ▸ hy
  have hfin_root : (Fn.rootSet M).Finite := (Fn.rootSetFintype M).finite
  have hdvd_fin := ramificationIdx_adjoin_finset_polyIterate_infty hd hp_deg hd_cast n Q hQ_inf
    hfin_root.toFinset (by simp [Fn])
  have htop_fin : IntermediateField.adjoin (RatFunc K) ((hfin_root.toFinset : Finset M) : Set M) =
      ⊤ := by
    rw [hfin_root.coe_toFinset, hM_top]
  let eTop : (IntermediateField.adjoin (RatFunc K) ((hfin_root.toFinset : Finset M) : Set M))
      ≃ₐ[RatFunc K] M := (IntermediateField.equivOfEq htop_fin).trans IntermediateField.topEquiv
  have _ : IsScalarTower K (RatFunc K)
      (IntermediateField.adjoin (RatFunc K) ((hfin_root.toFinset : Finset M) : Set M)) :=
    IsScalarTower.of_algebraMap_eq fun c ↦
      Subtype.ext (IsScalarTower.algebraMap_apply K (RatFunc K) M c)
  let eTopK := eTop.restrictScalars K
  have hplace_top : (Q.restrict K
      (IntermediateField.adjoin (RatFunc K) ((hfin_root.toFinset : Finset M) : Set M))).map eTopK =
      Q := by
    apply TauCeti.Place.integers_injective
    ext x
    rw [TauCeti.Place.mem_integers_map_iff, TauCeti.Place.mem_integers_restrict_iff]
    rfl
  rw [← hplace_top, TauCeti.Place.ramificationIdx_map eTopK (RingEquiv.refl (RatFunc K))
    (fun r ↦ by simp [eTopK, eTop])]
  exact hdvd_fin

end PolynomialTameInfty

/-! ### 3. Exact Geometric Tower Degree under Disjoint Affine Critical Orbits -/

section PolynomialTower


/-- Transporting tame-$\infty$ Hurwitz rigidity along `eBu : RatFunc K ≃ₐ[K] Bu` forces
`[I : Bu] = 1`. -/
private lemma finrank_eq_one_of_forall_isUnramified_ne_infty_of_isTame_equiv
    {K Bu I : Type*} [Field K] [IsAlgClosed K] [Field Bu] [Field I]
    [Algebra K Bu] [Algebra K I] [Algebra Bu I] [IsScalarTower K Bu I]
    [FiniteDimensional Bu I] [Algebra.IsSeparable Bu I]
    (hBu_ff : TauCeti.IsFunctionField K Bu) (eBu : RatFunc K ≃ₐ[K] Bu)
    (hunram_ne : ∀ P : TauCeti.Place K Bu, P ≠ (TauCeti.Place.infty K).map eBu →
      P.IsUnramified (k' := K) (F' := I))
    (htame_inf : ∀ Q : TauCeti.Place K I, Q.restrict K Bu = (TauCeti.Place.infty K).map eBu →
      ((TauCeti.Place.ramificationIdx Bu Q : ℕ) : K) ≠ 0) :
    finrank Bu I = 1 := by
  let _ : Algebra (RatFunc K) I := ((algebraMap Bu I).comp eBu.toRingHom).toAlgebra
  have hcomm : ∀ r : RatFunc K, algebraMap (RatFunc K) I r = algebraMap Bu I (eBu r) := fun _ ↦ rfl
  have _ : IsScalarTower K (RatFunc K) I :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap K I c = algebraMap Bu I (eBu (algebraMap K (RatFunc K) c))
      rw [eBu.commutes c, ← IsScalarTower.algebraMap_apply K Bu I]
  have hfin_eq : finrank (RatFunc K) I = finrank Bu I :=
    Algebra.finrank_eq_of_equiv_equiv eBu.toRingEquiv (RingEquiv.refl I)
      (RingHom.ext fun r ↦ (hcomm r).symm)
  have _ : FiniteDimensional (RatFunc K) I :=
    Module.finite_of_finrank_pos (hfin_eq ▸ Module.finrank_pos (R := Bu) (M := I))
  have _ : Algebra.IsSeparable (RatFunc K) I :=
    Algebra.IsSeparable.of_equiv_equiv eBu.symm.toRingEquiv (RingEquiv.refl I)
      (RingHom.ext fun b ↦ by
        simp [RingHom.comp_apply, hcomm (eBu.symm b), eBu.apply_symm_apply])
  have _ : Algebra.IsIntegral (RatFunc K) I := Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsIntegral Bu I := Algebra.IsIntegral.of_finite _ _
  rw [← hfin_eq]
  refine RatFunc.finrank_eq_one_of_forall_isUnramified_ne_infty_of_isTame (fun P hP_ne ↦ ?_)
    (fun Q hQ_inf ↦ ?_)
  · refine (isUnramified_map_iff_of_isAlgClosed (TauCeti.IsFunctionField.ratFunc K) hBu_ff eBu
      (AlgEquiv.refl : I ≃ₐ[K] I) hcomm P).mp ?_
    exact hunram_ne (P.map eBu) fun heq ↦ hP_ne ((TauCeti.Place.mapEquiv eBu).injective
      (by simpa only [TauCeti.Place.mapEquiv_apply] using heq))
  · have hQ_res : Q.restrict K Bu = (TauCeti.Place.infty K).map eBu := by
      have hres := TauCeti.Place.restrict_map (AlgEquiv.refl : I ≃ₐ[K] I) eBu
        (fun r ↦ (hcomm r).symm) Q
      rw [TauCeti.Place.map_refl, hQ_inf] at hres
      exact hres
    have hram_eq : TauCeti.Place.ramificationIdx (RatFunc K) Q =
        TauCeti.Place.ramificationIdx Bu Q := by
      rw [← TauCeti.Place.ramificationIdx_map (AlgEquiv.refl : I ≃ₐ[K] I) eBu.toRingEquiv
        (fun r ↦ (hcomm r).symm) Q, TauCeti.Place.map_refl]
    rw [hram_eq]
    exact htame_inf Q hQ_res

private lemma false_of_two_roots_restrict_iter_one_right
    {K M : Type*} [Field K] [Field M] [Algebra K M] [Algebra (RatFunc K) M]
    [IsScalarTower K (RatFunc K) M] [FiniteDimensional (RatFunc K) M]
    {d : ℕ} (hd : 2 ≤ d) {p : K[X]} (hp_deg : p.natDegree = d)
    (hdisj : ∀ a : K, aeval a p.derivative = 0 → ∀ b : K, aeval b p.derivative = 0 →
      ∀ m n : ℕ, (fun y ↦ p.eval y)^[m] a = (fun y ↦ p.eval y)^[n] b ↔ m = n ∧ a = b)
    {u v : M}
    (hu : u ∈ (iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet M)
    (hv : v ∈ (iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet M)
    (huv : u ≠ v) (Q : TauCeti.Place K M)
    {a b : P1 K} (ha : a ∈ criticalPointsP1 d p 1 K) (hb : b ∈ criticalPointsP1 d p 1 K)
    {m1 m2 : ℕ} (hm1 : 1 ≤ m1)
    (hQu :
      let _ : Algebra.IsIntegral ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) M :=
        Algebra.IsIntegral.of_finite _ _
      Q.restrict K ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) =
        (((evalP1 K d p 1)^[m1] a).ratFuncPlace).map
          (algEquivAdjoinRootOne ⟨Or.inr one_ne_zero, by simp [hp_deg], isCoprime_one_right⟩ hu))
    (hQv :
      let _ : Algebra.IsIntegral ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) M :=
        Algebra.IsIntegral.of_finite _ _
      Q.restrict K ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) =
        (((evalP1 K d p 1)^[m2] b).ratFuncPlace).map
          (algEquivAdjoinRootOne ⟨Or.inr one_ne_zero, by simp [hp_deg], isCoprime_one_right⟩ hv))
    (hne_inf : (evalP1 K d p 1)^[m1] a ≠ P1.infty) :
    False := by
  have h : IsRationalMapPair d p 1 :=
    ⟨Or.inr one_ne_zero, by simp [hp_deg], isCoprime_one_right⟩
  have _ : Algebra.IsIntegral (RatFunc K) M := Algebra.IsIntegral.of_finite _ _
  have _ : FiniteDimensional (RatFunc K) ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) :=
    IntermediateField.adjoin.finiteDimensional
      (IsAlgebraic.isIntegral ⟨iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K),
        iteratedPreimagePoly_ne_zero h 1 RatFunc.transcendental_X,
        aeval_eq_zero_of_mem_rootSet hu⟩)
  have _ : FiniteDimensional (RatFunc K) ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) :=
    IntermediateField.adjoin.finiteDimensional
      (IsAlgebraic.isIntegral ⟨iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K),
        iteratedPreimagePoly_ne_zero h 1 RatFunc.transcendental_X,
        aeval_eq_zero_of_mem_rootSet hv⟩)
  have _ : FiniteDimensional ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) M :=
    Module.Finite.of_restrictScalars_finite (RatFunc K) _ M
  have _ : FiniteDimensional ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) M :=
    Module.Finite.of_restrictScalars_finite (RatFunc K) _ M
  have _ : Algebra.IsIntegral (RatFunc K) ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) :=
    Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsIntegral (RatFunc K) ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) :=
    Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsIntegral ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) M :=
    Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsIntegral ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) M :=
    Algebra.IsIntegral.of_finite _ _
  have _ : IsScalarTower K (RatFunc K) ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K _ M c)
  have _ : IsScalarTower K (RatFunc K) ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K _ M c)
  have _ : IsScalarTower K ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M) M :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M) M :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rcases a with a₀ | _
  · rcases b with b₀ | _
    · have ha₀ : aeval a₀ p.derivative = 0 := mem_criticalPointsP1_one_right_finite.mp ha
      have hb₀ : aeval b₀ p.derivative = 0 := mem_criticalPointsP1_one_right_finite.mp hb
      have hP0_a : Q.restrict K (RatFunc K) =
          ((evalP1 K d p 1)^[m1 + 1] (P1.finite a₀)).ratFuncPlace := by
        have hrr : (Q.restrict K ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M)).restrict K
            (RatFunc K) = Q.restrict K (RatFunc K) := TauCeti.Place.restrict_restrict Q
        rw [← hrr, hQu, Function.iterate_succ_apply']
        exact restrict_map_ratFuncPlace_eq_evalP1 (by omega) h hu
          ((evalP1 K d p 1)^[m1] (P1.finite a₀))
      have hP0_b : Q.restrict K (RatFunc K) =
          ((evalP1 K d p 1)^[m2 + 1] (P1.finite b₀)).ratFuncPlace := by
        have hrr : (Q.restrict K ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M)).restrict K
            (RatFunc K) = Q.restrict K (RatFunc K) := TauCeti.Place.restrict_restrict Q
        rw [← hrr, hQv, Function.iterate_succ_apply']
        exact restrict_map_ratFuncPlace_eq_evalP1 (by omega) h hv
          ((evalP1 K d p 1)^[m2] (P1.finite b₀))
      have heq_p1 := P1.ratFuncPlace_injective K (hP0_a.symm.trans hP0_b)
      rw [evalP1_iterate_one_right_finite hp_deg.le,
        evalP1_iterate_one_right_finite hp_deg.le] at heq_p1
      have hfin_eq := P1.finite_injective heq_p1
      simp only [aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id,
        eval_polyIterate] at hfin_eq
      obtain ⟨hm12, hab⟩ := (hdisj a₀ ha₀ b₀ hb₀ (m1 + 1) (m2 + 1)).mp hfin_eq
      have hδ_eq : (evalP1 K d p 1)^[m2] (P1.finite b₀) =
          (evalP1 K d p 1)^[m1] (P1.finite a₀) := by
        have hm_eq : m1 = m2 := Nat.succ.inj hm12
        subst hm_eq hab; rfl
      rw [hδ_eq] at hQv
      set c₀ : K := (fun y ↦ p.eval y)^[m1] a₀
      have hγ_eq : (evalP1 K d p 1)^[m1] (P1.finite a₀) = P1.finite c₀ := by
        rw [evalP1_iterate_one_right_finite hp_deg.le]
        simp [c₀, aeval_def, eval_polyIterate]
      rw [hγ_eq] at hQu hQv
      have hhtM : Transcendental K (algebraMap (RatFunc K) M RatFunc.X) :=
        RatFunc.transcendental_X.algHom (Algebra.algHom K (RatFunc K) M)
          (algebraMap (RatFunc K) M).injective
      have huM : u ∈
          (iteratedPreimagePoly d p 1 1 (algebraMap (RatFunc K) M RatFunc.X)).rootSet M := by
        rw [← map_iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K), rootSet_map]; exact hu
      have hvM : v ∈
          (iteratedPreimagePoly d p 1 1 (algebraMap (RatFunc K) M RatFunc.X)).rootSet M := by
        rw [← map_iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K), rootSet_map]; exact hv
      have hc₀_crit : P1.finite c₀ ∈ criticalPointsP1 d p 1 K :=
        mem_criticalPointsP1_of_two_roots_same_ord (by omega) h hhtM huv huM hvM Q (.finite c₀)
          (ord_finite_pos_of_restrict_eq h hu Q c₀ hQu)
          (ord_finite_pos_of_restrict_eq h hv Q c₀ hQv)
      have hc₀' : aeval c₀ p.derivative = 0 := mem_criticalPointsP1_one_right_finite.mp hc₀_crit
      have hm1_zero : m1 = 0 := ((hdisj a₀ ha₀ c₀ hc₀' m1 0).mp rfl).1
      omega
    · have ha₀ : aeval a₀ p.derivative = 0 := mem_criticalPointsP1_one_right_finite.mp ha
      have hP0_a : Q.restrict K (RatFunc K) =
          ((evalP1 K d p 1)^[m1 + 1] (P1.finite a₀)).ratFuncPlace := by
        have hrr : (Q.restrict K ((RatFunc K)⟮u⟯ : IntermediateField (RatFunc K) M)).restrict K
            (RatFunc K) = Q.restrict K (RatFunc K) := TauCeti.Place.restrict_restrict Q
        rw [← hrr, hQu, Function.iterate_succ_apply']
        exact restrict_map_ratFuncPlace_eq_evalP1 (by omega) h hu
          ((evalP1 K d p 1)^[m1] (P1.finite a₀))
      have hP0_b : Q.restrict K (RatFunc K) =
          ((evalP1 K d p 1)^[m2 + 1] (P1.infty : P1 K)).ratFuncPlace := by
        have hrr : (Q.restrict K ((RatFunc K)⟮v⟯ : IntermediateField (RatFunc K) M)).restrict K
            (RatFunc K) = Q.restrict K (RatFunc K) := TauCeti.Place.restrict_restrict Q
        rw [← hrr, hQv, Function.iterate_succ_apply']
        exact restrict_map_ratFuncPlace_eq_evalP1 (by omega) h hv
          ((evalP1 K d p 1)^[m2] P1.infty)
      have heq_p1 := P1.ratFuncPlace_injective K (hP0_a.symm.trans hP0_b)
      rw [evalP1_iterate_one_right_finite hp_deg.le,
        evalP1_iterate_one_right_infty (p := p) (by omega)] at heq_p1
      exact P1.finite_ne_infty _ heq_p1
  · exact absurd (evalP1_iterate_one_right_infty (p := p) (by omega) m1) hne_inf

private lemma inertiaField_eq_of_le
    {K F M : Type*} [Field K] [Field F] [Field M]
    [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
    [FiniteDimensional F M] [IsGalois F M]
    (Q : TauCeti.Place K M) (B : IntermediateField F M)
    (hB_T0 : B ≤ TauCeti.Place.inertiaField F Q) :
    (TauCeti.Place.inertiaField B Q : Set M) = (TauCeti.Place.inertiaField F Q : Set M) := by
  have _ : FiniteDimensional F B := inferInstance
  have _ : FiniteDimensional B M := Module.Finite.of_restrictScalars_finite F B M
  have _ : Algebra.IsIntegral F B := Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsIntegral B M := Algebra.IsIntegral.of_finite _ _
  have _ : IsGalois B M := IsGalois.tower_top_of_isGalois F B M
  have hmap := Q.integers.map_restrictScalarsHom_inertiaSubgroup B
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, TauCeti.Place.mem_inertiaField_iff,
    TauCeti.Place.mem_inertiaField_iff]
  constructor
  · intro hx g hg
    have hgB : (g : M ≃ₐ[F] M) ∈ B.fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun b hb ↦
        (TauCeti.Place.mem_inertiaField_iff F Q b).mp (hB_T0 hb) g hg
    have hmem : (g : M ≃ₐ[F] M) ∈
        B.fixingSubgroup ⊓ (Q.integers.inertiaSubgroup F).map
          (Q.integers.decompositionSubgroup F).subtype :=
      ⟨hgB, g, hg, rfl⟩
    rw [← hmap] at hmem
    obtain ⟨τ, ⟨g', hg', rfl⟩, hτ_eq⟩ := hmem
    exact (congrFun (congrArg DFunLike.coe hτ_eq) x).symm.trans (hx g' hg')
  · intro hx g' hg'
    have hmem : AlgEquiv.restrictScalarsHom F (g' : M ≃ₐ[B] M) ∈
        B.fixingSubgroup ⊓ (Q.integers.inertiaSubgroup F).map
          (Q.integers.decompositionSubgroup F).subtype := by
      rw [← hmap]; exact ⟨g', ⟨g', hg', rfl⟩, rfl⟩
    obtain ⟨g, hg, hg_eq⟩ := hmem.2
    exact (congrFun (congrArg DFunLike.coe hg_eq) x).symm.trans (hx g hg)

private lemma place_ramificationIdx_dvd_of_le
    {K F M : Type*} [Field K] [Field F] [Field M]
    [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
    [FiniteDimensional F M]
    (hF_ff : TauCeti.IsFunctionField K F)
    {I N : IntermediateField F M} (hIN : I ≤ N)
    (Q_I : TauCeti.Place K I) :
    ∃ Q_N : TauCeti.Place K N,
      Q_N.restrict K F = Q_I.restrict K F ∧
      TauCeti.Place.ramificationIdx F Q_I ∣ TauCeti.Place.ramificationIdx F Q_N := by
  have _ : FiniteDimensional F I := inferInstance
  have _ : FiniteDimensional F N := inferInstance
  have _ : IsScalarTower K F I :=
    IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K F M c)
  have _ : IsScalarTower K F N :=
    IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K F M c)
  let _ : Algebra I N := (IntermediateField.inclusion hIN).toRingHom.toAlgebra
  have _ : IsScalarTower K I N :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      rw [IsScalarTower.algebraMap_apply K F N c, IsScalarTower.algebraMap_apply K F I c]
      exact ((IntermediateField.inclusion hIN).commutes _).symm
  have _ : IsScalarTower F I N :=
    IsScalarTower.of_algebraMap_eq fun b ↦ ((IntermediateField.inclusion hIN).commutes b).symm
  have _ : FiniteDimensional I N := Module.Finite.of_restrictScalars_finite F I N
  have _ : Algebra.IsIntegral F I := Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsIntegral I N := Algebra.IsIntegral.of_finite _ _
  have hI_ff : TauCeti.IsFunctionField K I := hF_ff.finite_extension
  have hN_ff : TauCeti.IsFunctionField K N := hF_ff.finite_extension
  obtain ⟨Q_N, hQ_N⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hI_ff hN_ff Q_I
  dsimp only at hQ_N
  refine ⟨Q_N, ?_, ?_⟩
  · have hrr : (Q_N.restrict K I).restrict K F = Q_N.restrict K F :=
      TauCeti.Place.restrict_restrict Q_N
    rw [← hrr, hQ_N]
  · have hmul := TauCeti.Place.ramificationIdx_restrict_mul (k₁ := K) (F₀ := F) (F₁ := I)
      Q_N
    rw [hQ_N] at hmul
    exact ⟨TauCeti.Place.ramificationIdx I Q_N, by rw [hmul, mul_comm]⟩

private lemma ramificationIdx_dvd_of_equiv_ratFunc_adjoin
    {K : Type*} [Field K] [PerfectField K]
    {d : ℕ} (hd : 2 ≤ d) {p : K[X]} (hp_deg : p.natDegree = d) (hd_cast : (d : K) ≠ 0)
    (n : ℕ) {M Bu : Type*} [Field M] [Field Bu] [Algebra K M] [Algebra K Bu]
    [Algebra Bu M] [IsScalarTower K Bu M]
    (eBu : RatFunc K ≃ₐ[K] Bu)
    (Nu : IntermediateField Bu M) [FiniteDimensional Bu Nu]
    (u : M) (hu_eq : algebraMap Bu M (eBu RatFunc.X) = u) (hu_tr : Transcendental K u)
    (hsplit_u : (iteratedPreimagePoly d p 1 n u).Splits)
    (hNu_sub : Nu.toSubfield = Subfield.closure
      (Set.range (algebraMap Bu M) ∪ (iteratedPreimagePoly d p 1 n u).rootSet M))
    (Q_Nu : TauCeti.Place K Nu)
    (hQ_Nu_Bu : Q_Nu.restrict K Bu = (TauCeti.Place.infty K).map eBu) :
    TauCeti.Place.ramificationIdx Bu Q_Nu ∣ d ^ n := by
  let _ : Algebra (RatFunc K) M := ((algebraMap Bu M).comp eBu.toRingHom).toAlgebra
  have hcomm : ∀ r : RatFunc K, algebraMap (RatFunc K) M r = algebraMap Bu M (eBu r) := fun _ ↦ rfl
  have _ : IsScalarTower K (RatFunc K) M := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap K M c = algebraMap Bu M (eBu (algebraMap K (RatFunc K) c))
    rw [eBu.commutes c, IsScalarTower.algebraMap_apply K Bu M]
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  obtain ⟨h, _⟩ := isRationalMapPair_and_wronskian_one_right hd hp_deg hd_cast
  let Fn : (RatFunc K)[X] := iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)
  have hpoly_eq_u : Fn.map (algebraMap (RatFunc K) M) = iteratedPreimagePoly d p 1 n u := by
    have := map_iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K) (L := RatFunc K) (M := M)
    rwa [hcomm, hu_eq] at this
  have hsplit_M_n : (Fn.map (algebraMap (RatFunc K) M)).Splits := hpoly_eq_u ▸ hsplit_u
  let M_rf : IntermediateField (RatFunc K) M := IntermediateField.adjoin (RatFunc K) (Fn.rootSet M)
  have hroot_eq : Fn.rootSet M = (iteratedPreimagePoly d p 1 n u).rootSet M := by
    ext z
    rw [mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n ht),
      mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h n hu_tr),
      aeval_def, eval₂_eq_eval_map, hpoly_eq_u, aeval_def, eval₂_eq_eval_map,
      Algebra.algebraMap_self, Polynomial.map_id]
  have hrange : Set.range (algebraMap (RatFunc K) M) = Set.range (algebraMap Bu M) := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨eBu r, (hcomm r).symm⟩
    · rintro ⟨b, rfl⟩; exact ⟨eBu.symm b, by rw [hcomm, eBu.apply_symm_apply]⟩
  have hsub_eq : M_rf.toSubfield = Nu.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, hNu_sub, hrange, hroot_eq]
  have hcar (z : M) : z ∈ M_rf ↔ z ∈ Nu := SetLike.ext_iff.mp hsub_eq z
  let eM : M_rf ≃ₐ[K] Nu :=
    { toFun := fun x ↦ ⟨x.1, (hcar x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (hcar x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have he_comm : ∀ r : RatFunc K,
      eM (algebraMap (RatFunc K) M_rf r) = algebraMap Bu Nu (eBu r) := fun r ↦
    Subtype.ext (hcomm r)
  have he_comm_symm : ∀ b : Bu,
      eM.symm (algebraMap Bu Nu b) = algebraMap (RatFunc K) M_rf (eBu.symm b) := fun b ↦ by
    apply eM.injective
    rw [eM.apply_symm_apply, he_comm, eBu.apply_symm_apply]
  have _ : FiniteDimensional (RatFunc K) M_rf :=
    let _ := IntermediateField.adjoin_rootSet_isSplittingField hsplit_M_n
    IsSplittingField.finiteDimensional M_rf Fn
  have _ : Algebra.IsIntegral (RatFunc K) M_rf := Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsIntegral Bu Nu := Algebra.IsIntegral.of_finite _ _
  have _ : IsScalarTower K (RatFunc K) M_rf :=
    IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K _ M c)
  have _ : IsScalarTower K Bu Nu :=
    IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K Bu M c)
  let Q_rf : TauCeti.Place K M_rf := Q_Nu.map eM.symm
  have hQ_rf_inf : Q_rf.restrict K (RatFunc K) = TauCeti.Place.infty K := by
    have hres := TauCeti.Place.restrict_map eM.symm eBu.symm he_comm_symm Q_Nu
    rw [hQ_Nu_Bu, TauCeti.Place.map_symm_map] at hres
    exact hres
  have hdvd_rf := ramificationIdx_adjoin_rootSet_iteratedPreimagePoly_one_right_infty
    hd hp_deg hd_cast n hsplit_M_n Q_rf hQ_rf_inf
  have hram_rf : TauCeti.Place.ramificationIdx (RatFunc K) Q_rf =
      TauCeti.Place.ramificationIdx Bu Q_Nu :=
    TauCeti.Place.ramificationIdx_map eM.symm eBu.symm.toRingEquiv he_comm_symm Q_Nu
  exact hram_rf ▸ hdvd_rf

private lemma finrank_adjoin_rootSet_one_right_succ_inf_bot.{u, v}
    {K : Type u} [Field K] [IsAlgClosed K]
    {d : ℕ} (hd : 2 ≤ d) {p : K[X]} (hp_deg : p.natDegree = d) (hd_cast : (d : K) ≠ 0)
    (hdisj : ∀ a : K, aeval a p.derivative = 0 → ∀ b : K, aeval b p.derivative = 0 →
      ∀ m n : ℕ, (fun y ↦ p.eval y)^[m] a = (fun y ↦ p.eval y)^[n] b ↔ m = n ∧ a = b)
    (n : ℕ)
    {M : Type v} [Field M] [Algebra K M] [Algebra (RatFunc K) M] [IsScalarTower K (RatFunc K) M]
    [FiniteDimensional (RatFunc K) M] [Normal (RatFunc K) M] [Algebra.IsSeparable (RatFunc K) M]
    (hsplit_M_1 : ((iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) M)).Splits)
    (E1 : IntermediateField (RatFunc K) M)
    (hE1_eq : E1 = IntermediateField.adjoin (RatFunc K)
      ((iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet M))
    (Nu : (iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet M →
      IntermediateField (RatFunc K) M)
    (hu_Bu : ∀ w : (iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet M,
      (RatFunc K)⟮(w : M)⟯ ≤ Nu w)
    (hu_E1 : ∀ w : (iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet M,
      (RatFunc K)⟮(w : M)⟯ ≤ E1)
    (hNu_split : ∀ w : (iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet M,
      (iteratedPreimagePoly d p 1 n (w : M)).Splits)
    (hNu_sub_all : ∀ w : (iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet M,
      let Bu_w : IntermediateField (RatFunc K) M := (RatFunc K)⟮(w : M)⟯
      let Nu_Bu_w : IntermediateField Bu_w M := IntermediateField.extendScalars (hu_Bu w)
      Nu_Bu_w.toSubfield = Subfield.closure
        (Set.range (algebraMap Bu_w M) ∪ (iteratedPreimagePoly d p 1 n (w : M)).rootSet M))
    (hbr_all : ∀ w : (iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet M,
      let Bu_w : IntermediateField (RatFunc K) M := (RatFunc K)⟮(w : M)⟯
      let Nu_Bu_w : IntermediateField Bu_w M := IntermediateField.extendScalars (hu_Bu w)
      let _ : FiniteDimensional Bu_w M :=
        Module.Finite.of_restrictScalars_finite (RatFunc K) Bu_w M
      let _ : FiniteDimensional Bu_w Nu_Bu_w := inferInstance
      ∀ P1 : TauCeti.Place K Bu_w,
        P1 ∈ TauCeti.Place.branchPlaces (k := K) (F := Bu_w) K Nu_Bu_w →
        ∃ a ∈ criticalPointsP1 d p 1 K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
          P1 = (((evalP1 K d p 1)^[m] a).ratFuncPlace).map
            (algEquivAdjoinRootOne ⟨Or.inr one_ne_zero, by simp [hp_deg], isCoprime_one_right⟩
              w.2))
    (u : (iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet M)
    (S : Finset ((iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet M))
    (huS : u ∉ S) :
    let Bu_u : IntermediateField (RatFunc K) M := (RatFunc K)⟮(u : M)⟯
    let Nu_Bu_u : IntermediateField Bu_u M := IntermediateField.extendScalars (hu_Bu u)
    let HS_Bu : IntermediateField Bu_u M :=
      IntermediateField.extendScalars (le_sup_right.trans' (hu_E1 u) : Bu_u ≤ S.sup Nu ⊔ E1)
    Nu_Bu_u ⊓ HS_Bu = ⊥ := by
  intro Bu_u Nu_Bu_u HS_Bu
  obtain ⟨h, hW⟩ := isRationalMapPair_and_wronskian_one_right hd hp_deg hd_cast
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  set I : IntermediateField Bu_u M := Nu_Bu_u ⊓ HS_Bu
  have _ : FiniteDimensional (RatFunc K) Bu_u := inferInstance
  have _ : FiniteDimensional Bu_u M :=
    Module.Finite.of_restrictScalars_finite (RatFunc K) Bu_u M
  have _ : FiniteDimensional Bu_u Nu_Bu_u := inferInstance
  have _ : FiniteDimensional Bu_u HS_Bu := inferInstance
  have _ : FiniteDimensional Bu_u I := inferInstance
  have _ : IsGalois (RatFunc K) M := ⟨⟩
  have _ : IsGalois Bu_u M := IsGalois.tower_top_of_isGalois (RatFunc K) Bu_u M
  have _ : Algebra.IsSeparable Bu_u M := inferInstance
  have _ : Algebra.IsSeparable Bu_u I := Algebra.isSeparable_tower_bot_of_isSeparable Bu_u I M
  have _ : Algebra.IsIntegral (RatFunc K) Bu_u := Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsIntegral Bu_u Nu_Bu_u := Algebra.IsIntegral.of_finite _ _
  have _ : Algebra.IsIntegral Bu_u I := Algebra.IsIntegral.of_finite _ _
  have _ : IsScalarTower K (RatFunc K) Bu_u :=
    IsScalarTower.of_algebraMap_eq fun c ↦
      Subtype.ext (IsScalarTower.algebraMap_apply K (RatFunc K) M c)
  have _ : IsScalarTower K Bu_u M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K Bu_u I := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K Bu_u Nu_Bu_u := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hBu_ff : TauCeti.IsFunctionField K Bu_u :=
    (TauCeti.IsFunctionField.ratFunc K).finite_extension
  let eBu : RatFunc K ≃ₐ[K] Bu_u := algEquivAdjoinRootOne h u.2
  have hunram_ne (Pu : TauCeti.Place K Bu_u) (hPu_ne : Pu ≠ (TauCeti.Place.infty K).map eBu) :
      Pu.IsUnramified (k' := K) (F' := I) := by
    by_contra hnot_unram
    rw [TauCeti.Place.isUnramified_iff_forall_le_inertiaField hBu_ff] at hnot_unram
    push Not at hnot_unram
    obtain ⟨Q, hQ_res, hI_not_le⟩ := hnot_unram
    have hPu_br_Nu : Pu ∈ TauCeti.Place.branchPlaces (k := K) (F := Bu_u) K Nu_Bu_u := by
      rw [TauCeti.Place.mem_branchPlaces_iff,
        TauCeti.Place.isUnramified_iff_forall_le_inertiaField hBu_ff]
      intro hall
      exact hI_not_le (inf_le_left.trans (hall Q hQ_res))
    obtain ⟨a, ha, m1, hm1_pos, _, hPu_eq⟩ := hbr_all u Pu hPu_br_Nu
    set γ := (evalP1 K d p 1)^[m1] a
    have hγ_ne_inf : γ ≠ P1.infty := by
      intro hγ_inf
      apply hPu_ne
      rw [hPu_eq, show γ = P1.infty from hγ_inf, P1.ratFuncPlace_infty]
    rcases a with a₀ | _
    · have ha₀ : aeval a₀ p.derivative = 0 := mem_criticalPointsP1_one_right_finite.mp ha
      set P0 : TauCeti.Place K (RatFunc K) := Q.restrict K (RatFunc K)
      have hP0_eq : P0 = (evalP1 K d p 1 γ).ratFuncPlace := by
        have hrr : (Q.restrict K Bu_u).restrict K (RatFunc K) = P0 :=
          TauCeti.Place.restrict_restrict Q
        rw [← hrr, hQ_res, hPu_eq]
        exact restrict_map_ratFuncPlace_eq_evalP1 (by omega) h u.2 γ
      have hP0_iter : P0 = ((evalP1 K d p 1)^[m1 + 1] (P1.finite a₀)).ratFuncPlace := by
        rw [hP0_eq, Function.iterate_succ_apply']
      have hP0_unram_E1 : P0.IsUnramified (k' := K) (F' := E1) := by
        by_contra hP0_br_E1
        have hP0_br_adj : P0 ∈ TauCeti.Place.branchPlaces K
            (IntermediateField.adjoin (RatFunc K)
              ((iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet M)) := by
          rw [TauCeti.Place.mem_branchPlaces_iff,
            ← TauCeti.Place.isUnramified_iff_of_algEquiv P0 (IntermediateField.equivOfEq hE1_eq)]
          exact hP0_br_E1
        obtain ⟨b, hb, hP0_b⟩ :=
          branchPlaces_adjoin_rootSet_iteratedPreimagePoly_one_subset (by omega) h hW hsplit_M_1
            hP0_br_adj
        have heq_p1 : (evalP1 K d p 1)^[m1 + 1] (P1.finite a₀) =
            (evalP1 K d p 1)^[1] b :=
          P1.ratFuncPlace_injective K (hP0_iter.symm.trans hP0_b.symm)
        rcases b with b₀ | _
        · have hb₀ : aeval b₀ p.derivative = 0 := mem_criticalPointsP1_one_right_finite.mp hb
          rw [evalP1_iterate_one_right_finite hp_deg.le,
            evalP1_iterate_one_right_finite hp_deg.le] at heq_p1
          have hfin_eq := P1.finite_injective heq_p1
          simp only [aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id,
            eval_polyIterate] at hfin_eq
          obtain ⟨hm_eq, _⟩ := (hdisj a₀ ha₀ b₀ hb₀ (m1 + 1) 1).mp hfin_eq
          omega
        · rw [evalP1_iterate_one_right_finite hp_deg.le,
            evalP1_iterate_one_right_infty (p := p) (by omega)] at heq_p1
          exact P1.finite_ne_infty _ heq_p1
      set T0 : IntermediateField (RatFunc K) M := TauCeti.Place.inertiaField (RatFunc K) Q
      have hE1_le_T0 : E1 ≤ T0 :=
        ((TauCeti.Place.isUnramified_iff_forall_le_inertiaField
          (TauCeti.IsFunctionField.ratFunc K) P0 E1).mp hP0_unram_E1) Q rfl
      have hnot_HS_T0 : ¬ (S.sup Nu ⊔ E1 ≤ T0) := by
        intro hHS_T0
        apply hI_not_le
        intro x hxI
        rw [← SetLike.mem_coe,
          inertiaField_eq_of_le Q Bu_u ((hu_E1 u).trans hE1_le_T0)]
        exact hHS_T0 hxI.2
      have hex_v : ∃ v ∈ S, ¬ (Nu v ≤ T0) := by
        by_contra hall_v
        push Not at hall_v
        exact hnot_HS_T0 (sup_le (Finset.sup_le hall_v) hE1_le_T0)
      obtain ⟨v, hvS, hnot_Nv_T0⟩ := hex_v
      have huv_ne : (u : M) ≠ (v : M) := fun heq ↦ huS (Subtype.ext heq ▸ hvS)
      let Bu_v : IntermediateField (RatFunc K) M := (RatFunc K)⟮(v : M)⟯
      let Nu_Bu_v : IntermediateField Bu_v M := IntermediateField.extendScalars (hu_Bu v)
      have _ : FiniteDimensional (RatFunc K) Bu_v := inferInstance
      have _ : FiniteDimensional Bu_v M :=
        Module.Finite.of_restrictScalars_finite (RatFunc K) Bu_v M
      have _ : FiniteDimensional Bu_v Nu_Bu_v := inferInstance
      have _ : Algebra.IsIntegral (RatFunc K) Bu_v := Algebra.IsIntegral.of_finite _ _
      have _ : Algebra.IsIntegral Bu_v Nu_Bu_v := Algebra.IsIntegral.of_finite _ _
      have _ : IsScalarTower K (RatFunc K) Bu_v :=
        IsScalarTower.of_algebraMap_eq fun c ↦
          Subtype.ext (IsScalarTower.algebraMap_apply K (RatFunc K) M c)
      have _ : IsScalarTower K Bu_v M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have _ : IsScalarTower K Bu_v Nu_Bu_v := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have hBv_fd : TauCeti.IsFunctionField K Bu_v :=
        (TauCeti.IsFunctionField.ratFunc K).finite_extension
      set Pv : TauCeti.Place K Bu_v := Q.restrict K Bu_v
      have hPv_br : Pv ∈ TauCeti.Place.branchPlaces (k := K) (F := Bu_v) K Nu_Bu_v := by
        rw [TauCeti.Place.mem_branchPlaces_iff,
          TauCeti.Place.isUnramified_iff_forall_le_inertiaField hBv_fd]
        intro hall_v
        apply hnot_Nv_T0
        intro x hxNv
        have hx_in := hall_v Q rfl hxNv
        rwa [← SetLike.mem_coe,
          inertiaField_eq_of_le Q Bu_v ((hu_E1 v).trans hE1_le_T0)] at hx_in
      obtain ⟨b, hb, m2, _, _, hPv_eq⟩ := hbr_all v Pv hPv_br
      exact false_of_two_roots_restrict_iter_one_right hd hp_deg hdisj u.2 v.2 huv_ne Q ha hb
        hm1_pos (hQ_res.trans hPu_eq) hPv_eq hγ_ne_inf
    · exact absurd (evalP1_iterate_one_right_infty (p := p) (by omega) m1) hγ_ne_inf
  have htame_inf (Q_I : TauCeti.Place K I)
      (hQ_I : Q_I.restrict K Bu_u = (TauCeti.Place.infty K).map eBu) :
      ((TauCeti.Place.ramificationIdx Bu_u Q_I : ℕ) : K) ≠ 0 := by
    obtain ⟨Q_Nu, hQ_Nu_Bu, hdvd_Nu⟩ :=
      place_ramificationIdx_dvd_of_le hBu_ff (inf_le_left : I ≤ Nu_Bu_u) Q_I
    have hu_tr : Transcendental K (u : M) :=
      transcendental_of_mem_rootSet_iteratedPreimagePoly h 1 ht u.2
    have heBu_X : algebraMap Bu_u M (eBu RatFunc.X) = (u : M) :=
      algEquivAdjoinRootOne_X h u.2
    have hQ_Nu_inf : Q_Nu.restrict K Bu_u = (TauCeti.Place.infty K).map eBu :=
      hQ_Nu_Bu.trans hQ_I
    have hdvd_rf := ramificationIdx_dvd_of_equiv_ratFunc_adjoin hd hp_deg hd_cast n eBu Nu_Bu_u
      (u : M) heBu_X hu_tr (hNu_split u) (hNu_sub_all u) Q_Nu hQ_Nu_inf
    have hdvd_I : TauCeti.Place.ramificationIdx Bu_u Q_I ∣ d ^ n := hdvd_Nu.trans hdvd_rf
    intro h0
    obtain ⟨m, hm⟩ := hdvd_I
    have hcast : ((d ^ n : ℕ) : K) = 0 := by
      rw [hm, Nat.cast_mul, h0, zero_mul]
    rw [Nat.cast_pow] at hcast
    exact absurd hcast (pow_ne_zero n hd_cast)
  have hfin1 : finrank Bu_u I = 1 :=
    finrank_eq_one_of_forall_isUnramified_ne_infty_of_isTame_equiv hBu_ff eBu hunram_ne htame_inf
  exact IntermediateField.finrank_eq_one_iff.mp hfin1

private lemma finrank_adjoin_rootSet_one_right_succ_aux.{u, v}
    {K : Type u} [Field K] [IsAlgClosed K]
    {d : ℕ} (hd : 2 ≤ d) {p : K[X]} (hp_deg : p.natDegree = d) (hd_cast : (d : K) ≠ 0)
    (hdisj : ∀ a : K, aeval a p.derivative = 0 → ∀ b : K, aeval b p.derivative = 0 →
      ∀ m n : ℕ, (fun y ↦ p.eval y)^[m] a = (fun y ↦ p.eval y)^[n] b ↔ m = n ∧ a = b)
    (n : ℕ)
    (ih : ∀ {E' : Type v} [Field E'] [Algebra K E'] [Algebra (RatFunc K) E']
        [IsScalarTower K (RatFunc K) E'],
      ((iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) E')).Splits →
      ((iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)).map
        (algebraMap (RatFunc K) E')).Splits →
      finrank (RatFunc K) (IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)).rootSet E')) =
      (finrank (RatFunc K) (IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet E'))) ^
          (∑ k ∈ Finset.range n, d ^ k))
    {M : Type v} [Field M] [Algebra K M] [Algebra (RatFunc K) M] [IsScalarTower K (RatFunc K) M]
    [FiniteDimensional (RatFunc K) M] [Normal (RatFunc K) M] [Algebra.IsSeparable (RatFunc K) M]
    (hsplit_M_n1 : ((iteratedPreimagePoly d p 1 (n + 1) (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) M)).Splits)
    (hM_top : IntermediateField.adjoin (RatFunc K)
      ((iteratedPreimagePoly d p 1 (n + 1) (RatFunc.X : RatFunc K)).rootSet M) = ⊤) :
    finrank (RatFunc K) M =
      (finrank (RatFunc K) (IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet M))) ^
          (∑ k ∈ Finset.range (n + 1), d ^ k) := by
  obtain ⟨h, hW⟩ := isRationalMapPair_and_wronskian_one_right hd hp_deg hd_cast
  have hd_pos : 0 < d := by omega
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  have _ : IsGalois (RatFunc K) M := ⟨⟩
  set Fn1 := iteratedPreimagePoly d p 1 (n + 1) (RatFunc.X : RatFunc K)
  set F1 := iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)
  have hsplit_M_1 : (F1.map (algebraMap (RatFunc K) M)).Splits :=
    splits_iteratedPreimagePoly_one_of_splits hd_pos h n ht hsplit_M_n1
  set E1 : IntermediateField (RatFunc K) M := IntermediateField.adjoin (RatFunc K) (F1.rootSet M)
  have _ : IsSplittingField (RatFunc K) E1 F1 :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit_M_1
  set qDeg := finrank (RatFunc K) E1
  have hqDeg_univ : ∀ {E' : Type v} [Field E'] [Algebra K E'] [Algebra (RatFunc K) E']
      [IsScalarTower K (RatFunc K) E'],
      IsSplittingField (RatFunc K) E' F1 → finrank (RatFunc K) E' = qDeg := by
    intro E' _ _ _ _ hsf'
    exact ((IsSplittingField.algEquiv E' F1).trans
      (IsSplittingField.algEquiv E1 F1).symm).toLinearEquiv.finrank_eq
  set R1 := F1.rootSet M
  have _ : Fintype R1 := F1.rootSetFintype M
  have hcard_R1 : Fintype.card R1 = d := by
    rw [← Nat.card_eq_fintype_card]
    simpa using
      card_rootSet_iteratedPreimagePoly_of_wronskian_ne_zero (by omega) h hW 1 ht hsplit_M_1
  let Nu : R1 → IntermediateField (RatFunc K) M := fun u ↦
    IntermediateField.adjoin (RatFunc K)
      (insert (u : M) ((iteratedPreimagePoly d p 1 n (u : M)).rootSet M))
  let supField : Finset R1 → IntermediateField (RatFunc K) M := fun S ↦ S.sup Nu ⊔ E1
  have htop : supField Finset.univ = ⊤ := by
    rw [eq_top_iff, ← hM_top, IntermediateField.adjoin_le_iff]
    intro z hz
    obtain ⟨u, hu, hzu⟩ := (mem_rootSet_iteratedPreimagePoly_succ_iff h n ht z).mp hz
    let u1 : R1 := ⟨u, hu⟩
    have h1 : z ∈ Nu u1 := IntermediateField.subset_adjoin (RatFunc K) _ (Or.inr hzu)
    have h2a : Nu u1 ≤ Finset.univ.sup Nu := Finset.le_sup (Finset.mem_univ u1)
    have h2b : Finset.univ.sup Nu ≤ supField Finset.univ := le_sup_left
    exact h2b (h2a h1)
  let Bu : R1 → IntermediateField (RatFunc K) M := fun u ↦ (RatFunc K)⟮(u : M)⟯
  have hu_Bu (u : R1) : Bu u ≤ Nu u :=
    IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.subset_adjoin (RatFunc K) _ (Or.inl rfl))
  have hu_E1 (u : R1) : Bu u ≤ E1 :=
    IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin (RatFunc K) _ u.2)
  let Nu_Bu (u : R1) : IntermediateField (Bu u) M :=
    IntermediateField.extendScalars (hu_Bu u)
  have hNu_split (u : R1) : (iteratedPreimagePoly d p 1 n (u : M)).Splits :=
    hsplit_M_n1.of_dvd (Polynomial.map_ne_zero (iteratedPreimagePoly_ne_zero h (n + 1) ht))
      (iteratedPreimagePoly_dvd_succ_of_mem_rootSet_one (by omega) h hW n u.2)
  have hNu_sub_all (u : R1) : (Nu_Bu u).toSubfield = Subfield.closure
      (Set.range (algebraMap (Bu u) M) ∪ (iteratedPreimagePoly d p 1 n (u : M)).rootSet M) := by
    have hcar : (Nu_Bu u : IntermediateField (Bu u) M).toSubfield = (Nu u).toSubfield := rfl
    rw [hcar, IntermediateField.adjoin_toSubfield]
    refine le_antisymm (Subfield.closure_le.mpr (Set.union_subset ?_ ?_))
      (Subfield.closure_le.mpr (Set.union_subset ?_ ?_))
    · rintro _ ⟨r, rfl⟩
      exact Subfield.subset_closure (Or.inl ⟨algebraMap (RatFunc K) (Bu u) r, rfl⟩)
    · rintro w (rfl | hw)
      · exact Subfield.subset_closure
          (Or.inl ⟨⟨(u : M), mem_adjoin_simple_self (RatFunc K) (u : M)⟩, rfl⟩)
      · exact Subfield.subset_closure (Or.inr hw)
    · rintro _ ⟨⟨b, hb⟩, rfl⟩
      have hle : (Bu u).toSubfield ≤ (Nu u).toSubfield := by
        rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield]
        exact Subfield.closure_mono (Set.union_subset Set.subset_union_left
          (Set.singleton_subset_iff.mpr (Or.inr (Or.inl rfl))))
      exact hle hb
    · intro w hw
      exact Subfield.subset_closure (Or.inr (Or.inr hw))
  have hNu_props (u : R1) :
      Normal (Bu u) (Nu_Bu u) ∧
      finrank (Bu u) (Nu_Bu u) = qDeg ^ (∑ k ∈ Finset.range n, d ^ k) ∧
      ∀ P1 : TauCeti.Place K (Bu u),
        let _ : FiniteDimensional (Bu u) M :=
          Module.Finite.of_restrictScalars_finite (RatFunc K) (Bu u) M
        let _ : FiniteDimensional (Bu u) (Nu_Bu u) := inferInstance
        P1 ∈ TauCeti.Place.branchPlaces (k := K) (F := Bu u) K (Nu_Bu u) →
        ∃ a ∈ criticalPointsP1 d p 1 K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
          P1 = (((evalP1 K d p 1)^[m] a).ratFuncPlace).map (algEquivAdjoinRootOne h u.2) := by
    have _ : FiniteDimensional (RatFunc K) (Bu u) := inferInstance
    have _ : FiniteDimensional (Bu u) M :=
      Module.Finite.of_restrictScalars_finite (RatFunc K) (Bu u) M
    have _ : FiniteDimensional (Bu u) (Nu_Bu u) := inferInstance
    have _ : Algebra.IsIntegral (RatFunc K) (Bu u) := Algebra.IsIntegral.of_finite _ _
    have _ : Algebra.IsIntegral (Bu u) (Nu_Bu u) := Algebra.IsIntegral.of_finite _ _
    have _ : IsScalarTower K (RatFunc K) (Bu u) :=
      IsScalarTower.of_algebraMap_eq fun c ↦
        Subtype.ext (IsScalarTower.algebraMap_apply K (RatFunc K) M c)
    have _ : IsScalarTower K (Bu u) M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower K (Bu u) (Nu_Bu u) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hu_tr : Transcendental K (u : M) :=
      transcendental_of_mem_rootSet_iteratedPreimagePoly h 1 ht u.2
    have hsplit_u : (iteratedPreimagePoly d p 1 n (u : M)).Splits := hNu_split u
    let Fn_Bu : (Bu u)[X] := iteratedPreimagePoly d p 1 n
      (⟨(u : M), mem_adjoin_simple_self (RatFunc K) (u : M)⟩ : Bu u)
    have hFn_Bu_map : Fn_Bu.map (algebraMap (Bu u) M) = iteratedPreimagePoly d p 1 n (u : M) :=
      map_iteratedPreimagePoly d p 1 n
        (⟨(u : M), mem_adjoin_simple_self (RatFunc K) (u : M)⟩ : Bu u)
    have hsplit_Bu : (Fn_Bu.map (algebraMap (Bu u) M)).Splits := by
      rw [hFn_Bu_map]; exact hsplit_u
    have hNu_sub := hNu_sub_all u
    have hnorm : Normal (Bu u) (Nu_Bu u) := by
      have heq_NuBu : Nu_Bu u = IntermediateField.adjoin (Bu u) (Fn_Bu.rootSet M) := by
        apply IntermediateField.toSubfield_injective
        have hroot_Bu : Fn_Bu.rootSet M = (iteratedPreimagePoly d p 1 n (u : M)).rootSet M := by
          rw [← hFn_Bu_map, rootSet_map]
        rw [hNu_sub, IntermediateField.adjoin_toSubfield, hroot_Bu]
      rw [heq_NuBu]
      have _ := IntermediateField.adjoin_rootSet_isSplittingField hsplit_Bu
      exact Normal.of_isSplittingField Fn_Bu
    have hBu_ff : TauCeti.IsFunctionField K (Bu u) :=
      (TauCeti.IsFunctionField.ratFunc K).finite_extension
    let eBu : RatFunc K ≃ₐ[K] Bu u := algEquivAdjoinRootOne h u.2
    have heBu_X : (eBu RatFunc.X : M) = (u : M) := algEquivAdjoinRootOne_X h u.2
    obtain ⟨hfinrank, hbr⟩ :
        finrank (Bu u) (Nu_Bu u) = qDeg ^ (∑ k ∈ Finset.range n, d ^ k) ∧
        ∀ P1 : TauCeti.Place K (Bu u),
          P1 ∈ TauCeti.Place.branchPlaces (k := K) (F := Bu u) K (Nu_Bu u) →
          ∃ a ∈ criticalPointsP1 d p 1 K, ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
            P1 = (((evalP1 K d p 1)^[m] a).ratFuncPlace).map eBu := by
      let algM_u : Algebra (RatFunc K) M := ((Bu u).val.toRingHom.comp eBu.toRingHom).toAlgebra
      have hstM_u : @IsScalarTower K (RatFunc K) M _ algM_u.toSMul _ :=
        @IsScalarTower.of_algebraMap_eq K (RatFunc K) M _ _ _ _ algM_u _ fun c ↦ by
          change algebraMap K M c = ((eBu (algebraMap K (RatFunc K) c) : Bu u) : M)
          rw [eBu.commutes c]; rfl
      exact @nu_over_bu_props K _ _ d (by omega) p 1 h hW n ih M _ _ algM_u hstM_u (Bu u)
        _ _ _ _ _ hBu_ff eBu (fun _ ↦ rfl) (Nu_Bu u) _ (u : M) heBu_X hu_tr hsplit_u
        hNu_sub qDeg hqDeg_univ
    exact ⟨hnorm, hfinrank, fun P1 hP1 ↦ hbr P1 hP1⟩
  have hsup_finrank (S : Finset R1) :
      finrank (RatFunc K) (supField S) =
        qDeg * (qDeg ^ (∑ k ∈ Finset.range n, d ^ k)) ^ S.card := by
    induction S using Finset.cons_induction with
    | empty =>
      have heq : supField ∅ = E1 := by simp [supField]
      rw [heq, Finset.card_empty, pow_zero, mul_one]
    | cons u S huS ihS =>
      have heq_cons : supField (Finset.cons u S huS) = Nu u ⊔ supField S := by
        simp [supField, sup_assoc]
      have hBu_le_HS : Bu u ≤ supField S := le_sup_right.trans' (hu_E1 u)
      let HS_Bu : IntermediateField (Bu u) M := IntermediateField.extendScalars hBu_le_HS
      obtain ⟨hnorm_u, hdeg_u, _⟩ := hNu_props u
      have _ : FiniteDimensional (Bu u) M :=
        Module.Finite.of_restrictScalars_finite (RatFunc K) (Bu u) M
      have _ : IsGalois (Bu u) M := IsGalois.tower_top_of_isGalois (RatFunc K) (Bu u) M
      have hinf_bot : Nu_Bu u ⊓ HS_Bu = ⊥ :=
        finrank_adjoin_rootSet_one_right_succ_inf_bot hd hp_deg hd_cast hdisj n hsplit_M_1
          E1 rfl Nu hu_Bu hu_E1 hNu_split hNu_sub_all
          (fun w P1 hP1 ↦ (hNu_props w).2.2 P1 hP1) u S huS
      have hsup_Bu := finrank_sup_eq_mul_of_inf_eq_bot (Nu_Bu u) HS_Bu hinf_bot
      have hBu_le_cons : Bu u ≤ supField (Finset.cons u S huS) :=
        hBu_le_HS.trans (by rw [heq_cons]; exact le_sup_right)
      let Scons_Bu : IntermediateField (Bu u) M := IntermediateField.extendScalars hBu_le_cons
      have hcar_sup : ((Nu_Bu u ⊔ HS_Bu : IntermediateField (Bu u) M) : Set M) =
          (Scons_Bu : Set M) := by
        change ((Nu_Bu u ⊔ HS_Bu : IntermediateField (Bu u) M).restrictScalars (RatFunc K) :
          Set M) = (supField (Finset.cons u S huS) : Set M)
        rw [heq_cons]
        congr 1
        apply IntermediateField.toSubfield_injective
        rw [IntermediateField.restrictScalars_toSubfield, IntermediateField.sup_toSubfield,
          IntermediateField.sup_toSubfield]
        rfl
      have hfin_eq : finrank (Bu u) Scons_Bu = finrank (Bu u) ↥(Nu_Bu u ⊔ HS_Bu) :=
        (IntermediateField.equivOfEq (IntermediateField.toSubfield_injective
          (SetLike.ext'_iff.mpr hcar_sup.symm))).toLinearEquiv.finrank_eq
      have hmul_cons : finrank (RatFunc K) (Bu u) * finrank (Bu u) Scons_Bu =
          finrank (RatFunc K) (supField (Finset.cons u S huS)) := by
        let e : Scons_Bu ≃ₐ[RatFunc K] supField (Finset.cons u S huS) :=
          { toFun := fun x ↦ ⟨x.1, x.2⟩
            invFun := fun x ↦ ⟨x.1, x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            commutes' := fun _ ↦ rfl }
        rw [← e.toLinearEquiv.finrank_eq]
        exact Module.finrank_mul_finrank (RatFunc K) (Bu u) Scons_Bu
      have hmul_S : finrank (RatFunc K) (Bu u) * finrank (Bu u) HS_Bu =
          finrank (RatFunc K) (supField S) := by
        let e : HS_Bu ≃ₐ[RatFunc K] supField S :=
          { toFun := fun x ↦ ⟨x.1, x.2⟩
            invFun := fun x ↦ ⟨x.1, x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            commutes' := fun _ ↦ rfl }
        rw [← e.toLinearEquiv.finrank_eq]
        exact Module.finrank_mul_finrank (RatFunc K) (Bu u) HS_Bu
      rw [← hmul_cons, hfin_eq, hsup_Bu, hdeg_u,
        show finrank (RatFunc K) (Bu u) *
            (qDeg ^ (∑ k ∈ Finset.range n, d ^ k) * finrank (Bu u) HS_Bu) =
            (finrank (RatFunc K) (Bu u) * finrank (Bu u) HS_Bu) *
              qDeg ^ (∑ k ∈ Finset.range n, d ^ k) by ring,
        hmul_S, ihS, Finset.card_cons, pow_succ, mul_assoc]
  have huniv := hsup_finrank Finset.univ
  rw [htop, IntermediateField.finrank_top', Finset.card_univ, hcard_R1, ← pow_mul, ← pow_succ',
    show (∑ k ∈ Finset.range n, d ^ k) * d + 1 = ∑ k ∈ Finset.range (n + 1), d ^ k by
      rw [Finset.sum_range_succ' (fun k ↦ d ^ k) n, Finset.sum_mul, pow_zero]
      simp_rw [← pow_succ]] at huniv
  exact huniv

/-- **Exact geometric tower degree for polynomial maps under disjoint affine critical orbits**:
let $K$ be an algebraically closed field and $p \in K[X]$ a polynomial of degree $d \ge 2$ with
$(d : K) \ne 0$ whose affine critical orbits
$\{p^{\circ m}(a) : p'(a) = 0,\, m \in \mathbb{N}\}$ are pairwise disjoint and injective. Then in
any overfield $E / \mathrm{RatFunc}\,K$ in which $F_1$ and $F_n$ split, the degree of
$E_n = (\mathrm{RatFunc}\,K)(F_n^{-1}(0))$ over `RatFunc K` equals
$[E_1 : \mathrm{RatFunc}\,K]^{\sum_{k < n} d^k}$. -/
theorem finrank_adjoin_rootSet_iteratedPreimagePoly_one_right_of_disjoint_affineCritOrbits
    {K : Type*} [Field K] [IsAlgClosed K] {d : ℕ} (hd : 2 ≤ d) {p : K[X]} (hp_deg : p.natDegree = d)
    (hd_cast : (d : K) ≠ 0)
    (hdisj : ∀ a : K, aeval a p.derivative = 0 → ∀ b : K, aeval b p.derivative = 0 →
      ∀ m n : ℕ, (fun y ↦ p.eval y)^[m] a = (fun y ↦ p.eval y)^[n] b ↔ m = n ∧ a = b)
    (n : ℕ) {E : Type*} [Field E] [Algebra K E] [Algebra (RatFunc K) E]
    [IsScalarTower K (RatFunc K) E]
    (hsplit1 : ((iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits)
    (hsplit : ((iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)).map
      (algebraMap (RatFunc K) E)).Splits) :
    finrank (RatFunc K)
        (IntermediateField.adjoin (RatFunc K)
          ((iteratedPreimagePoly d p 1 n (RatFunc.X : RatFunc K)).rootSet E)) =
      (finrank (RatFunc K)
        (IntermediateField.adjoin (RatFunc K)
          ((iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)).rootSet E))) ^
        (∑ k ∈ Finset.range n, d ^ k) := by
  obtain ⟨h, hW⟩ := isRationalMapPair_and_wronskian_one_right hd hp_deg hd_cast
  have ht : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
  induction n generalizing E with
  | zero =>
    have hbot : IntermediateField.adjoin (RatFunc K)
        ((iteratedPreimagePoly d p 1 0 (RatFunc.X : RatFunc K)).rootSet E) = ⊥ := by
      rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
      intro z hz
      have hz0 := aeval_eq_zero_of_mem_rootSet hz
      rw [iteratedPreimagePoly_zero, map_sub, aeval_X, aeval_C, sub_eq_zero] at hz0
      rw [hz0]; exact (⊥ : IntermediateField (RatFunc K) E).algebraMap_mem _
    rw [hbot, IntermediateField.finrank_bot, Finset.range_zero, Finset.sum_empty, pow_zero]
  | succ n ih =>
    set Fn1 := iteratedPreimagePoly d p 1 (n + 1) (RatFunc.X : RatFunc K)
    set F1 := iteratedPreimagePoly d p 1 1 (RatFunc.X : RatFunc K)
    set M := IntermediateField.adjoin (RatFunc K) (Fn1.rootSet E)
    have hsfM : IsSplittingField (RatFunc K) M Fn1 :=
      IntermediateField.adjoin_rootSet_isSplittingField hsplit
    have _ : FiniteDimensional (RatFunc K) M := IsSplittingField.finiteDimensional M Fn1
    have _ : Normal (RatFunc K) M := Normal.of_isSplittingField Fn1
    have hsep_n1 := separable_iteratedPreimagePoly_of_wronskian_ne_zero (by omega) h hW (n + 1) ht
    have _ : Algebra.IsSeparable (RatFunc K) M :=
      (IntermediateField.isSeparable_adjoin_iff_isSeparable (RatFunc K) E).mpr fun x hx ↦
        hsep_n1.of_dvd (minpoly.dvd (RatFunc K) x (aeval_eq_zero_of_mem_rootSet hx))
    have hsplit_M_n1 : (Fn1.map (algebraMap (RatFunc K) M)).Splits := hsfM.splits
    have hM_top : IntermediateField.adjoin (RatFunc K) (Fn1.rootSet M) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨z, hz⟩ _
      have hsub : M ≤ (IntermediateField.adjoin (RatFunc K) (Fn1.rootSet M)).map M.val := by
        refine IntermediateField.adjoin_le_iff.mpr fun w hw ↦ ?_
        have hw_mem : w ∈ M := IntermediateField.subset_adjoin (RatFunc K) (Fn1.rootSet E) hw
        have hwM : (⟨w, hw_mem⟩ : M) ∈ Fn1.rootSet M :=
          (mem_rootSet_of_ne (iteratedPreimagePoly_ne_zero h (n + 1) ht)).mpr <| by
            apply M.val.injective
            change M.val (aeval (⟨w, hw_mem⟩ : M) Fn1) = 0
            rw [← aeval_algHom_apply M.val]
            exact aeval_eq_zero_of_mem_rootSet hw
        exact ⟨⟨w, hw_mem⟩,
          IntermediateField.subset_adjoin (RatFunc K) (Fn1.rootSet M) hwM, rfl⟩
      obtain ⟨y, hy, hyz⟩ := hsub hz
      exact (Subtype.ext hyz : y = ⟨z, hz⟩) ▸ hy
    have hsplit_M_1 : (F1.map (algebraMap (RatFunc K) M)).Splits :=
      splits_iteratedPreimagePoly_one_of_splits (by omega) h n ht hsplit_M_n1
    set E1_E := IntermediateField.adjoin (RatFunc K) (F1.rootSet E)
    set E1_M := IntermediateField.adjoin (RatFunc K) (F1.rootSet M)
    have _ : IsSplittingField (RatFunc K) E1_E F1 :=
      IntermediateField.adjoin_rootSet_isSplittingField hsplit1
    have _ : IsSplittingField (RatFunc K) E1_M F1 :=
      IntermediateField.adjoin_rootSet_isSplittingField hsplit_M_1
    have hcard_E1 : finrank (RatFunc K) E1_M = finrank (RatFunc K) E1_E :=
      ((IsSplittingField.algEquiv E1_M F1).trans
        (IsSplittingField.algEquiv E1_E F1).symm).toLinearEquiv.finrank_eq
    rw [← hcard_E1]
    exact finrank_adjoin_rootSet_one_right_succ_aux hd hp_deg hd_cast hdisj n ih hsplit_M_n1
      hM_top

end PolynomialTower

end Polynomial
