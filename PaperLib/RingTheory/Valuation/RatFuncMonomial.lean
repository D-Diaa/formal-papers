module

public import PaperLib.AlgebraicGeometry.Berkovich.ValuativeTree.ValueGroup
public import PaperLib.RingTheory.Valuation.KeyPolynomial.Basic
public import PaperLib.RingTheory.Valuation.AlgebraicExtension
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.FieldTheory.RatFunc.Map

import PaperLib.Algebra.Tropical.Valuation
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Monomial Valuations on Rational Function Fields

Defines the monomial (Gauss-centered) valuation `AddValuation.monomialRatFunc v a γ` on
`RatFunc K` for an additive valuation `v : AddValuation K (WithTop Γ)`, center `a : K`, and
finite weight `γ : Γ`, as the unique fraction-field extension of
`PaperLib.AddValuation.linearExtension`.

## Main declarations

* `AddValuation.supp_linearExtension_eq_bot`, `AddValuation.monomialRatFunc`,
  `AddValuation.monomialRatFunc_algebraMap`, `AddValuation.monomialRatFunc_C`,
  `AddValuation.comap_monomialRatFunc_algebraMap`, `AddValuation.monomialRatFunc_X_sub_C`,
  `AddValuation.monomialRatFunc_X_sub_C_eq_min`, `AddValuation.monomialRatFunc_eq_iff`:
  construction, evaluation rules, and the Alexandru–Zaharescu equality criterion.
* `AddValuation.monomialRatFunc_of_splits`, `AddValuation.monomialRatFunc_of_isAlgClosed`,
  `AddValuation.rootBallCard`, `AddValuation.taylor_rootBallCard_eq`,
  `AddValuation.lt_taylor_of_rootBallCard_lt`: factorization over split polynomials and exact
  Taylor-degree characterization of closed root balls.
* `AddValuation.comap_mapRingEquiv_monomialRatFunc`, `AddValuation.monomialRatFunc_rat_witness`:
  Galois equivariance under base-field automorphisms and non-vacuous witness over `ℚ`.
-/

public section

open scoped Polynomial

namespace AddValuation

open PaperLib.AddValuation

section Construction

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- For a finite threshold `γ : Γ`, `linearExtension v a (γ : WithTop Γ)` has support `⊥`. -/
theorem supp_linearExtension_eq_bot (v : AddValuation K (WithTop Γ)) (a : K) (γ : Γ) :
    (linearExtension v a (γ : WithTop Γ)).supp = ⊥ :=
  (isKrull_iff _).mp (isKrull_of_isKeyPolynomial
    (isKeyPolynomial_linearExtension_of_lt_top v a (WithTop.coe_lt_top γ)))

/-- The monomial valuation `v_{a, γ}` on `RatFunc K`, extending `linearExtension v a γ` from
`K[X]` to its fraction field `RatFunc K`. -/
noncomputable def monomialRatFunc (v : AddValuation K (WithTop Γ)) (a : K) (γ : Γ) :
    AddValuation (RatFunc K) (WithTop Γ) :=
  (linearExtension v a (γ : WithTop Γ)).extendToFractionRing
    (supp_linearExtension_eq_bot v a γ) (RatFunc K)

@[simp]
theorem monomialRatFunc_algebraMap (v : AddValuation K (WithTop Γ)) (a : K) (γ : Γ) (f : K[X]) :
    monomialRatFunc v a γ (algebraMap K[X] (RatFunc K) f) =
      linearExtension v a (γ : WithTop Γ) f := by
  rw [monomialRatFunc, extendToFractionRing_algebraMap]

@[simp]
theorem monomialRatFunc_C (v : AddValuation K (WithTop Γ)) (a : K) (γ : Γ) (c : K) :
    monomialRatFunc v a γ (RatFunc.C c) = v c := by
  rw [← RatFunc.algebraMap_C, monomialRatFunc_algebraMap, linearExtension_C]

theorem comap_monomialRatFunc_algebraMap (v : AddValuation K (WithTop Γ)) (a : K) (γ : Γ) :
    (monomialRatFunc v a γ).comap (algebraMap K (RatFunc K)) = v := by
  ext c; exact monomialRatFunc_C v a γ c

@[simp]
theorem monomialRatFunc_X_sub_C (v : AddValuation K (WithTop Γ)) (a : K) (γ : Γ) :
    monomialRatFunc v a γ (RatFunc.X - RatFunc.C a) = (γ : WithTop Γ) := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← _root_.map_sub,
    monomialRatFunc_algebraMap, linearExtension_self]

theorem monomialRatFunc_X_sub_C_eq_min (v : AddValuation K (WithTop Γ)) (a : K) (γ : Γ) (z : K) :
    monomialRatFunc v a γ (RatFunc.X - RatFunc.C z) = min (γ : WithTop Γ) (v (a - z)) := by
  have hdec : (RatFunc.X - RatFunc.C z : RatFunc K) =
      (RatFunc.X - RatFunc.C a) + RatFunc.C (a - z) := by
    rw [_root_.map_sub (RatFunc.C : K →+* RatFunc K)]; ring
  by_cases hlt : (γ : WithTop Γ) < v (a - z)
  · rw [hdec, (monomialRatFunc v a γ).map_add_eq_of_lt_left
        (by rw [monomialRatFunc_X_sub_C, monomialRatFunc_C]; exact hlt),
      monomialRatFunc_X_sub_C, min_eq_left hlt.le]
  · rw [not_lt] at hlt
    rcases eq_or_lt_of_le hlt with heq | hgt
    · rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← _root_.map_sub,
        monomialRatFunc_algebraMap, linearExtension_eq_inf_coeff,
        Polynomial.natDegree_X_sub_C z]
      have hcomp : (Polynomial.X - Polynomial.C z : K[X]).comp (Polynomial.X + Polynomial.C a) =
          Polynomial.X + Polynomial.C (a - z) := by
        simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_sub]
        ring
      rw [hcomp]
      have h0 : v ((Polynomial.X + Polynomial.C (a - z)).coeff 0) + (0 : ℕ) • (γ : WithTop Γ) =
          (γ : WithTop Γ) := by
        simp [heq]
      have h1 : v ((Polynomial.X + Polynomial.C (a - z)).coeff 1) + (1 : ℕ) • (γ : WithTop Γ) =
          (γ : WithTop Γ) := by
        simp [v.map_one]
      rw [show Finset.range (1 + 1) = {0, 1} by decide, Finset.inf_insert, Finset.inf_singleton,
        h0, h1, min_self, heq, min_self]
    · rw [hdec, (monomialRatFunc v a γ).map_add_eq_of_lt_right
          (by rw [monomialRatFunc_X_sub_C, monomialRatFunc_C]; exact hgt),
        monomialRatFunc_C, min_eq_right hgt.le]

end Construction

section AZEquality

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private lemma finset_inf_le_map_sum {R ι : Type*} [CommRing R]
    (v : AddValuation R (WithTop Γ)) (s : Finset ι) (f : ι → R) :
    s.inf (fun i ↦ v (f i)) ≤ v (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.inf_insert, Finset.sum_insert hi]
    exact le_trans (min_le_min le_rfl ih) (v.map_add _ _)

private lemma linearExtension_le_linearExtension (v : AddValuation K (WithTop Γ))
    {a₁ a₂ : K} {γ : Γ} (h : (γ : WithTop Γ) ≤ v (a₁ - a₂)) (f : K[X]) :
    linearExtension v a₁ (γ : WithTop Γ) f ≤ linearExtension v a₂ (γ : WithTop Γ) f := by
  let g := f.comp (Polynomial.X + Polynomial.C a₁)
  have hf : f = g.comp (Polynomial.X - Polynomial.C a₁) := by
    simp only [g, Polynomial.comp_assoc]
    have hcomp : (Polynomial.X + Polynomial.C a₁).comp (Polynomial.X - Polynomial.C a₁) =
        Polynomial.X := by
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]; ring
    rw [hcomp, Polynomial.comp_X]
  have hsum : f = ∑ i ∈ Finset.range (g.natDegree + 1),
      Polynomial.C (g.coeff i) * (Polynomial.X - Polynomial.C a₁) ^ i := by
    conv_lhs => rw [hf, Polynomial.as_sum_range_C_mul_X_pow g, Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hbase : linearExtension v a₂ (γ : WithTop Γ) (Polynomial.X - Polynomial.C a₁) =
      (γ : WithTop Γ) := by
    rw [← monomialRatFunc_algebraMap, _root_.map_sub, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C, monomialRatFunc_X_sub_C_eq_min, min_eq_left]
    rwa [← v.map_neg, neg_sub] at h
  have hdeg : g.natDegree = f.natDegree := by simp [g, Polynomial.natDegree_comp]
  conv_rhs => rw [hsum]
  refine le_trans ?_ (finset_inf_le_map_sum (linearExtension v a₂ (γ : WithTop Γ)) _ _)
  rw [Finset.le_inf_iff]
  intro i hi
  rw [map_mul, linearExtension_C, map_pow, hbase, linearExtension_eq_inf_coeff]
  rw [hdeg] at hi
  exact Finset.inf_le hi

/-- **Alexandru–Zaharescu (1988), Proposition 3**: Two monomial valuations `v_{a₁, γ₁}` and
`v_{a₂, γ₂}` on `RatFunc K` coincide if and only if `γ₁ = γ₂` and `v (a₁ - a₂) ≥ γ₁`. -/
theorem monomialRatFunc_eq_iff (v : AddValuation K (WithTop Γ)) (a₁ a₂ : K) (γ₁ γ₂ : Γ) :
    monomialRatFunc v a₁ γ₁ = monomialRatFunc v a₂ γ₂ ↔
      γ₁ = γ₂ ∧ (γ₁ : WithTop Γ) ≤ v (a₁ - a₂) := by
  constructor
  · intro heq
    have h1 := DFunLike.congr_fun heq (RatFunc.X - RatFunc.C a₁)
    have h2 := DFunLike.congr_fun heq (RatFunc.X - RatFunc.C a₂)
    rw [monomialRatFunc_X_sub_C, monomialRatFunc_X_sub_C_eq_min,
      ← v.map_neg, neg_sub, eq_comm, min_eq_iff] at h1
    rw [monomialRatFunc_X_sub_C_eq_min, monomialRatFunc_X_sub_C, min_eq_iff] at h2
    have hle1 : (γ₁ : WithTop Γ) ≤ γ₂ := by
      rcases h1 with ⟨he, _⟩ | ⟨he, hle⟩
      · exact he.symm.le
      · exact he.symm.trans_le hle
    have hle2 : (γ₂ : WithTop Γ) ≤ γ₁ := by
      rcases h2 with ⟨he, _⟩ | ⟨he, hle⟩
      · exact he.ge
      · exact he.symm.trans_le hle
    have hγ : γ₁ = γ₂ := WithTop.coe_inj.mp (le_antisymm hle1 hle2)
    refine ⟨hγ, ?_⟩
    subst hγ
    rcases h1 with ⟨_, hle⟩ | ⟨he, _⟩
    · exact hle
    · exact he.ge
  · rintro ⟨rfl, h⟩
    have hle : ∀ f : K[X],
        linearExtension v a₁ (γ₁ : WithTop Γ) f = linearExtension v a₂ (γ₁ : WithTop Γ) f :=
      fun f ↦ le_antisymm
        (linearExtension_le_linearExtension v h f)
        (linearExtension_le_linearExtension v (by rwa [← v.map_neg, neg_sub]) f)
    have hsub : (monomialRatFunc v a₁ γ₁).comap (algebraMap K[X] (RatFunc K)) =
        linearExtension v a₂ (γ₁ : WithTop Γ) := by
      ext f; rw [comap_apply, monomialRatFunc_algebraMap, hle f]
    have hsub₂ : (monomialRatFunc v a₂ γ₁).comap (algebraMap K[X] (RatFunc K)) =
        linearExtension v a₂ (γ₁ : WithTop Γ) := by
      ext f; rw [comap_apply, monomialRatFunc_algebraMap]
    let hS : nonZeroDivisors K[X] ≤ (linearExtension v a₂ (γ₁ : WithTop Γ)).supp.primeCompl :=
      fun _ hd h0 ↦ nonZeroDivisors.ne_zero hd
        (Ideal.mem_bot.mp ((supp_linearExtension_eq_bot v a₂ γ₁) ▸ h0))
    exact (eq_extendToLocalization_of_comap_eq _ hS (RatFunc K) hsub).trans
      (eq_extendToLocalization_of_comap_eq _ hS (RatFunc K) hsub₂).symm

end AZEquality

section SplitsAndTaylor

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private lemma map_multiset_prod_addVal {R : Type*} [CommRing R]
    (v : AddValuation R (WithTop Γ)) (m : Multiset R) :
    v m.prod = (m.map v).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, v.map_mul, ih]

/-- Splitting formula for `monomialRatFunc v a γ` on a nonzero split polynomial `f : K[X]`. -/
theorem monomialRatFunc_of_splits (v : AddValuation K (WithTop Γ)) (a : K) (γ : Γ)
    {f : K[X]} (hs : f.Splits) :
    monomialRatFunc v a γ (algebraMap K[X] (RatFunc K) f) =
      v f.leadingCoeff + (f.roots.map fun z ↦ min (γ : WithTop Γ) (v (a - z))).sum := by
  conv_lhs => rw [hs.eq_prod_roots]
  rw [_root_.map_mul, (monomialRatFunc v a γ).map_mul, RatFunc.algebraMap_C, monomialRatFunc_C,
    _root_.map_multiset_prod, map_multiset_prod_addVal]
  congr 1
  simp only [Multiset.map_map, Function.comp_def, _root_.map_sub, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, monomialRatFunc_X_sub_C_eq_min]

/-- Over an algebraically closed field, `monomialRatFunc v a γ` splits on every `f : K[X]`. -/
theorem monomialRatFunc_of_isAlgClosed [IsAlgClosed K] (v : AddValuation K (WithTop Γ))
    (a : K) (γ : Γ) (f : K[X]) :
    monomialRatFunc v a γ (algebraMap K[X] (RatFunc K) f) =
      v f.leadingCoeff + (f.roots.map fun z ↦ min (γ : WithTop Γ) (v (a - z))).sum :=
  monomialRatFunc_of_splits v a γ (IsAlgClosed.splits f)

/-- Cardinality (with multiplicity) of the closed root ball `{z ∈ R(f) | γ ≤ v (a - z)}`. -/
@[expose] noncomputable def rootBallCard (v : AddValuation K (WithTop Γ))
    (a : K) (γ : Γ) (f : K[X]) : ℕ :=
  (f.roots.filter fun z ↦ (γ : WithTop Γ) ≤ v (a - z)).card

theorem rootBallCard_eq (v : AddValuation K (WithTop Γ)) (a : K) (γ : Γ) (f : K[X]) :
    rootBallCard v a γ f = (f.roots.filter fun z ↦ (γ : WithTop Γ) ≤ v (a - z)).card := rfl

private lemma multiset_sum_min_ne_top (v : AddValuation K (WithTop Γ)) (a : K) (γ : Γ)
    (m : Multiset K) : (m.map fun z ↦ min (γ : WithTop Γ) (v (a - z))).sum ≠ ⊤ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, WithTop.add_ne_top]
    exact ⟨ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _), ih⟩

private lemma taylor_root_ball_aux (v : AddValuation K (WithTop Γ)) (a : K) (γ : Γ)
    (c : K) (hc : c ≠ 0) (m : Multiset K) :
    let f := Polynomial.C c * (m.map fun z ↦ Polynomial.X - Polynomial.C z).prod
    let k := (m.filter fun z ↦ (γ : WithTop Γ) ≤ v (a - z)).card
    let val := v c + (m.map fun z ↦ min (γ : WithTop Γ) (v (a - z))).sum
    (∀ i, val ≤ v ((Polynomial.taylor a f).coeff i) + i • (γ : WithTop Γ)) ∧
    v ((Polynomial.taylor a f).coeff k) + k • (γ : WithTop Γ) = val ∧
    (∀ i, k < i → val < v ((Polynomial.taylor a f).coeff i) + i • (γ : WithTop Γ)) := by
  induction m using Multiset.induction_on with
  | empty =>
    intro f k val
    have hf : f = Polynomial.C c := by simp [f]
    have hval : val = v c := by simp [val]
    have hk : k = 0 := by simp [k]
    rw [hf, hval, hk, Polynomial.taylor_C]
    refine ⟨fun i ↦ ?_, by simp, fun i hi ↦ ?_⟩
    · cases i with
      | zero => simp
      | succ i => simp
    · rw [Polynomial.coeff_C_of_ne_zero (by omega), v.map_zero, WithTop.top_add]
      exact lt_top_iff_ne_top.mpr (v.ne_top_iff.mpr hc)
  | cons z s ih =>
    rcases ih with ⟨ih_le, ih_eq, ih_gt⟩
    intro f k val
    set g := Polynomial.C c * (s.map fun w ↦ Polynomial.X - Polynomial.C w).prod
    set kg := (s.filter fun w ↦ (γ : WithTop Γ) ≤ v (a - w)).card
    set vg := v c + (s.map fun w ↦ min (γ : WithTop Γ) (v (a - w))).sum
    have hvg_top : vg ≠ ⊤ :=
      WithTop.add_ne_top.mpr ⟨v.ne_top_iff.mpr hc, multiset_sum_min_ne_top v a γ s⟩
    have hf_eq : f = (Polynomial.X - Polynomial.C z) * g := by
      simp only [f, g, Multiset.map_cons, Multiset.prod_cons]; ring
    have htay : Polynomial.taylor a f =
        (Polynomial.X + Polynomial.C (a - z)) * Polynomial.taylor a g := by
      rw [hf_eq, Polynomial.taylor_mul, Polynomial.taylor_apply]
      congr 1
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_sub]
      ring
    have hcoeff_zero : (Polynomial.taylor a f).coeff 0 =
        (a - z) * (Polynomial.taylor a g).coeff 0 := by
      rw [htay, Polynomial.mul_coeff_zero, Polynomial.coeff_add, Polynomial.coeff_X_zero,
        Polynomial.coeff_C_zero, zero_add, mul_comm]
    have hcoeff_succ : ∀ i : ℕ, (Polynomial.taylor a f).coeff (i + 1) =
        (Polynomial.taylor a g).coeff i + (a - z) * (Polynomial.taylor a g).coeff (i + 1) := by
      intro i
      rw [htay, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, mul_comm (a - z)]
    have hval_eq : val = min (γ : WithTop Γ) (v (a - z)) + vg := by
      simp only [val, vg, Multiset.map_cons, Multiset.sum_cons, add_left_comm]
    have hle_all : ∀ i, val ≤ v ((Polynomial.taylor a f).coeff i) + i • (γ : WithTop Γ) := by
      intro i
      cases i with
      | zero =>
        rw [hcoeff_zero, v.map_mul, zero_smul, add_zero, hval_eq]
        exact add_le_add (min_le_right _ _) (by simpa using ih_le 0)
      | succ i =>
        rw [hcoeff_succ i, succ_nsmul]
        rcases min_le_iff.mp (v.map_add ((Polynomial.taylor a g).coeff i)
            ((a - z) * (Polynomial.taylor a g).coeff (i + 1))) with hm | hm
        · refine le_trans ?_ (add_le_add hm le_rfl)
          rw [hval_eq]
          have h1 := add_le_add (le_refl (γ : WithTop Γ)) (ih_le i)
          refine (add_le_add (min_le_left _ _) (le_refl vg)).trans ?_
          simpa [add_comm, add_left_comm, add_assoc] using h1
        · refine le_trans ?_ (add_le_add hm le_rfl)
          rw [v.map_mul, hval_eq]
          have h1 := ih_le (i + 1)
          rw [succ_nsmul] at h1
          have h2 := add_le_add (min_le_right (γ : WithTop Γ) (v (a - z))) h1
          simpa [add_assoc] using h2
    by_cases hz : (γ : WithTop Γ) ≤ v (a - z)
    · have hk_eq : k = kg + 1 := by simp [k, kg, hz]
      have hval' : val = (γ : WithTop Γ) + vg := by rw [hval_eq, min_eq_left hz]
      refine ⟨hle_all, ?_, fun i hi ↦ ?_⟩
      · rw [hk_eq, hcoeff_succ kg, succ_nsmul]
        have ht1 : v ((Polynomial.taylor a g).coeff kg) +
            (kg • (γ : WithTop Γ) + (γ : WithTop Γ)) = val := by
          rw [hval', add_comm (γ : WithTop Γ) vg, ← ih_eq]
          simp [add_assoc]
        have ht2 : val < v ((a - z) * (Polynomial.taylor a g).coeff (kg + 1)) +
            (kg • (γ : WithTop Γ) + (γ : WithTop Γ)) := by
          have hgt := ih_gt (kg + 1) (Nat.lt_succ_self kg)
          rw [succ_nsmul] at hgt
          rw [v.map_mul, hval']
          calc (γ : WithTop Γ) + vg
              < (γ : WithTop Γ) + (v ((Polynomial.taylor a g).coeff (kg + 1)) +
                  (kg • (γ : WithTop Γ) + (γ : WithTop Γ))) :=
                WithTop.add_lt_add_left WithTop.coe_ne_top hgt
            _ ≤ v (a - z) + (v ((Polynomial.taylor a g).coeff (kg + 1)) +
                  (kg • (γ : WithTop Γ) + (γ : WithTop Γ))) :=
                add_le_add hz le_rfl
            _ = v (a - z) + v ((Polynomial.taylor a g).coeff (kg + 1)) +
                  (kg • (γ : WithTop Γ) + (γ : WithTop Γ)) := by rw [add_assoc]
        have hlt_terms : v ((Polynomial.taylor a g).coeff kg) <
            v ((a - z) * (Polynomial.taylor a g).coeff (kg + 1)) := by
          by_contra hge
          rw [not_lt] at hge
          have hbad : v ((a - z) * (Polynomial.taylor a g).coeff (kg + 1)) +
              (kg • (γ : WithTop Γ) + (γ : WithTop Γ)) ≤ val := by
            rw [← ht1]
            exact add_le_add hge le_rfl
          exact not_lt_of_ge hbad ht2
        rw [v.map_add_eq_of_lt_left hlt_terms, ht1]
      · rw [hk_eq] at hi
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        have hj : kg < j := Nat.lt_of_succ_lt_succ hi
        rw [hcoeff_succ j, succ_nsmul, hval']
        have h1 : (γ : WithTop Γ) + vg < v ((Polynomial.taylor a g).coeff j) +
            (j • (γ : WithTop Γ) + (γ : WithTop Γ)) := by
          have hgt := WithTop.add_lt_add_left (WithTop.coe_ne_top (a := γ)) (ih_gt j hj)
          simpa [add_comm, add_left_comm, add_assoc] using hgt
        have h2 : (γ : WithTop Γ) + vg < v ((a - z) * (Polynomial.taylor a g).coeff (j + 1)) +
            (j • (γ : WithTop Γ) + (γ : WithTop Γ)) := by
          have hgt := ih_gt (j + 1) (by omega)
          rw [succ_nsmul] at hgt
          rw [v.map_mul]
          calc (γ : WithTop Γ) + vg
              < (γ : WithTop Γ) + (v ((Polynomial.taylor a g).coeff (j + 1)) +
                  (j • (γ : WithTop Γ) + (γ : WithTop Γ))) :=
                WithTop.add_lt_add_left WithTop.coe_ne_top hgt
            _ ≤ v (a - z) + (v ((Polynomial.taylor a g).coeff (j + 1)) +
                  (j • (γ : WithTop Γ) + (γ : WithTop Γ))) := add_le_add hz le_rfl
            _ = v (a - z) + v ((Polynomial.taylor a g).coeff (j + 1)) +
                  (j • (γ : WithTop Γ) + (γ : WithTop Γ)) := by rw [add_assoc]
        rcases min_le_iff.mp (v.map_add ((Polynomial.taylor a g).coeff j)
            ((a - z) * (Polynomial.taylor a g).coeff (j + 1))) with hm | hm
        · exact lt_of_lt_of_le h1 (add_le_add hm le_rfl)
        · exact lt_of_lt_of_le h2 (add_le_add hm le_rfl)
    · rw [not_le] at hz
      have hk_eq : k = kg := by simp [k, kg, not_le.mpr hz]
      have hval' : val = v (a - z) + vg := by rw [hval_eq, min_eq_right hz.le]
      have haz_top : v (a - z) ≠ ⊤ := ne_top_of_lt hz
      refine ⟨hle_all, ?_, fun i hi ↦ ?_⟩
      · rw [hk_eq]
        cases hkg : kg with
        | zero =>
          rw [hcoeff_zero, v.map_mul, zero_smul, add_zero, hval']
          congr 1
          simpa [hkg] using ih_eq
        | succ m' =>
          have hcm' := ih_le m'
          have hcm1 := ih_eq
          rw [hkg] at hcm1
          rw [hcoeff_succ m', succ_nsmul, hval']
          have ht1 : v ((a - z) * (Polynomial.taylor a g).coeff (m' + 1)) +
              (m' • (γ : WithTop Γ) + (γ : WithTop Γ)) = v (a - z) + vg := by
            rw [v.map_mul, add_assoc, ← succ_nsmul, hcm1]
          have ht2 : v (a - z) + vg < v ((Polynomial.taylor a g).coeff m') +
              (m' • (γ : WithTop Γ) + (γ : WithTop Γ)) := by
            calc v (a - z) + vg
                < (γ : WithTop Γ) + vg := WithTop.add_lt_add_right hvg_top hz
              _ ≤ (γ : WithTop Γ) + (v ((Polynomial.taylor a g).coeff m') +
                    m' • (γ : WithTop Γ)) := add_le_add le_rfl hcm'
              _ = v ((Polynomial.taylor a g).coeff m') +
                    (m' • (γ : WithTop Γ) + (γ : WithTop Γ)) := by ac_rfl
          have hlt_terms : v ((a - z) * (Polynomial.taylor a g).coeff (m' + 1)) <
              v ((Polynomial.taylor a g).coeff m') := by
            by_contra hge
            rw [not_lt] at hge
            have hbad : v ((Polynomial.taylor a g).coeff m') +
                (m' • (γ : WithTop Γ) + (γ : WithTop Γ)) ≤ v (a - z) + vg := by
              rw [← ht1]
              exact add_le_add hge le_rfl
            exact not_lt_of_ge hbad ht2
          rw [v.map_add_eq_of_lt_right hlt_terms, ht1]
      · rw [hk_eq] at hi
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        have hj : kg < j + 1 := by omega
        rw [hcoeff_succ j, succ_nsmul, hval']
        have h1 : v (a - z) + vg < v ((Polynomial.taylor a g).coeff j) +
            (j • (γ : WithTop Γ) + (γ : WithTop Γ)) := by
          calc v (a - z) + vg
              < (γ : WithTop Γ) + vg := WithTop.add_lt_add_right hvg_top hz
            _ ≤ (γ : WithTop Γ) + (v ((Polynomial.taylor a g).coeff j) + j • (γ : WithTop Γ)) :=
                add_le_add le_rfl (ih_le j)
            _ = v ((Polynomial.taylor a g).coeff j) +
                  (j • (γ : WithTop Γ) + (γ : WithTop Γ)) := by ac_rfl
        have h2 : v (a - z) + vg < v ((a - z) * (Polynomial.taylor a g).coeff (j + 1)) +
            (j • (γ : WithTop Γ) + (γ : WithTop Γ)) := by
          have hgt := ih_gt (j + 1) hj
          rw [succ_nsmul] at hgt
          rw [v.map_mul, add_assoc]
          exact WithTop.add_lt_add_left haz_top hgt
        rcases min_le_iff.mp (v.map_add ((Polynomial.taylor a g).coeff j)
            ((a - z) * (Polynomial.taylor a g).coeff (j + 1))) with hm | hm
        · exact lt_of_lt_of_le h1 (add_le_add hm le_rfl)
        · exact lt_of_lt_of_le h2 (add_le_add hm le_rfl)

/-- For a nonzero split polynomial `f : K[X]`, the `(X - a)`-Taylor term of index
`k = rootBallCard v a γ f` attains `monomialRatFunc v a γ f`. -/
theorem taylor_rootBallCard_eq (v : AddValuation K (WithTop Γ)) (a : K) (γ : Γ)
    {f : K[X]} (hf0 : f ≠ 0) (hs : f.Splits) :
    v ((Polynomial.taylor a f).coeff (rootBallCard v a γ f)) +
        (rootBallCard v a γ f) • (γ : WithTop Γ) =
      monomialRatFunc v a γ (algebraMap K[X] (RatFunc K) f) := by
  rw [monomialRatFunc_of_splits v a γ hs]
  have hc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have haux := (taylor_root_ball_aux v a γ f.leadingCoeff hc f.roots).2.1
  rwa [← hs.eq_prod_roots] at haux

/-- Every `(X - a)`-Taylor term of index strictly larger than `rootBallCard v a γ f` has
strictly larger value than `monomialRatFunc v a γ f`. -/
theorem lt_taylor_of_rootBallCard_lt (v : AddValuation K (WithTop Γ)) (a : K) (γ : Γ)
    {f : K[X]} (hf0 : f ≠ 0) (hs : f.Splits) {i : ℕ} (hi : rootBallCard v a γ f < i) :
    monomialRatFunc v a γ (algebraMap K[X] (RatFunc K) f) <
      v ((Polynomial.taylor a f).coeff i) + i • (γ : WithTop Γ) := by
  rw [monomialRatFunc_of_splits v a γ hs]
  have hc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have haux := (taylor_root_ball_aux v a γ f.leadingCoeff hc f.roots).2.2 i hi
  rwa [← hs.eq_prod_roots] at haux

end SplitsAndTaylor

section GaloisAndWitness

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Equivariance of monomial valuations under valuation-preserving field automorphisms of `K`. -/
theorem comap_mapRingEquiv_monomialRatFunc (v : AddValuation K (WithTop Γ)) (b : K) (γ : Γ)
    {σ : K ≃+* K} (hσ : v.comap σ.toRingHom = v) :
    (monomialRatFunc v b γ).comap (TauCeti.RatFunc.mapRingEquiv σ).toRingHom =
      monomialRatFunc v (σ.symm b) γ := by
  have hσ' : ∀ x : K, v ((σ : K →+* K) x) = v x := fun x ↦ DFunLike.congr_fun hσ x
  have hsub : ((monomialRatFunc v b γ).comap (TauCeti.RatFunc.mapRingEquiv σ).toRingHom).comap
      (algebraMap K[X] (RatFunc K)) = linearExtension v (σ.symm b) (γ : WithTop Γ) := by
    ext f
    rw [comap_apply, comap_apply]
    change monomialRatFunc v b γ
      (TauCeti.RatFunc.mapRingEquiv σ (algebraMap K[X] (RatFunc K) f)) = _
    rw [TauCeti.RatFunc.mapRingEquiv_algebraMap, monomialRatFunc_algebraMap,
      linearExtension_eq_inf_coeff, linearExtension_eq_inf_coeff,
      Polynomial.natDegree_map_eq_of_injective σ.injective]
    refine Finset.inf_congr rfl fun i _ ↦ ?_
    have hcomp : (f.map (σ : K →+* K)).comp (Polynomial.X + Polynomial.C b) =
        (f.comp (Polynomial.X + Polynomial.C (σ.symm b))).map (σ : K →+* K) := by
      rw [Polynomial.map_comp]
      simp [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    rw [hcomp, Polynomial.coeff_map, hσ']
  have hsub₂ : (monomialRatFunc v (σ.symm b) γ).comap (algebraMap K[X] (RatFunc K)) =
      linearExtension v (σ.symm b) (γ : WithTop Γ) := by
    ext f; rw [comap_apply, monomialRatFunc_algebraMap]
  let hS : nonZeroDivisors K[X] ≤ (linearExtension v (σ.symm b) (γ : WithTop Γ)).supp.primeCompl :=
    fun _ hd h0 ↦ nonZeroDivisors.ne_zero hd
      (Ideal.mem_bot.mp ((supp_linearExtension_eq_bot v (σ.symm b) γ) ▸ h0))
  exact (eq_extendToLocalization_of_comap_eq _ hS (RatFunc K) hsub).trans
    (eq_extendToLocalization_of_comap_eq _ hS (RatFunc K) hsub₂).symm

/-- Non-vacuous witness over `ℚ`: two distinct centers with valuation-close difference yield the
same monomial valuation on `RatFunc ℚ`, while a smaller difference separates them. -/
theorem monomialRatFunc_rat_witness :
    let v : AddValuation ℚ (WithTop ℤ) :=
      AddValuation.of (fun x : ℚ ↦ if x = 0 then (⊤ : WithTop ℤ) else (0 : WithTop ℤ))
        (by simp) (by simp) (fun x y ↦ by
          by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hxy : x + y = 0 <;>
            simp [hx, hy, hxy])
        (fun x y ↦ by
          by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, mul_eq_zero])
    monomialRatFunc v 0 (0 : ℤ) = monomialRatFunc v 1 (0 : ℤ) ∧
      monomialRatFunc v 0 (1 : ℤ) ≠ monomialRatFunc v 1 (1 : ℤ) := by
  intro v
  have hv0 : v (0 - 1 : ℚ) = (0 : WithTop ℤ) := by
    simp [v]
  constructor
  · rw [monomialRatFunc_eq_iff]
    exact ⟨rfl, hv0.ge⟩
  · rw [ne_eq, monomialRatFunc_eq_iff, hv0]
    rintro ⟨_, h⟩
    exact absurd (WithTop.coe_le_coe.mp h) (by decide)

end GaloisAndWitness

end AddValuation
