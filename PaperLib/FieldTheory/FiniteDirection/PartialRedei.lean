module

public import PaperLib.FieldTheory.FiniteDirection.Redei
public import TauCeti.Algebra.MvPolynomial.Fin.Two
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Partial Direction Sets and Partial Rédei Polynomials

This module defines the partial direction set `FiniteField.partialDirectionSet S g` of a function
`g : F → F` restricted to a subset `S ⊆ F`, proves its basic API under standard Lean axioms, and
establishes the Euclidean quotient and homogeneous top-component factorization for the partial
Rédei polynomial underlying Szőnyi's (1996) partial function extension theorems.

## Main declarations

* `FiniteField.partialDirectionSet`: the slope set
  `D_{S, g} = { (g(x) - g(y)) / (x - y) : x, y ∈ S, x ≠ y }`.
* `FiniteField.partialDirectionSet_def`, `FiniteField.mem_partialDirectionSet_iff`,
  `FiniteField.mem_partialDirectionSet_iff_exists_eq`,
  `FiniteField.notMem_partialDirectionSet_iff_injOn`, `FiniteField.partialDirectionSet_empty`,
  `FiniteField.partialDirectionSet_singleton`, `FiniteField.partialDirectionSet_univ`,
  `FiniteField.partialDirectionSet_mono`, `FiniteField.partialDirectionSet_congr`,
  `FiniteField.partialDirectionSet_subset_directionSet`, `FiniteField.partialDirectionSet_finite`.
* `FiniteField.partialRedeiH`, `FiniteField.partialRedeiH_def`,
  `FiniteField.monic_partialRedeiH`, `FiniteField.natDegree_partialRedeiH`,
  `FiniteField.evalY_partialRedeiH`: the monic bivariate polynomial
  `H(X, Y) = ∏_{x ∈ S} (X + (x Y - g(x))) ∈ F[Y][X]`.
* `FiniteField.coeff_partialRedeiQ_deg_and_top`: Euclidean division of `X^q - X` by `H(X, Y)` in
  `F[Y][X]` yields a monic quotient `Q` of `X`-degree `q - |S|` whose specialization at every
  `m ∉ D_{S, g}` satisfies `X^q - X = H(X, m) Q(X, m)` and whose top homogeneous component equals
  `∏_{u ∈ F \ S} (X + u Y)`.
* `FiniteField.coeff_equivMvPolynomial`, `FiniteField.homogeneousComponent_top_mul`,
  `FiniteField.totalDegree_le_of_coeff_deg_le`, `FiniteField.natDegree_coeff_dvd_le_of_monic_top`,
  `FiniteField.linear_factor_of_dvd_Q`, `FiniteField.topHom_factors_of_dvd_Q`: total-degree
  additivity, linear-factor structure, and top homogeneous factorizations of divisors of `Q`.

## References

* T. Szőnyi, *On the number of directions determined by a set of points in an affine Galois
  plane*, J. Combin. Theory Ser. A **74** (1996), no. 1, 141–146.
-/

@[expose] public section

open scoped Polynomial Polynomial.Bivariate

namespace FiniteField

/-! ### 1. Partial direction set definition and basic API -/

section PartialDirectionSet

variable {F : Type*} [Field F]

/-- The partial direction set determined by the restriction of `g : F → F` to a subset `S ⊆ F`:
`D_{S, g} = { (g(x) - g(y)) / (x - y) : x, y ∈ S, x ≠ y }`. -/
def partialDirectionSet (S : Set F) (g : F → F) : Set F :=
  {d : F | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (g x - g y) / (x - y) = d}

theorem partialDirectionSet_def (S : Set F) (g : F → F) :
    partialDirectionSet S g =
      {d : F | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (g x - g y) / (x - y) = d} :=
  rfl

@[simp, grind =]
theorem mem_partialDirectionSet_iff {S : Set F} {g : F → F} {d : F} :
    d ∈ partialDirectionSet S g ↔
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (g x - g y) / (x - y) = d :=
  Iff.rfl

/-- A slope `d` lies in `D_{S, g}` iff `x ↦ g(x) - d x` is non-injective on `S`. -/
theorem mem_partialDirectionSet_iff_exists_eq {S : Set F} {g : F → F} {d : F} :
    d ∈ partialDirectionSet S g ↔
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ g x - d * x = g y - d * y := by
  rw [mem_partialDirectionSet_iff]
  refine ⟨fun ⟨x, hx, y, hy, hxy, hd⟩ ↦ ⟨x, hx, y, hy, hxy, ?_⟩,
    fun ⟨x, hx, y, hy, hxy, heq⟩ ↦ ⟨x, hx, y, hy, hxy, ?_⟩⟩
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hmul : g x - g y = d * (x - y) := (div_eq_iff hne).mp hd
    linear_combination hmul
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    rw [div_eq_iff hne]
    linear_combination heq

/-- `d ∉ D_{S, g}` iff `x ↦ g(x) - d x` is injective on `S`. -/
theorem notMem_partialDirectionSet_iff_injOn {S : Set F} {g : F → F} {d : F} :
    d ∉ partialDirectionSet S g ↔ Set.InjOn (fun x ↦ g x - d * x) S := by
  rw [mem_partialDirectionSet_iff_exists_eq, Set.InjOn]
  constructor
  · intro h x hx y hy heq
    by_contra hne
    exact h ⟨x, hx, y, hy, hne, heq⟩
  · rintro hinj ⟨x, hx, y, hy, hne, heq⟩
    exact hne (hinj hx hy heq)

@[simp]
theorem partialDirectionSet_empty (g : F → F) :
    partialDirectionSet (∅ : Set F) g = ∅ := by
  ext d
  simp [partialDirectionSet]

@[simp]
theorem partialDirectionSet_singleton (a : F) (g : F → F) :
    partialDirectionSet ({a} : Set F) g = ∅ := by
  ext d
  simp [partialDirectionSet]

@[simp]
theorem partialDirectionSet_univ (g : F → F) :
    partialDirectionSet (Set.univ : Set F) g = directionSet g := by
  ext d
  simp [partialDirectionSet, mem_directionSet]

theorem partialDirectionSet_mono {S T : Set F} (hST : S ⊆ T) (g : F → F) :
    partialDirectionSet S g ⊆ partialDirectionSet T g := by
  intro d ⟨x, hx, y, hy, hxy, hd⟩
  exact ⟨x, hST hx, y, hST hy, hxy, hd⟩

theorem partialDirectionSet_congr {S : Set F} {g₁ g₂ : F → F} (h : Set.EqOn g₁ g₂ S) :
    partialDirectionSet S g₁ = partialDirectionSet S g₂ := by
  ext d
  simp only [mem_partialDirectionSet_iff]
  refine ⟨fun ⟨x, hx, y, hy, hxy, hd⟩ ↦ ⟨x, hx, y, hy, hxy, ?_⟩,
    fun ⟨x, hx, y, hy, hxy, hd⟩ ↦ ⟨x, hx, y, hy, hxy, ?_⟩⟩
  · rw [← h hx, ← h hy]; exact hd
  · rw [h hx, h hy]; exact hd

theorem partialDirectionSet_subset_directionSet {S : Set F} {g g' : F → F}
    (h : Set.EqOn g' g S) :
    partialDirectionSet S g ⊆ directionSet g' := by
  rw [← partialDirectionSet_congr h, ← partialDirectionSet_univ g']
  exact partialDirectionSet_mono (Set.subset_univ S) g'

theorem partialDirectionSet_finite [Finite F] (S : Set F) (g : F → F) :
    (partialDirectionSet S g).Finite :=
  Set.toFinite _

end PartialDirectionSet

/-! ### 2. Partial Rédei polynomial, Euclidean quotient, and absolute irreducibility -/

section PartialRedeiMachinery

open _root_.Polynomial

/-- Monic bivariate polynomial in `(F[Y])[X]` encoding `(x, g x)` over `S : Finset F`. -/
noncomputable def partialRedeiH {F : Type*} [CommRing F] (S : Finset F) (g : F → F) :
    (F[X])[X] :=
  ∏ x ∈ S, (X + C (C x * X - C (g x)))

lemma partialRedeiH_def {F : Type*} [CommRing F] (S : Finset F) (g : F → F) :
    partialRedeiH S g = ∏ x ∈ S, (X + C (C x * X - C (g x))) :=
  rfl

lemma monic_partialRedeiH {F : Type*} [CommRing F] (S : Finset F) (g : F → F) :
    (partialRedeiH S g).Monic :=
  monic_prod_of_monic S _ fun x _ ↦ monic_X_add_C (C x * X - C (g x))

lemma natDegree_partialRedeiH {F : Type*} [Field F] (S : Finset F) (g : F → F) :
    (partialRedeiH S g).natDegree = S.card := by
  rw [partialRedeiH, natDegree_prod_of_monic S _ fun x _ ↦ monic_X_add_C _]
  simp_rw [natDegree_X_add_C]
  simp

lemma evalY_partialRedeiH {F : Type*} [CommRing F] (S : Finset F) (g : F → F) (m : F) :
    (partialRedeiH S g).map (evalRingHom m) = ∏ x ∈ S, (X - C (g x - m * x)) := by
  rw [partialRedeiH, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [Polynomial.map_add, map_X, Polynomial.map_C]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_X, sub_eq_add_neg, map_neg,
    map_add, mul_comm m x]
  abel

private lemma natDegree_coeff_prod_linear_add_le {F : Type*} [CommRing F]
    (S : Finset F) (b c : F → F) (j : ℕ) :
    ((∏ x ∈ S, (X + C (C (b x) * X + C (c x)))).coeff j).natDegree ≤ S.card - j := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty =>
    cases j <;> simp [coeff_one]
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    set P := ∏ y ∈ S, (X + C (C (b y) * X + C (c y)))
    set L : F[X] := C (b x) * X + C (c x)
    have hL_deg : L.natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
        (by simp))
    have hc : ((X + C L) * P).coeff j =
        (if j = 0 then 0 else P.coeff (j - 1)) + L * P.coeff j := by
      rw [add_mul, coeff_add, coeff_C_mul]
      cases j <;> simp
    have hP_deg : P.natDegree ≤ S.card := by
      refine (natDegree_prod_le _ _).trans ?_
      have h1 : ∀ y ∈ S, (X + C (C (b y) * X + C (c y))).natDegree ≤ 1 := fun y _ ↦
        (natDegree_add_le _ _).trans
          (max_le natDegree_X_le (by rw [natDegree_C]; exact Nat.zero_le _))
      exact (Finset.sum_le_sum h1).trans (by simp)
    rw [hc]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · cases j with
      | zero => simp
      | succ k => simp [ih k]
    · by_cases hj_le : S.card < j
      · rw [coeff_eq_zero_of_natDegree_lt (hP_deg.trans_lt hj_le), mul_zero, natDegree_zero]
        exact Nat.zero_le _
      · exact (natDegree_mul_le).trans (by have := ih j; omega)

private lemma prod_X_add_C_mul_Y {F : Type*} [Field F] [Fintype F] :
    (∏ x : F, (X + C (C x * X) : (F[X])[X])) =
      X ^ Fintype.card F - C (X ^ (Fintype.card F - 1)) * X := by
  classical
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  set L : (F[X])[X] := ∏ x : F, (X + C (C x * X))
  set R : (F[X])[X] := X ^ q - C (X ^ (q - 1)) * X
  have hL_mon : L.Monic := monic_prod_of_monic Finset.univ _ fun x _ ↦ monic_X_add_C _
  have hR_mon : R.Monic := (monic_X_pow q).sub_of_left <| by
    rw [degree_X_pow]
    exact (degree_C_mul_X_le _).trans_lt (WithBot.coe_lt_coe.mpr hq)
  have hL_deg : L.natDegree = q := by
    dsimp only [L]
    rw [natDegree_prod_of_monic Finset.univ _ fun x _ ↦ monic_X_add_C _]
    simp_rw [natDegree_X_add_C]
    simp [q]
  have hR_deg : R.natDegree = q := by
    dsimp only [R]
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow q
    · rw [natDegree_X_pow]
      exact (natDegree_C_mul_le _ _).trans_lt (by simpa using hq)
  ext j
  by_cases hjq : q ≤ j
  · rcases eq_or_lt_of_le hjq with rfl | hgt
    · have hL1 : L.coeff L.natDegree = 1 := hL_mon.leadingCoeff
      have hR1 : R.coeff R.natDegree = 1 := hR_mon.leadingCoeff
      rw [hL_deg] at hL1
      rw [hR_deg] at hR1
      rw [hL1, hR1]
    · have hL0 : L.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (hL_deg ▸ hgt)
      have hR0 : R.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (hR_deg ▸ hgt)
      rw [hL0, hR0]
  · push Not at hjq
    have hL_degY : (L.coeff j).natDegree < q := by
      have h1 := natDegree_coeff_prod_linear_add_le (Finset.univ : Finset F) id (fun _ ↦ 0) j
      simp only [Finset.card_univ] at h1
      have hL_eq : L = ∏ x : F, (X + C (C (id x) * X + C ((fun _ : F ↦ (0 : F)) x))) := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        simp
      rw [← hL_eq] at h1
      by_cases hj0 : j = 0
      · subst hj0
        have hLc0 : L.coeff 0 = ∏ x : F, C x * X := by
          have h0 : ∀ P : (F[X])[X], P.coeff 0 = eval 0 P := fun P ↦ coeff_zero_eq_eval_zero P
          rw [h0]
          dsimp only [L]
          rw [eval_prod]
          refine Finset.prod_congr rfl fun x _ ↦ by rw [eval_add, eval_X, eval_C, zero_add]
        rw [hLc0, Finset.prod_eq_zero (Finset.mem_univ (0 : F)) (by simp), natDegree_zero]
        exact zero_lt_one.trans hq
      · exact h1.trans_lt (by omega)
    have hR_degY : (R.coeff j).natDegree < q := by
      dsimp only [R]
      rw [coeff_sub, coeff_X_pow, ite_eq_right hjq.ne, zero_sub, natDegree_neg, coeff_C_mul_X]
      split_ifs
      · rw [natDegree_X_pow]
        omega
      · rw [natDegree_zero]
        omega
    suffices h : L.coeff j = R.coeff j by rw [h]
    rw [← sub_eq_zero]
    by_contra hne
    have hsub_deg : (L.coeff j - R.coeff j).natDegree < q :=
      (natDegree_sub_le _ _).trans_lt (max_lt hL_degY hR_degY)
    have hev_zero : ∀ m : F, (L.coeff j - R.coeff j).eval m = 0 := fun m ↦ by
      rw [eval_sub, sub_eq_zero]
      have hLm : L.map (evalRingHom m) = ∏ x : F, (X + C (x * m)) := by
        dsimp only [L]
        rw [Polynomial.map_prod]
        exact Finset.prod_congr rfl fun x _ ↦ by simp
      have hRm : R.map (evalRingHom m) = X ^ q - C (m ^ (q - 1)) * X := by
        simp [R, map_pow, map_X, Polynomial.map_C]
      have hprod_eq : (∏ x : F, (X + C (x * m))) = X ^ q - C (m ^ (q - 1)) * X := by
        by_cases hm : m = 0
        · subst hm
          simp only [mul_zero, map_zero, add_zero, Finset.prod_const, Finset.card_univ]
          rw [zero_pow (by omega), map_zero, zero_mul, sub_zero]
        · have heqv : (Finset.univ.image fun x : F ↦ -(x * m)) = Finset.univ := by
            refine Finset.eq_univ_of_forall fun y ↦ Finset.mem_image.mpr
              ⟨-y / m, Finset.mem_univ _, by rw [neg_div, neg_mul, neg_neg, div_mul_cancel₀ _ hm]⟩
          have hmul_eq : (∏ x : F, (X + C (x * m))) = ∏ c : F, (X - C c) := by
            conv_rhs => rw [← heqv]
            rw [Finset.prod_image (fun x _ y _ h ↦ mul_right_cancel₀ hm (neg_inj.mp h))]
            refine Finset.prod_congr rfl fun x _ ↦ by rw [sub_eq_add_neg, ← map_neg, neg_neg]
          have hm_pow : m ^ (q - 1) = 1 := by
            have := FiniteField.pow_card_sub_one_eq_one m hm
            simpa [q, Nat.card_eq_fintype_card] using this
          rw [hmul_eq, hm_pow, map_one, one_mul, prod_X_sub_C_eq_X_pow_natCard_sub_X,
            Nat.card_eq_fintype_card]
      have hmap_eq : L.map (evalRingHom m) = R.map (evalRingHom m) := by
        rw [hLm, hRm, hprod_eq]
      have hcoeff_eq := congrArg (fun p : F[X] ↦ p.coeff j) hmap_eq
      simpa using hcoeff_eq
    have hsub : (Finset.univ : Finset F).val ⊆ (L.coeff j - R.coeff j).roots := fun m _ ↦
      (mem_roots hne).mpr (hev_zero m)
    have hle : q ≤ (L.coeff j - R.coeff j).roots.card := by
      change Fintype.card F ≤ _
      rw [← Finset.card_univ]
      exact Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr hsub)
    have hcr := card_roots' (L.coeff j - R.coeff j)
    omega

lemma coeff_partialRedeiQ_deg_and_top {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {S : Finset F} (hS2 : 2 ≤ S.card) (hS_lt : S.card < Fintype.card F)
    (g : F → F) :
    let q := Fintype.card F
    let k := q - S.card
    let H := partialRedeiH S g
    let Q := (X ^ q - X) /ₘ H
    let R := (X ^ q - X) %ₘ H
    let Bhom : (F[X])[X] := ∏ u ∈ (Finset.univ \ S), (X + C (C u * X))
    Q.Monic ∧ Q.natDegree = k ∧
      (∀ m : F, m ∉ partialDirectionSet (S : Set F) g →
        R.map (evalRingHom m) = 0 ∧
          X ^ q - X = (H.map (evalRingHom m)) * (Q.map (evalRingHom m))) ∧
      (∀ j ≤ k, (Q.coeff j).natDegree ≤ k - j ∧
        (Q.coeff j).coeff (k - j) = (Bhom.coeff j).coeff (k - j)) := by
  intro q k H Q R Bhom
  have hq2 : 2 < q := lt_of_le_of_lt hS2 hS_lt
  have hH_mon : H.Monic := monic_partialRedeiH S g
  have hH_deg : H.natDegree = S.card := natDegree_partialRedeiH S g
  have hXq_deg : (X ^ q - X : (F[X])[X]).natDegree = q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow q
    · rw [natDegree_X, natDegree_X_pow]
      omega
  have hQ_mon : Q.Monic := by
    have hXq_ne : (X ^ q - X : (F[X])[X]) ≠ 0 :=
      X_pow_sub_X_ne_zero (by exact hq2.trans_le' (by omega))
    have hle : H.degree ≤ (X ^ q - X : (F[X])[X]).degree := by
      rw [degree_eq_natDegree hH_mon.ne_zero, degree_eq_natDegree hXq_ne, hH_deg, hXq_deg]
      exact WithBot.coe_le_coe.mpr hS_lt.le
    rw [Monic, leadingCoeff_divByMonic_of_monic hH_mon hle]
    exact ((monic_X_pow q).sub_of_left
      (by rw [degree_X, degree_X_pow]
          exact WithBot.coe_lt_coe.mpr (by exact hq2.trans_le' (by omega)))).leadingCoeff
  have hQ_deg : Q.natDegree = k := by
    dsimp only [Q]
    rw [natDegree_divByMonic _ hH_mon, hXq_deg, hH_deg]
  have hspec : ∀ m : F, m ∉ partialDirectionSet (S : Set F) g →
      R.map (evalRingHom m) = 0 ∧
        X ^ q - X = (H.map (evalRingHom m)) * (Q.map (evalRingHom m)) := by
    intro m hm
    have hinj : Set.InjOn (fun x : F ↦ g x - m * x) (S : Set F) :=
      notMem_partialDirectionSet_iff_injOn.mp hm
    have hdvd_Hm : H.map (evalRingHom m) ∣ (X ^ q - X : F[X]) := by
      rw [evalY_partialRedeiH]
      have hXq_F : (X ^ q - X : F[X]) = ∏ c : F, (X - C c) := by
        rw [prod_X_sub_C_eq_X_pow_natCard_sub_X, Nat.card_eq_fintype_card]
      rw [hXq_F]
      refine Finset.prod_dvd_of_coprime
        (fun x₁ hx₁ x₂ hx₂ hne ↦ isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun heq ↦ hne (hinj hx₁ hx₂ heq)))))
        fun x _ ↦ ?_
      rw [dvd_iff_isRoot, IsRoot, eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ (g x - m * x)) (by simp)]
    have hdiv_eq := congrArg (Polynomial.map (evalRingHom m)) (modByMonic_add_div (X ^ q - X) H)
    have hHm_mon : (H.map (evalRingHom m)).Monic := hH_mon.map _
    have hRm_zero : R.map (evalRingHom m) = 0 := by
      dsimp only [R]
      rw [map_modByMonic (evalRingHom m) hH_mon, Polynomial.map_sub, Polynomial.map_pow, map_X,
        modByMonic_eq_zero_iff_dvd hHm_mon]
      exact hdvd_Hm
    have hmul_eq : (X ^ q - X : F[X]) = H.map (evalRingHom m) * Q.map (evalRingHom m) := by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
        map_X] at hdiv_eq
      change R.map (evalRingHom m) + H.map (evalRingHom m) * Q.map (evalRingHom m) =
        X ^ q - X at hdiv_eq
      rw [hRm_zero, zero_add] at hdiv_eq
      exact hdiv_eq.symm
    exact ⟨hRm_zero, hmul_eq⟩
  set Hhom : (F[X])[X] := ∏ x ∈ S, (X + C (C x * X))
  have hHhom_mon : Hhom.Monic := monic_prod_of_monic S _ fun x _ ↦ monic_X_add_C _
  have hHhom_deg : Hhom.natDegree = S.card := by
    dsimp only [Hhom]
    rw [natDegree_prod_of_monic S _ fun x _ ↦ monic_X_add_C _]
    simp_rw [natDegree_X_add_C]
    simp
  have hBhom_mon : Bhom.Monic := monic_prod_of_monic _ _ fun u _ ↦ monic_X_add_C _
  have hBhom_card : (Finset.univ \ S).card = k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hBhom_deg : Bhom.natDegree = k := by
    dsimp only [Bhom]
    rw [natDegree_prod_of_monic _ _ fun u _ ↦ monic_X_add_C _]
    simp_rw [natDegree_X_add_C]
    simpa using hBhom_card
  have hHB_prod : Hhom * Bhom = X ^ q - C (X ^ (q - 1)) * X := by
    have hunion : S ∪ (Finset.univ \ S) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
    dsimp only [Hhom, Bhom]
    rw [← Finset.prod_union hdisj, hunion]
    exact prod_X_add_C_mul_Y
  have hH_coeff_top : ∀ (T : Finset F) (i : ℕ),
      ((∏ x ∈ T, (X + C (C x * X - C (g x)))).coeff i).natDegree ≤ T.card - i ∧
        ((∏ x ∈ T, (X + C (C x * X))).coeff i).natDegree ≤ T.card - i ∧
        ((∏ x ∈ T, (X + C (C x * X - C (g x)))).coeff i).coeff (T.card - i) =
          ((∏ x ∈ T, (X + C (C x * X))).coeff i).coeff (T.card - i) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro i
      cases i <;> simp [coeff_one]
    | insert x T hx ih =>
      intro i
      rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
      set P₁ := ∏ y ∈ T, (X + C (C y * X - C (g y)))
      set P₂ := ∏ y ∈ T, (X + C (C y * X))
      have hc1 : ((X + C (C x * X - C (g x))) * P₁).coeff i =
          (if i = 0 then 0 else P₁.coeff (i - 1)) + (C x * X - C (g x)) * P₁.coeff i := by
        rw [add_mul, coeff_add, coeff_C_mul]
        cases i <;> simp
      have hc2 : ((X + C (C x * X)) * P₂).coeff i =
          (if i = 0 then 0 else P₂.coeff (i - 1)) + (C x * X) * P₂.coeff i := by
        rw [add_mul, coeff_add, coeff_C_mul]
        cases i <;> simp
      have hP1_deg : P₁.natDegree ≤ T.card := by
        refine (natDegree_prod_le _ _).trans ?_
        have h1 : ∀ y ∈ T, (X + C (C y * X - C (g y))).natDegree ≤ 1 := fun y _ ↦ by
          rw [natDegree_X_add_C]
        exact (Finset.sum_le_sum h1).trans (by simp)
      have hP2_deg : P₂.natDegree ≤ T.card := by
        refine (natDegree_prod_le _ _).trans ?_
        have h1 : ∀ y ∈ T, (X + C (C y * X)).natDegree ≤ 1 := fun y _ ↦ by
          rw [natDegree_X_add_C]
        exact (Finset.sum_le_sum h1).trans (by simp)
      have hdeg1 : (((X + C (C x * X - C (g x))) * P₁).coeff i).natDegree ≤ T.card + 1 - i := by
        rw [hc1]
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · cases i with
          | zero => simp
          | succ j => simp [(ih j).1]
        · by_cases hi_le : T.card < i
          · rw [coeff_eq_zero_of_natDegree_lt (hP1_deg.trans_lt hi_le), mul_zero, natDegree_zero]
            exact Nat.zero_le _
          · exact (natDegree_mul_le).trans (by
              have hL1 : (C x * X - C (g x)).natDegree ≤ 1 :=
                (natDegree_sub_le _ _).trans
                  (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
              have := (ih i).1
              omega)
      have hdeg2 : (((X + C (C x * X)) * P₂).coeff i).natDegree ≤ T.card + 1 - i := by
        rw [hc2]
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · cases i with
          | zero => simp
          | succ j => simp [(ih j).2.1]
        · by_cases hi_le : T.card < i
          · rw [coeff_eq_zero_of_natDegree_lt (hP2_deg.trans_lt hi_le), mul_zero, natDegree_zero]
            exact Nat.zero_le _
          · exact (natDegree_mul_le).trans (by
              have hL2 : (C x * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
              have := (ih i).2.1
              omega)
      refine ⟨hdeg1, hdeg2, ?_⟩
      by_cases hi_gt : T.card + 1 < i
      · have hP1_i : P₁.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hP1_deg.trans_lt (by omega))
        have hP2_i : P₂.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hP2_deg.trans_lt (by omega))
        have hi0 : i ≠ 0 := by omega
        have hP1_p : P₁.coeff (i - 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt (hP1_deg.trans_lt (by omega))
        have hP2_p : P₂.coeff (i - 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt (hP2_deg.trans_lt (by omega))
        rw [hc1, hc2, ite_eq_right hi0, hP1_i, hP2_i, hP1_p, hP2_p]
        simp
      · push Not at hi_gt
        rw [hc1, hc2, coeff_add, coeff_add]
        have hleft : (if i = 0 then (0 : F[X]) else P₁.coeff (i - 1)).coeff (T.card + 1 - i) =
            (if i = 0 then (0 : F[X]) else P₂.coeff (i - 1)).coeff (T.card + 1 - i) := by
          cases i with
          | zero => simp
          | succ j =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have heq_idx : T.card + 1 - (j + 1) = T.card - j := by omega
            rw [heq_idx]
            exact (ih j).2.2
        have hright : ((C x * X - C (g x)) * P₁.coeff i).coeff (T.card + 1 - i) =
            ((C x * X) * P₂.coeff i).coeff (T.card + 1 - i) := by
          by_cases hi_eq : i = T.card + 1
          · subst hi_eq
            have hP1_i : P₁.coeff (T.card + 1) = 0 :=
              coeff_eq_zero_of_natDegree_lt (hP1_deg.trans_lt (by omega))
            have hP2_i : P₂.coeff (T.card + 1) = 0 :=
              coeff_eq_zero_of_natDegree_lt (hP2_deg.trans_lt (by omega))
            simp [hP1_i, hP2_i]
          · have heq_sub : T.card + 1 - i = (T.card - i) + 1 := by omega
            rw [heq_sub, sub_mul, coeff_sub]
            have hC_deg : (C (g x) * P₁.coeff i).natDegree ≤ T.card - i :=
              (natDegree_C_mul_le _ _).trans (ih i).1
            rw [coeff_eq_zero_of_natDegree_lt (hC_deg.trans_lt (by omega)), sub_zero]
            have hmul1 : (C x * X * P₁.coeff i).coeff ((T.card - i) + 1) =
                x * (P₁.coeff i).coeff (T.card - i) := by
              rw [mul_assoc, coeff_C_mul, mul_comm X (P₁.coeff i), coeff_mul_X]
            have hmul2 : (C x * X * P₂.coeff i).coeff ((T.card - i) + 1) =
                x * (P₂.coeff i).coeff (T.card - i) := by
              rw [mul_assoc, coeff_C_mul, mul_comm X (P₂.coeff i), coeff_mul_X]
            rw [hmul1, hmul2, (ih i).2.2]
        rw [hleft, hright]
  have hBhom_coeff : ∀ j : ℕ, (Bhom.coeff j).natDegree ≤ k - j := fun j ↦ by
    have h1 := natDegree_coeff_prod_linear_add_le (Finset.univ \ S) id (fun _ ↦ 0) j
    have hB_eq : Bhom =
        ∏ x ∈ Finset.univ \ S, (X + C (C (id x) * X + C ((fun _ : F ↦ (0 : F)) x))) := by
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      simp
    rw [← hB_eq, hBhom_card] at h1
    exact h1
  have hQ_ind : ∀ m : ℕ, m ≤ k → (Q.coeff (k - m)).natDegree ≤ m ∧
      (Q.coeff (k - m)).coeff m = (Bhom.coeff (k - m)).coeff m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm_le
      cases m with
      | zero =>
        simp only [Nat.sub_zero]
        have hQk : Q.coeff k = 1 := by rw [← hQ_deg]; exact hQ_mon.leadingCoeff
        have hBk : Bhom.coeff k = 1 := by rw [← hBhom_deg]; exact hBhom_mon.leadingCoeff
        rw [hQk, hBk]
        simp
      | succ m' =>
        set m := m' + 1
        set j := k - m
        set r := S.card + j
        have hr_ge : S.card ≤ r := Nat.le_add_right _ _
        have hR_deg : R.natDegree < S.card := by
          dsimp only [R]
          refine (natDegree_modByMonic_lt _ hH_mon fun h1 ↦ ?_).trans_eq hH_deg
          have := congrArg natDegree h1
          rw [hH_deg, natDegree_one] at this
          omega
        have hRr : R.coeff r = 0 := coeff_eq_zero_of_natDegree_lt (hR_deg.trans_le hr_ge)
        have hHQ_r : (H * Q).coeff r = ((X ^ q - X : (F[X])[X]).coeff r) := by
          have := congrArg (fun P : (F[X])[X] ↦ P.coeff r) (modByMonic_add_div (X ^ q - X) H)
          rw [coeff_add, hRr, zero_add] at this
          exact this
        have hHB_r : (Hhom * Bhom).coeff r =
            ((X ^ q - C (X ^ (q - 1) : F[X]) * X : (F[X])[X]).coeff r) := by
          rw [hHB_prod]
        have hr_ge2 : 2 ≤ r := hS2.trans hr_ge
        have hr1 : (1 : ℕ) ≠ r := by omega
        have hr1' : r ≠ 1 := by omega
        have htop_r_eq : ((X ^ q - X : (F[X])[X]).coeff r) =
            ((X ^ q - C (X ^ (q - 1) : F[X]) * X : (F[X])[X]).coeff r) := by
          rw [coeff_sub, coeff_sub, coeff_X, coeff_C_mul_X, ite_eq_right hr1, ite_eq_right hr1']
        have hprod_eq : (H * Q).coeff r = (Hhom * Bhom).coeff r :=
          hHQ_r.trans (htop_r_eq.trans hHB_r.symm)
        rw [coeff_mul, coeff_mul] at hprod_eq
        have hmem_diag : (S.card, j) ∈ Finset.antidiagonal r := Finset.mem_antidiagonal.mpr rfl
        have hsplit1 : ∑ p ∈ Finset.antidiagonal r, H.coeff p.1 * Q.coeff p.2 =
            H.coeff S.card * Q.coeff j +
              ∑ p ∈ (Finset.antidiagonal r).erase (S.card, j), H.coeff p.1 * Q.coeff p.2 :=
          (Finset.add_sum_erase (Finset.antidiagonal r) (fun p : ℕ × ℕ ↦ H.coeff p.1 * Q.coeff p.2)
            hmem_diag).symm
        have hsplit2 : ∑ p ∈ Finset.antidiagonal r, Hhom.coeff p.1 * Bhom.coeff p.2 =
            Hhom.coeff S.card * Bhom.coeff j +
              ∑ p ∈ (Finset.antidiagonal r).erase (S.card, j),
                Hhom.coeff p.1 * Bhom.coeff p.2 :=
          (Finset.add_sum_erase (Finset.antidiagonal r)
            (fun p : ℕ × ℕ ↦ Hhom.coeff p.1 * Bhom.coeff p.2) hmem_diag).symm
        have hHS_one : H.coeff S.card = 1 := by rw [← hH_deg]; exact hH_mon.leadingCoeff
        have hHhomS_one : Hhom.coeff S.card = 1 := by rw [← hHhom_deg]; exact hHhom_mon.leadingCoeff
        rw [hsplit1, hsplit2, hHS_one, hHhomS_one, one_mul, one_mul] at hprod_eq
        have hQ_eq : Q.coeff j = Bhom.coeff j +
            ∑ p ∈ (Finset.antidiagonal r).erase (S.card, j),
              (Hhom.coeff p.1 * Bhom.coeff p.2 - H.coeff p.1 * Q.coeff p.2) := by
          rw [Finset.sum_sub_distrib]
          linear_combination hprod_eq
        have hmul_coeff_add : ∀ {A B : F[X]} {d₁ d₂ : ℕ},
            A.natDegree ≤ d₁ → B.natDegree ≤ d₂ →
            (A * B).coeff (d₁ + d₂) = A.coeff d₁ * B.coeff d₂ := by
          intro A B d₁ d₂ hA hB
          rw [coeff_mul]
          refine Finset.sum_eq_single (d₁, d₂) (fun x hx hne ↦ ?_)
            (fun h ↦ absurd (Finset.mem_antidiagonal.mpr rfl : (d₁, d₂) ∈ Finset.antidiagonal _) h)
          have hx_add : x.1 + x.2 = d₁ + d₂ := Finset.mem_antidiagonal.mp hx
          rcases lt_trichotomy x.1 d₁ with h1 | h1 | h1
          · have h2 : d₂ < x.2 := by omega
            rw [coeff_eq_zero_of_natDegree_lt (hB.trans_lt h2), mul_zero]
          · exact absurd (Prod.ext h1 (by omega)) hne
          · rw [coeff_eq_zero_of_natDegree_lt (hA.trans_lt h1), zero_mul]
        have hterm_diff : ∀ p ∈ (Finset.antidiagonal r).erase (S.card, j),
            (Hhom.coeff p.1 * Bhom.coeff p.2 - H.coeff p.1 * Q.coeff p.2).natDegree < m := by
          intro p hp
          have hp_ne : p ≠ (S.card, j) := (Finset.mem_erase.mp hp).1
          have hp_add : p.1 + p.2 = S.card + j :=
            Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
          by_cases hp1 : S.card < p.1
          · have hp1_Hhom : Hhom.natDegree < p.1 := hHhom_deg.symm ▸ hp1
            have hp1_H : H.natDegree < p.1 := hH_deg.symm ▸ hp1
            rw [coeff_eq_zero_of_natDegree_lt hp1_Hhom,
              coeff_eq_zero_of_natDegree_lt hp1_H, zero_mul, zero_mul, sub_self,
              natDegree_zero]
            omega
          · by_cases hp2 : k < p.2
            · have hp2_Bhom : Bhom.natDegree < p.2 := hBhom_deg.symm ▸ hp2
              have hp2_Q : Q.natDegree < p.2 := hQ_deg.symm ▸ hp2
              rw [coeff_eq_zero_of_natDegree_lt hp2_Bhom,
                coeff_eq_zero_of_natDegree_lt hp2_Q, mul_zero, mul_zero, sub_self,
                natDegree_zero]
              omega
            · push Not at hp1 hp2
              have hp1_lt : p.1 < S.card :=
                lt_of_le_of_ne hp1 fun h ↦ hp_ne (Prod.ext h (by omega))
              have hp2_gt : j < p.2 := by omega
              have hm'_lt : k - p.2 < m := by omega
              have hIH := ih (k - p.2) hm'_lt (by omega)
              have hp2_eq : k - (k - p.2) = p.2 := by omega
              rw [hp2_eq] at hIH
              have hH_top := hH_coeff_top S p.1
              change (H.coeff p.1).natDegree ≤ S.card - p.1 ∧
                (Hhom.coeff p.1).natDegree ≤ S.card - p.1 ∧
                (H.coeff p.1).coeff (S.card - p.1) =
                  (Hhom.coeff p.1).coeff (S.card - p.1) at hH_top
              have hHB_deg : (Hhom.coeff p.1 * Bhom.coeff p.2).natDegree ≤ m := by
                refine (natDegree_mul_le).trans ?_
                have := hH_top.2.1
                have := hBhom_coeff p.2
                omega
              have hHQ_deg : (H.coeff p.1 * Q.coeff p.2).natDegree ≤ m := by
                refine (natDegree_mul_le).trans ?_
                have := hH_top.1
                have := hIH.1
                omega
              have hdeg_le : (Hhom.coeff p.1 * Bhom.coeff p.2 -
                  H.coeff p.1 * Q.coeff p.2).natDegree ≤ m :=
                (natDegree_sub_le _ _).trans (max_le hHB_deg hHQ_deg)
              have hm_eq : m = (S.card - p.1) + (k - p.2) := by omega
              have hcoeff_eq : (Hhom.coeff p.1 * Bhom.coeff p.2 -
                  H.coeff p.1 * Q.coeff p.2).coeff m = 0 := by
                rw [coeff_sub, hm_eq,
                  hmul_coeff_add hH_top.2.1 (hBhom_coeff p.2),
                  hmul_coeff_add hH_top.1 hIH.1,
                  hH_top.2.2, hIH.2, sub_self]
              by_cases hz : Hhom.coeff p.1 * Bhom.coeff p.2 - H.coeff p.1 * Q.coeff p.2 = 0
              · rw [hz, natDegree_zero]; omega
              · refine lt_of_le_of_ne hdeg_le fun hnat ↦ ?_
                have hlc := leadingCoeff_ne_zero.mpr hz
                rw [leadingCoeff, hnat, hcoeff_eq] at hlc
                exact hlc rfl
        have hdiff_deg : (∑ p ∈ (Finset.antidiagonal r).erase (S.card, j),
            (Hhom.coeff p.1 * Bhom.coeff p.2 - H.coeff p.1 * Q.coeff p.2)).natDegree < m := by
          refine (natDegree_sum_le _ _).trans_lt ?_
          change ((Finset.antidiagonal r).erase (S.card, j)).sup
            (natDegree ∘ fun p ↦ Hhom.coeff p.1 * Bhom.coeff p.2 - H.coeff p.1 * Q.coeff p.2) < m
          rw [Finset.sup_lt_iff (by change 0 < m; omega)]
          exact hterm_diff
        have hdeg_Q : (Q.coeff j).natDegree ≤ m := by
          rw [hQ_eq]
          refine (natDegree_add_le _ _).trans (max_le ?_ hdiff_deg.le)
          have hBj := hBhom_coeff j
          have hkj : k - j = m := by dsimp only [j]; omega
          rwa [hkj] at hBj
        have hcoeff_Q : (Q.coeff j).coeff m = (Bhom.coeff j).coeff m := by
          rw [hQ_eq, coeff_add, coeff_eq_zero_of_natDegree_lt hdiff_deg, add_zero]
        exact ⟨hdeg_Q, hcoeff_Q⟩
  refine ⟨hQ_mon, hQ_deg, hspec, fun j hj ↦ ?_⟩
  have hres := hQ_ind (k - j) (by omega)
  have heq : k - (k - j) = j := by omega
  rwa [heq] at hres

lemma coeff_equivMvPolynomial {R : Type*} [CommRing R] (P : (R[X])[X])
    (s : Fin 2 →₀ ℕ) :
    ((Bivariate.equivMvPolynomial R) P).coeff s = (P.coeff (s 1)).coeff (s 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add]
    erw [AddMonoidAlgebra.coeff_add]
    rw [Finsupp.add_apply]
    exact congrArg₂ (· + ·) hp hq
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [← C_mul_X_pow_eq_monomial, C_add, add_mul, map_add, Polynomial.coeff_add,
        Polynomial.coeff_add]
      erw [AddMonoidAlgebra.coeff_add]
      rw [Finsupp.add_apply]
      simp_rw [← C_mul_X_pow_eq_monomial] at ha hb
      exact congrArg₂ (· + ·) ha hb
    | monomial m r =>
      simp_rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X,
        Bivariate.equivMvPolynomial_X]
      rw [mul_assoc, MvPolynomial.coeff_C_mul]
      have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hs_eq, MvPolynomial.coeff_X_zero_pow_mul_X_one_pow]
      rw [← map_pow, ← map_mul, coeff_C_mul_X_pow]
      by_cases hsn : s 1 = n
      · rw [ite_eq_left hsn, coeff_C_mul_X_pow]
        by_cases hsm : s 0 = m
        · rw [ite_eq_left ⟨hsm.symm, hsn.symm⟩, ite_eq_left hsm, mul_one]
        · rw [ite_eq_right (fun h ↦ hsm h.1.symm), ite_eq_right hsm, mul_zero]
      · rw [ite_eq_right hsn, ite_eq_right (fun h ↦ hsn h.2.symm), mul_zero, coeff_zero]

lemma homogeneousComponent_top_mul {F : Type*} [Field F] {A B : MvPolynomial (Fin 2) F}
    {m n : ℕ} (hA : A.totalDegree ≤ m) (hB : B.totalDegree ≤ n) :
    MvPolynomial.homogeneousComponent (m + n) (A * B) =
      MvPolynomial.homogeneousComponent m A * MvPolynomial.homogeneousComponent n B := by
  classical
  ext s
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hs
  · refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hxy_add : xy.1 + xy.2 = s := Finset.mem_antidiagonal.mp hxy
    have hdeg_xy : xy.1.degree + xy.2.degree = m + n := by
      rw [← map_add, hxy_add, hs]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases h1 : xy.1.degree = m
    · have h2 : xy.2.degree = n := by omega
      rw [ite_eq_left h1, ite_eq_left h2]
    · by_cases h1_gt : m < xy.1.degree
      · have hA_eq : A.coeff xy.1 = 0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt <| by
          change A.totalDegree < xy.1.degree
          exact hA.trans_lt h1_gt
        rw [ite_eq_right h1, hA_eq, zero_mul, zero_mul]
      · have h2_gt : n < xy.2.degree := by omega
        have hB_eq : B.coeff xy.2 = 0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt <| by
          change B.totalDegree < xy.2.degree
          exact hB.trans_lt h2_gt
        rw [hB_eq, mul_zero, ite_eq_right (by omega : xy.2.degree ≠ n), mul_zero]
  · symm
    refine Finset.sum_eq_zero fun xy hxy ↦ ?_
    have hxy_add : xy.1 + xy.2 = s := Finset.mem_antidiagonal.mp hxy
    have hdeg_xy : xy.1.degree + xy.2.degree = s.degree := by
      rw [← map_add, hxy_add]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exact absurd (by omega : s.degree = m + n) hs
    · simp
    · simp
    · simp

lemma totalDegree_le_of_coeff_deg_le {F : Type*} [Field F] {P : (F[X])[X]} {d : ℕ}
    (hP_deg : ∀ j ≤ P.natDegree, (P.coeff j).natDegree ≤ d - j) (hPd : P.natDegree ≤ d) :
    (Bivariate.equivMvPolynomial F P).totalDegree ≤ d := by
  refine Finset.sup_le fun s hs ↦ ?_
  have hc : (P.coeff (s 1)).coeff (s 0) ≠ 0 := by
    rw [← coeff_equivMvPolynomial]; exact MvPolynomial.mem_support_iff.mp hs
  have hs1 : s 1 ≤ P.natDegree :=
    le_natDegree_of_ne_zero (fun h0 ↦ hc (by rw [h0, coeff_zero]))
  have := hP_deg (s 1) hs1
  have := le_natDegree_of_ne_zero hc
  have hsum : (s.sum fun _ e ↦ e) = s 0 + s 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  rw [hsum]
  omega

/-- Total degree bound on any divisor `P` of `Q` when every `Q.coeff j` has `Y`-degree
at most `Q.natDegree - j`. -/
lemma natDegree_coeff_dvd_le_of_monic_top {F : Type*} [Field F]
    {P Q : (F[X])[X]} (hP : P.Monic) (hQ : Q.Monic) (hdvd : P ∣ Q)
    (hQ_deg : ∀ j ≤ Q.natDegree, (Q.coeff j).natDegree ≤ Q.natDegree - j) :
    ∀ j ≤ P.natDegree, (P.coeff j).natDegree ≤ P.natDegree - j := by
  classical
  obtain ⟨G, hQ_eq⟩ := hdvd
  have hG_mon : G.Monic := hP.of_mul_monic_left (hQ_eq ▸ hQ)
  have hdeg_sum : P.natDegree + G.natDegree = Q.natDegree := by
    rw [hQ_eq, hP.natDegree_mul hG_mon]
  let e := Bivariate.equivMvPolynomial F
  have hP_ne : e P ≠ 0 := (map_ne_zero_iff e e.injective).mpr hP.ne_zero
  have hG_ne : e G ≠ 0 := (map_ne_zero_iff e e.injective).mpr hG_mon.ne_zero
  have hQ_tot : (e Q).totalDegree ≤ Q.natDegree :=
    totalDegree_le_of_coeff_deg_le hQ_deg le_rfl
  have hP_ge : P.natDegree ≤ (e P).totalDegree := by
    let s : Fin 2 →₀ ℕ := Finsupp.single 1 P.natDegree
    have hs_coeff : (e P).coeff s = 1 := by
      rw [coeff_equivMvPolynomial]
      simp [s, hP.leadingCoeff]
    have hmem : s ∈ (e P).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hs_coeff]; exact one_ne_zero)
    have hle := MvPolynomial.le_totalDegree hmem
    simpa [s] using hle
  have hG_ge : G.natDegree ≤ (e G).totalDegree := by
    let s : Fin 2 →₀ ℕ := Finsupp.single 1 G.natDegree
    have hs_coeff : (e G).coeff s = 1 := by
      rw [coeff_equivMvPolynomial]
      simp [s, hG_mon.leadingCoeff]
    have hmem : s ∈ (e G).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hs_coeff]; exact one_ne_zero)
    have hle := MvPolynomial.le_totalDegree hmem
    simpa [s] using hle
  have hPQ_tot : (e Q).totalDegree = (e P).totalDegree + (e G).totalDegree := by
    rw [hQ_eq, map_mul]
    exact MvPolynomial.totalDegree_mul_of_isDomain hP_ne hG_ne
  have hP_tot : (e P).totalDegree = P.natDegree := by omega
  intro j hj
  by_cases hj0 : P.coeff j = 0
  · simp [hj0]
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
    by_contra hd0
    let s : Fin 2 →₀ ℕ := Finsupp.single 0 d + Finsupp.single 1 j
    have hs_coeff : (e P).coeff s = (P.coeff j).coeff d := by
      rw [coeff_equivMvPolynomial]
      simp [s]
    have hmem : s ∈ (e P).support := MvPolynomial.mem_support_iff.mpr (by rwa [hs_coeff])
    have hle := MvPolynomial.le_totalDegree hmem
    have hsum : s.sum (fun _ n ↦ n) = d + j := by
      simp [s, Finsupp.sum_add_index']
    rw [hsum, hP_tot] at hle
    omega

private lemma isHomogeneous_prod_X_add_C_mul_Y {F : Type*} [Field F] (T : Finset F) :
    MvPolynomial.IsHomogeneous
      ((Bivariate.equivMvPolynomial F) (∏ u ∈ T, (X + C (C u * X)))) T.card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simpa using MvPolynomial.isHomogeneous_one F (σ := Fin 2)
  | insert u T hu ih =>
    rw [Finset.prod_insert hu, Finset.card_insert_of_notMem hu, map_mul,
      show T.card + 1 = 1 + T.card by omega]
    refine MvPolynomial.IsHomogeneous.mul ?_ ih
    have hlin : (Bivariate.equivMvPolynomial F) (X + C (C u * X)) =
        MvPolynomial.X (1 : Fin 2) + MvPolynomial.C u * MvPolynomial.X (0 : Fin 2) := by
      rw [map_add, Bivariate.equivMvPolynomial_X, C_mul, map_mul,
        Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X]
    rw [hlin]
    refine MvPolynomial.IsHomogeneous.add (MvPolynomial.isHomogeneous_X F (1 : Fin 2)) ?_
    exact (MvPolynomial.isHomogeneous_X F (0 : Fin 2)).C_mul u

private lemma topHom_dvd_of_dvd_Q {F : Type*} [Field F] {P G Q : (F[X])[X]}
    (T : Finset F) (hT : T.card = Q.natDegree)
    (hP : P.Monic) (hG : G.Monic) (hQ : Q.Monic) (hPQ : P * G = Q)
    (hQ_deg : ∀ j ≤ Q.natDegree, (Q.coeff j).natDegree ≤ Q.natDegree - j)
    (hQB : ∀ j ≤ Q.natDegree,
      (Q.coeff j).coeff (Q.natDegree - j) =
        ((∏ u ∈ T, (X + C (C u * X))).coeff j).coeff (Q.natDegree - j)) :
    let e := Bivariate.equivMvPolynomial F
    (MvPolynomial.homogeneousComponent P.natDegree (e P)) *
      (MvPolynomial.homogeneousComponent G.natDegree (e G)) =
        e (∏ u ∈ T, (X + C (C u * X))) := by
  intro e
  set Bhom : (F[X])[X] := ∏ u ∈ T, (X + C (C u * X))
  have hP_deg := natDegree_coeff_dvd_le_of_monic_top hP hQ ⟨G, hPQ.symm⟩ hQ_deg
  have hG_deg := natDegree_coeff_dvd_le_of_monic_top hG hQ ⟨P, by rw [mul_comm, hPQ]⟩ hQ_deg
  have hdeg_sum : P.natDegree + G.natDegree = Q.natDegree := by
    rw [← hPQ, hP.natDegree_mul hG]
  have hP_tot : (e P).totalDegree ≤ P.natDegree :=
    totalDegree_le_of_coeff_deg_le hP_deg le_rfl
  have hG_tot : (e G).totalDegree ≤ G.natDegree :=
    totalDegree_le_of_coeff_deg_le hG_deg le_rfl
  have htop_mul : (MvPolynomial.homogeneousComponent P.natDegree (e P)) *
      (MvPolynomial.homogeneousComponent G.natDegree (e G)) =
      MvPolynomial.homogeneousComponent Q.natDegree (e Q) := by
    rw [← hdeg_sum, ← homogeneousComponent_top_mul hP_tot hG_tot]
    congr 1
    rw [← hPQ, map_mul]
  rw [htop_mul]
  have hhom_B : MvPolynomial.IsHomogeneous (e Bhom) Q.natDegree := by
    rw [← hT]
    exact isHomogeneous_prod_X_add_C_mul_Y T
  ext s
  rw [MvPolynomial.coeff_homogeneousComponent]
  have hdeg_s : s.degree = s 0 + s 1 := by
    change (∑ i ∈ s.support, s i) = s 0 + s 1
    rw [Finset.sum_subset (Finset.subset_univ s.support) fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi], Fin.sum_univ_two]
  split_ifs with hs
  · have hs_sum : s 0 + s 1 = Q.natDegree := hdeg_s ▸ hs
    have hs1 : s 1 ≤ Q.natDegree := by omega
    have hs0 : s 0 = Q.natDegree - s 1 := by omega
    rw [coeff_equivMvPolynomial, coeff_equivMvPolynomial, hs0, hQB (s 1) hs1]
  · exact (hhom_B.coeff_eq_zero hs).symm

/-- Over any field `K` extending `F`, any monic polynomial `P ∈ K[Y][X]` of `X`-degree `1`
dividing `Q` has the form `X + C (C u * Y - C v)` with `u ∈ F \ S`. -/
lemma linear_factor_of_dvd_Q {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype F] [DecidableEq F] {S : Finset F} (hS2 : 2 ≤ S.card)
    (hS_lt : S.card < Fintype.card F) (g : F → F) (P : (K[X])[X])
    (hP_mon : P.Monic) (hP_deg : P.natDegree = 1)
    (hP_dvd : P ∣ ((X ^ Fintype.card F - X) /ₘ (partialRedeiH S g)).map
      (mapRingHom (algebraMap F K))) :
    ∃ u ∈ Finset.univ \ S, ∃ v : K, P = X + C (C (algebraMap F K u) * X - C v) := by
  classical
  have haux := coeff_partialRedeiQ_deg_and_top hS2 hS_lt g
  set q := Fintype.card F
  set k := q - S.card
  set Q₀ := (X ^ q - X) /ₘ (partialRedeiH S g)
  set fK := algebraMap F K
  set Q := Q₀.map (mapRingHom fK)
  have hQ0_mon : Q₀.Monic := haux.1
  have hQ0_deg : Q₀.natDegree = k := haux.2.1
  have hQ0_coeff := haux.2.2.2
  have hQ_mon : Q.Monic := hQ0_mon.map _
  have hQ_deg : Q.natDegree = k := by
    dsimp only [Q]
    rw [hQ0_mon.natDegree_map, hQ0_deg]
  have hQ_coeff_deg : ∀ j ≤ Q.natDegree, (Q.coeff j).natDegree ≤ Q.natDegree - j := by
    intro j hj
    rw [hQ_deg] at hj ⊢
    dsimp only [Q]
    rw [coeff_map]
    exact (natDegree_map_le).trans (hQ0_coeff j hj).1
  have hQB : ∀ j ≤ Q.natDegree,
      (Q.coeff j).coeff (Q.natDegree - j) =
        ((∏ u ∈ (Finset.univ \ S), (X + C (C (fK u) * X))).coeff j).coeff (Q.natDegree - j) := by
    intro j hj
    rw [hQ_deg] at hj ⊢
    have hprod_map : (∏ u ∈ (Finset.univ \ S), (X + C (C (fK u) * X))) =
        (∏ u ∈ (Finset.univ \ S), (X + C (C u * X))).map (mapRingHom fK) := by
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      simp [fK]
    rw [hprod_map]
    dsimp only [Q]
    rw [coeff_map, coeff_map]
    change (mapRingHom fK (Q₀.coeff j)).coeff (k - j) =
      (mapRingHom fK ((∏ u ∈ (Finset.univ \ S), (X + C (C u * X))).coeff j)).coeff (k - j)
    rw [coe_mapRingHom, coeff_map, coeff_map, (hQ0_coeff j hj).2]
  obtain ⟨G, hPQ⟩ := hP_dvd
  have hG_mon : G.Monic := hP_mon.of_mul_monic_left (hPQ ▸ hQ_mon)
  have hBhom_card : ((Finset.univ \ S).image fK).card = Q.natDegree := by
    rw [Finset.card_image_of_injective _ (RingHom.injective fK),
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hQ_deg]
  have hQB_img : ∀ j ≤ Q.natDegree,
      (Q.coeff j).coeff (Q.natDegree - j) =
        ((∏ u ∈ (Finset.univ \ S).image fK, (X + C (C u * X))).coeff j).coeff
          (Q.natDegree - j) := by
    intro j hj
    rw [Finset.prod_image (fun x _ y _ h ↦ RingHom.injective fK h)]
    exact hQB j hj
  have htop_eq := topHom_dvd_of_dvd_Q ((Finset.univ \ S).image fK) hBhom_card hP_mon hG_mon hQ_mon
    hPQ.symm hQ_coeff_deg hQB_img
  have hP_deg0 : (P.coeff 0).natDegree ≤ 1 := by
    have h1 := natDegree_coeff_dvd_le_of_monic_top hP_mon hQ_mon ⟨G, hPQ⟩ hQ_coeff_deg
      0 (Nat.zero_le _)
    rwa [hP_deg, Nat.sub_zero] at h1
  have hP_eq : P = X + C (P.coeff 0) := by
    ext j
    rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj1
    · obtain rfl : j = 0 := by omega
      simp
    · rw [coeff_add, coeff_X_one, coeff_C_succ, add_zero]
      have h1 : P.coeff 1 = 1 := by rw [← hP_deg]; exact hP_mon.leadingCoeff
      rw [h1]
    · have hP_j : P.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hj1)
      rw [hP_j, coeff_add, coeff_X_of_ne_one (by omega), coeff_C_of_ne_zero (by omega), zero_add]
  set a : K := (P.coeff 0).coeff 1
  set v : K := -((P.coeff 0).coeff 0)
  have hP0_eq : P.coeff 0 = C a * X - C v := by
    ext i
    rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi1
    · obtain rfl : i = 0 := by omega
      simp [v]
    · simp [a]
    · rw [coeff_sub, coeff_C_mul_X, ite_eq_right (by omega : i ≠ 1), coeff_C_of_ne_zero (by omega),
        sub_zero, coeff_eq_zero_of_natDegree_lt (hP_deg0.trans_lt hi1)]
  have hP_form : P = X + C (C a * X - C v) := by rw [hP_eq, hP0_eq]
  set eK := Bivariate.equivMvPolynomial K
  have hP_top : MvPolynomial.homogeneousComponent P.natDegree (eK P) =
      MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0 := by
    have heK_P : eK P =
        MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0 - MvPolynomial.C v := by
      rw [hP_form, map_add, Bivariate.equivMvPolynomial_X]
      simp [eK, Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X]
      ring
    rw [hP_deg, heK_P, map_sub, map_add]
    have hax0_hom : MvPolynomial.IsHomogeneous
        (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) 1 :=
      (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).C_mul a
    have hax0 : MvPolynomial.homogeneousComponent 1
        (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) =
        MvPolynomial.C a * MvPolynomial.X 0 := by
      rw [MvPolynomial.homogeneousComponent_of_mem hax0_hom, ite_eq_left rfl]
    have hx1 : MvPolynomial.homogeneousComponent 1
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) = MvPolynomial.X 1 := by
      rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X K (1 : Fin 2)),
        ite_eq_left rfl]
    have hcv : MvPolynomial.homogeneousComponent 1
        (MvPolynomial.C v : MvPolynomial (Fin 2) K) = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero _ _
        (by rw [MvPolynomial.totalDegree_C]; exact zero_lt_one)
    rw [hx1, hax0, hcv, sub_zero]
  have htop_prod_eq :
      (MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0 : MvPolynomial (Fin 2) K) *
        MvPolynomial.homogeneousComponent G.natDegree (eK G) =
        eK (∏ u ∈ (Finset.univ \ S).image fK, (X + C (C u * X))) := by
    rw [← hP_top]
    exact htop_eq
  have hev0 : MvPolynomial.eval ![1, -a]
      (eK (∏ u ∈ (Finset.univ \ S).image fK, (X + C (C u * X)))) = 0 := by
    rw [← htop_prod_eq, map_mul]
    have h1 : MvPolynomial.eval ![1, -a]
        (MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = 0 := by
      simp
    rw [h1, zero_mul]
  have hev_prod : MvPolynomial.eval ![1, -a]
      (eK (∏ u ∈ (Finset.univ \ S).image fK, (X + C (C u * X)))) =
      ∏ u ∈ (Finset.univ \ S).image fK, (-a + u) := by
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp [eK, Bivariate.equivMvPolynomial_X]
  rw [hev_prod, Finset.prod_eq_zero_iff] at hev0
  obtain ⟨uK, huK, huK_eq⟩ := hev0
  obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp huK
  have ha_eq : a = fK u := by linear_combination -huK_eq
  exact ⟨u, huS, v, by rw [← ha_eq]; exact hP_form⟩

private lemma prod_dvd_of_prime_inj {R α : Type*} [CommRing R]
    (s : Finset α) {f : α → R} {p : R} (hp_prime : ∀ a ∈ s, Prime (f a))
    (hinj : ∀ a ∈ s, ∀ b ∈ s, f a ∣ f b → a = b) (hdvd : ∀ a ∈ s, f a ∣ p) :
    (∏ a ∈ s, f a) ∣ p := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨q, rfl⟩ := hdvd a (Finset.mem_insert_self a s)
    refine mul_dvd_mul_left (f a) (ih (fun b hb ↦ hp_prime b (Finset.mem_insert_of_mem hb))
      (fun b hb c hc ↦ hinj b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc)) ?_)
    intro b hb
    have hb_mem : b ∈ insert a s := Finset.mem_insert_of_mem hb
    exact ((hp_prime b hb_mem).dvd_or_dvd (hdvd b hb_mem)).resolve_left fun hba ↦
      ha (hinj b hb_mem a (Finset.mem_insert_self a s) hba ▸ hb)

lemma topHom_factors_of_dvd_Q {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype F] [DecidableEq F] {S : Finset F} (hS2 : 2 ≤ S.card)
    (hS_lt : S.card < Fintype.card F) (g : F → F) {P G : (K[X])[X]}
    (hP_mon : P.Monic) (hG_mon : G.Monic)
    (hPQ : P * G = ((X ^ Fintype.card F - X) /ₘ (partialRedeiH S g)).map
      (mapRingHom (algebraMap F K))) :
    ∃ T ⊆ Finset.univ \ S,
      T.card = P.natDegree ∧
      let eK := Bivariate.equivMvPolynomial K
      let fK := algebraMap F K
      (MvPolynomial.homogeneousComponent P.natDegree (eK P) =
        eK (∏ u ∈ T, (X + C (C (fK u) * X)))) ∧
      (MvPolynomial.homogeneousComponent G.natDegree (eK G) =
        eK (∏ u ∈ ((Finset.univ \ S) \ T), (X + C (C (fK u) * X)))) := by
  classical
  have haux := coeff_partialRedeiQ_deg_and_top hS2 hS_lt g
  set q := Fintype.card F
  set k := q - S.card
  set Q₀ := (X ^ q - X) /ₘ (partialRedeiH S g)
  set fK := algebraMap F K
  set Q := Q₀.map (mapRingHom fK)
  have hQ0_mon : Q₀.Monic := haux.1
  have hQ0_deg : Q₀.natDegree = k := haux.2.1
  have hQ0_coeff := haux.2.2.2
  have hQ_mon : Q.Monic := hQ0_mon.map _
  have hQ_deg : Q.natDegree = k := by
    dsimp only [Q]
    rw [hQ0_mon.natDegree_map, hQ0_deg]
  have hQ_coeff_deg : ∀ j ≤ Q.natDegree, (Q.coeff j).natDegree ≤ Q.natDegree - j := by
    intro j hj
    rw [hQ_deg] at hj ⊢
    dsimp only [Q]
    rw [coeff_map]
    exact (natDegree_map_le).trans (hQ0_coeff j hj).1
  have hQB : ∀ j ≤ Q.natDegree,
      (Q.coeff j).coeff (Q.natDegree - j) =
        ((∏ u ∈ (Finset.univ \ S), (X + C (C (fK u) * X))).coeff j).coeff (Q.natDegree - j) := by
    intro j hj
    rw [hQ_deg] at hj ⊢
    have hprod_map : (∏ u ∈ (Finset.univ \ S), (X + C (C (fK u) * X))) =
        (∏ u ∈ (Finset.univ \ S), (X + C (C u * X))).map (mapRingHom fK) := by
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      simp [fK]
    rw [hprod_map]
    dsimp only [Q]
    rw [coeff_map, coeff_map]
    change (mapRingHom fK (Q₀.coeff j)).coeff (k - j) =
      (mapRingHom fK ((∏ u ∈ (Finset.univ \ S), (X + C (C u * X))).coeff j)).coeff (k - j)
    rw [coe_mapRingHom, coeff_map, coeff_map, (hQ0_coeff j hj).2]
  have hBhom_card : ((Finset.univ \ S).image fK).card = Q.natDegree := by
    rw [Finset.card_image_of_injective _ (RingHom.injective fK),
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hQ_deg]
  have hQB_img : ∀ j ≤ Q.natDegree,
      (Q.coeff j).coeff (Q.natDegree - j) =
        ((∏ u ∈ (Finset.univ \ S).image fK, (X + C (C u * X))).coeff j).coeff
          (Q.natDegree - j) := by
    intro j hj
    rw [Finset.prod_image (fun x _ y _ h ↦ RingHom.injective fK h)]
    exact hQB j hj
  have htop_eq := topHom_dvd_of_dvd_Q ((Finset.univ \ S).image fK) hBhom_card hP_mon hG_mon hQ_mon
    hPQ hQ_coeff_deg hQB_img
  set eK := Bivariate.equivMvPolynomial K
  set Ptop := MvPolynomial.homogeneousComponent P.natDegree (eK P)
  set Gtop := MvPolynomial.homogeneousComponent G.natDegree (eK G)
  let L : Finset F := (Finset.univ \ S).filter fun u ↦
    (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2)) ∣ Ptop
  have hlin_prime : ∀ u : F,
      Prime (MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) := by
    intro u
    let p₁ : (K[X])[X] := X + C (C (fK u) * X)
    have hp₁_mon : p₁.Monic := monic_X_add_C _
    have hp₁_deg : p₁.natDegree = 1 := natDegree_X_add_C _
    have hp₁_irr : Irreducible p₁ := by
      refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
      have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hp₁_mon.ne_zero)
      have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hp₁_mon.ne_zero)
      have hlc_prod : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hab, hp₁_mon.leadingCoeff]
      have ha_u : IsUnit a.leadingCoeff :=
        ⟨⟨a.leadingCoeff, b.leadingCoeff, hlc_prod, mul_comm _ _ |>.trans hlc_prod⟩, rfl⟩
      have hb_u : IsUnit b.leadingCoeff :=
        ⟨⟨b.leadingCoeff, a.leadingCoeff, mul_comm _ _ |>.trans hlc_prod, hlc_prod⟩, rfl⟩
      have hdeg := congrArg natDegree hab
      rw [hp₁_deg, natDegree_mul' (by
        rw [← leadingCoeff_mul, ← hab, hp₁_mon.leadingCoeff]; exact one_ne_zero)] at hdeg
      rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0) with ha0 | hb0
      · left
        rw [eq_C_of_natDegree_eq_zero ha0]
        rw [leadingCoeff, ha0] at ha_u
        exact ha_u.map C
      · right
        rw [eq_C_of_natDegree_eq_zero hb0]
        rw [leadingCoeff, hb0] at hb_u
        exact hb_u.map C
    have hp₁_mv : eK p₁ = MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2) := by
      rw [_root_.map_add, Bivariate.equivMvPolynomial_X, C_mul, _root_.map_mul,
        Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X]
    rw [← hp₁_mv]
    exact ((MulEquiv.irreducible_iff eK.toMulEquiv).mpr hp₁_irr).prime
  have hlin_dvd_iff : ∀ u v : F,
      (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2)) ∣
        (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (fK v) * MvPolynomial.X (0 : Fin 2)) ↔
        u = v := by
    intro u v
    refine ⟨fun h ↦ ?_, by rintro rfl; exact dvd_rfl⟩
    obtain ⟨w, hw⟩ := h
    have hev := congrArg (MvPolynomial.eval ![1, -fK u]) hw
    simp only [_root_.map_add, _root_.map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at hev
    have h0 : (-fK u + fK u) * MvPolynomial.eval ![1, -fK u] w = 0 := by ring
    rw [h0] at hev
    exact RingHom.injective fK (by linear_combination -hev)
  have hPtop_ne : Ptop ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : MvPolynomial (Fin 2) K ↦ x.coeff (Finsupp.single 1 P.natDegree)) h0
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (by simp),
      coeff_equivMvPolynomial] at h1
    simp [hP_mon.leadingCoeff] at h1
  have hL_dvd : (∏ u ∈ L, (MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2))) ∣ Ptop :=
    prod_dvd_of_prime_inj L (fun u _ ↦ hlin_prime u)
      (fun u _ v _ h ↦ (hlin_dvd_iff u v).mp h) (fun u hu ↦ (Finset.mem_filter.mp hu).2)
  have hR_dvd : (∏ u ∈ (Finset.univ \ S) \ L, (MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2))) ∣ Gtop := by
    refine prod_dvd_of_prime_inj _ (fun u _ ↦ hlin_prime u)
      (fun u _ v _ h ↦ (hlin_dvd_iff u v).mp h) fun u hu ↦ ?_
    rw [Finset.mem_sdiff] at hu
    have hprod_eq_mv : eK (∏ x ∈ (Finset.univ \ S).image fK, (X + C (C x * X))) =
        ∏ x ∈ Finset.univ \ S, (MvPolynomial.X (1 : Fin 2) +
          MvPolynomial.C (fK x) * MvPolynomial.X (0 : Fin 2)) := by
      rw [Finset.prod_image (fun x _ y _ h ↦ RingHom.injective fK h), _root_.map_prod]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [_root_.map_add, Bivariate.equivMvPolynomial_X, C_mul, _root_.map_mul,
        Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X]
    have hdvd_prod : (MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2)) ∣ Ptop * Gtop := by
      rw [htop_eq, hprod_eq_mv]
      exact Finset.dvd_prod_of_mem _ hu.1
    exact ((hlin_prime u).dvd_or_dvd hdvd_prod).resolve_left fun hP ↦
      hu.2 (Finset.mem_filter.mpr ⟨hu.1, hP⟩)
  obtain ⟨uP, huP⟩ := hL_dvd
  obtain ⟨uG, huG⟩ := hR_dvd
  have hprod_full : (∏ u ∈ (Finset.univ \ S), (MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2))) =
      (∏ u ∈ L, (MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2))) *
      (∏ u ∈ (Finset.univ \ S) \ L, (MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2))) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff)]
    congr 1
    exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
  have huPuG_eq : uP * uG = 1 := by
    have hprod_ne : (∏ u ∈ (Finset.univ \ S), (MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ ↦ (hlin_prime u).ne_zero
    have heq1 : (∏ u ∈ (Finset.univ \ S), (MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2))) * (uP * uG) =
        (∏ u ∈ (Finset.univ \ S), (MvPolynomial.X (1 : Fin 2) +
          MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2))) * 1 := by
      calc (∏ u ∈ (Finset.univ \ S), _) * (uP * uG)
          = ((∏ u ∈ L, _) * uP) * ((∏ u ∈ (Finset.univ \ S) \ L, _) * uG) := by
            rw [hprod_full]; ring
        _ = Ptop * Gtop := by rw [← huP, ← huG]
        _ = eK (∏ u ∈ (Finset.univ \ S).image fK, (X + C (C u * X))) := htop_eq
        _ = (∏ u ∈ (Finset.univ \ S), _) * 1 := by
            rw [mul_one, Finset.prod_image (fun x _ y _ h ↦ RingHom.injective fK h),
              _root_.map_prod]
            refine Finset.prod_congr rfl fun u _ ↦ ?_
            rw [_root_.map_add, Bivariate.equivMvPolynomial_X, C_mul, _root_.map_mul,
              Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X]
    exact mul_left_cancel₀ hprod_ne heq1
  have huP_unit : IsUnit uP := ⟨⟨uP, uG, huPuG_eq, mul_comm _ _ |>.trans huPuG_eq⟩, rfl⟩
  obtain ⟨cP, hcP_ne, hcP_eq⟩ : ∃ c : K, c ≠ 0 ∧ uP = MvPolynomial.C c := by
    have hdeg0 : uP.totalDegree = 0 :=
      (MvPolynomial.isUnit_iff_totalDegree_eq_zero huP_unit.ne_zero).mp huP_unit
    have hc : uP = MvPolynomial.C (uP.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    exact ⟨uP.coeff 0, fun h0 ↦ huP_unit.ne_zero (by rw [hc, h0, _root_.map_zero]), hc⟩
  have hPtop_c : Ptop = MvPolynomial.C cP * ∏ u ∈ L, (MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2)) := by
    rw [huP, hcP_eq, mul_comm]
  have hhom_L_img :
      (eK (∏ u ∈ L, (X + C (C (fK u) * X)))).IsHomogeneous (L.image fK).card := by
    have himg : ∏ u ∈ L, (X + C (C (fK u) * X)) =
        ∏ x ∈ L.image fK, (X + C (C x * X) : (K[X])[X]) := by
      rw [Finset.prod_image (f := fun x : K ↦ (X + C (C x * X) : (K[X])[X]))
        (fun x _ y _ h ↦ RingHom.injective fK h)]
    rw [himg]
    exact isHomogeneous_prod_X_add_C_mul_Y (L.image fK)
  have hhom_L_mv :
      (∏ u ∈ L, (MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2))).IsHomogeneous L.card := by
    have himg_card : (L.image fK).card = L.card :=
      Finset.card_image_of_injective L (RingHom.injective fK)
    have h1 : eK (∏ u ∈ L, (X + C (C (fK u) * X))) =
        ∏ u ∈ L, (MvPolynomial.X (1 : Fin 2) +
          MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2)) := by
      rw [_root_.map_prod]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [_root_.map_add, Bivariate.equivMvPolynomial_X, C_mul, _root_.map_mul,
        Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X]
    rw [← h1, ← himg_card]
    exact hhom_L_img
  have hL_card : L.card = P.natDegree := by
    have hPtop_hom : Ptop.IsHomogeneous P.natDegree :=
      MvPolynomial.homogeneousComponent_isHomogeneous _ _
    have hR_hom : (MvPolynomial.C cP * ∏ u ∈ L, (MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2))).IsHomogeneous L.card := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 2) cP).mul hhom_L_mv
    have htot1 := hPtop_hom.totalDegree hPtop_ne
    have htot2 := hR_hom.totalDegree (hPtop_c ▸ hPtop_ne)
    rw [hPtop_c] at htot1
    omega
  have hcP_one : cP = 1 := by
    have hcoeff1 : Ptop.coeff (Finsupp.single 1 P.natDegree) = 1 := by
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (by simp),
        coeff_equivMvPolynomial]
      simp [hP_mon.leadingCoeff]
    have hcoeff2 : (MvPolynomial.C cP * ∏ u ∈ L, (MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2))).coeff
        (Finsupp.single 1 L.card) = cP := by
      have hprod_mv : (∏ u ∈ L, (MvPolynomial.X (1 : Fin 2) +
          MvPolynomial.C (fK u) * MvPolynomial.X (0 : Fin 2))) =
          eK (∏ u ∈ L, (X + C (C (fK u) * X))) := by
        rw [_root_.map_prod]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        rw [_root_.map_add, Bivariate.equivMvPolynomial_X, C_mul, _root_.map_mul,
          Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X]
      rw [hprod_mv, MvPolynomial.coeff_C_mul, coeff_equivMvPolynomial]
      have hmon_L : (∏ u ∈ L, (X + C (C (fK u) * X))).Monic :=
        monic_prod_of_monic L _ fun u _ ↦ monic_X_add_C _
      have hdeg_L : (∏ u ∈ L, (X + C (C (fK u) * X))).natDegree = L.card := by
        rw [natDegree_prod_of_monic L _ fun u _ ↦ monic_X_add_C _]
        simp_rw [natDegree_X_add_C]; simp
      have hlc_L : (∏ u ∈ L, (X + C (C (fK u) * X))).coeff L.card = 1 := by
        rw [← hdeg_L]; exact hmon_L.leadingCoeff
      have h0_L : ((∏ u ∈ L, (X + C (C (fK u) * X))).coeff L.card).coeff 0 = 1 := by
        rw [hlc_L]; simp
      have hsingle : Finsupp.single (1 : Fin 2) L.card 0 = 0 ∧
          Finsupp.single (1 : Fin 2) L.card 1 = L.card :=
        ⟨Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same⟩
      rw [hsingle.1, hsingle.2, h0_L, mul_one]
    rw [hL_card] at hcoeff2
    rw [← hcoeff1, hPtop_c, hcoeff2]
  have hPtop_eq : Ptop = eK (∏ u ∈ L, (X + C (C (fK u) * X))) := by
    rw [hPtop_c, hcP_one, _root_.map_one, one_mul, _root_.map_prod]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [_root_.map_add, Bivariate.equivMvPolynomial_X, C_mul, _root_.map_mul,
      Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X]
  have hGtop_eq : Gtop = eK (∏ u ∈ (Finset.univ \ S) \ L, (X + C (C (fK u) * X))) := by
    have h1 : Ptop * Gtop = Ptop * eK (∏ u ∈ (Finset.univ \ S) \ L, (X + C (C (fK u) * X))) := by
      calc Ptop * Gtop = eK (∏ u ∈ (Finset.univ \ S).image fK, (X + C (C u * X))) := htop_eq
        _ = eK (∏ u ∈ (Finset.univ \ S), (X + C (C (fK u) * X))) := by
            rw [Finset.prod_image (fun x _ y _ h ↦ RingHom.injective fK h)]
        _ = eK (∏ u ∈ L, (X + C (C (fK u) * X))) *
              eK (∏ u ∈ (Finset.univ \ S) \ L, (X + C (C (fK u) * X))) := by
            rw [← _root_.map_mul, ← Finset.prod_union Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
        _ = Ptop * eK (∏ u ∈ (Finset.univ \ S) \ L, (X + C (C (fK u) * X))) := by
            rw [← hPtop_eq]
    exact mul_left_cancel₀ hPtop_ne h1
  exact ⟨L, Finset.filter_subset _ _, hL_card, hPtop_eq, hGtop_eq⟩

end PartialRedeiMachinery

end FiniteField
