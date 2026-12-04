module

public import PaperLib.NumberTheory.BhargavaFactorial.Factorial
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Vandermonde Energy Ideals and Optimal Subsets

This module defines the Vandermonde energy ideal $\mathcal{E}(T)$ of a finite subset $T$ of a
commutative ring $R$, proves universal divisibility by squared Barnes products of Bhargava
factorials over any Dedekind domain $R$, establishes the Byszewski--Frączyk--Szumowicz
characterization of $n$-optimal subsets, and exhibits optimal and non-optimal witnesses over
$\mathbb{Z}$.

## Main declarations

- `IsDedekindDomain.vandermondeEnergyIdeal`, `IsDedekindDomain.vandermondeEnergyIdeal_def`,
  `IsDedekindDomain.vandermondeEnergyIdeal_empty`,
  `IsDedekindDomain.vandermondeEnergyIdeal_singleton`,
  `IsDedekindDomain.vandermondeEnergyIdeal_pair`,
  `IsDedekindDomain.vandermondeEnergyIdeal_ne_bot`,
  `IsDedekindDomain.vandermondeEnergyIdeal_eq_span_det_sq`: Vandermonde energy ideal
  $\mathcal{E}(T) = \left(\prod_{x \ne y \in T}(x - y)\right)$ and its squared Vandermonde
  determinant representation.
- `IsDedekindDomain.IsOptimalEnergySubset`, `IsDedekindDomain.isOptimalEnergySubset_def`,
  `IsDedekindDomain.prod_bhargavaFactorial_sq_dvd_vandermondeEnergyIdeal`,
  `IsDedekindDomain.isOptimalEnergySubset_iff`: universal factorial-square divisibility and the
  Byszewski--Frączyk--Szumowicz optimality criterion.
- `Int.isOptimalEnergySubset_range`, `Int.isOptimalEnergySubset_zero_one`,
  `Int.isOptimalEnergySubset_zero_one_two`, `Int.not_isOptimalEnergySubset_zero_one_three`:
  $n$-optimal sets $\{0, 1, \dots, n\}$ and the negative witness $\{0, 1, 3\}$ over $\mathbb{Z}$.
-/

public section

open scoped Polynomial

namespace IsDedekindDomain

section VandermondeEnergy

variable (R : Type*) [CommRing R]

/-- The Vandermonde energy ideal $\mathcal{E}(T) = \left(\prod_{x \ne y \in T} (x - y)\right)$. -/
def vandermondeEnergyIdeal (T : Finset R) : Ideal R :=
  Ideal.span {∏ p ∈ T.offDiag, (p.1 - p.2)}

/-- Definitional unfolding of `IsDedekindDomain.vandermondeEnergyIdeal`. -/
theorem vandermondeEnergyIdeal_def (T : Finset R) :
    vandermondeEnergyIdeal R T = Ideal.span {∏ p ∈ T.offDiag, (p.1 - p.2)} := by rfl

/-- Energy ideal of the empty set is `⊤`. -/
@[simp, grind =]
theorem vandermondeEnergyIdeal_empty : vandermondeEnergyIdeal R ∅ = ⊤ := by
  simp [vandermondeEnergyIdeal_def]

/-- Energy ideal of a singleton is `⊤`. -/
@[simp, grind =]
theorem vandermondeEnergyIdeal_singleton (x : R) : vandermondeEnergyIdeal R {x} = ⊤ := by
  have hoff : ({x} : Finset R).offDiag = ∅ := by ext p; simp
  simp [vandermondeEnergyIdeal_def, hoff]

/-- Energy ideal of a two-element set `{x, y}` (`x ≠ y`) is `Ideal.span {(x - y) ^ 2}`. -/
theorem vandermondeEnergyIdeal_pair [DecidableEq R] {x y : R} (hxy : x ≠ y) :
    vandermondeEnergyIdeal R {x, y} = Ideal.span {(x - y) ^ 2} := by
  have hoff : ({x, y} : Finset R).offDiag = {(x, y), (y, x)} := by
    ext p; simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    grind
  rw [vandermondeEnergyIdeal_def, hoff, Finset.prod_pair (by simp [hxy])]
  have hid : (x - y) * (y - x) = -((x - y) ^ 2) := by ring
  rw [hid, Ideal.span_singleton_neg]

/-- Every Vandermonde energy ideal in an integral domain is nonzero. -/
theorem vandermondeEnergyIdeal_ne_bot [IsDomain R] (T : Finset R) :
    vandermondeEnergyIdeal R T ≠ ⊥ := by
  rw [vandermondeEnergyIdeal_def, Ne, Ideal.span_singleton_eq_bot]
  exact Finset.prod_ne_zero_iff.mpr fun p hp ↦ sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2

/-- Bridge between `vandermondeEnergyIdeal R T` and the squared Vandermonde determinant of any
bijection `e : Fin m ≃ T`. -/
theorem vandermondeEnergyIdeal_eq_span_det_sq {T : Finset R} {m : ℕ} (e : Fin m ≃ T) :
    vandermondeEnergyIdeal R T = Ideal.span {(Matrix.vandermonde fun i ↦ (e i : R)).det ^ 2} := by
  classical
  let v : Fin m → R := fun i ↦ (e i : R)
  have hprod_off : ∏ p ∈ T.offDiag, (p.1 - p.2) =
      ∏ p ∈ (Finset.univ : Finset (Fin m)).offDiag, (v p.1 - v p.2) := by
    refine (Finset.prod_bij (fun p _ ↦ (v p.1, v p.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro p hp
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(e p.1).2, (e p.2).2, fun h ↦ hp (e.injective (Subtype.ext h))⟩
    · intro _ _ _ _ hp
      exact Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst hp)))
        (e.injective (Subtype.ext (congrArg Prod.snd hp)))
    · intro q hq
      obtain ⟨hq1, hq2, hqne⟩ := Finset.mem_offDiag.mp hq
      refine ⟨(e.symm ⟨q.1, hq1⟩, e.symm ⟨q.2, hq2⟩), ?_, by simp [v]⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact fun h ↦ hqne (congrArg Subtype.val (e.symm.injective h))
  let upper : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 < p.2
  let lower : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hunion : (Finset.univ : Finset (Fin m)).offDiag = upper ∪ lower := by
    ext p; simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, upper, lower]; exact ne_iff_lt_or_gt
  have hdisj : Disjoint upper lower := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, upper, lower] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hswap : ∏ p ∈ lower, (v p.1 - v p.2) = ∏ p ∈ upper, (v p.2 - v p.1) :=
    Finset.prod_bij (fun p _ ↦ (p.2, p.1)) (fun _ hp ↦ by simpa [upper, lower] using hp)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), by simpa [upper, lower] using hq, rfl⟩) (fun _ _ ↦ rfl)
  have hdet_eq : (Matrix.vandermonde v).det = ∏ p ∈ upper, (v p.2 - v p.1) := by
    rw [Matrix.det_vandermonde, Finset.prod_sigma']
    refine Finset.prod_bij (fun (s : Σ _ : Fin m, Fin m) _ ↦ (s.1, s.2))
      (fun s hs ↦ by simpa [upper] using hs) ?_ ?_ (fun _ _ ↦ rfl)
    · intro s₁ _ s₂ _ h; cases s₁; cases s₂; simp only [Prod.mk.injEq] at h; simp [h]
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and, upper] at hq
      exact ⟨⟨q.1, q.2⟩, by simp [hq], rfl⟩
  have hupper_flip : ∏ p ∈ upper, (v p.1 - v p.2) =
      (-1 : R) ^ upper.card * ∏ p ∈ upper, (v p.2 - v p.1) := by
    have hneg : ∀ p : Fin m × Fin m, v p.1 - v p.2 = (-1 : R) * (v p.2 - v p.1) := fun p ↦ by ring
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const]
  rw [vandermondeEnergyIdeal_def, hprod_off, hunion, Finset.prod_union hdisj, hswap, hupper_flip,
    mul_assoc, ← sq, ← hdet_eq]
  refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))) ?_
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  have hsq : (-1 : R) ^ upper.card * (-1 : R) ^ upper.card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  refine ⟨(-1 : R) ^ upper.card, ?_⟩
  calc (Matrix.vandermonde fun i ↦ (e i : R)).det ^ 2
      = (Matrix.vandermonde v).det ^ 2 * ((-1 : R) ^ upper.card * (-1 : R) ^ upper.card) := by
        rw [hsq, mul_one]
    _ = ((-1 : R) ^ upper.card * (Matrix.vandermonde v).det ^ 2) * (-1 : R) ^ upper.card := by
        ring

/-- A finite subset `T : Finset R` of cardinality `n + 1` is **`n`-optimal** (in the sense of
Byszewski--Frączyk--Szumowicz) if its Vandermonde energy ideal divides that of every other
`(n + 1)`-element subset `U : Finset R`. -/
def IsOptimalEnergySubset (n : ℕ) (T : Finset R) : Prop :=
  T.card = n + 1 ∧
    ∀ U : Finset R, U.card = n + 1 → vandermondeEnergyIdeal R T ∣ vandermondeEnergyIdeal R U

/-- Definitional unfolding of `IsDedekindDomain.IsOptimalEnergySubset`. -/
theorem isOptimalEnergySubset_def (n : ℕ) (T : Finset R) :
    IsOptimalEnergySubset R n T ↔
      T.card = n + 1 ∧
        ∀ U : Finset R, U.card = n + 1 →
          vandermondeEnergyIdeal R T ∣ vandermondeEnergyIdeal R U := by rfl

end VandermondeEnergy

private lemma monic_prod_X_sub {R : Type*} [CommRing R] (a : ℕ → R) (k : ℕ) :
    (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (a j))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (a j)

private lemma natDegree_prod_X_sub {R : Type*} [CommRing R] [IsDomain R] (a : ℕ → R) (k : ℕ) :
    (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (a j))).natDegree = k := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (a j)]; simp

private lemma dvd_of_forall_count_le {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ p : HeightOneSpectrum R,
      (Associates.mk p.asIdeal).count (Associates.mk I).factors ≤
        (Associates.mk p.asIdeal).count (Associates.mk J).factors) :
    I ∣ J := by
  classical
  have hI0 : I ≠ 0 := by simpa [Ideal.zero_eq_bot] using hI
  have hJ0 : J ≠ 0 := by simpa [Ideal.zero_eq_bot] using hJ
  have hIfin := Ideal.hasFiniteMulSupport hI0
  have hJfin := Ideal.hasFiniteMulSupport hJ0
  let u : Finset (HeightOneSpectrum R) := hIfin.toFinset ∪ hJfin.toFinset
  rw [← Ideal.finprod_heightOneSpectrum_factorization hI0,
    finprod_eq_finsetProd_of_mulSupport_subset _ (s := u)
      (fun p hp ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (hIfin.mem_toFinset.mpr hp)))]
  conv_rhs =>
    rw [← Ideal.finprod_heightOneSpectrum_factorization hJ0,
      finprod_eq_finsetProd_of_mulSupport_subset _ (s := u)
        (fun p hp ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (hJfin.mem_toFinset.mpr hp)))]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow _ (h p)

private noncomputable def equivImageRange {α : Type*} [DecidableEq α] (f : ℕ → α)
    (hf : Function.Injective f) (n : ℕ) : Fin (n + 1) ≃ ((Finset.range (n + 1)).image f) :=
  Equiv.ofBijective
    (fun i : Fin (n + 1) ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_range.mpr i.isLt)⟩)
    ⟨fun _ _ hij ↦ Fin.ext (hf (congrArg Subtype.val hij)), fun y ↦ by
      obtain ⟨k, hk, hky⟩ := Finset.mem_image.mp y.2
      exact ⟨⟨k, Finset.mem_range.mp hk⟩, Subtype.ext hky⟩⟩

private lemma count_finset_prod {R ι : Type*} [CommRing R] [IsDedekindDomain R]
    (p : HeightOneSpectrum R) (s : Finset ι) (f : ι → Ideal R) (hf : ∀ i ∈ s, f i ≠ ⊥) :
    (Associates.mk p.asIdeal).count (Associates.mk (∏ i ∈ s, f i)).factors =
      ∑ i ∈ s, (Associates.mk p.asIdeal).count (Associates.mk (f i)).factors := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, Associates.mk_one, Associates.factors_one,
      Associates.count_zero p.associates_irreducible]
  | insert a s has ih =>
    have ha0 : f a ≠ 0 := by simpa [Ideal.zero_eq_bot] using hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
      simpa [Ideal.zero_eq_bot] using hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert has, Finset.sum_insert has, ← Associates.mk_mul_mk,
      Associates.count_mul (Associates.mk_ne_zero.mpr ha0) (Associates.mk_ne_zero.mpr hs0)
        p.associates_irreducible, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma count_prod_bhargavaFactorial_sq {R : Type*} [CommRing R] [IsDedekindDomain R]
    (p : HeightOneSpectrum R) (S : Set R) (n : ℕ) :
    (Associates.mk p.asIdeal).count
        (Associates.mk ((∏ m ∈ Finset.Icc 1 n, bhargavaFactorial R S m) ^ 2)).factors =
      2 * ∑ m ∈ Finset.Icc 1 n, bhargavaVal p S m := by
  have hBne : (∏ m ∈ Finset.Icc 1 n, bhargavaFactorial R S m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ by
      simpa [Ideal.zero_eq_bot] using bhargavaFactorial_ne_bot R S m
  rw [sq, ← Associates.mk_mul_mk,
    Associates.count_mul (Associates.mk_ne_zero.mpr hBne) (Associates.mk_ne_zero.mpr hBne)
      p.associates_irreducible,
    ← two_mul, count_finset_prod p _ _ fun m _ ↦ bhargavaFactorial_ne_bot R S m]
  simp

private lemma sum_fin_eq_sum_Icc {g : ℕ → ℕ} (hg0 : g 0 = 0) (n : ℕ) :
    ∑ i : Fin (n + 1), g i = ∑ m ∈ Finset.Icc 1 n, g m := by
  induction n with
  | zero => simp [hg0]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last,
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n))]
    simp_rw [Fin.val_castSucc]; rw [ih]

private lemma prod_bhargavaFactorial_sq_ne_bot {R : Type*} [CommRing R] [IsDedekindDomain R]
    (S : Set R) (n : ℕ) : (∏ m ∈ Finset.Icc 1 n, bhargavaFactorial R S m) ^ 2 ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot]
  exact pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun m _ ↦ by
    simpa [Ideal.zero_eq_bot] using bhargavaFactorial_ne_bot R S m)

/-- **Universal Vandermonde divisibility theorem**: for any subset `S : Set R` and any finite
subset `T : Finset R` with `(T : Set R) ⊆ S` and `T.card = n + 1`, the square of the Barnes
product `∏ m ∈ Finset.Icc 1 n, bhargavaFactorial R S m` divides `vandermondeEnergyIdeal R T`. -/
theorem prod_bhargavaFactorial_sq_dvd_vandermondeEnergyIdeal {R : Type*} [CommRing R]
    [IsDedekindDomain R] {S : Set R} {n : ℕ} {T : Finset R} (hTS : (T : Set R) ⊆ S)
    (hcard : T.card = n + 1) :
    (∏ m ∈ Finset.Icc 1 n, bhargavaFactorial R S m) ^ 2 ∣ vandermondeEnergyIdeal R T := by
  classical
  by_cases hS : S.Infinite
  · let e : Fin (n + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    let v : Fin (n + 1) → R := fun i ↦ (e i : R)
    have hv_inj : Function.Injective v := Subtype.coe_injective.comp e.injective
    have hd_ne : (Ideal.span {(Matrix.vandermonde v).det} : Ideal R) ≠ 0 := by
      simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using
        Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
    refine dvd_of_forall_count_le (prod_bhargavaFactorial_sq_ne_bot S n)
      (vandermondeEnergyIdeal_ne_bot R T) fun p ↦ ?_
    rw [count_prod_bhargavaFactorial_sq, vandermondeEnergyIdeal_eq_span_det_sq R e, sq,
      ← Ideal.span_singleton_mul_span_singleton, ← Associates.mk_mul_mk,
      Associates.count_mul (Associates.mk_ne_zero.mpr hd_ne) (Associates.mk_ne_zero.mpr hd_ne)
        p.associates_irreducible,
      ← two_mul, ← sum_fin_eq_sum_Icc (bhargavaVal_zero p S)]
    exact Nat.mul_le_mul_left 2
      (sum_bhargavaVal_le_count_det_vandermonde hS (fun i ↦ hTS (e i).2) hv_inj p)
  · simp_rw [bhargavaFactorial_eq_top_of_not_infinite hS, ← Ideal.one_eq_top,
      Finset.prod_const_one, one_pow]
    exact one_dvd _

private lemma count_vandermondeEnergyIdeal_image_isPOrdering {R : Type*} [CommRing R]
    [IsDedekindDomain R] (p : HeightOneSpectrum R) (hS : (Set.univ : Set R).Infinite) (n : ℕ) :
    ∃ U : Finset R, U.card = n + 1 ∧
      (Associates.mk p.asIdeal).count (Associates.mk (vandermondeEnergyIdeal R U)).factors =
        2 * ∑ m ∈ Finset.Icc 1 n, bhargavaVal p Set.univ m := by
  classical
  let a := (exists_isPOrdering p (Set.univ : Set R) hS).choose
  have ha := (exists_isPOrdering p (Set.univ : Set R) hS).choose_spec
  have hainj := ha.injective hS
  let U : Finset R := (Finset.range (n + 1)).image a
  refine ⟨U, by rw [Finset.card_image_of_injective _ hainj, Finset.card_range], ?_⟩
  let f : Fin (n + 1) → R[X] :=
    fun j ↦ ∏ k ∈ Finset.range j, (Polynomial.X - Polynomial.C (a k))
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of (fun i j ↦ (f j).eval (a i))
  have hMlow : M.IsLowerTriangular := fun i j hij ↦ by
    simp only [M, Matrix.of_apply, f, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hij) (sub_self _)
  have hdet_eq : (Matrix.vandermonde fun i : Fin (n + 1) ↦ a i).det =
      ∏ i : Fin (n + 1), ∏ k ∈ Finset.range i, (a i - a k) := by
    rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ f
      (fun j ↦ natDegree_prod_X_sub a j) (fun j ↦ monic_prod_X_sub a j)]
    change M.det = _
    rw [Matrix.det_of_isLowerTriangular M hMlow]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [M, f, Polynomial.eval_prod]
  have hspan_det : (Ideal.span {(Matrix.vandermonde fun i : Fin (n + 1) ↦ a i).det} :
      Ideal R) ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using
      Matrix.det_vandermonde_ne_zero_iff.mpr (fun _ _ hij ↦ Fin.ext (hainj hij))
  have hprod_span : Ideal.span {∏ i : Fin (n + 1), ∏ k ∈ Finset.range i, (a i - a k)} =
      ∏ i : Fin (n + 1), Ideal.span {∏ k ∈ Finset.range i, (a i - a k)} := by
    induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
    | empty => simp [Ideal.span_singleton_one, Ideal.one_eq_top]
    | insert i s his ih =>
      rw [Finset.prod_insert his, Finset.prod_insert his, ← ih,
        Ideal.span_singleton_mul_span_singleton]
  have hterm_ne : ∀ i : Fin (n + 1),
      (Ideal.span {∏ k ∈ Finset.range i, (a i - a k)} : Ideal R) ≠ ⊥ := fun i ↦ by
    simpa [Ideal.span_singleton_eq_bot] using ha.prod_sub_ne_zero hS i
  have heqv : (fun i : Fin (n + 1) ↦ (equivImageRange a hainj n i : R)) =
      fun i : Fin (n + 1) ↦ a i := rfl
  rw [vandermondeEnergyIdeal_eq_span_det_sq R (equivImageRange a hainj n), heqv, sq,
    ← Ideal.span_singleton_mul_span_singleton, ← Associates.mk_mul_mk,
    Associates.count_mul (Associates.mk_ne_zero.mpr hspan_det)
      (Associates.mk_ne_zero.mpr hspan_det) p.associates_irreducible,
    ← two_mul, hdet_eq, hprod_span, count_finset_prod p _ _ fun i _ ↦ hterm_ne i,
    ← sum_fin_eq_sum_Icc (bhargavaVal_zero p Set.univ)]
  exact congrArg (2 * ·)
    (Finset.sum_congr rfl fun i _ ↦ (bhargavaVal_eq_of_isPOrdering hS ha i).symm)

/-- **Byszewski--Frączyk--Szumowicz optimality criterion**: a subset `T : Finset R` is
`n`-optimal iff `T.card = n + 1` and its Vandermonde energy ideal equals
`(∏ m ∈ Finset.Icc 1 n, bhargavaFactorial R Set.univ m) ^ 2`. -/
@[simp, grind =]
theorem isOptimalEnergySubset_iff {R : Type*} [CommRing R] [IsDedekindDomain R]
    {n : ℕ} {T : Finset R} :
    IsOptimalEnergySubset R n T ↔
      T.card = n + 1 ∧
        vandermondeEnergyIdeal R T =
          (∏ m ∈ Finset.Icc 1 n, bhargavaFactorial R Set.univ m) ^ 2 := by
  classical
  constructor
  · rintro ⟨hcard, hmin⟩
    refine ⟨hcard, ?_⟩
    have hB_dvd := prod_bhargavaFactorial_sq_dvd_vandermondeEnergyIdeal
      (S := (Set.univ : Set R)) (Set.subset_univ _) hcard
    by_cases hS : (Set.univ : Set R).Infinite
    · have hT_dvd : vandermondeEnergyIdeal R T ∣
          (∏ m ∈ Finset.Icc 1 n, bhargavaFactorial R Set.univ m) ^ 2 := by
        refine dvd_of_forall_count_le (vandermondeEnergyIdeal_ne_bot R T)
          (prod_bhargavaFactorial_sq_ne_bot (Set.univ : Set R) n) fun p ↦ ?_
        obtain ⟨U, hUcard, hUcount⟩ := count_vandermondeEnergyIdeal_image_isPOrdering p hS n
        have hcount_le : (Associates.mk p.asIdeal).count
              (Associates.mk (vandermondeEnergyIdeal R T)).factors ≤
            (Associates.mk p.asIdeal).count
              (Associates.mk (vandermondeEnergyIdeal R U)).factors := by
          rw [p.le_count_associates_iff_le_pow (vandermondeEnergyIdeal_ne_bot R U)]
          exact (Ideal.dvd_iff_le.mp (hmin U hUcard)).trans
            ((p.le_count_associates_iff_le_pow (vandermondeEnergyIdeal_ne_bot R T) _).mp le_rfl)
        rw [count_prod_bhargavaFactorial_sq]
        exact hcount_le.trans_eq hUcount
      exact associated_iff_eq.mp (associated_of_dvd_dvd hT_dvd hB_dvd)
    · have hfin : Finite R := Set.finite_univ_iff.mp (Set.not_infinite.mp hS)
      let _ : Field R := (Finite.isField_of_domain R).toField
      rw [(Ideal.eq_bot_or_top _).resolve_left (vandermondeEnergyIdeal_ne_bot R T)]
      simp_rw [bhargavaFactorial_eq_top_of_not_infinite hS, ← Ideal.one_eq_top,
        Finset.prod_const_one, one_pow]
  · rintro ⟨hcard, hT⟩
    exact ⟨hcard, fun U hU ↦ hT ▸ prod_bhargavaFactorial_sq_dvd_vandermondeEnergyIdeal
      (Set.subset_univ _) hU⟩

end IsDedekindDomain

namespace Int

open IsDedekindDomain
open scoped Nat

/-- For every `n : ℕ`, `{0, 1, ..., n}` is `n`-optimal over `ℤ`. -/
theorem isOptimalEnergySubset_range (n : ℕ) :
    IsOptimalEnergySubset ℤ n ((Finset.range (n + 1)).image Nat.cast) := by
  rw [isOptimalEnergySubset_iff]
  refine ⟨by rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range], ?_⟩
  let e := IsDedekindDomain.equivImageRange (Nat.cast : ℕ → ℤ) Nat.cast_injective n
  have he : (fun i : Fin (n + 1) ↦ (e i : ℤ)) = fun i : Fin (n + 1) ↦ (i : ℤ) := rfl
  rw [vandermondeEnergyIdeal_eq_span_det_sq ℤ e, he, Matrix.det_vandermonde_id_eq_superFactorial]
  have hprod : ∏ m ∈ Finset.Icc 1 n, IsDedekindDomain.bhargavaFactorial ℤ Set.univ m =
      Ideal.span {(n.superFactorial : ℤ)} := by
    simp_rw [span_bhargavaFactorial, bhargavaFactorial_univ]
    have hspan : ∀ s : Finset ℕ,
        ∏ m ∈ s, (Ideal.span {(m ! : ℤ)} : Ideal ℤ) =
          Ideal.span {((∏ m ∈ s, m ! : ℕ) : ℤ)} := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [Ideal.span_singleton_one, Ideal.one_eq_top]
      | insert a s has ih =>
        rw [Finset.prod_insert has, Finset.prod_insert has, ih,
          Ideal.span_singleton_mul_span_singleton, Nat.cast_mul]
    rw [hspan, Nat.prod_Icc_factorial]
  rw [hprod, Ideal.span_singleton_pow]

/-- Concrete `1`-optimal energy witness `{0, 1}` over `ℤ`. -/
theorem isOptimalEnergySubset_zero_one : IsOptimalEnergySubset ℤ 1 {0, 1} :=
  (by decide : ({0, 1} : Finset ℤ) = (Finset.range 2).image (Nat.cast : ℕ → ℤ)) ▸
    isOptimalEnergySubset_range 1

/-- Concrete `2`-optimal energy witness `{0, 1, 2}` over `ℤ`. -/
theorem isOptimalEnergySubset_zero_one_two : IsOptimalEnergySubset ℤ 2 {0, 1, 2} :=
  (by decide : ({0, 1, 2} : Finset ℤ) = (Finset.range 3).image (Nat.cast : ℕ → ℤ)) ▸
    isOptimalEnergySubset_range 2

/-- Negative energy witness over `ℤ`: `{0, 1, 3}` is not `2`-optimal because its Vandermonde
energy ideal is `(36)` rather than `(4)`. -/
theorem not_isOptimalEnergySubset_zero_one_three : ¬ IsOptimalEnergySubset ℤ 2 {0, 1, 3} := by
  intro hopt
  rw [isOptimalEnergySubset_iff] at hopt
  have hopt_ideal := hopt.2
  have hB : (∏ m ∈ Finset.Icc 1 2, IsDedekindDomain.bhargavaFactorial ℤ Set.univ m) ^ 2 =
      Ideal.span {(4 : ℤ)} := by
    rw [(by decide : Finset.Icc 1 2 = {1, 2}), Finset.prod_pair (by decide),
      span_bhargavaFactorial, bhargavaFactorial_univ, span_bhargavaFactorial,
      bhargavaFactorial_univ, Ideal.span_singleton_mul_span_singleton, sq,
      Ideal.span_singleton_mul_span_singleton]
    norm_num
  have hE : vandermondeEnergyIdeal ℤ {0, 1, 3} = Ideal.span {(36 : ℤ)} := by
    rw [vandermondeEnergyIdeal_def,
      (by decide : ∏ p ∈ ({0, 1, 3} : Finset ℤ).offDiag, (p.1 - p.2) = -36),
      ← Ideal.span_singleton_neg]; norm_num
  rw [hE, hB, Ideal.span_singleton_eq_span_singleton] at hopt_ideal
  obtain ⟨u, hu⟩ := hopt_ideal
  rcases Int.units_eq_one_or u with rfl | rfl <;> omega

end Int
