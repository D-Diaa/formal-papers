module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

import PaperLib.Algebra.Polynomial.DysonConstantTerm
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Additive Latin Transversals with Repeated Shifts and Special Services

This module formalizes polynomial-method existence theorems and sharpness counterexamples for
additive Latin transversals with repeated shifts, together with the theory of special services in
finite additive commutative groups, following Noga Alon (1999, 2000), Siddharth Dasgupta, Gyula
Károlyi, Oriol Serra, and Balázs Szegedy (2001), and Henk D. L. Hollmann, Karan Khathuria,
Ago-Erik Riet, and Vitaly Skachek (2023).

Given a subset `X` of cardinality `m` in an additive commutative group `G` and a shift sequence
`r : Fin m → G` (with repetitions allowed), an additive Latin transversal numbering orders `X` as
`x 0, …, x (m - 1)` so that the shifted elements `x 0 + r 0, …, x (m - 1) + r (m - 1)` are also
pairwise distinct. Combining Alon's Combinatorial Nullstellensatz (1999) with Dyson's constant term
identity yields such a numbering over any integral domain in which `(m ! : F) ≠ 0`, and hence over
elementary abelian `p`-groups `(Fin a → ZMod p)` whenever `m < p`. Embedding `ZMod (p ^ a)` into
`ℂˣ` via primitive roots of unity and applying Vandermonde determinants and cyclotomic polynomial
evaluation at `1` extends the `m < p` theorem to prime-power cyclic groups `ZMod (p ^ a)`. Alon's
(2000) zero-sum constructions establish sharpness at `m = p` both on the full cyclic group `ZMod m`
and on proper subgroups of `ZMod (m * s)`. Finally, we formalize special services (requiring all
`2m` elements `x i` and `x j + r j` to be pairwise distinct) and the canonical open Special Service
Conjecture for finite additive commutative groups, proving unconditional base cases for groups of
order at most `4` and sharpness of the `2 * m ≤ Fintype.card G - 1` threshold on `ZMod 4`. All
results are proved under standard Lean axioms.

## Main declarations

* `Finset.exists_numbering_inj_add_of_factorial_ne_zero`: over an integral domain `F` with
  `(m ! : F) ≠ 0`, every `m`-element subset `X : Finset F` admits a bijection `x : Fin m → X` whose
  shifted sums `i ↦ x i + r i` are pairwise distinct for any `r : Fin m → F`.
* `Finset.exists_numbering_inj_add_pi_zmod_prime`: additive Latin transversal numbering for every
  `m`-element subset of `(Fin a → ZMod p)` when `p` is prime and `m < p`.
* `Finset.exists_numbering_inj_add_zmod_prime_pow`: additive Latin transversal numbering for every
  `m`-element subset of `ZMod (p ^ a)` when `p` is prime and `m < p`.
* `Finset.not_exists_numbering_inj_add_univ_zmod`,
  `Finset.not_exists_numbering_inj_add_subgroup_zmod`: Alon's sharpness counterexamples at `m ≥ 2`
  on `ZMod m` and on the `m`-element subgroup of `ZMod (m * s)` (`s ≥ 2`).
* `AddCommGroup.IsSpecialService`, `AddCommGroup.isSpecialService_def`,
  `AddCommGroup.isSpecialService_iff`, `AddCommGroup.IsSpecialService.r_ne_zero`,
  `AddCommGroup.IsSpecialService.add_const`, `AddCommGroup.isSpecialService_zero`,
  `AddCommGroup.isSpecialService_one`: special services in additive commutative groups and their
  basic properties.
* `AddCommGroup.SpecialServiceConjectureFor`, `AddCommGroup.specialServiceConjectureFor_def`,
  `AddCommGroup.specialServiceConjectureFor_iff`,
  `AddCommGroup.specialServiceConjectureFor_of_card_le_four`,
  `AddCommGroup.not_exists_isSpecialService_zmod_four`, `AddCommGroup.SpecialServiceConjecture`,
  `AddCommGroup.specialServiceConjecture_def`, `AddCommGroup.specialServiceConjecture_iff`: the
  group-specific and universal formulations of the Special Service Conjecture, unconditional truth
  for groups of cardinality at most `4`, and sharpness of the `2 * m ≤ Fintype.card G - 1` bound.
-/

public section

open scoped Finset Nat

namespace Finset

section IntegralDomain

private lemma totalDegree_X_le_one {R σ : Type*} [CommRing R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp [Subsingleton.elim (MvPolynomial.X i : MvPolynomial σ R) 0]
  · simp

private lemma totalDegree_X_sub_X_le_one {R σ : Type*} [CommRing R] (i j : σ) :
    (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_sub _ _).trans
    (max_le (totalDegree_X_le_one j) (totalDegree_X_le_one i))

private lemma prod_add_C_totalDegree_and_support {ι R : Type*} [CommRing R] {m : ℕ}
    (s : Finset ι) (L : ι → MvPolynomial (Fin m) R) (c : ι → R)
    (hL : ∀ α ∈ s, (L α).totalDegree ≤ 1) :
    (∏ α ∈ s, (L α + MvPolynomial.C (c α))).totalDegree ≤ #s ∧
      ∀ d ∈ (∏ α ∈ s, (L α + MvPolynomial.C (c α)) - ∏ α ∈ s, L α).support,
        d.degree < #s := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have ha : (L a).totalDegree ≤ 1 := hL a (Finset.mem_cons_self a t)
    rcases ih (fun α hα ↦ hL α (Finset.mem_cons_of_mem hα)) with ⟨htdeg, hsupp⟩
    have hfac : (L a + MvPolynomial.C (c a)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans
        (max_le ha (by simp [MvPolynomial.totalDegree_C]))
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons]
    refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by omega), fun d hd ↦ ?_⟩
    set P₁ := ∏ α ∈ t, (L α + MvPolynomial.C (c α))
    set P₀ := ∏ α ∈ t, L α
    have hdecomp : (L a + MvPolynomial.C (c a)) * P₁ - L a * P₀ =
        L a * (P₁ - P₀) + MvPolynomial.C (c a) * P₁ := by ring
    rw [hdecomp] at hd
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hd₁ | hd₂
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd₁
      obtain ⟨uv, huv_mem, huv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd₁
      rcases uv with ⟨u, v⟩
      rw [Finset.mem_antidiagonal] at huv_mem
      have hu : u.degree ≤ 1 :=
        (MvPolynomial.le_totalDegree
          (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul huv_ne))).trans ha
      have hv : v.degree < #t :=
        hsupp v (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul huv_ne))
      have hdeg : d.degree = u.degree + v.degree := by
        rw [← huv_mem, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
        simp [Finset.sum_add_distrib]
      omega
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hd₂
      have hdP₁ : d ∈ P₁.support :=
        MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hd₂)
      have hle : d.degree ≤ #t := (MvPolynomial.le_totalDegree hdP₁).trans htdeg
      omega

private lemma offDiag_univ_eq_biUnion (m : ℕ) :
    (Finset.univ : Finset (Fin m)).offDiag =
      Finset.univ.biUnion (fun i : Fin m ↦
        (Finset.univ.erase i).map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
  ext ⟨i, j⟩
  simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, and_true, Finset.mem_biUnion,
    Finset.mem_map, Finset.mem_erase]
  constructor
  · intro hij
    exact ⟨i, j, hij.symm, rfl⟩
  · rintro ⟨i', j', hji, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact hji.symm

private lemma offDiag_fibers_pairwiseDisjoint (m : ℕ) :
    ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun i : Fin m ↦
      (Finset.univ.erase i).map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
  intro i _ i' _ hii'
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  rcases Finset.mem_map.mp hp₁ with ⟨j₁, -, rfl⟩
  rcases Finset.mem_map.mp hp₂ with ⟨j₂, -, heq⟩
  exact hii' (Prod.mk.inj heq).1.symm

private lemma prod_offDiag_univ_eq {M : Type*} [CommMonoid M] {m : ℕ}
    (f : Fin m → Fin m → M) :
    (∏ p ∈ (Finset.univ : Finset (Fin m)).offDiag, f p.1 p.2) =
      ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, f i j := by
  rw [offDiag_univ_eq_biUnion m, Finset.prod_biUnion (offDiag_fibers_pairwiseDisjoint m)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_map]
  rfl

private lemma card_offDiag_univ (m : ℕ) :
    #((Finset.univ : Finset (Fin m)).offDiag) = (m - 1) * m := by
  rw [offDiag_univ_eq_biUnion m, Finset.card_biUnion (offDiag_fibers_pairwiseDisjoint m)]
  simp [Finset.card_erase_of_mem, Nat.mul_comm]

/-- **Additive Latin Transversal Theorem over Integral Domains** (Dasgupta, Károlyi, Serra, and
Szegedy, 2001, extending Alon, 2000): over any commutative domain `F` in which `(m ! : F) ≠ 0`,
every `m`-element subset `X : Finset F` and every tuple `r : Fin m → F` (with repetitions allowed)
admit an enumeration `x : Fin m → F` of `X` whose shifted sums `i ↦ x i + r i` are also pairwise
distinct. -/
theorem exists_numbering_inj_add_of_factorial_ne_zero {F : Type*} [CommRing F] [IsDomain F]
    [DecidableEq F] {m : ℕ} (hm : (m ! : F) ≠ 0) (X : Finset F) (hX : #X = m)
    (r : Fin m → F) :
    ∃ x : Fin m → F, Function.Injective x ∧ (∀ i, x i ∈ X) ∧ Finset.univ.image x = X ∧
      Function.Injective (fun i ↦ x i + r i) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, fun i ↦ Fin.elim0 i⟩
    rw [Finset.card_eq_zero.mp hX]
    simp
  · let U : Finset (Fin m × Fin m) := (Finset.univ : Finset (Fin m)).offDiag
    let L : Fin m × Fin m → MvPolynomial (Fin m) F :=
      fun p ↦ MvPolynomial.X p.2 - MvPolynomial.X p.1
    let c : Fin m × Fin m → F := fun p ↦ if p.1 < p.2 then 0 else r p.2 - r p.1
    let P : MvPolynomial (Fin m) F := ∏ p ∈ U, (L p + MvPolynomial.C (c p))
    let t : Fin m →₀ ℕ := MvPolynomial.dysonExp (fun _ : Fin m ↦ 1)
    have hcardU : #U = (m - 1) * m := card_offDiag_univ m
    have ht_deg : t.degree = #U := by
      rw [MvPolynomial.degree_dysonExp, hcardU]
      simp
    rcases prod_add_C_totalDegree_and_support U L c
        (fun p _ ↦ totalDegree_X_sub_X_le_one p.1 p.2) with ⟨hP_tdeg, hP_supp⟩
    have hP₀ : (∏ p ∈ U, L p) = MvPolynomial.dysonPoly (R := F) (fun _ : Fin m ↦ 1) := by
      rw [prod_offDiag_univ_eq (fun i j ↦ MvPolynomial.X j - MvPolynomial.X i),
        MvPolynomial.dysonPoly_def]
      simp
    have hdiff_zero : (P - ∏ p ∈ U, L p).coeff t = 0 := by
      by_contra hne
      have hlt := hP_supp t (MvPolynomial.mem_support_iff.mpr hne)
      omega
    have hP_coeff : P.coeff t = (m ! : F) := by
      have heq : P.coeff t = (∏ p ∈ U, L p).coeff t :=
        sub_eq_zero.mp (by rwa [MvPolynomial.coeff_sub] at hdiff_zero)
      have hmult : Nat.multinomial (Finset.univ : Finset (Fin m)) (fun _ ↦ 1) = m ! := by
        simp [Nat.multinomial]
      rw [heq, hP₀, MvPolynomial.coeff_dysonExp_dysonPoly, hmult]
    have hP_coeff_ne : P.coeff t ≠ 0 := hP_coeff ▸ hm
    have hP_deg_eq : P.totalDegree = t.degree := by
      refine le_antisymm (ht_deg ▸ hP_tdeg) ?_
      exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hP_coeff_ne)
    obtain ⟨x, hxX, hx_eval⟩ :=
      MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero P t hP_coeff_ne hP_deg_eq
        (fun _ ↦ X) (fun i ↦ by
          rw [hX, MvPolynomial.dysonExp_apply]
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          omega)
    have hfac_ne : ∀ {i j : Fin m}, i ≠ j →
        x j - x i + (if i < j then 0 else r j - r i) ≠ 0 := fun {i j} hij hzero ↦ by
      have hp_mem : (i, j) ∈ U := by simp [U, Finset.mem_offDiag, hij]
      rw [MvPolynomial.eval_prod] at hx_eval
      refine hx_eval (Finset.prod_eq_zero hp_mem ?_)
      simpa [L, c] using hzero
    have hx_inj : Function.Injective x := fun i j hij_eq ↦ by
      by_contra! hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hfac_ne hij (by simp [hlt, hij_eq])
      · exact hfac_ne hij.symm (by simp [hgt, hij_eq])
    have hxr_inj : Function.Injective (fun i ↦ x i + r i) := fun i j hij_eq ↦ by
      by_contra! hij
      have hsub : ∀ {u v : Fin m}, x u + r u = x v + r v → x v - x u + (r v - r u) = 0 :=
        fun h ↦ by linear_combination -h
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hnot : ¬ j < i := asymm hlt
        exact hfac_ne hij.symm (by simp [hnot, hsub hij_eq.symm])
      · have hnot : ¬ i < j := asymm hgt
        exact hfac_ne hij (by simp [hnot, hsub hij_eq])
    have himg : Finset.univ.image x = X := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i _ ↦ hxX i) ?_
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin, hX]
    exact ⟨x, hx_inj, hxX, himg, hxr_inj⟩

end IntegralDomain

section ElementaryAbelianAndPrimePower

private lemma prime_not_dvd_factorial {p m : ℕ} (hp : p.Prime) (hm : m < p) : ¬ p ∣ m ! := by
  induction m with
  | zero => exact hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have hle := Nat.le_of_dvd (Nat.succ_pos n) h1
      omega
    · exact ih (by omega) h2

private lemma exists_numbering_of_subsingleton {G : Type*} [AddCommGroup G] [DecidableEq G]
    [Subsingleton G] {m : ℕ} (X : Finset G) (hX : #X = m) (r : Fin m → G) :
    ∃ x : Fin m → G, Function.Injective x ∧ (∀ i, x i ∈ X) ∧ Finset.univ.image x = X ∧
      Function.Injective (fun i ↦ x i + r i) := by
  have hm_le : m ≤ 1 := by
    have hcard : #X ≤ 1 := Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
    omega
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, fun i ↦ Fin.elim0 i⟩
    rw [Finset.card_eq_zero.mp hX]
    simp
  · obtain rfl : m = 1 := by omega
    obtain ⟨g, hg⟩ := Finset.card_pos.mp (hX ▸ hm_pos)
    refine ⟨fun _ ↦ g, fun i j _ ↦ Subsingleton.elim i j, fun _ ↦ hg, ?_,
      fun i j _ ↦ Subsingleton.elim i j⟩
    ext y
    simp [Subsingleton.elim y g, hg]

/-- **Additive Latin Transversal Theorem for Elementary Abelian `p`-Groups** (Alon, 2000;
Dasgupta, Károlyi, Serra, and Szegedy, 2001): if `p` is prime and `m < p`, then every `m`-element
subset `X` of `(Fin a → ZMod p)` and every tuple `r : Fin m → (Fin a → ZMod p)` admit an
enumeration `x : Fin m → (Fin a → ZMod p)` of `X` whose shifted sums `i ↦ x i + r i` are pairwise
distinct. -/
theorem exists_numbering_inj_add_pi_zmod_prime {p a m : ℕ} [Fact p.Prime] (hm : m < p)
    (X : Finset (Fin a → ZMod p)) (hX : #X = m) (r : Fin m → (Fin a → ZMod p)) :
    ∃ x : Fin m → (Fin a → ZMod p),
      Function.Injective x ∧ (∀ i, x i ∈ X) ∧ Finset.univ.image x = X ∧
        Function.Injective (fun i ↦ x i + r i) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact exists_numbering_of_subsingleton X hX r
  · classical
    have hfin : Module.finrank (ZMod p) (Fin a → ZMod p) =
        Module.finrank (ZMod p) (GaloisField p a) := by
      rw [Module.finrank_fin_fun, GaloisField.finrank p ha]
    let e : (Fin a → ZMod p) ≃ₗ[ZMod p] GaloisField p a :=
      LinearEquiv.ofFinrankEq (Fin a → ZMod p) (GaloisField p a) hfin
    have hfac_zmod : (m ! : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact prime_not_dvd_factorial (Fact.out : p.Prime) hm
    have hfac : (m ! : GaloisField p a) ≠ 0 := by
      rw [← map_natCast (algebraMap (ZMod p) (GaloisField p a)) (m !)]
      exact (map_ne_zero_iff _ (algebraMap (ZMod p) (GaloisField p a)).injective).mpr hfac_zmod
    let X' : Finset (GaloisField p a) := X.image e
    have hX' : #X' = m := by
      rw [Finset.card_image_of_injective X e.injective, hX]
    obtain ⟨y, hy_inj, hyX', -, hyr_inj⟩ :=
      exists_numbering_inj_add_of_factorial_ne_zero hfac X' hX' (fun i ↦ e (r i))
    let x : Fin m → (Fin a → ZMod p) := fun i ↦ e.symm (y i)
    have hx_inj : Function.Injective x := e.symm.injective.comp hy_inj
    have hxX : ∀ i : Fin m, x i ∈ X := fun i ↦ by
      rcases Finset.mem_image.mp (hyX' i) with ⟨g, hgX, hge⟩
      simpa [x, ← hge] using hgX
    have himg : Finset.univ.image x = X := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i _ ↦ hxX i) ?_
      rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin, hX]
    have hxr_inj : Function.Injective (fun i ↦ x i + r i) := fun i j hij ↦ by
      apply hyr_inj
      have he : e (x i + r i) = e (x j + r j) := congr_arg e hij
      simpa [x, map_add] using he
    exact ⟨x, hx_inj, hxX, himg, hxr_inj⟩

private lemma totalDegree_C_mul_X_sub_le_one {R σ : Type*} [CommRing R] (a b : R) (i j : σ) :
    (MvPolynomial.C b * MvPolynomial.X j - MvPolynomial.C a * MvPolynomial.X i :
      MvPolynomial σ R).totalDegree ≤ 1 := by
  have hterm : ∀ (c : R) (k : σ),
      (MvPolynomial.C c * MvPolynomial.X k : MvPolynomial σ R).totalDegree ≤ 1 := fun c k ↦ by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hc : (MvPolynomial.C c : MvPolynomial σ R).totalDegree = 0 :=
      MvPolynomial.totalDegree_C c
    have hk := totalDegree_X_le_one (R := R) k
    omega
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hterm b j) (hterm a i))

private lemma sum_card_Ioi_fin_mul_two (m : ℕ) :
    2 * ∑ i : Fin m, #(Finset.Ioi i) = m * (m - 1) := by
  have huniv : ∀ i : Fin m, #(Finset.Iio i) + #(Finset.Ioi i) = m - 1 := fun i ↦ by
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) :=
      Finset.disjoint_left.mpr fun _ hj₁ hj₂ ↦
        lt_asymm (Finset.mem_Iio.mp hj₁) (Finset.mem_Ioi.mp hj₂)
    have hunion : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt]
    have hc := congr_arg Finset.card hunion
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj] at hc
    exact hc.symm
  have hsymm : ∑ i : Fin m, #(Finset.Iio i) = ∑ i : Fin m, #(Finset.Ioi i) := by
    simp_rw [Finset.card_eq_sum_ones]
    exact Finset.sum_comm' fun _ _ ↦ by simp
  have hsum : ∑ i : Fin m, (#(Finset.Iio i) + #(Finset.Ioi i)) = ∑ _ : Fin m, (m - 1) :=
    Finset.sum_congr rfl fun i _ ↦ huniv i
  rw [Finset.sum_add_distrib, hsymm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

private lemma prod_C_mul_X_pow_eq_monomial {R : Type*} [CommRing R] {m : ℕ}
    (b : Fin m → R) (e : Fin m → ℕ) :
    (∏ k : Fin m, (MvPolynomial.C (b k) * MvPolynomial.X k : MvPolynomial (Fin m) R) ^ e k) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) (∏ k : Fin m, b k ^ e k) := by
  have hgen : ∀ s : Finset (Fin m),
      (∏ k ∈ s, (MvPolynomial.C (b k) * MvPolynomial.X k : MvPolynomial (Fin m) R) ^ e k) =
        MvPolynomial.monomial (∑ k ∈ s, Finsupp.single k (e k))
          (∏ k ∈ s, b k ^ e k) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k t hkt ih =>
      have hfac : (MvPolynomial.C (b k) * MvPolynomial.X k : MvPolynomial (Fin m) R) ^ e k =
          MvPolynomial.monomial (Finsupp.single k (e k)) (b k ^ e k) := by
        rw [mul_pow, ← map_pow, MvPolynomial.C_mul_X_pow_eq_monomial]
      rw [Finset.prod_cons, Finset.sum_cons, Finset.prod_cons, hfac, ih,
        MvPolynomial.monomial_mul_monomial]
  have happly : ∀ (s : Finset (Fin m)) (j : Fin m),
      (∑ k ∈ s, Finsupp.single k (e k)) j = if j ∈ s then e j else 0 := fun s j ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k t hkt ih =>
      rw [Finset.sum_cons, Finsupp.add_apply, ih]
      rcases eq_or_ne j k with rfl | hjk
      · simp [hkt]
      · simp [hjk]
  have hsum : (∑ k : Fin m, Finsupp.single k (e k)) = Finsupp.equivFunOnFinite.symm e := by
    ext j
    simp [happly]
  simpa [hsum] using hgen Finset.univ

private lemma vandermonde_mul_scaled_vandermonde_coeff {R : Type*} [CommRing R] {m : ℕ}
    (b : Fin m → R) :
    let Q₁ : MvPolynomial (Fin m) R :=
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)
    let Q₂ : MvPolynomial (Fin m) R :=
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
        (MvPolynomial.C (b j) * MvPolynomial.X j - MvPolynomial.C (b i) * MvPolynomial.X i)
    let t : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : Fin m ↦ m - 1)
    (Q₁ * Q₂).totalDegree ≤ m * (m - 1) ∧
      (Q₁ * Q₂).coeff t =
        ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : R) *
          ∑ τ : Equiv.Perm (Fin m), ∏ k : Fin m, b k ^ (τ k : ℕ) := by
  classical
  intro Q₁ Q₂ t
  have hdeg₁ : Q₁.totalDegree ≤ ∑ i : Fin m, #(Finset.Ioi i) := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ j ∈ Finset.Ioi i,
          (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin m) R).totalDegree
        ≤ ∑ _j ∈ Finset.Ioi i, 1 :=
          Finset.sum_le_sum fun j _ ↦ totalDegree_X_sub_X_le_one i j
      _ = #(Finset.Ioi i) := by simp
  have hdeg₂ : Q₂.totalDegree ≤ ∑ i : Fin m, #(Finset.Ioi i) := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ j ∈ Finset.Ioi i,
          (MvPolynomial.C (b j) * MvPolynomial.X j -
            MvPolynomial.C (b i) * MvPolynomial.X i : MvPolynomial (Fin m) R).totalDegree
        ≤ ∑ _j ∈ Finset.Ioi i, 1 :=
          Finset.sum_le_sum fun j _ ↦ totalDegree_C_mul_X_sub_le_one (b i) (b j) i j
      _ = #(Finset.Ioi i) := by simp
  have htdeg : (Q₁ * Q₂).totalDegree ≤ m * (m - 1) := by
    have hmul := MvPolynomial.totalDegree_mul Q₁ Q₂
    have h2 := sum_card_Ioi_fin_mul_two m
    omega
  refine ⟨htdeg, ?_⟩
  let u : Equiv.Perm (Fin m) → (Fin m →₀ ℕ) := fun σ ↦
    Finsupp.equivFunOnFinite.symm (fun k ↦ (σ k : ℕ))
  have hdet_monomial : ∀ d : Fin m → R,
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
          (MvPolynomial.C (d j) * MvPolynomial.X j -
            MvPolynomial.C (d i) * MvPolynomial.X i : MvPolynomial (Fin m) R)) =
        ∑ τ : Equiv.Perm (Fin m),
          MvPolynomial.monomial (u τ)
            (((Equiv.Perm.sign τ : ℤ) : R) * ∏ k : Fin m, d k ^ (τ k : ℕ)) := fun d ↦ by
    rw [← Matrix.det_vandermonde
      (fun i : Fin m ↦ (MvPolynomial.C (d i) * MvPolynomial.X i : MvPolynomial (Fin m) R)),
      Matrix.det_apply']
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Matrix.vandermonde_apply]
    have hreindex :
        (∏ i : Fin m,
          (MvPolynomial.C (d (τ⁻¹ i)) * MvPolynomial.X (τ⁻¹ i) :
            MvPolynomial (Fin m) R) ^ (i : ℕ)) =
        ∏ k : Fin m,
          (MvPolynomial.C (d k) * MvPolynomial.X k : MvPolynomial (Fin m) R) ^ (τ k : ℕ) := by
      rw [← Equiv.prod_comp τ]
      simp
    rw [hreindex, prod_C_mul_X_pow_eq_monomial d (fun k ↦ (τ k : ℕ)),
      ← map_intCast (MvPolynomial.C (R := R) (σ := Fin m)) (Equiv.Perm.sign τ : ℤ),
      MvPolynomial.C_mul_monomial]
  have hQ₁_sum : Q₁ =
      ∑ σ : Equiv.Perm (Fin m), MvPolynomial.monomial (u σ) ((Equiv.Perm.sign σ : ℤ) : R) := by
    have h1 := hdet_monomial (fun _ : Fin m ↦ (1 : R))
    simpa only [map_one, one_mul, one_pow, Finset.prod_const_one, mul_one] using h1
  have hQ₂_sum : Q₂ =
      ∑ τ : Equiv.Perm (Fin m),
        MvPolynomial.monomial (u τ)
          (((Equiv.Perm.sign τ : ℤ) : R) * ∏ k : Fin m, b k ^ (τ k : ℕ)) :=
    hdet_monomial b
  rw [hQ₁_sum, hQ₂_sum, Finset.sum_mul_sum, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
  rw [Finset.sum_comm]
  have hinner : ∀ τ : Equiv.Perm (Fin m),
      (∑ σ : Equiv.Perm (Fin m),
        if u σ + u τ = t then
          ((Equiv.Perm.sign σ : ℤ) : R) *
            (((Equiv.Perm.sign τ : ℤ) : R) * ∏ k : Fin m, b k ^ (τ k : ℕ))
        else 0) =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : R) *
        ∏ k : Fin m, b k ^ (τ k : ℕ) := fun τ ↦ by
    have hu_iff : ∀ σ : Equiv.Perm (Fin m), u σ + u τ = t ↔ σ = τ.trans Fin.revPerm := fun σ ↦ by
      constructor
      · intro h
        ext k
        have hk := DFunLike.congr_fun h k
        simp only [u, t, Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply] at hk
        simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
        omega
      · rintro rfl
        ext k
        simp only [u, t, Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
          Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
        have hlt : (τ k : ℕ) < m := (τ k).2
        omega
    simp_rw [hu_iff]
    rw [Finset.sum_ite_eq' Finset.univ (τ.trans Fin.revPerm)]
    simp only [Finset.mem_univ, ↓reduceIte, Equiv.Perm.sign_trans]
    have hsign_sq : ((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    push_cast
    calc
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : R) *
          ((Equiv.Perm.sign τ : ℤ) : R) *
          (((Equiv.Perm.sign τ : ℤ) : R) * ∏ k : Fin m, b k ^ (τ k : ℕ))
        = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : R) *
            (((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) *
            ∏ k : Fin m, b k ^ (τ k : ℕ) := by ring
      _ = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : R) *
            ∏ k : Fin m, b k ^ (τ k : ℕ) := by rw [hsign_sq, mul_one]
  simp_rw [hinner, ← Finset.mul_sum]

private lemma dvd_int_of_dvd_map_rat {Φ F : Polynomial ℤ} (hΦ : Φ.Monic)
    (hdvd : Φ.map (Int.castRingHom ℚ) ∣ F.map (Int.castRingHom ℚ)) : Φ ∣ F := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hΦ]
  by_contra hrem
  have hdiv := Polynomial.modByMonic_add_div F Φ
  have hmap_div := congr_arg (Polynomial.map (Int.castRingHom ℚ)) hdiv
  rw [Polynomial.map_add, Polynomial.map_mul] at hmap_div
  have hdvd_rem : Φ.map (Int.castRingHom ℚ) ∣ (F %ₘ Φ).map (Int.castRingHom ℚ) := by
    have hsub : (F %ₘ Φ).map (Int.castRingHom ℚ) =
        F.map (Int.castRingHom ℚ) -
          Φ.map (Int.castRingHom ℚ) * (F /ₘ Φ).map (Int.castRingHom ℚ) := by
      linear_combination hmap_div
    rw [hsub]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  have hrem_q : (F %ₘ Φ).map (Int.castRingHom ℚ) ≠ 0 := fun h0 ↦
    hrem (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
  have hdeg_le := Polynomial.degree_le_of_dvd hdvd_rem hrem_q
  rw [Polynomial.degree_map_eq_of_injective Int.cast_injective,
    Polynomial.degree_map_eq_of_injective Int.cast_injective] at hdeg_le
  exact not_lt_of_ge hdeg_le (Polynomial.degree_modByMonic_lt F hΦ)

private lemma perm_root_of_unity_sum_ne_zero {p k m : ℕ} [Fact p.Prime] (hm : m < p)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) (c : Fin m → ℕ) :
    (∑ τ : Equiv.Perm (Fin m), ∏ i : Fin m, (ζ ^ c i) ^ (τ i : ℕ)) ≠ 0 := by
  intro hsum
  have hq_pos : 0 < p ^ (k + 1) := pow_pos (Fact.out : p.Prime).pos (k + 1)
  let F : Polynomial ℤ :=
    ∑ τ : Equiv.Perm (Fin m), ∏ i : Fin m, Polynomial.X ^ (c i * (τ i : ℕ))
  have haeval_q : Polynomial.aeval ζ (F.map (Int.castRingHom ℚ)) = 0 := by
    have hmap : F.map (Int.castRingHom ℚ) =
        ∑ τ : Equiv.Perm (Fin m),
          ∏ i : Fin m, (Polynomial.X : Polynomial ℚ) ^ (c i * (τ i : ℕ)) := by
      simp only [F, Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_pow,
        Polynomial.map_X]
    rw [hmap, map_sum]
    have hterm : ∀ τ : Equiv.Perm (Fin m),
        Polynomial.aeval ζ (∏ i : Fin m, (Polynomial.X : Polynomial ℚ) ^ (c i * (τ i : ℕ))) =
          ∏ i : Fin m, (ζ ^ c i) ^ (τ i : ℕ) := fun τ ↦ by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, Polynomial.aeval_X, pow_mul]
    simp_rw [hterm]
    exact hsum
  have hmin : Polynomial.cyclotomic (p ^ (k + 1)) ℚ = minpoly ℚ ζ :=
    Polynomial.cyclotomic_eq_minpoly_rat hζ hq_pos
  have hdvd_q : (Polynomial.cyclotomic (p ^ (k + 1)) ℤ).map (Int.castRingHom ℚ) ∣
      F.map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_cyclotomic, hmin]
    exact minpoly.dvd ℚ ζ haeval_q
  have hdvd_z : Polynomial.cyclotomic (p ^ (k + 1)) ℤ ∣ F :=
    dvd_int_of_dvd_map_rat (Polynomial.cyclotomic.monic (p ^ (k + 1)) ℤ) hdvd_q
  obtain ⟨G, hFG⟩ := hdvd_z
  have heval1 : (Polynomial.cyclotomic (p ^ (k + 1)) ℤ).eval 1 ∣ F.eval 1 :=
    ⟨G.eval 1, by rw [hFG, Polynomial.eval_mul]⟩
  rw [Polynomial.eval_one_cyclotomic_prime_pow k] at heval1
  have hFeval1 : F.eval 1 = (m ! : ℤ) := by
    simp [F, Polynomial.eval_finsetSum, Polynomial.eval_prod, Fintype.card_perm]
  rw [hFeval1] at heval1
  have hdvd_nat : p ∣ m ! := Int.ofNat_dvd.mp heval1
  exact prime_not_dvd_factorial (Fact.out : p.Prime) hm hdvd_nat

/-- **Additive Latin Transversal Theorem for Prime-Power Cyclic Groups** (Dasgupta, Károlyi, Serra,
and Szegedy, 2001): if `p` is prime and `m < p`, then for every `a : ℕ`, every `m`-element subset
`X` of `ZMod (p ^ a)` and every tuple `r : Fin m → ZMod (p ^ a)` admit an enumeration
`x : Fin m → ZMod (p ^ a)` of `X` whose shifted sums `i ↦ x i + r i` are pairwise distinct. -/
theorem exists_numbering_inj_add_zmod_prime_pow {p a m : ℕ} [Fact p.Prime] (hm : m < p)
    (X : Finset (ZMod (p ^ a))) (hX : #X = m) (r : Fin m → ZMod (p ^ a)) :
    ∃ x : Fin m → ZMod (p ^ a),
      Function.Injective x ∧ (∀ i, x i ∈ X) ∧ Finset.univ.image x = X ∧
        Function.Injective (fun i ↦ x i + r i) := by
  rcases a with _ | k
  · let _ : Subsingleton (ZMod (p ^ 0)) := by
      change Subsingleton (ZMod 1)
      infer_instance
    exact exists_numbering_of_subsingleton X hX r
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, fun i ↦ Fin.elim0 i⟩
      rw [Finset.card_eq_zero.mp hX]
      simp
    · classical
      let q : ℕ := p ^ (k + 1)
      have hq_pos : 0 < q := pow_pos (Fact.out : p.Prime).pos (k + 1)
      have hq0 : q ≠ 0 := hq_pos.ne'
      let _ : NeZero q := ⟨hq0⟩
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)
      have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq0
      let ψ : ZMod q → ℂ := fun g ↦ ζ ^ g.val
      have hψ_inj : Function.Injective ψ := fun g₁ g₂ hg ↦ by
        apply ZMod.val_injective q
        exact hζ.pow_inj (ZMod.val_lt g₁) (ZMod.val_lt g₂) hg
      have hψ_add : ∀ g h : ZMod q, ψ (g + h) = ψ g * ψ h := fun g h ↦ by
        dsimp only [ψ]
        rw [← pow_add, ZMod.val_add]
        have hmod := (Nat.div_add_mod (g.val + h.val) q).symm
        conv_rhs => rw [hmod, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      let b : Fin m → ℂ := fun i ↦ ψ (r i)
      let Q₁ : MvPolynomial (Fin m) ℂ :=
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)
      let Q₂ : MvPolynomial (Fin m) ℂ :=
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
          (MvPolynomial.C (b j) * MvPolynomial.X j - MvPolynomial.C (b i) * MvPolynomial.X i)
      let Q : MvPolynomial (Fin m) ℂ := Q₁ * Q₂
      let t : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : Fin m ↦ m - 1)
      rcases vandermonde_mul_scaled_vandermonde_coeff b with ⟨hQ_tdeg, hQ_coeff⟩
      have hsign_ne : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : ℂ) ≠ 0 := by
        norm_cast
        exact Units.ne_zero _
      have hsum_ne : (∑ τ : Equiv.Perm (Fin m), ∏ i : Fin m, b i ^ (τ i : ℕ)) ≠ 0 :=
        perm_root_of_unity_sum_ne_zero hm hζ (fun i ↦ (r i).val)
      have hQ_coeff_ne : Q.coeff t ≠ 0 := by
        dsimp only [Q, Q₁, Q₂, t]
        rw [hQ_coeff]
        exact mul_ne_zero hsign_ne hsum_ne
      have ht_deg : t.degree = m * (m - 1) := by
        rw [Finsupp.degree_eq_sum]
        simp [t]
      have hQ_deg_eq : Q.totalDegree = t.degree := by
        refine le_antisymm (ht_deg ▸ hQ_tdeg) ?_
        exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hQ_coeff_ne)
      let S : Finset ℂ := X.image ψ
      have hS_card : #S = m := by
        rw [Finset.card_image_of_injective X hψ_inj, hX]
      obtain ⟨y, hyS, hy_eval⟩ :=
        MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero Q t hQ_coeff_ne hQ_deg_eq
          (fun _ ↦ S) (fun i ↦ by
            simp only [t, Finsupp.equivFunOnFinite_symm_apply_apply, hS_card]
            omega)
      have hex : ∀ i : Fin m, ∃ g ∈ X, ψ g = y i := fun i ↦ Finset.mem_image.mp (hyS i)
      choose x hxX hψx using hex
      rw [MvPolynomial.eval_mul] at hy_eval
      have hyQ₁ : MvPolynomial.eval y Q₁ ≠ 0 := left_ne_zero_of_mul hy_eval
      have hyQ₂ : MvPolynomial.eval y Q₂ ≠ 0 := right_ne_zero_of_mul hy_eval
      have hx_lt_ne : ∀ {i j : Fin m}, i < j → x i ≠ x j := fun {i j} hij heq ↦ by
        rw [MvPolynomial.eval_prod] at hyQ₁
        refine hyQ₁ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
        rw [MvPolynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hij) ?_
        simp [← hψx i, ← hψx j, heq]
      have hx_inj : Function.Injective x := fun i j hij_eq ↦ by
        by_contra! hij
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hx_lt_ne hlt hij_eq
        · exact hx_lt_ne hgt hij_eq.symm
      have hxr_lt_ne : ∀ {i j : Fin m}, i < j → x i + r i ≠ x j + r j := fun {i j} hij heq ↦ by
        rw [MvPolynomial.eval_prod] at hyQ₂
        refine hyQ₂ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
        rw [MvPolynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hij) ?_
        have hmul_eq : b j * y j = b i * y i := by
          calc
            b j * y j = ψ (x j) * ψ (r j) := by rw [← hψx j, mul_comm]
            _ = ψ (x j + r j) := (hψ_add (x j) (r j)).symm
            _ = ψ (x i + r i) := by rw [heq]
            _ = ψ (x i) * ψ (r i) := hψ_add (x i) (r i)
            _ = b i * y i := by rw [← hψx i, mul_comm]
        simp [hmul_eq]
      have hxr_inj : Function.Injective (fun i ↦ x i + r i) := fun i j hij_eq ↦ by
        by_contra! hij
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hxr_lt_ne hlt hij_eq
        · exact hxr_lt_ne hgt hij_eq.symm
      have himg : Finset.univ.image x = X := by
        refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i _ ↦ hxX i) ?_
        rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin, hX]
      exact ⟨x, hx_inj, hxX, himg, hxr_inj⟩

end ElementaryAbelianAndPrimePower

section AlonSharpness

private lemma sum_ite_last_fin {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 1 ≤ m) (g : G) :
    (∑ i : Fin m, if i.1 + 1 = m then g else 0) = g := by
  let i₀ : Fin m := ⟨m - 1, by omega⟩
  rw [Finset.sum_eq_single i₀]
  · have hi₀ : i₀.1 + 1 = m := by dsimp [i₀]; omega
    simp [hi₀]
  · intro i _ hi
    have hne : i.1 + 1 ≠ m := fun h ↦ hi (Fin.ext (by dsimp [i₀]; omega))
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ i₀) hnot

/-- **Alon's Full-Group Sharpness Counterexample** (Alon, 2000): for every `m ≥ 2`, the shift tuple
`(0, …, 0, 1)` in `ZMod m` admits no bijection `x : Fin m → ZMod m` whose shifted sums
`i ↦ x i + (if i.1 + 1 = m then 1 else 0)` are pairwise distinct, showing that the hypothesis
`m < p` in `Finset.exists_numbering_inj_add_zmod_prime_pow` is sharp at `m = p`. -/
theorem not_exists_numbering_inj_add_univ_zmod {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∃ x : Fin m → ZMod m,
      Function.Injective x ∧
        Function.Injective (fun i : Fin m ↦ x i + if i.1 + 1 = m then 1 else 0) := by
  rintro ⟨x, hx_inj, hy_inj⟩
  let _ : NeZero m := ⟨by omega⟩
  let y : Fin m → ZMod m := fun i ↦ x i + if i.1 + 1 = m then 1 else 0
  have hx_univ : Finset.univ.image x = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin,
      ZMod.card]
  have hy_univ : Finset.univ.image y = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin,
      ZMod.card]
  have hsum_x : ∑ i : Fin m, x i = ∑ g : ZMod m, g := by
    rw [← hx_univ, Finset.sum_image (fun _ _ _ _ h ↦ hx_inj h)]
  have hsum_y : ∑ i : Fin m, y i = ∑ g : ZMod m, g := by
    rw [← hy_univ, Finset.sum_image (fun _ _ _ _ h ↦ hy_inj h)]
  have heq : ∑ i : Fin m, y i = ∑ i : Fin m, x i := hsum_y.trans hsum_x.symm
  dsimp only [y] at heq
  rw [Finset.sum_add_distrib, sum_ite_last_fin (by omega) (1 : ZMod m)] at heq
  have hone : (1 : ZMod m) = 0 := add_left_cancel (heq.trans (add_zero _).symm)
  have hval := congr_arg ZMod.val hone
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hval
  exact one_ne_zero hval

/-- **Alon's Proper-Subgroup Sharpness Counterexample** (Alon, 2000): for any `m ≥ 2` and `s ≥ 2`,
letting `H` be the `m`-element subgroup `{0, s, 2s, …, (m - 1)s}` of `ZMod (m * s)` and choosing
the shift tuple `(0, …, 0, s)` in `H`, no enumeration `x : Fin m → ZMod (m * s)` of `H` makes the
shifted sums `i ↦ x i + (if i.1 + 1 = m then s else 0)` pairwise distinct. -/
theorem not_exists_numbering_inj_add_subgroup_zmod {m s : ℕ} (hm : 2 ≤ m) (hs : 2 ≤ s) :
    ¬ ∃ x : Fin m → ZMod (m * s),
      Function.Injective x ∧
        (∀ i, x i ∈ (Finset.range m).image (fun k : ℕ ↦ ((k * s : ℕ) : ZMod (m * s)))) ∧
        Function.Injective
          (fun i : Fin m ↦ x i + if i.1 + 1 = m then (s : ZMod (m * s)) else 0) := by
  rintro ⟨x, hx_inj, hxH, hy_inj⟩
  let H : Finset (ZMod (m * s)) :=
    (Finset.range m).image (fun k : ℕ ↦ ((k * s : ℕ) : ZMod (m * s)))
  let y : Fin m → ZMod (m * s) :=
    fun i ↦ x i + if i.1 + 1 = m then (s : ZMod (m * s)) else 0
  have hH_card_le : #H ≤ m := by
    simpa [H] using Finset.card_image_le (s := Finset.range m)
  have hx_img : Finset.univ.image x = H := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i _ ↦ hxH i) ?_
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
    exact hH_card_le
  have hH_card : #H = m := by
    rw [← hx_img, Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  have hyH : ∀ i : Fin m, y i ∈ H := fun i ↦ by
    dsimp only [y]
    split_ifs with hlast
    · rcases Finset.mem_image.mp (hxH i) with ⟨k, hk_mem, hxk⟩
      rw [Finset.mem_range] at hk_mem
      rw [← hxk]
      rcases eq_or_ne (k + 1) m with hkm | hkm
      · refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        have hmul : (k * s : ℕ) + s = m * s := by
          calc
            k * s + s = (k + 1) * s := by ring
            _ = m * s := by rw [hkm]
        calc
          ((0 * s : ℕ) : ZMod (m * s)) = 0 := by simp
          _ = ((m * s : ℕ) : ZMod (m * s)) := (ZMod.natCast_self (m * s)).symm
          _ = (((k * s + s : ℕ)) : ZMod (m * s)) := by rw [hmul]
          _ = ((k * s : ℕ) : ZMod (m * s)) + (s : ZMod (m * s)) := by push_cast; rfl
      · refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hmul : (k + 1) * s = k * s + s := by ring
        rw [hmul]
        push_cast
        rfl
    · rw [add_zero]
      exact hxH i
  have hy_img : Finset.univ.image y = H := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun i _ ↦ hyH i) ?_
    rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin, hH_card]
  have hsum_x : ∑ i : Fin m, x i = ∑ g ∈ H, g := by
    rw [← hx_img, Finset.sum_image (fun _ _ _ _ h ↦ hx_inj h)]
  have hsum_y : ∑ i : Fin m, y i = ∑ g ∈ H, g := by
    rw [← hy_img, Finset.sum_image (fun _ _ _ _ h ↦ hy_inj h)]
  have heq : ∑ i : Fin m, y i = ∑ i : Fin m, x i := hsum_y.trans hsum_x.symm
  dsimp only [y] at heq
  rw [Finset.sum_add_distrib, sum_ite_last_fin (by omega) (s : ZMod (m * s))] at heq
  have hs_zero : (s : ZMod (m * s)) = 0 := add_left_cancel (heq.trans (add_zero _).symm)
  have hdvd : m * s ∣ s := (ZMod.natCast_eq_zero_iff s (m * s)).mp hs_zero
  have hle : m * s ≤ s := Nat.le_of_dvd (by omega) hdvd
  have hlt : s < m * s := by nlinarith
  omega

end AlonSharpness

end Finset

namespace AddCommGroup

universe u

section SpecialService

/-- For a shift tuple `r : Fin m → G` in an additive commutative group `G`, a tuple
`x : Fin m → G` is a *special service* for `r` if the `2m` group elements `x 0, …, x (m - 1)` and
`x 0 + r 0, …, x (m - 1) + r (m - 1)` are pairwise distinct. -/
def IsSpecialService {G : Type*} [AddCommGroup G] {m : ℕ} (r x : Fin m → G) : Prop :=
  Function.Injective x ∧ Function.Injective (fun i ↦ x i + r i) ∧ ∀ i j : Fin m, x i ≠ x j + r j

/-- Unfolding identity for `AddCommGroup.IsSpecialService`. -/
theorem isSpecialService_def {G : Type*} [AddCommGroup G] {m : ℕ} (r x : Fin m → G) :
    IsSpecialService r x =
      (Function.Injective x ∧ Function.Injective (fun i ↦ x i + r i) ∧
        ∀ i j : Fin m, x i ≠ x j + r j) := by
  rfl

theorem isSpecialService_iff {G : Type*} [AddCommGroup G] {m : ℕ} {r x : Fin m → G} :
    IsSpecialService r x ↔
      Function.Injective x ∧ Function.Injective (fun i ↦ x i + r i) ∧
        ∀ i j : Fin m, x i ≠ x j + r j := by
  rfl

/-- Every entry `r i` of a tuple admitting a special service is nonzero. -/
theorem IsSpecialService.r_ne_zero {G : Type*} [AddCommGroup G] {m : ℕ} {r x : Fin m → G}
    (h : IsSpecialService r x) (i : Fin m) : r i ≠ 0 := by
  intro hri
  exact h.2.2 i i (by simp [hri])

/-- Special services are invariant under simultaneous translation of all coordinates `x i` by a
constant `c : G`. -/
theorem IsSpecialService.add_const {G : Type*} [AddCommGroup G] {m : ℕ} {r x : Fin m → G}
    (h : IsSpecialService r x) (c : G) : IsSpecialService r (fun i ↦ x i + c) := by
  refine ⟨fun i j hij ↦ h.1 (add_right_cancel hij), fun i j hij ↦ h.2.1 ?_,
    fun i j hij ↦ h.2.2 i j ?_⟩
  · apply add_right_cancel (b := c)
    simpa [add_right_comm] using hij
  · apply add_right_cancel (b := c)
    simpa [add_right_comm] using hij

/-- The empty tuple `x : Fin 0 → G` is unconditionally a special service for `r : Fin 0 → G`. -/
theorem isSpecialService_zero {G : Type*} [AddCommGroup G] (r x : Fin 0 → G) :
    IsSpecialService r x :=
  ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- For `m = 1`, `x : Fin 1 → G` is a special service for `r : Fin 1 → G` if and only if
`r 0 ≠ 0`. -/
theorem isSpecialService_one {G : Type*} [AddCommGroup G] (r x : Fin 1 → G) :
    IsSpecialService r x ↔ r 0 ≠ 0 := by
  constructor
  · exact fun h ↦ h.r_ne_zero 0
  · intro hr0
    refine ⟨fun i j _ ↦ Subsingleton.elim i j, fun i j _ ↦ Subsingleton.elim i j,
      fun i j hij ↦ ?_⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at hij
    exact hr0 (add_left_cancel (hij.symm.trans (add_zero (x 0)).symm))

/-- The **Special Service Conjecture** for a specific finite additive commutative group `G`
(Hollmann, Khathuria, Riet, and Skachek, 2023): for every `m : ℕ` with `2 * m ≤ Fintype.card G - 1`
and every tuple `r : Fin m → G` of nonzero elements, there exists `x : Fin m → G` satisfying
`AddCommGroup.IsSpecialService r x`. -/
def SpecialServiceConjectureFor (G : Type*) [AddCommGroup G] [Fintype G] : Prop :=
  ∀ (m : ℕ), 2 * m ≤ Fintype.card G - 1 →
    ∀ r : Fin m → G, (∀ i : Fin m, r i ≠ 0) → ∃ x : Fin m → G, IsSpecialService r x

/-- Unfolding identity for `AddCommGroup.SpecialServiceConjectureFor`. -/
theorem specialServiceConjectureFor_def (G : Type*) [AddCommGroup G] [Fintype G] :
    SpecialServiceConjectureFor G =
      (∀ (m : ℕ), 2 * m ≤ Fintype.card G - 1 →
        ∀ r : Fin m → G, (∀ i : Fin m, r i ≠ 0) → ∃ x : Fin m → G, IsSpecialService r x) := by
  rfl

theorem specialServiceConjectureFor_iff {G : Type*} [AddCommGroup G] [Fintype G] :
    SpecialServiceConjectureFor G ↔
      ∀ (m : ℕ), 2 * m ≤ Fintype.card G - 1 →
        ∀ r : Fin m → G, (∀ i : Fin m, r i ≠ 0) → ∃ x : Fin m → G, IsSpecialService r x := by
  rfl

/-- **Special Service Conjecture** (Hollmann, Khathuria, Riet, and Skachek, 2023): every finite
additive commutative group `G` in universe `u` satisfies `SpecialServiceConjectureFor G`. -/
def SpecialServiceConjecture : Prop :=
  ∀ (G : Type u) [AddCommGroup G] [Fintype G], SpecialServiceConjectureFor G

/-- Unfolding identity for `AddCommGroup.SpecialServiceConjecture`. -/
theorem specialServiceConjecture_def :
    SpecialServiceConjecture.{u} =
      (∀ (G : Type u) [AddCommGroup G] [Fintype G], SpecialServiceConjectureFor G) := by
  rfl

theorem specialServiceConjecture_iff :
    SpecialServiceConjecture.{u} ↔
      ∀ (G : Type u) [AddCommGroup G] [Fintype G], SpecialServiceConjectureFor G := by
  rfl

/-- Every finite additive commutative group `G` of cardinality at most `4` unconditionally
satisfies `AddCommGroup.SpecialServiceConjectureFor G`. -/
theorem specialServiceConjectureFor_of_card_le_four {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : Fintype.card G ≤ 4) : SpecialServiceConjectureFor G := by
  rw [specialServiceConjectureFor_iff]
  intro m hm r hr
  have hm_le : m ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨Fin.elim0, isSpecialService_zero r Fin.elim0⟩
  · obtain rfl : m = 1 := by omega
    exact ⟨0, (isSpecialService_one r 0).mpr (hr 0)⟩

/-- Sharpness of the `2 * m ≤ Fintype.card G - 1` bound in `SpecialServiceConjectureFor`:
in `ZMod 4` at `m = 2` (`2 * m = Fintype.card (ZMod 4)`), the nonzero shift tuple
`fun i : Fin 2 ↦ if i = 0 then 1 else 2` admits no special service `x : Fin 2 → ZMod 4`. -/
theorem not_exists_isSpecialService_zmod_four :
    (∀ i : Fin 2, (if i = 0 then (1 : ZMod 4) else 2) ≠ 0) ∧
      ¬ ∃ x : Fin 2 → ZMod 4,
        IsSpecialService (fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 4) else 2) x := by
  refine ⟨by decide, ?_⟩
  rintro ⟨x, hx⟩
  rw [isSpecialService_iff] at hx
  revert hx
  revert x
  decide

end SpecialService

end AddCommGroup
