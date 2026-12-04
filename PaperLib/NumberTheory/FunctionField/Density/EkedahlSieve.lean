/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PaperLib.NumberTheory.FunctionField.Density.LocalToGlobal
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
/-!
# Ekedahl's Sieve over Holomorphy Rings of Global Function Fields

This module proves the Schwartz–Zippel root count bound for multivariate polynomials over
integral domains and establishes Ekedahl's sieve over holomorphy rings `holomorphyRing S` of
global function fields `F / k` over a finite constant field `k`: for any `d ≥ 1` and any pair
of polynomials `f, g ∈ (holomorphyRing S)[x₁, …, x_d]` that are coprime in `F[x₁, …, x_d]`,
the upper natural density of tuples `y ∈ (holomorphyRing S)^d` simultaneously annihilating `f`
and `g` modulo at least one place `P ∈ S` of degree `≥ t` tends to `0` as `t → ∞`.

## Main definitions

* `PaperLib.FunctionFieldDensity.commonRootBadSet`: the set of `d`-tuples in `holomorphyRing S`
  where two polynomials vanish simultaneously modulo at least one place in `placesOfDegreeGe S t`.

## Main results

* `PaperLib.MvPolynomial.card_roots_le_totalDegree_mul_pow`: integer cardinality form of the
  Schwartz–Zippel bound over an integral domain.
* `PaperLib.FunctionFieldDensity.ekedahl_tendsto_upperDensity_common_roots`: Ekedahl's sieve over
  holomorphy rings of global function fields (`upperDensity S d (commonRootBadSet S d f g t) → 0`
  as `t → ∞` for coprime `f, g` and `d ≥ 1`).
* `PaperLib.FunctionFieldDensity.ekedahl_tendsto_upperDensity_localTailSet_common_roots`:
  reformulation in terms of `localTailSet` for direct composition with Micheli's local-to-global
  principle.

## References

* T. Ekedahl, *An Infinite Version of the Chinese Remainder Theorem*, Comment. Math. Univ.
  St. Paul. (1991).
* B. Poonen, *Squarefree values of multivariable polynomials*, Duke Math. J. 118 (2003), 353-373,
  DOI `10.1215/s0012-7094-03-11826-8`.
* M. Rosen, *Number Theory in Function Fields*, GTM 210, Springer, 2002,
  DOI `10.1007/978-1-4757-6046-0`, ISBN `978-1-4419-2954-9`.
* R. Lidl and H. Niederreiter, *Finite Fields*, CUP, 1996, DOI `10.1017/cbo9780511525926`,
  ISBN `978-0-521-39231-0`.
-/
open Filter MeasureTheory Set Topology TauCeti
open scoped ENNReal BigOperators Polynomial nonZeroDivisors
namespace PaperLib.MvPolynomial
public section
/-- Cardinality form of the Schwartz–Zippel lemma over an integral domain `R`: for any nonempty
finite subset `L ⊆ R` and any nonzero polynomial `h ∈ R[x₁, …, x_m]` of total degree at most `M`,
the number of roots of `h` in `L^m` is at most `M * L.card ^ (m - 1)`. -/
theorem card_roots_le_totalDegree_mul_pow {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {m : ℕ} (L : Finset R) (hL : L.Nonempty) {h : _root_.MvPolynomial (Fin m) R} (hh : h ≠ 0)
    {M : ℕ} (hdeg : h.totalDegree ≤ M) :
    ((Fintype.piFinset fun _ : Fin m ↦ L).filter fun y ↦
        _root_.MvPolynomial.eval y h = 0).card ≤ M * L.card ^ (m - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hconst : h = _root_.MvPolynomial.C (h.coeff 0) := _root_.MvPolynomial.eq_C_of_isEmpty h
    have hc0 : h.coeff 0 ≠ 0 := fun hc ↦ hh (by rw [hconst, hc, map_zero])
    have hempty : ((Fintype.piFinset fun _ : Fin 0 ↦ L).filter fun y ↦
        _root_.MvPolynomial.eval y h = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro y _; rw [hconst, _root_.MvPolynomial.eval_C]
      exact hc0
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  · have hsz := _root_.MvPolynomial.schwartz_zippel_totalDegree hh L
    have hLpos : (0 : ℚ≥0) < (L.card : ℚ≥0) := by exact_mod_cast hL.card_pos
    have hpow : (L.card : ℚ≥0) ^ m = (L.card : ℚ≥0) * (L.card : ℚ≥0) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hdiv := mul_le_mul_of_nonneg_right hsz (pow_nonneg hLpos.le m)
    rw [div_mul_cancel₀ _ (pow_ne_zero m hLpos.ne'), hpow, ← mul_assoc,
      div_mul_cancel₀ _ hLpos.ne'] at hdiv
    exact (by exact_mod_cast hdiv : _ ≤ h.totalDegree * L.card ^ (m - 1)).trans
      (Nat.mul_le_mul_right _ hdeg)
end
end PaperLib.MvPolynomial
namespace PaperLib.FunctionFieldDensity
public section
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
/-! ### Part 1: Common-root locus modulo high-degree places -/
section CommonRootSet
/-- The set of `d`-tuples `y ∈ (holomorphyRing S)^d` where `f(y)` and `g(y)` both vanish modulo
`holomorphyCenterIdeal` for at least one place `P ∈ placesOfDegreeGe S t`. -/
@[expose] def commonRootBadSet (S : Set (Place k F)) (d : ℕ)
    (f g : MvPolynomial (Fin d) ↥(holomorphyRing S)) (t : ℕ) :
    Set (Fin d → ↥(holomorphyRing S)) :=
  {y | ∃ (P : Place k F) (hP : P ∈ placesOfDegreeGe S t),
    MvPolynomial.eval y f ∈ holomorphyCenterIdeal (placesOfDegreeGe_subset S t hP) ∧
    MvPolynomial.eval y g ∈ holomorphyCenterIdeal (placesOfDegreeGe_subset S t hP)}
/-- Unfolding lemma for `commonRootBadSet`. -/
theorem commonRootBadSet_def (S : Set (Place k F)) (d : ℕ)
    (f g : MvPolynomial (Fin d) ↥(holomorphyRing S)) (t : ℕ) :
    commonRootBadSet S d f g t = {y | ∃ (P : Place k F) (hP : P ∈ placesOfDegreeGe S t),
        MvPolynomial.eval y f ∈ holomorphyCenterIdeal (placesOfDegreeGe_subset S t hP) ∧
        MvPolynomial.eval y g ∈ holomorphyCenterIdeal (placesOfDegreeGe_subset S t hP)} := rfl
theorem mem_commonRootBadSet_iff {S : Set (Place k F)} {d : ℕ}
    {f g : MvPolynomial (Fin d) ↥(holomorphyRing S)} {t : ℕ}
    {y : Fin d → ↥(holomorphyRing S)} :
    y ∈ commonRootBadSet S d f g t ↔ ∃ (P : Place k F) (hP : P ∈ placesOfDegreeGe S t),
        MvPolynomial.eval y f ∈ holomorphyCenterIdeal (placesOfDegreeGe_subset S t hP) ∧
        MvPolynomial.eval y g ∈ holomorphyCenterIdeal (placesOfDegreeGe_subset S t hP) := Iff.rfl
/-- `commonRootBadSet S d f g` is antitone in the degree threshold `t`. -/
theorem commonRootBadSet_antitone (S : Set (Place k F)) (d : ℕ)
    (f g : MvPolynomial (Fin d) ↥(holomorphyRing S)) :
    Antitone (commonRootBadSet S d f g) := fun _ _ hle _ ⟨P, hP, hf, hg⟩ ↦
  ⟨P, placesOfDegreeGe_antitone S hle hP, hf, hg⟩
end CommonRootSet
/-! ### Part 2: Finiteness of prime divisors, denominator clearing, and base case `d = 1` -/
section Helpers
/-- Every global function field `F / k` is infinite. -/
private theorem infinite_of_isFunctionField (hF : IsFunctionField k F) : Infinite F := by
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  refine Infinite.of_injective (fun n : ℕ ↦ x ^ n) fun i j hij ↦ ?_; by_contra hne
  exact hx ⟨Polynomial.X ^ i - Polynomial.X ^ j, fun h0 ↦ by
    have hcoeff := congrArg (fun p : Polynomial k ↦ p.coeff i) h0
    simp [Polynomial.coeff_X_pow, hne] at hcoeff, by simp [hij]⟩
/-- Any nonzero element `c ∈ holomorphyRing S` belongs to `holomorphyCenterIdeal` for only
finitely many places `P ∈ S`, hence for no place in `placesOfDegreeGe S t` once `t` is large. -/
private theorem exists_deg_bound_notMem_holomorphyCenterIdeal
    (hF : IsFunctionField k F) {S : Set (Place k F)} {c : ↥(holomorphyRing S)} (hc : c ≠ 0) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ (P : Place k F) (hP : P ∈ placesOfDegreeGe S t),
      c ∉ holomorphyCenterIdeal (placesOfDegreeGe_subset S t hP) := by
  have hcF : (c : F) ≠ 0 := fun h ↦ hc (Subtype.ext h)
  let D : Divisor k F := Divisor.poles hF (Units.mk0 (c : F) hcF)
  have hD_nonneg : 0 ≤ D := Divisor.poles_nonneg hF _; have hcD : (c : F) ∈ riemannRochSpace D :=
    (poles_le_iff_mem_riemannRochSpace hF hD_nonneg _).mp le_rfl
  let B := (Divisor.degree D).toNat; refine ⟨B + 1, fun t ht P hP hmem ↦ ?_⟩
  have hord : (1 : ℤ) ≤ P.ord (c : F) := by
    have hpos := (P.valuation_lt_one_iff_ord_pos hcF).mp
      ((mem_holomorphyCenterIdeal_iff (placesOfDegreeGe_subset S t hP) c).mp hmem); omega
  have hsum := sum_degree_mul_ord_le_degree_of_mem_riemannRochSpace hF hD_nonneg hcF hcD
    (T := {P}) (fun Q hQ ↦ by rw [Finset.mem_singleton] at hQ; subst hQ; omega)
  simp only [Finset.sum_singleton] at hsum
  have hdeg_le : P.degree ≤ B := Int.ofNat_le.mp (by
    dsimp only [B]; rw [Int.toNat_of_nonneg (Divisor.degree_nonneg hD_nonneg)]; nlinarith)
  have hdeg_ge : t ≤ P.degree := (mem_placesOfDegreeGe_iff.mp hP).2; omega
/-- Any nonzero multivariate polynomial `H` over `holomorphyRing S` has at least one nonzero
coefficient, so its image under `holomorphyToResidueField` is nonzero for all large `t`. -/
private theorem exists_deg_bound_map_residueField_ne_zero
    (hF : IsFunctionField k F) {S : Set (Place k F)} {d : ℕ}
    {H : MvPolynomial (Fin d) ↥(holomorphyRing S)} (hH : H ≠ 0) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ (P : Place k F) (hP : P ∈ placesOfDegreeGe S t), MvPolynomial.map
        (holomorphyToResidueField (placesOfDegreeGe_subset S t hP)).toRingHom H ≠ 0 := by
  classical
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hH
  obtain ⟨t₀, ht₀⟩ := exists_deg_bound_notMem_holomorphyCenterIdeal hF
    (MvPolynomial.mem_support_iff.mp hm)
  refine ⟨t₀, fun t ht P hP hmap0 ↦ ht₀ t ht P hP ?_⟩
  rw [holomorphyCenterIdeal_def, RingHom.mem_ker]
  have h1 := congrArg (fun p : MvPolynomial (Fin d) P.ResidueField ↦ p.coeff m) hmap0
  rwa [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at h1
private theorem coeff_sum_monomial_mv {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ]
    (s : Finset (σ →₀ ℕ)) (f : (σ →₀ ℕ) → R) (m : σ →₀ ℕ) :
    (∑ i ∈ s, MvPolynomial.monomial i (f i)).coeff m = if m ∈ s then f m else 0 := by
  simp [MvPolynomial.coeff_monomial, eq_comm]
private theorem coeff_sum_monomial_poly {R : Type*} [Semiring R] (s : Finset ℕ) (f : ℕ → R)
    (j : ℕ) : (∑ i ∈ s, Polynomial.monomial i (f i)).coeff j = if j ∈ s then f j else 0 := by
  classical simp [Finsupp.single_apply, eq_comm]
private theorem totalDegree_map_le {R S' : Type*} [CommSemiring R] [CommSemiring S'] {σ : Type*}
    (f : R →+* S') (p : MvPolynomial σ R) : (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_le fun _ hm ↦ Finset.le_sup
    (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) (MvPolynomial.support_map_subset f p hm)
/-- Clearing `F`-denominators for a finite family of multivariate polynomials over `F` into
`holomorphyRing S`. -/
private theorem exists_clear_denom_mvPolynomial (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) {d : ℕ} {ι : Type*} [Finite ι]
    (u : ι → MvPolynomial (Fin d) F) :
    ∃ (α : ↥(holomorphyRing S)) (u' : ι → MvPolynomial (Fin d) ↥(holomorphyRing S)),
      α ≠ 0 ∧ ∀ i, MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) (u' i) =
        MvPolynomial.C (α : F) * u i := by
  classical
  have _ := Fintype.ofFinite ι; let _ : IsFractionRing ↥(holomorphyRing S) F :=
    isFractionRing_holomorphyRing hF ((Set.ne_univ_iff_exists_notMem S).mp hS_ne_univ)
  let s : Finset (ι × (Fin d →₀ ℕ)) :=
    Finset.univ.biUnion fun i ↦ (u i).support.image fun m ↦ (i, m)
  obtain ⟨⟨α, hα_nzd⟩, hmult⟩ := IsLocalization.exist_integer_multiples (↥(holomorphyRing S))⁰ s
    fun p : ι × (Fin d →₀ ℕ) ↦ (u p.1).coeff p.2
  choose c hc using fun (i : ι) (m : Fin d →₀ ℕ) ↦ (by
    by_cases hm : m ∈ (u i).support
    · obtain ⟨r, hr⟩ := hmult (i, m)
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩)
      exact ⟨r, by rw [hr, Algebra.smul_def]; rfl⟩
    · rw [MvPolynomial.notMem_support_iff] at hm; exact ⟨0, by simp [hm]⟩ :
    ∃ r : ↥(holomorphyRing S), algebraMap ↥(holomorphyRing S) F r = (α : F) * (u i).coeff m)
  refine ⟨α, fun i ↦ ∑ m ∈ (u i).support, MvPolynomial.monomial m (c i m),
    nonZeroDivisors.ne_zero hα_nzd, fun i ↦ ?_⟩
  ext m; rw [MvPolynomial.coeff_map, coeff_sum_monomial_mv, MvPolynomial.coeff_C_mul]
  split_ifs with hm; · exact hc i m
  · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero, map_zero]
/-- Clearing `F`-denominators for a finite family of univariate polynomials over
`MvPolynomial (Fin d) F` into `Polynomial (MvPolynomial (Fin d) ↥(holomorphyRing S))`. -/
private theorem exists_clear_denom_poly_mvPolynomial (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) {d : ℕ} {ι : Type*} [Finite ι]
    (P : ι → Polynomial (MvPolynomial (Fin d) F)) :
    ∃ (α : ↥(holomorphyRing S)) (P' : ι → Polynomial (MvPolynomial (Fin d) ↥(holomorphyRing S))),
      α ≠ 0 ∧ ∀ i, (P' i).map (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F)) =
          Polynomial.C (MvPolynomial.C (α : F)) * P i := by
  classical
  have _ := Fintype.ofFinite ι; let maxDeg := Finset.univ.sup fun i : ι ↦ (P i).natDegree
  obtain ⟨α, coeff', hα0, hclear⟩ := exists_clear_denom_mvPolynomial hF hS_ne_univ
    fun p : ι × Fin (maxDeg + 1) ↦ (P p.1).coeff p.2
  let getC : ι → ℕ → MvPolynomial (Fin d) ↥(holomorphyRing S) := fun i j ↦
    if hj : j < maxDeg + 1 then coeff' (i, ⟨j, hj⟩) else 0
  refine ⟨α, fun i ↦ ∑ j ∈ (P i).support, Polynomial.monomial j (getC i j), hα0, fun i ↦ ?_⟩
  ext j m; rw [Polynomial.coeff_map, coeff_sum_monomial_poly, Polynomial.coeff_C_mul]
  split_ifs with hj
  · have hj_lt : j < maxDeg + 1 := Nat.lt_succ_of_le
      ((Polynomial.le_natDegree_of_mem_supp j hj).trans
        (Finset.le_sup (f := fun i : ι ↦ (P i).natDegree) (Finset.mem_univ i)))
    simp only [getC, hj_lt, ↓reduceDIte]; rw [hclear (i, ⟨j, hj_lt⟩)]
  · rw [Polynomial.notMem_support_iff.mp hj, mul_zero, map_zero]
/-- Base case `d = 1` of Ekedahl's sieve: for coprime `f, g ∈ (holomorphyRing S)[x₀]`, the set
`commonRootBadSet S 1 f g t` is empty for all sufficiently large `t`. -/
private theorem ekedahl_base_one (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ)
    (f g : MvPolynomial (Fin 1) ↥(holomorphyRing S))
    (hcop : IsRelPrime (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) f)
      (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) g)) :
    Filter.Tendsto (fun t : ℕ ↦ upperDensity S 1 (commonRootBadSet S 1 f g t))
      Filter.atTop (𝓝 0) := by
  let ι := algebraMap ↥(holomorphyRing S) F
  let e : MvPolynomial (Fin 1) F ≃ₐ[F] Polynomial F := MvPolynomial.uniqueAlgEquiv F (Fin 1)
  have hrel_poly : IsRelPrime (e (MvPolynomial.map ι f)) (e (MvPolynomial.map ι g)) := fun d h1 h2 ↦
    (MulEquiv.isUnit_map e.symm.toMulEquiv).mp
      (hcop (by simpa using map_dvd e.symm h1) (by simpa using map_dvd e.symm h2))
  obtain ⟨u₀, v₀, huv₀⟩ := isRelPrime_iff_isCoprime.mp hrel_poly
  have huv_mv : e.symm u₀ * MvPolynomial.map ι f + e.symm v₀ * MvPolynomial.map ι g = 1 := by
    simpa only [map_add, map_mul, map_one, AlgEquiv.symm_apply_apply] using congrArg e.symm huv₀
  obtain ⟨c, uv', hc0, hclear⟩ := exists_clear_denom_mvPolynomial hF hS_ne_univ
    (fun b : Bool ↦ cond b (e.symm u₀) (e.symm v₀))
  change ∀ i, MvPolynomial.map ι (uv' i) = _ at hclear
  have hid : uv' true * f + uv' false * g = MvPolynomial.C c :=
    MvPolynomial.map_injective ι Subtype.val_injective (by
      rw [map_add, map_mul, map_mul, hclear true, hclear false, cond, cond, MvPolynomial.map_C]
      change MvPolynomial.C (c : F) * e.symm u₀ * MvPolynomial.map ι f +
        MvPolynomial.C (c : F) * e.symm v₀ * MvPolynomial.map ι g = MvPolynomial.C (c : F)
      linear_combination MvPolynomial.C (c : F) * huv_mv)
  obtain ⟨t₀, ht₀⟩ := exists_deg_bound_notMem_holomorphyCenterIdeal hF hc0
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩)
  dsimp only; rw [show commonRootBadSet S 1 f g t = ∅ by
    ext y; simp only [mem_commonRootBadSet_iff, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro P hP hfP hgP; have heval := congrArg (MvPolynomial.eval y) hid
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C] at heval
    exact ht₀ t ht P hP (heval ▸ (holomorphyCenterIdeal _).add_mem
      ((holomorphyCenterIdeal _).mul_mem_left _ hfP)
      ((holomorphyCenterIdeal _).mul_mem_left _ hgP)), upperDensity_empty]
/-! ### Part 3: UFD primitive/content factorization, Vandermonde avoidance, and elimination -/

/-- In a unique factorization domain `R`, if `a ≠ 0` and no irreducible factor of `a` divides `b`,
then `IsRelPrime a b`. -/
private theorem isRelPrime_of_forall_factor_not_dvd {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {a b : R} (ha0 : a ≠ 0)
    (hndvd : ∀ q ∈ UniqueFactorizationMonoid.factors a, ¬ q ∣ b) : IsRelPrime a b := by
  intro r hra hrb; by_contra hnot_unit; have hr0 : r ≠ 0 := fun h ↦ ha0 (zero_dvd_iff.mp (h ▸ hra))
  obtain ⟨q, hq_irr, hqr⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hr0
  obtain ⟨q', hq'_mem, hassoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_factors_of_dvd ha0 hq_irr (hqr.trans hra)
  exact hndvd q' hq'_mem ((Associated.dvd hassoc.symm).trans (hqr.trans hrb))
private theorem coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] (n : ℕ) (c : ℕ → R) (i : ℕ) :
    (∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.X ^ j).coeff i =
      if i < n then c i else 0 := by
  simp only [Polynomial.C_mul_X_pow_eq_monomial, coeff_sum_monomial_poly, Finset.mem_range]
private theorem eval_sum_C_mul_X_pow {R : Type*} [CommSemiring R] (n : ℕ) (c : ℕ → R) (x : R) :
    (∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.X ^ j).eval x =
      ∑ j ∈ Finset.range n, c j * x ^ j := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, ih]
/-- Vandermonde root-avoidance over an infinite field `F`: for any primitive polynomial
`p : Polynomial (MvPolynomial (Fin d) F)`, there exists `μ : F` such that
`∑ j ∈ Finset.range (p.natDegree + 1), MvPolynomial.C (μ ^ j) * p.coeff j` is relatively prime to
`p.leadingCoeff`. -/
private theorem exists_vandermonde_coprime_coeff (hF : IsFunctionField k F) {d : ℕ}
    {p : Polynomial (MvPolynomial (Fin d) F)} (hp : p.IsPrimitive) :
    ∃ μ : F, IsRelPrime p.leadingCoeff
      (∑ j ∈ Finset.range (p.natDegree + 1), MvPolynomial.C (μ ^ j) * p.coeff j) := by
  classical
  have _ : Infinite F := infinite_of_isFunctionField hF; let R₀ := MvPolynomial (Fin d) F
  have hlc0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
  let facs : Finset R₀ := (UniqueFactorizationMonoid.factors p.leadingCoeff).toFinset
  have hbad_fin : ∀ q ∈ facs, {μ : F |
      q ∣ ∑ j ∈ Finset.range (p.natDegree + 1), MvPolynomial.C (μ ^ j) * p.coeff j}.Finite := by
    intro q hq_mem; have hq_irr : Irreducible q :=
      UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp hq_mem)
    let I : Ideal R₀ := Ideal.span {q}
    have hI_prime : I.IsPrime := (Ideal.span_singleton_prime hq_irr.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr)
    let _ : IsDomain (R₀ ⧸ I) := Ideal.Quotient.isDomain I
    let π : R₀ →+* (R₀ ⧸ I) := Ideal.Quotient.mk I; let Q : Polynomial (R₀ ⧸ I) :=
      ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.C (π (p.coeff j)) * Polynomial.X ^ j
    have hQ0 : Q ≠ 0 := fun hQ_eq ↦ by
      have hdvd_all : ∀ j : ℕ, q ∣ p.coeff j := fun j ↦ by
        by_cases hj : j ≤ p.natDegree
        · have hcj := congrArg (fun f : Polynomial (R₀ ⧸ I) ↦ f.coeff j) hQ_eq
          dsimp only [Q] at hcj
          rwa [coeff_sum_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
            Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hcj
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]; exact dvd_zero q
      exact hq_irr.not_isUnit (hp q ⟨∑ j ∈ Finset.range (p.natDegree + 1),
        Polynomial.monomial j (hdvd_all j).choose, AddMonoidAlgebra.ext <| Finsupp.ext fun j ↦ by
          rw [Polynomial.coeff_C_mul, coeff_sum_monomial_poly]; split_ifs with hj
          · exact (hdvd_all j).choose_spec
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
              (by simp [Finset.mem_range] at hj; omega), mul_zero]⟩)
    let emb : F →+* (R₀ ⧸ I) := π.comp MvPolynomial.C
    exact ((Q.roots.toFinset.finite_toSet).preimage emb.injective.injOn).subset fun μ hμ ↦ by
      rw [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ0,
        Polynomial.IsRoot]
      have hπ0 : π (∑ j ∈ Finset.range (p.natDegree + 1), MvPolynomial.C (μ ^ j) * p.coeff j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hμ)
      dsimp only [Q]; rw [eval_sum_C_mul_X_pow]; simpa [emb, mul_comm] using hπ0
  obtain ⟨μ, hμ⟩ := (facs.finite_toSet.biUnion hbad_fin).infinite_compl.nonempty
  exact ⟨μ, isRelPrime_of_forall_factor_not_dvd hlc0
    fun q hq hdvd ↦ hμ (Set.mem_biUnion (Multiset.mem_toFinset.mpr hq) hdvd)⟩
/-- Over a UFD `R₀` with fraction field `K₀`, two relatively prime primitive polynomials in `R₀[X]`
remain relatively prime (hence coprime) in `K₀[X]`. -/
private theorem isCoprime_map_fractionRing_of_isPrimitive {R₀ K₀ : Type*} [CommRing R₀]
    [IsDomain R₀] [UniqueFactorizationMonoid R₀] [Field K₀] [Algebra R₀ K₀] [IsFractionRing R₀ K₀]
    {p q : Polynomial R₀} (hp : p.IsPrimitive) (_hq : q.IsPrimitive) (hrel : IsRelPrime p q) :
    IsCoprime (p.map (algebraMap R₀ K₀)) (q.map (algebraMap R₀ K₀)) := by
  let _ : NormalizedGCDMonoid R₀ := Nonempty.some inferInstance
  have hinj : Function.Injective (algebraMap R₀ K₀) := IsFractionRing.injective R₀ K₀
  refine isRelPrime_iff_isCoprime.mp fun d hdp hdq ↦ ?_; have hd0 : d ≠ 0 := fun h ↦ hp.ne_zero
    (Polynomial.map_injective _ hinj (by simpa using zero_dvd_iff.mp (h ▸ hdp)))
  let d₀ := IsLocalization.integerNormalization R₀⁰ d
  let d' := d₀.primPart; have hd'_prim : d'.IsPrimitive := Polynomial.isPrimitive_primPart _
  obtain ⟨c, hc_nzd, hc⟩ := IsLocalization.integerNormalization_spec R₀⁰ d
  have hcont0 : algebraMap R₀ K₀ d₀.content ≠ 0 := fun h0 ↦ hd0
    ((IsLocalization.integerNormalization_eq_zero_iff (le_rfl : R₀⁰ ≤ R₀⁰) d).mp
      (Polynomial.content_eq_zero_iff.mp
        ((injective_iff_map_eq_zero (algebraMap R₀ K₀)).mp hinj _ h0)))
  have hc0 : algebraMap R₀ K₀ c ≠ 0 := fun h0 ↦
    nonZeroDivisors.ne_zero hc_nzd ((injective_iff_map_eq_zero _).mp hinj c h0)
  have hu_unit : IsUnit (Polynomial.C (algebraMap R₀ K₀ c * (algebraMap R₀ K₀ d₀.content)⁻¹)) :=
    Polynomial.isUnit_C.mpr (Ne.isUnit (mul_ne_zero hc0 (inv_ne_zero hcont0)))
  have hd'_eq : d'.map (algebraMap R₀ K₀) =
      Polynomial.C (algebraMap R₀ K₀ c * (algebraMap R₀ K₀ d₀.content)⁻¹) * d := by
    have hcd : Polynomial.map (algebraMap R₀ K₀) d₀ = Polynomial.C (algebraMap R₀ K₀ c) * d := by
      ext j; rw [hc, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_C_mul, Algebra.smul_def]
    have hfac := congrArg (Polynomial.map (algebraMap R₀ K₀)) d₀.eq_C_content_mul_primPart
    rw [hcd, Polynomial.map_mul, Polynomial.map_C] at hfac
    have hmul := congrArg (fun z : K₀[X] ↦ Polynomial.C (algebraMap R₀ K₀ d₀.content)⁻¹ * z) hfac
    simp only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hcont0, Polynomial.C_1,
      one_mul] at hmul
    rw [mul_comm _ (algebraMap R₀ K₀ c)] at hmul; exact hmul.symm
  exact Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hd0
    (hrel (hd'_prim.dvd_of_fraction_map_dvd_fraction_map
        (hd'_eq ▸ mul_comm _ d ▸ hu_unit.mul_right_dvd.mpr hdp))
      (hd'_prim.dvd_of_fraction_map_dvd_fraction_map
        (hd'_eq ▸ mul_comm _ d ▸ hu_unit.mul_right_dvd.mpr hdq)))
private theorem exists_clear_bezout_ufd {R₀ : Type*} (K₀ : Type*) [CommRing R₀] [IsDomain R₀]
    [UniqueFactorizationMonoid R₀] [Field K₀] [Algebra R₀ K₀] [IsFractionRing R₀ K₀]
    {fp gp : Polynomial R₀} (hfp : fp.IsPrimitive) (hgp : gp.IsPrimitive)
    (hrel : IsRelPrime fp gp) :
    ∃ (HF : R₀) (UF VF : Polynomial R₀), HF ≠ 0 ∧ UF * fp + VF * gp = Polynomial.C HF := by
  classical
  obtain ⟨U₀, V₀, hUV₀⟩ := isCoprime_map_fractionRing_of_isPrimitive (K₀ := K₀) hfp hgp hrel
  let suppUV : Finset (Bool × ℕ) :=
    (U₀.support.image fun j ↦ (true, j)) ∪ (V₀.support.image fun j ↦ (false, j))
  obtain ⟨⟨HF, hHF_nzd⟩, hHF_int⟩ := IsLocalization.exist_integer_multiples R₀⁰ suppUV
    fun p : Bool × ℕ ↦ cond p.1 (U₀.coeff p.2) (V₀.coeff p.2)
  have hUV_mem : ∀ (b : Bool) (j : ℕ),
      ∃ r : R₀, algebraMap R₀ K₀ r = HF • cond b (U₀.coeff j) (V₀.coeff j) := fun b j ↦ by
    by_cases hj : j ∈ cond b U₀.support V₀.support
    · refine hHF_int (b, j) ?_
      cases b <;> simp only [suppUV, cond, Finset.mem_union, Finset.mem_image] at hj ⊢
      exacts [Or.inr ⟨j, hj, rfl⟩, Or.inl ⟨j, hj, rfl⟩]
    · refine ⟨0, ?_⟩; cases b <;> simp at hj ⊢ <;> simp [hj]
  let UF : Polynomial R₀ := ∑ j ∈ U₀.support, Polynomial.monomial j (hUV_mem true j).choose
  let VF : Polynomial R₀ := ∑ j ∈ V₀.support, Polynomial.monomial j (hUV_mem false j).choose
  refine ⟨HF, UF, VF, nonZeroDivisors.ne_zero hHF_nzd, ?_⟩
  refine Polynomial.map_injective (algebraMap R₀ K₀) (IsFractionRing.injective R₀ K₀) ?_
  have hmap_uv : ∀ (b : Bool) (W : Polynomial K₀),
      (∀ j, cond b (U₀.coeff j) (V₀.coeff j) = W.coeff j) →
      (∑ j ∈ W.support, Polynomial.monomial j (hUV_mem b j).choose).map (algebraMap R₀ K₀) =
        Polynomial.C (algebraMap R₀ K₀ HF) * W := fun b W hW ↦ by
    ext j; rw [Polynomial.coeff_map, coeff_sum_monomial_poly, Polynomial.coeff_C_mul]
    split_ifs with hj
    · exact (hUV_mem b j).choose_spec.trans (by rw [Algebra.smul_def, hW j])
    · rw [Polynomial.notMem_support_iff.mp hj, mul_zero, map_zero]
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    hmap_uv true U₀ (fun _ ↦ rfl), hmap_uv false V₀ (fun _ ↦ rfl)]
  linear_combination Polynomial.C (algebraMap R₀ K₀ HF) * hUV₀

/-- Elimination structure over `holomorphyRing S` extracted from two coprime `(d + 1)`-variable
polynomials `f, g`. -/
private structure EliminationData (S : Set (Place k F)) (d : ℕ)
    (f g : MvPolynomial (Fin (d + 1)) ↥(holomorphyRing S)) where
  α : ↥(holomorphyRing S)
  hα0 : α ≠ 0
  (c₁ c₂ a₁ b₁ a₂ b₂ h : MvPolynomial (Fin d) ↥(holomorphyRing S))
  hh0 : h ≠ 0
  (f₁ g₁ u v : Polynomial (MvPolynomial (Fin d) ↥(holomorphyRing S)))
  hcop_c : IsRelPrime (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) c₁)
    (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) c₂)
  hcop_ab₁ : IsRelPrime (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) a₁)
    (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) b₁)
  hcop_ab₂ : IsRelPrime (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) a₂)
    (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) b₂)
  hfac_f : Polynomial.C (MvPolynomial.C (α ^ 2)) *
    MvPolynomial.finSuccEquiv (↥(holomorphyRing S)) d f = Polynomial.C c₁ * f₁
  hfac_g : Polynomial.C (MvPolynomial.C (α ^ 2)) *
    MvPolynomial.finSuccEquiv (↥(holomorphyRing S)) d g = Polynomial.C c₂ * g₁
  hbezout : u * f₁ + v * g₁ = Polynomial.C h
  hzero_f₁ : ∀ {R' : Type*} [CommRing R'] (φ : ↥(holomorphyRing S) →+* R')
    (y' : Fin d → ↥(holomorphyRing S)), (f₁.map (MvPolynomial.eval y')).map φ = 0 →
      φ (MvPolynomial.eval y' a₁) = 0 ∧ φ (MvPolynomial.eval y' b₁) = 0
  hzero_g₁ : ∀ {R' : Type*} [CommRing R'] (φ : ↥(holomorphyRing S) →+* R')
    (y' : Fin d → ↥(holomorphyRing S)), (g₁.map (MvPolynomial.eval y')).map φ = 0 →
      φ (MvPolynomial.eval y' a₂) = 0 ∧ φ (MvPolynomial.eval y' b₂) = 0

/-- Existence of `EliminationData S d f g` for any pair of polynomials in `d + 1` variables that
are relatively prime over `F`. -/
private theorem exists_eliminationData (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) {d : ℕ}
    (f g : MvPolynomial (Fin (d + 1)) ↥(holomorphyRing S))
    (hcop : IsRelPrime (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) f)
      (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) g)) :
    Nonempty (EliminationData S d f g) := by
  classical
  let ι := algebraMap ↥(holomorphyRing S) F
  let ιR : MvPolynomial (Fin d) ↥(holomorphyRing S) →+* MvPolynomial (Fin d) F := MvPolynomial.map ι
  let R₀ := MvPolynomial (Fin d) F; let _ : NormalizedGCDMonoid R₀ := Nonempty.some inferInstance
  let ef := MvPolynomial.finSuccEquiv F d; let fF : Polynomial R₀ := ef (MvPolynomial.map ι f)
  let gF : Polynomial R₀ := ef (MvPolynomial.map ι g)
  have hrel_fg : IsRelPrime fF gF := fun q h1 h2 ↦ (MulEquiv.isUnit_map ef.symm.toMulEquiv).mp
    (hcop (by simpa [fF] using map_dvd ef.symm h1) (by simpa [gF] using map_dvd ef.symm h2))
  let cf : R₀ := fF.content; let cg : R₀ := gF.content
  let fp : Polynomial R₀ := fF.primPart; let gp : Polynomial R₀ := gF.primPart
  have hfp_prim : fp.IsPrimitive := Polynomial.isPrimitive_primPart fF
  have hgp_prim : gp.IsPrimitive := Polynomial.isPrimitive_primPart gF
  have hrel_c : IsRelPrime cf cg := fun _ hrcf hrcg ↦ Polynomial.isUnit_C.mp
    (hrel_fg (Polynomial.dvd_content_iff_C_dvd.mp (hrcf.trans (Associated.refl cf).dvd))
      (Polynomial.dvd_content_iff_C_dvd.mp (hrcg.trans (Associated.refl cg).dvd)))
  have hrel_prim : IsRelPrime fp gp := fun _ hrp hrq ↦ hrel_fg
    (hrp.trans ⟨Polynomial.C cf, by rw [mul_comm]; exact fF.eq_C_content_mul_primPart⟩)
    (hrq.trans ⟨Polynomial.C cg, by rw [mul_comm]; exact gF.eq_C_content_mul_primPart⟩)
  obtain ⟨μf, hμf⟩ := exists_vandermonde_coprime_coeff hF hfp_prim
  obtain ⟨μg, hμg⟩ := exists_vandermonde_coprime_coeff hF hgp_prim
  let bf : R₀ := ∑ j ∈ Finset.range (fp.natDegree + 1), MvPolynomial.C (μf ^ j) * fp.coeff j
  let bg : R₀ := ∑ j ∈ Finset.range (gp.natDegree + 1), MvPolynomial.C (μg ^ j) * gp.coeff j
  obtain ⟨HF, UF, VF, hHF0, hUV_F⟩ :=
    exists_clear_bezout_ufd (FractionRing R₀) hfp_prim hgp_prim hrel_prim
  let maxDeg := max fp.natDegree gp.natDegree
  let idx := (Fin 7) ⊕ (Fin (maxDeg + 1)) ⊕ (Fin (maxDeg + 1))
  let rFam : idx → R₀ := fun x ↦ match x with
    | Sum.inl 0 => cf | Sum.inl 1 => cg | Sum.inl 2 => fp.leadingCoeff | Sum.inl 3 => bf
    | Sum.inl 4 => gp.leadingCoeff | Sum.inl 5 => bg | Sum.inl 6 => HF
    | Sum.inr (Sum.inl j) => MvPolynomial.C (μf ^ (j : ℕ))
    | Sum.inr (Sum.inr j) => MvPolynomial.C (μg ^ (j : ℕ))
  let pFam : Fin 4 → Polynomial R₀ := fun i ↦ match i with | 0 => fp | 1 => gp | 2 => UF | 3 => VF
  obtain ⟨α₁, rClear, hα₁0, hrClear⟩ := exists_clear_denom_mvPolynomial hF hS_ne_univ rFam
  obtain ⟨α₂, pClear, hα₂0, hpClear⟩ := exists_clear_denom_poly_mvPolynomial hF hS_ne_univ pFam
  let α := α₁ * α₂; have hα0 : α ≠ 0 := mul_ne_zero hα₁0 hα₂0
  let sc₁ : MvPolynomial (Fin d) ↥(holomorphyRing S) := MvPolynomial.C α₂
  let sc₂ : MvPolynomial (Fin d) ↥(holomorphyRing S) := MvPolynomial.C α₁
  let c₁ := sc₁ * rClear (Sum.inl 0); let c₂ := sc₁ * rClear (Sum.inl 1)
  let a₁ := sc₁ * rClear (Sum.inl 2); let a₂ := sc₁ * rClear (Sum.inl 4)
  let f₁ := Polynomial.C sc₂ * pClear 0; let g₁ := Polynomial.C sc₂ * pClear 1
  let u := Polynomial.C sc₂ * pClear 2; let v := Polynomial.C sc₂ * pClear 3
  let h := MvPolynomial.C (α₁ * α₂ ^ 2) * rClear (Sum.inl 6)
  let b₁ := sc₁ * ∑ j : Fin (fp.natDegree + 1), rClear (Sum.inr (Sum.inl
    (Fin.castLE (Nat.succ_le_succ (Nat.le_max_left fp.natDegree gp.natDegree)) j))) * f₁.coeff j.1
  let b₂ := sc₁ * ∑ j : Fin (gp.natDegree + 1), rClear (Sum.inr (Sum.inr
    (Fin.castLE (Nat.succ_le_succ (Nat.le_max_right fp.natDegree gp.natDegree)) j))) * g₁.coeff j.1
  have hαF : (α : F) ≠ 0 := fun h0 ↦ hα0 (Subtype.ext h0)
  have hunit_Cα : IsUnit (MvPolynomial.C (α : F) : R₀) := isUnit_iff_exists_inv.mpr
    ⟨MvPolynomial.C (α : F)⁻¹, by rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hαF, MvPolynomial.C_1]⟩
  have hι_r : ∀ k₀, ιR (sc₁ * rClear k₀) = MvPolynomial.C (α : F) * rFam k₀ := fun k₀ ↦ by
    change MvPolynomial.map ι (MvPolynomial.C α₂ * rClear k₀) = MvPolynomial.C (α : F) * rFam k₀
    rw [map_mul, MvPolynomial.map_C, hrClear k₀, ← mul_assoc, ← MvPolynomial.C_mul,
      mul_comm (ι α₂)]; rfl
  have hι_p : ∀ i₀, (Polynomial.C sc₂ * pClear i₀).map ιR =
      Polynomial.C (MvPolynomial.C (α : F)) * pFam i₀ := fun i₀ ↦ by
    change (Polynomial.C (MvPolynomial.C α₁) * pClear i₀).map (MvPolynomial.map ι) =
      Polynomial.C (MvPolynomial.C (α : F)) * pFam i₀
    rw [Polynomial.map_mul, Polynomial.map_C, MvPolynomial.map_C, hpClear i₀, ← mul_assoc,
      ← Polynomial.C_mul, ← MvPolynomial.C_mul]; rfl
  have hι_h : ιR h = MvPolynomial.C ((α : F) ^ 2) * HF := by
    change MvPolynomial.map ι (MvPolynomial.C (α₁ * α₂ ^ 2) * rClear (Sum.inl 6)) = _
    rw [map_mul, MvPolynomial.map_C, hrClear (Sum.inl 6), ← mul_assoc, ← MvPolynomial.C_mul]
    congr 2; dsimp only [α]; rw [map_mul, map_pow, Submonoid.coe_mul]
    change (α₁ : F) * (α₂ : F) ^ 2 * (α₁ : F) = ((α₁ : F) * (α₂ : F)) ^ 2; ring
  have hι_b : ∀ (n : ℕ) (s : Fin (n + 1) → idx) (q : Polynomial (MvPolynomial (Fin d) _))
      (qp : Polynomial R₀) (μ : F), q.map ιR = Polynomial.C (MvPolynomial.C (α : F)) * qp →
      (∀ j : Fin (n + 1), rFam (s j) = MvPolynomial.C (μ ^ (j : ℕ))) →
      ιR (sc₁ * ∑ j : Fin (n + 1), rClear (s j) * q.coeff j.1) = MvPolynomial.C ((α : F) ^ 2) *
        ∑ j ∈ Finset.range (n + 1), MvPolynomial.C (μ ^ j) * qp.coeff j := fun n s q qp μ hq hs ↦ by
    simp only [ιR, Finset.mul_sum, map_sum, ← mul_assoc, map_mul, ← Polynomial.coeff_map, hq,
      Polynomial.coeff_C_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_mul, show MvPolynomial.map ι (sc₁ * rClear (s j)) =
      MvPolynomial.C (α : F) * rFam (s j) from hι_r (s j), hs j,
      map_pow MvPolynomial.C (α : F) 2]; ring
  have hι_b₁ : ιR b₁ = MvPolynomial.C ((α : F) ^ 2) * bf := hι_b _ _ _ _ _ (hι_p 0) fun _ ↦ rfl
  have hι_b₂ : ιR b₂ = MvPolynomial.C ((α : F) ^ 2) * bg := hι_b _ _ _ _ _ (hι_p 1) fun _ ↦ rfl
  have hrel_unit : ∀ {x y u₁ u₂ : R₀}, IsUnit u₁ → IsUnit u₂ → IsRelPrime x y →
      IsRelPrime (u₁ * x) (u₂ * y) := fun {x y u₁ u₂} hu₁ hu₂ hxy _ hr₁ hr₂ ↦
    hxy (hr₁.trans ⟨((hu₁.unit⁻¹ : R₀ˣ) : R₀), by
          rw [mul_assoc, mul_comm x _, ← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩)
      (hr₂.trans ⟨((hu₂.unit⁻¹ : R₀ˣ) : R₀), by
          rw [mul_assoc, mul_comm y _, ← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩)
  have hh0 : h ≠ 0 := fun h0 ↦ hHF0 ((mul_eq_zero.mp (hι_h.symm.trans
    ((congrArg ιR h0).trans (map_zero ιR)))).resolve_left
    fun hC ↦ pow_ne_zero 2 hαF (MvPolynomial.C_eq_zero.mp hC))
  have hfinSucc_comm : ∀ p : MvPolynomial (Fin (d + 1)) ↥(holomorphyRing S),
      (MvPolynomial.finSuccEquiv (↥(holomorphyRing S)) d p).map ιR =
        ef (MvPolynomial.map ι p) := fun p ↦ by
    dsimp only [ef]; rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.finSuccEquiv_apply]
    change Polynomial.mapRingHom ιR (MvPolynomial.eval₂Hom _ _ p) = MvPolynomial.eval₂Hom _ _ _
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂,
      MvPolynomial.eval₂_map]
    congr 1
    · ext r; simp [ιR]
    · ext i; cases i using Fin.cases with | zero => simp | succ j => simp [ιR]
  have hCα2 : ιR (MvPolynomial.C (α ^ 2)) = MvPolynomial.C (α : F) * MvPolynomial.C (α : F) := by
    simp only [ιR, pow_two, map_mul, MvPolynomial.map_C]; rfl
  have hfac_clear : ∀ (p : MvPolynomial (Fin (d + 1)) ↥(holomorphyRing S)) (k₀ : idx) (i₀ : Fin 4),
      ef (MvPolynomial.map ι p) = Polynomial.C (rFam k₀) * pFam i₀ →
      Polynomial.C (MvPolynomial.C (α ^ 2)) * MvPolynomial.finSuccEquiv (↥(holomorphyRing S)) d p =
          Polynomial.C (sc₁ * rClear k₀) * (Polynomial.C sc₂ * pClear i₀) := fun p k₀ i₀ hpf ↦
    Polynomial.map_injective ιR (MvPolynomial.map_injective ι Subtype.val_injective) (by
      rw [Polynomial.map_mul, Polynomial.map_C, hfinSucc_comm p, Polynomial.map_mul,
        Polynomial.map_C, hι_r k₀, hι_p i₀, hCα2, Polynomial.C_mul, Polynomial.C_mul, hpf]; ring)
  have hbezout : u * f₁ + v * g₁ = Polynomial.C h :=
    Polynomial.map_injective ιR (MvPolynomial.map_injective ι Subtype.val_injective) (by
      rw [Polynomial.map_add, Polynomial.map_mul (p := u) (q := f₁),
        Polynomial.map_mul (p := v) (q := g₁), Polynomial.map_C,
        hι_p 2, hι_p 3, hι_p 0, hι_p 1, hι_h, Polynomial.C_mul,
        map_pow MvPolynomial.C (α : F) 2, Polynomial.C_pow]
      linear_combination Polynomial.C (MvPolynomial.C (α : F)) ^ 2 * hUV_F)
  have ha₁_coeff : a₁ = f₁.coeff fp.natDegree := MvPolynomial.map_injective ι Subtype.val_injective
    (by rw [hι_r (Sum.inl 2), ← Polynomial.coeff_map, hι_p 0, Polynomial.coeff_C_mul]; rfl)
  have ha₂_coeff : a₂ = g₁.coeff gp.natDegree := MvPolynomial.map_injective ι Subtype.val_injective
    (by rw [hι_r (Sum.inl 4), ← Polynomial.coeff_map, hι_p 1, Polynomial.coeff_C_mul]; rfl)
  refine ⟨⟨α, hα0, c₁, c₂, a₁, b₁, a₂, b₂, h, hh0, f₁, g₁, u, v,
    by rw [hι_r (Sum.inl 0), hι_r (Sum.inl 1)]; exact hrel_unit hunit_Cα hunit_Cα hrel_c,
    by rw [hι_r (Sum.inl 2), hι_b₁, map_pow]; exact hrel_unit hunit_Cα (hunit_Cα.pow 2) hμf,
    by rw [hι_r (Sum.inl 4), hι_b₂, map_pow]; exact hrel_unit hunit_Cα (hunit_Cα.pow 2) hμg,
    hfac_clear f (Sum.inl 0) 0 (by simpa [cf, fp] using fF.eq_C_content_mul_primPart),
    hfac_clear g (Sum.inl 1) 1 (by simpa [cg, gp] using gF.eq_C_content_mul_primPart),
    hbezout, fun φ y' hy' ↦ by
      have hcoeff0 : ∀ j, φ (MvPolynomial.eval y' (f₁.coeff j)) = 0 := fun j ↦ by
        simpa using congrArg (fun p : Polynomial _ ↦ p.coeff j) hy'
      exact ⟨by rw [ha₁_coeff]; exact hcoeff0 _, by simp [b₁, hcoeff0]⟩, fun φ y' hy' ↦ by
      have hcoeff0 : ∀ j, φ (MvPolynomial.eval y' (g₁.coeff j)) = 0 := fun j ↦ by
        simpa using congrArg (fun p : Polynomial _ ↦ p.coeff j) hy'
      exact ⟨by rw [ha₂_coeff]; exact hcoeff0 _, by simp [b₂, hcoeff0]⟩⟩⟩
/-! ### Part 4: Density shift, Riemann–Roch degree bounds, and fiber counting -/
/-- Compatibility of `MvPolynomial.eval` with `MvPolynomial.finSuccEquiv`. -/
private theorem eval_eq_eval_map_finSuccEquiv {R : Type*} [CommRing R] {d : ℕ}
    (p : MvPolynomial (Fin (d + 1)) R) (y : Fin (d + 1) → R) : MvPolynomial.eval y p =
      ((MvPolynomial.finSuccEquiv R d p).map (MvPolynomial.eval (Fin.tail y))).eval (y 0) :=
  congrFun (congrArg DFunLike.coe (MvPolynomial.ringHom_ext
    (fun r ↦ by simp [MvPolynomial.finSuccEquiv_apply])
    (fun i ↦ Fin.cases (by simp [MvPolynomial.finSuccEquiv_X_zero])
      (fun j ↦ by simp [MvPolynomial.finSuccEquiv_X_succ]; rfl) i) :
    MvPolynomial.eval y = (Polynomial.evalRingHom (y 0)).comp
      ((Polynomial.mapRingHom (MvPolynomial.eval (Fin.tail y))).comp
        (MvPolynomial.finSuccEquiv R d).toRingHom))) p
/-- Pulling back a set `E ⊆ (holomorphyRing S)^d` along `Fin.tail` preserves `upperDensity`. -/
private theorem upperDensity_tail_shift_eq [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ) (E : Set (Fin d → ↥(holomorphyRing S))) :
    upperDensity S (d + 1) {y : Fin (d + 1) → ↥(holomorphyRing S) | Fin.tail y ∈ E} =
      upperDensity S d E := by
  rw [upperDensity_def, upperDensity_def]
  refine congrArg (Filter.limsup · Filter.atTop) (funext fun D ↦ ?_)
  let A₁ := {a : Fin (d + 1) → riemannRochSpace D.1 // riemannRochTupleToHolomorphy D.2 (d + 1) a ∈
      {y : Fin (d + 1) → ↥(holomorphyRing S) | Fin.tail y ∈ E}}
  let A₀ := {a' : Fin d → riemannRochSpace D.1 // riemannRochTupleToHolomorphy D.2 d a' ∈ E}
  have htail_comm : ∀ a : Fin (d + 1) → riemannRochSpace D.1, Fin.tail
      (riemannRochTupleToHolomorphy D.2 (d + 1) a) = riemannRochTupleToHolomorphy D.2 d
      (Fin.tail a) := fun a ↦ funext fun i ↦ Subtype.ext (by simp [Fin.tail])
  let eqv : A₁ ≃ riemannRochSpace D.1 × A₀ :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨a 0, ⟨Fin.tail a, by simpa [htail_comm] using ha⟩⟩
      invFun := fun ⟨a₀, ⟨a', ha'⟩⟩ ↦ ⟨Fin.cons a₀ a', by simpa [htail_comm] using ha'⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (Fin.cons_self_tail a)
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hq_pos : (0 : ℝ) < (Nat.card k : ℝ) ^ Divisor.dim D.1 := by
    exact_mod_cast pow_pos (Nat.card_pos (α := k)) (Divisor.dim D.1)
  rw [boxDensityRatio_def, boxDensityRatio_def]
  change (Nat.card A₁ : ℝ) / ((Nat.card k : ℝ) ^ (Divisor.dim D.1 * (d + 1))) =
    (Nat.card A₀ : ℝ) / ((Nat.card k : ℝ) ^ (Divisor.dim D.1 * d))
  rw [Nat.card_congr eqv, Nat.card_prod, natCard_riemannRochSpace hF D.1, Nat.cast_mul,
    Nat.cast_pow, mul_add, mul_one, pow_add, mul_comm ((Nat.card k : ℝ) ^ (Divisor.dim D.1 * d)),
    mul_div_mul_left _ _ hq_pos.ne']
private theorem prod_withZero_exp {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, WithZero.exp (f i) = WithZero.exp (∑ i ∈ s, f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← WithZero.exp_add]
/-- For any polynomial `H ∈ (holomorphyRing S)[x₀, …, x_{d-1}]`, there is a fixed effective
divisor `D_H ≥ 0` such that evaluating `H` on any `d`-tuple from `riemannRochSpace D`
(`D ∈ divisorsSupportedOutside S`) lands in `riemannRochSpace (D_H + H.totalDegree • D)`. -/
private theorem exists_divisor_riemannRoch_eval (hF : IsFunctionField k F)
    {S : Set (Place k F)} {d : ℕ} (H : MvPolynomial (Fin d) ↥(holomorphyRing S)) :
    ∃ D_H : Divisor k F, 0 ≤ D_H ∧ ∀ (D : ↥(divisorsSupportedOutside S))
      (a' : Fin d → riemannRochSpace D.1),
        (MvPolynomial.eval (riemannRochTupleToHolomorphy D.2 d a') H : F) ∈
          riemannRochSpace (D_H + H.totalDegree • D.1) := by
  classical
  let termDiv : (Fin d →₀ ℕ) → Divisor k F := fun m ↦
    if hm : (H.coeff m : F) = 0 then 0 else Divisor.poles hF (Units.mk0 (H.coeff m : F) hm)
  let D_H : Divisor k F := ∑ m ∈ H.support, termDiv m
  have hterm_nonneg : ∀ m, 0 ≤ termDiv m := fun m ↦ by
    dsimp only [termDiv]; split_ifs; exacts [le_rfl, Divisor.poles_nonneg hF _]
  refine ⟨D_H, Finset.sum_nonneg fun m _ ↦ hterm_nonneg m, fun D a' ↦ ?_⟩
  rw [MvPolynomial.eval_eq]; push_cast
  refine Submodule.sum_mem _ fun m hm ↦ ?_; let cF : F := (H.coeff m : F)
  have hcF0 : cF ≠ 0 := fun h0 ↦ MvPolynomial.mem_support_iff.mp hm (Subtype.ext h0)
  have hc_mem : cF ∈ riemannRochSpace D_H := riemannRochSpace_mono (Finset.single_le_sum
      (fun m' _ ↦ hterm_nonneg m') hm)
    ((by dsimp only [termDiv]; rw [dite_eq_right (fun h0 ↦ absurd h0 hcF0)] :
      termDiv m = Divisor.poles hF (Units.mk0 cF hcF0)).symm ▸
      (poles_le_iff_mem_riemannRochSpace hF (Divisor.poles_nonneg hF _) _).mp le_rfl)
  rw [mem_riemannRochSpace_iff] at hc_mem ⊢; intro P; rw [map_mul, map_prod]
  have hD_nonneg : 0 ≤ D.1 := (mem_divisorsSupportedOutside_iff.mp D.2).1
  have hprod_le : (∏ i ∈ m.support, P.valuation ((a' i : F) ^ m i)) ≤
      WithZero.exp ((H.totalDegree • D.1) P) :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ zero_le) fun i _ ↦ by
      rw [map_pow]; exact (pow_le_pow_left' (mem_riemannRochSpace_iff.mp (a' i).2 P) (m i)).trans_eq
        (by rw [← WithZero.exp_nsmul, nsmul_eq_mul])).trans
      ((prod_withZero_exp _ _).trans_le (WithZero.exp_le_exp.mpr (by
        change ∑ i ∈ m.support, (m i : ℤ) * D.1 P ≤ (H.totalDegree : ℤ) * D.1 P
        rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (hD_nonneg P)
        exact_mod_cast (Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e) hm))))
  simp only [riemannRochTupleToHolomorphy_apply, coe_riemannRochToHolomorphy]
  exact (mul_le_mul' (hc_mem P) hprod_le).trans_eq (by rw [← WithZero.exp_add]; rfl)

/-- `k`-linear reduction map from `riemannRochSpace D.1` to `P.ResidueField` for `P ∈ S`. -/
private noncomputable def riemannRochResidueMap {S : Set (Place k F)}
    (D : ↥(divisorsSupportedOutside S)) {P : Place k F} (hPS : P ∈ S) :
    riemannRochSpace D.1 →ₗ[k] P.ResidueField where
  toFun x := holomorphyToResidueField hPS (riemannRochToHolomorphy D.2 x)
  map_add' x y := by
    rw [show riemannRochToHolomorphy D.2 (x + y) = riemannRochToHolomorphy D.2 x +
      riemannRochToHolomorphy D.2 y from Subtype.ext (by simp), map_add]
  map_smul' c x := by
    rw [show riemannRochToHolomorphy D.2 (c • x) = c • riemannRochToHolomorphy D.2 x from
      Subtype.ext (by simp [Algebra.smul_def]), map_smul]; rfl

/-- Surjectivity of `riemannRochResidueMap` when `C ≤ Divisor.degree D.1 - P.degree`. -/
private theorem surjective_riemannRochResidueMap [Finite k] (hF : IsFunctionField k F) {C : ℤ}
    (hC : ∀ D E : Divisor k F, C ≤ Divisor.degree (D - E) → C ≤ Divisor.degree D →
      (Divisor.dim (D - E) : ℤ) = (Divisor.dim D : ℤ) - Divisor.degree E)
    {S : Set (Place k F)} (D : ↥(divisorsSupportedOutside S))
    {P : Place k F} (hPS : P ∈ S) (hP_deg : C ≤ Divisor.degree D.1 - P.degree) :
    Function.Surjective (riemannRochResidueMap D hPS) := by
  have hDS : (D.1.support : Set (Place k F)) ⊆ Sᶜ := (mem_divisorsSupportedOutside_iff.mp D.2).2
  have hsurj_red := surjective_riemannRochReduction_of_deg_ge hF hC hDS {P}
    (by simpa using hPS) (fun _ ↦ 1) (by simpa using hP_deg)
  intro y; obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, hx⟩ := hsurj_red fun ⟨Q', hQ'⟩ ↦ Ideal.Quotient.mk (completionIdealPow Q' 1)
    (Q'.completionIntegersEmbedding ⟨(r₀ : F), Finset.mem_singleton.mp hQ' ▸ r₀.2⟩)
  refine ⟨x, ?_⟩
  have hxP := congrFun hx ⟨P, Finset.mem_singleton_self P⟩
  simp only [riemannRochReduction_apply, completionIdealPow_one, Ideal.Quotient.eq,
    ← map_sub] at hxP
  rw [← pow_one (IsLocalRing.maximalIdeal _),
    P.completionPlace.mem_maximalIdeal_pow_iff_coe_mem_filtration, Place.mem_filtration_iff,
    Place.completionIntegersEmbedding_apply, Place.completionPlace_valuation,
    Place.valuation_completionEmbedding,
    ← Place.mem_filtration_iff, ← P.mem_maximalIdeal_pow_iff_coe_mem_filtration, pow_one] at hxP
  rw [show riemannRochResidueMap D hPS x =
      holomorphyToResidueField hPS (riemannRochToHolomorphy D.2 x) from rfl,
    holomorphyToResidueField_apply]
  simp only [coe_riemannRochToHolomorphy]
  exact Ideal.Quotient.eq.mpr hxP

/-- Fiber cardinality bound for `riemannRochSpace D.1` modulo a single place `P ∈ S`: every fiber
of `riemannRochResidueMap D hPS` has cardinality at most
`Nat.card k ^ Divisor.dim (D.1 - ofPoint P)`. -/
private theorem card_fiber_riemannRoch_residue_le [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (D : ↥(divisorsSupportedOutside S))
    {P : Place k F} (hPS : P ∈ S) (r : P.ResidueField) :
    Nat.card {x : riemannRochSpace D.1 // riemannRochResidueMap D hPS x = r} ≤
      Nat.card k ^ Divisor.dim (D.1 - AlgebraicGeometry.WeilDivisor.ofPoint P) := by
  classical
  have _ := finiteDimensional_riemannRochSpace hF D.1
  have _ : Finite (riemannRochSpace D.1) := Module.finite_of_finite k
  let φ := riemannRochResidueMap D hPS
  have hDS : (D.1.support : Set (Place k F)) ⊆ Sᶜ := (mem_divisorsSupportedOutside_iff.mp D.2).2
  have hker_sub : ∀ z ∈ LinearMap.ker φ,
      (z : F) ∈ riemannRochSpace (D.1 - AlgebraicGeometry.WeilDivisor.ofPoint P) := by
    intro z hz
    have hval : P.valuation (z : F) < 1 := by
      simpa using (mem_holomorphyCenterIdeal_iff hPS _).mp
        (by rw [holomorphyCenterIdeal_def, RingHom.mem_ker]; exact hz :
          riemannRochToHolomorphy D.2 z ∈ holomorphyCenterIdeal hPS)
    rw [mem_riemannRochSpace_iff]; intro Q; rw [AlgebraicGeometry.WeilDivisor.coeff_sub]
    change Q.valuation (z : F) ≤
      WithZero.exp (D.1 Q - (AlgebraicGeometry.WeilDivisor.ofPoint P).coeff Q)
    rcases eq_or_ne Q P with rfl | hQP
    · have hQD : D.1 Q = 0 := by
        by_contra hne; exact hDS (AlgebraicGeometry.WeilDivisor.mem_support_iff.mpr hne) hPS
      rw [hQD, AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, zero_sub]
      rcases eq_or_ne (z : F) 0 with hz0 | hz0
      · simp [hz0]
      · rw [Place.valuation_eq_exp_neg_ord Q hz0, WithZero.exp_le_exp]
        have hpos := (Q.valuation_lt_one_iff_ord_pos hz0).mp hval; omega
    · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQP, sub_zero]
      exact mem_riemannRochSpace_iff.mp z.2 Q
  rcases isEmpty_or_nonempty {x : riemannRochSpace D.1 // φ x = r} with hemp | ⟨⟨x₀⟩⟩
  · simp
  · let inj : {x : riemannRochSpace D.1 // φ x = r} →
        riemannRochSpace (D.1 - AlgebraicGeometry.WeilDivisor.ofPoint P) :=
      fun x ↦ ⟨((x.1 - x₀.1 : riemannRochSpace D.1) : F), hker_sub (x.1 - x₀.1) (by
        rw [LinearMap.mem_ker, map_sub, x.2, x₀.2, sub_self])⟩
    have hinj : Function.Injective inj := fun x₁ x₂ h ↦ Subtype.ext (sub_left_inj.mp (Subtype.ext
      (congrArg (fun u : riemannRochSpace (D.1 - AlgebraicGeometry.WeilDivisor.ofPoint P) ↦
        (u : F)) h)))
    have _ := finiteDimensional_riemannRochSpace hF (D.1 - AlgebraicGeometry.WeilDivisor.ofPoint P)
    have _ : Finite (riemannRochSpace (D.1 - AlgebraicGeometry.WeilDivisor.ofPoint P)) :=
      Module.finite_of_finite k
    exact (Nat.card_le_card_of_injective inj hinj).trans_eq (natCard_riemannRochSpace hF _)

private noncomputable def polyUnionRoots {K : Type*} [Field K] (fp gp : Polynomial K) :
    Finset K := by
  classical
  exact (if fp = 0 then ∅ else fp.roots.toFinset) ∪ (if gp = 0 then ∅ else gp.roots.toFinset)
private theorem mem_polyUnionRoots_of_left {K : Type*} [Field K] {fp gp : Polynomial K}
    (hfp : fp ≠ 0) {x : K} (hx : fp.eval x = 0) : x ∈ polyUnionRoots fp gp := by
  classical simp only [polyUnionRoots, hfp, ↓reduceIte, Finset.mem_union, Multiset.mem_toFinset,
    Polynomial.mem_roots hfp, Polynomial.IsRoot]; exact Or.inl hx
private theorem mem_polyUnionRoots_of_right {K : Type*} [Field K] {fp gp : Polynomial K}
    (hgp : gp ≠ 0) {x : K} (hx : gp.eval x = 0) : x ∈ polyUnionRoots fp gp := by
  classical simp only [polyUnionRoots, hgp, ↓reduceIte, Finset.mem_union, Multiset.mem_toFinset,
    Polynomial.mem_roots hgp, Polynomial.IsRoot]; exact Or.inr hx
private theorem card_polyUnionRoots_le {K : Type*} [Field K] (fp gp : Polynomial K) {M_X : ℕ}
    (hfp : fp.natDegree ≤ M_X) (hgp : gp.natDegree ≤ M_X) :
    (polyUnionRoots fp gp).card ≤ 2 * M_X := by
  classical
  have h1 : ∀ q : Polynomial K, q.natDegree ≤ M_X →
      (if q = 0 then (∅ : Finset K) else q.roots.toFinset).card ≤ M_X := fun q hq ↦ by
    split_ifs with h0
    · simp
    · exact ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans hq
  exact (Finset.card_union_le _ _).trans
    ((Nat.add_le_add (h1 fp hfp) (h1 gp hgp)).trans_eq (by ring))
private theorem card_biUnion_fiber_le {α β : Type*} [DecidableEq β] (B : Finset α)
    (F : α → Finset β) (c : ℕ) (hc : ∀ a ∈ B, (F a).card ≤ c) : (B.biUnion F).card ≤ B.card * c :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum hc).trans_eq (by simp))
private def isGoodResidueRoot {S : Set (Place k F)} {d : ℕ}
    (H : MvPolynomial (Fin d) ↥(holomorphyRing S))
    (f₁ g₁ : Polynomial (MvPolynomial (Fin d) ↥(holomorphyRing S)))
    {P : Place k F} (hPS : P ∈ S) (y : Fin (d + 1) → ↥(holomorphyRing S)) : Prop :=
  let y' := Fin.tail y
  MvPolynomial.eval y' H ∈ holomorphyCenterIdeal hPS ∧
  (((f₁.map (MvPolynomial.eval y')).eval (y 0) ∈ holomorphyCenterIdeal hPS ∧
    (f₁.map (MvPolynomial.eval y')).map (holomorphyToResidueField hPS).toRingHom ≠ 0) ∨
   ((g₁.map (MvPolynomial.eval y')).eval (y 0) ∈ holomorphyCenterIdeal hPS ∧
    (g₁.map (MvPolynomial.eval y')).map (holomorphyToResidueField hPS).toRingHom ≠ 0))

private theorem natCard_riemannRochSpace_fin (hF : IsFunctionField k F)
    (D : Divisor k F) (m : ℕ) :
    Nat.card (Fin m → riemannRochSpace D) = Nat.card k ^ (Divisor.dim D * m) := by
  rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    natCard_riemannRochSpace hF D, ← pow_mul]

/-- Small-place counting bound in `d + 1` variables (`1 ≤ d`): for a place `P ∈ S` with
`C ≤ Divisor.degree D.1 - P.degree` and `H` nonvanishing in `P.ResidueField`, the proportion of
tuples `a : Fin (d + 1) → riemannRochSpace D.1` hitting the good common-root locus at `P` is at
most `((H.totalDegree * (2 * M_X) : ℕ) : ℝ) / ((Nat.card k : ℝ) ^ (2 * P.degree))`. -/
private theorem box_ratio_small_place_le [Finite k] (hF : IsFunctionField k F) {C : ℤ}
    (hC : ∀ D E : Divisor k F, C ≤ Divisor.degree (D - E) → C ≤ Divisor.degree D →
      (Divisor.dim (D - E) : ℤ) = (Divisor.dim D : ℤ) - Divisor.degree E)
    {S : Set (Place k F)} {d : ℕ} (hd : 1 ≤ d) (D : ↥(divisorsSupportedOutside S))
    {P : Place k F} (hPS : P ∈ S) (hP_deg : C ≤ Divisor.degree D.1 - P.degree)
    (H : MvPolynomial (Fin d) ↥(holomorphyRing S))
    (hHP_ne : MvPolynomial.map (holomorphyToResidueField hPS).toRingHom H ≠ 0)
    (f₁ g₁ : Polynomial (MvPolynomial (Fin d) ↥(holomorphyRing S)))
    (M_X : ℕ) (hdeg_f₁ : f₁.natDegree ≤ M_X) (hdeg_g₁ : g₁.natDegree ≤ M_X)
    (Bad : Set (Fin (d + 1) → ↥(holomorphyRing S)))
    (hBad_spec : ∀ y ∈ Bad, isGoodResidueRoot H f₁ g₁ hPS y) :
    (Nat.card {a : Fin (d + 1) → riemannRochSpace D.1 //
        riemannRochTupleToHolomorphy D.2 (d + 1) a ∈ Bad} : ℝ) /
      ((Nat.card k : ℝ) ^ (Divisor.dim D.1 * (d + 1))) ≤
      ((H.totalDegree * (2 * M_X) : ℕ) : ℝ) / ((Nat.card k : ℝ) ^ (2 * P.degree)) := by
  classical
  let π : ↥(holomorphyRing S) →+* P.ResidueField := (holomorphyToResidueField hPS).toRingHom
  have hker : ∀ z, z ∈ holomorphyCenterIdeal hPS ↔ π z = 0 := fun _ ↦ by
    rw [holomorphyCenterIdeal_def, RingHom.mem_ker]; rfl
  let Ψ₁ := riemannRochResidueMap D hPS
  have hΨ₁_surj : Function.Surjective Ψ₁ := surjective_riemannRochResidueMap hF hC D hPS hP_deg
  let Ψ : (Fin (d + 1) → riemannRochSpace D.1) →ₗ[k] (Fin (d + 1) → P.ResidueField) :=
    LinearMap.pi fun i ↦ Ψ₁.comp (LinearMap.proj i)
  have hΨ_surj : Function.Surjective Ψ := fun w ↦ by
    choose x hx using fun i ↦ hΨ₁_surj (w i); exact ⟨x, funext hx⟩
  have hfin_RR : Finite (riemannRochSpace D.1) := by
    have _ := finiteDimensional_riemannRochSpace hF D.1; exact Module.finite_of_finite k
  have hcard_KP : Nat.card P.ResidueField = Nat.card k ^ P.degree := natCard_residueField hF P
  have _ : Finite P.ResidueField :=
    Nat.finite_of_card_ne_zero (by rw [hcard_KP]; exact (pow_pos Nat.card_pos _).ne')
  let _ : Fintype (riemannRochSpace D.1) := Fintype.ofFinite _
  let _ : Fintype P.ResidueField := Fintype.ofFinite _
  let _ : Finite (LinearMap.ker Ψ) := Subtype.finite
  let _ : Fintype (LinearMap.ker Ψ) := Fintype.ofFinite _
  have hfiber_card : ∀ w : Fin (d + 1) → P.ResidueField,
      Nat.card {a : Fin (d + 1) → riemannRochSpace D.1 // Ψ a = w} =
        Nat.card (LinearMap.ker Ψ) := fun w ↦ by
    obtain ⟨a₀, ha₀⟩ := hΨ_surj w; exact Nat.card_congr
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a - a₀, by simp [LinearMap.mem_ker, ha, ha₀]⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨z + a₀, by rw [LinearMap.mem_ker] at hz; simp [hz, ha₀]⟩
        left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (sub_add_cancel a a₀)
        right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (add_sub_cancel_right z a₀) }
  let HP := MvPolynomial.map π H
  let f₁P := f₁.map (MvPolynomial.map π); let g₁P := g₁.map (MvPolynomial.map π)
  let W_base : Finset (Fin d → P.ResidueField) :=
    (Fintype.piFinset fun _ : Fin d ↦ (Finset.univ : Finset P.ResidueField)).filter
      fun w' ↦ MvPolynomial.eval w' HP = 0
  let W_P : Finset (Fin (d + 1) → P.ResidueField) := W_base.biUnion fun w' ↦
    (polyUnionRoots (f₁P.map (MvPolynomial.eval w')) (g₁P.map (MvPolynomial.eval w'))).image
      fun w₀ ↦ Fin.cons w₀ w'
  have hcomm_poly : ∀ (q : Polynomial (MvPolynomial (Fin d) ↥(holomorphyRing S)))
      (y' : Fin d → ↥(holomorphyRing S)),
      (q.map (MvPolynomial.eval y')).map π =
        (q.map (MvPolynomial.map π)).map (MvPolynomial.eval fun i ↦ π (y' i)) := fun q y' ↦ by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_); simp only [Polynomial.coeff_map]
    induction q.coeff j using MvPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | monomial m r =>
      rw [MvPolynomial.eval_monomial, MvPolynomial.map_monomial, MvPolynomial.eval_monomial,
        map_mul]; congr 1; simp only [Finsupp.prod, map_prod, map_pow]
  have hBad_in_WP : ∀ a : Fin (d + 1) → riemannRochSpace D.1,
      riemannRochTupleToHolomorphy D.2 (d + 1) a ∈ Bad → Ψ a ∈ W_P := by
    intro a ha; obtain ⟨hH_mem, hfg_or⟩ := hBad_spec _ ha
    let y := riemannRochTupleToHolomorphy D.2 (d + 1) a
    have hΨ_tail : Fin.tail (Ψ a) = fun i ↦ π (Fin.tail y i) := funext fun i ↦ by
      simp [Ψ, Ψ₁, riemannRochResidueMap, π, y, Fin.tail]
    have hΨ_zero : Ψ a 0 = π (y 0) := by simp [Ψ, Ψ₁, riemannRochResidueMap, π, y]
    refine Finset.mem_biUnion.mpr ⟨Fin.tail (Ψ a), ?_,
      Finset.mem_image.mpr ⟨Ψ a 0, ?_, Fin.cons_self_tail (Ψ a)⟩⟩
    · simp only [W_base, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, implies_true,
        true_and, hΨ_tail]
      rw [show MvPolynomial.eval (fun i ↦ π (Fin.tail y i)) HP =
        π (MvPolynomial.eval (Fin.tail y) H) from by
          simpa [HP, MvPolynomial.eval_map] using
            (MvPolynomial.hom_eval₂ H (RingHom.id _) π (Fin.tail y)).symm]
      exact (hker _).mp hH_mem
    · rw [hΨ_tail, hΨ_zero]; rcases hfg_or with ⟨hf_mem, hf_ne⟩ | ⟨hg_mem, hg_ne⟩
      · refine mem_polyUnionRoots_of_left (by rw [← hcomm_poly]; exact hf_ne) ?_
        rw [← congrArg (fun p : Polynomial P.ResidueField ↦ p.eval (π (y 0)))
          (hcomm_poly f₁ (Fin.tail y)), Polynomial.eval_map, Polynomial.eval₂_at_apply]
        exact (hker _).mp hf_mem
      · refine mem_polyUnionRoots_of_right (by rw [← hcomm_poly]; exact hg_ne) ?_
        rw [← congrArg (fun p : Polynomial P.ResidueField ↦ p.eval (π (y 0)))
          (hcomm_poly g₁ (Fin.tail y)), Polynomial.eval_map, Polynomial.eval₂_at_apply]
        exact (hker _).mp hg_mem
  have hcard_bad_le : Nat.card {a : Fin (d + 1) → riemannRochSpace D.1 //
      riemannRochTupleToHolomorphy D.2 (d + 1) a ∈ Bad} ≤
      W_P.card * Nat.card (LinearMap.ker Ψ) := by
    let ψ : {a : Fin (d + 1) → riemannRochSpace D.1 //
        riemannRochTupleToHolomorphy D.2 (d + 1) a ∈ Bad} → W_P :=
      fun a ↦ ⟨Ψ a.1, hBad_in_WP a.1 a.2⟩
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv ψ).symm, Nat.card_sigma]
    refine (Finset.sum_le_sum fun w _ ↦ (Nat.card_le_card_of_injective
      (f := fun x : {a : {a : Fin (d + 1) → riemannRochSpace D.1 //
        riemannRochTupleToHolomorphy D.2 (d + 1) a ∈ Bad} // ψ a = w} ↦
        (⟨x.1.1, congrArg Subtype.val x.2⟩ : {a // Ψ a = w.1}))
      fun _ _ h ↦ Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : {a // Ψ a = w.1} → _) h))).trans_eq
      (hfiber_card w.1)).trans_eq (by simp)
  have hW_base_card : W_base.card ≤ H.totalDegree * (Nat.card k ^ P.degree) ^ (d - 1) := by
    have hsz := PaperLib.MvPolynomial.card_roots_le_totalDegree_mul_pow
      (Finset.univ : Finset P.ResidueField) Finset.univ_nonempty hHP_ne (totalDegree_map_le π H)
    simpa [W_base, HP, π, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_KP] using hsz
  have hWP_card : W_P.card ≤ (H.totalDegree * (2 * M_X)) * (Nat.card k ^ P.degree) ^ (d - 1) :=
    ((card_biUnion_fiber_le W_base _ (2 * M_X) fun w' _ ↦
      Finset.card_image_le.trans (card_polyUnionRoots_le _ _
        (Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans hdeg_f₁))
        (Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans hdeg_g₁)))).trans
      (Nat.mul_le_mul_right _ hW_base_card)).trans_eq (by ring)
  have hcard_KPd1 : Nat.card (Fin (d + 1) → P.ResidueField) =
      (Nat.card k ^ P.degree) ^ (d + 1) := by
    rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard_KP]
  have hker_pos : (0 : ℝ) < Nat.card (LinearMap.ker Ψ) := Nat.cast_pos.mpr Nat.card_pos
  have hqP_pos : (0 : ℝ) < (Nat.card k : ℝ) ^ P.degree :=
    pow_pos (Nat.cast_pos.mpr Nat.card_pos) P.degree
  rw [← Nat.cast_pow, ← natCard_riemannRochSpace_fin hF D.1 (d + 1),
    Nat.card_congr (Equiv.sigmaFiberEquiv Ψ).symm, Nat.card_sigma,
    show ∑ w, Nat.card {a // Ψ a = w} =
      Nat.card (Fin (d + 1) → P.ResidueField) * Nat.card (LinearMap.ker Ψ) by
      simp [hfiber_card, ← Nat.card_eq_fintype_card]]
  refine ((div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hcard_bad_le :
      (Nat.card _ : ℝ) ≤ ((W_P.card * Nat.card (LinearMap.ker Ψ) : ℕ) : ℝ))
    (by positivity)).trans_eq (by push_cast; rw [mul_div_mul_right _ _ hker_pos.ne'])).trans
    ((div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hWP_card :
        (W_P.card : ℝ) ≤ (((H.totalDegree * (2 * M_X)) * (Nat.card k ^ P.degree) ^ (d - 1) : ℕ) :
          ℝ))
      (by positivity)).trans_eq ?_)
  rw [hcard_KPd1, show (Nat.card k ^ P.degree) ^ (d + 1) =
    (Nat.card k ^ P.degree) ^ (d - 1) * (Nat.card k ^ P.degree) ^ 2 by
      conv_lhs => rw [show d + 1 = (d - 1) + 2 by omega, pow_add]]; push_cast
  rw [mul_comm (((Nat.card k : ℝ) ^ P.degree) ^ (d - 1)),
    mul_div_mul_right _ _ (pow_ne_zero (d - 1) hqP_pos.ne'), ← pow_mul, mul_comm P.degree 2]

private theorem card_fiber_polyUnionRoots_le [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (D : ↥(divisorsSupportedOutside S)) {P : Place k F} (hPS : P ∈ S)
    (fp gp : Polynomial P.ResidueField) {M_X K₀ : ℕ}
    (hfp : fp.natDegree ≤ M_X) (hgp : gp.natDegree ≤ M_X)
    (hdim : Divisor.dim (D.1 - AlgebraicGeometry.WeilDivisor.ofPoint P) ≤ K₀) :
    Nat.card {a₀ : riemannRochSpace D.1 //
      (holomorphyToResidueField hPS) (riemannRochToHolomorphy D.2 a₀) ∈
        polyUnionRoots fp gp} ≤ (2 * M_X) * Nat.card k ^ K₀ := by
  classical
  have _ := finiteDimensional_riemannRochSpace hF D.1
  have _ : Finite (riemannRochSpace D.1) := Module.finite_of_finite k
  let _ : Fintype (riemannRochSpace D.1) := Fintype.ofFinite _
  let π := (holomorphyToResidueField hPS).toRingHom; set rootsP := polyUnionRoots fp gp
  have hcard_eq : Nat.card {a₀ : riemannRochSpace D.1 //
      π (riemannRochToHolomorphy D.2 a₀) ∈ rootsP} =
      (Finset.univ.filter fun a₀ : riemannRochSpace D.1 ↦
        π (riemannRochToHolomorphy D.2 a₀) ∈ rootsP).card := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  change Nat.card {a₀ : riemannRochSpace D.1 // π (riemannRochToHolomorphy D.2 a₀) ∈ rootsP} ≤ _
  rw [hcard_eq]
  have hsub : (Finset.univ.filter fun a₀ : riemannRochSpace D.1 ↦
      π (riemannRochToHolomorphy D.2 a₀) ∈ rootsP) ⊆
      rootsP.biUnion fun r ↦ Finset.univ.filter fun a₀ : riemannRochSpace D.1 ↦
        π (riemannRochToHolomorphy D.2 a₀) = r := fun a₀ ha₀ ↦
    Finset.mem_biUnion.mpr ⟨_, (Finset.mem_filter.mp ha₀).2, by simp⟩
  refine ((Finset.card_le_card hsub).trans (card_biUnion_fiber_le rootsP _
    (Nat.card k ^ K₀) fun r _ ↦ ?_)).trans
    (Nat.mul_le_mul_right _ (card_polyUnionRoots_le fp gp hfp hgp))
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
      Finset.mem_coe.trans (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))))]
  exact (card_fiber_riemannRoch_residue_le hF D hPS r).trans
    (Nat.pow_le_pow_right Nat.card_pos hdim)

/-- Large-place counting bound in `d + 1` variables (`1 ≤ d`): for a fixed divisor
`D ∈ divisorsSupportedOutside S` with `C ≤ Divisor.degree D.1`, the proportion of tuples
`a : Fin (d + 1) → riemannRochSpace D.1` hitting the good common-root locus at some place
`P ∈ placesOfDegreeGe S t` with `Divisor.degree D.1 - C < P.degree` is at most
`((H.totalDegree + N_large(D) * (2 * M_X) * Nat.card k ^ K₀ : ℕ) : ℝ) /
  ((Nat.card k : ℝ) ^ Divisor.dim D.1)`. -/
private theorem box_ratio_large_places_le [Finite k] (hF : IsFunctionField k F)
    {C : ℤ} {S : Set (Place k F)} {d : ℕ} (hd : 1 ≤ d)
    (D : ↥(divisorsSupportedOutside S)) (hD_deg : C ≤ Divisor.degree D.1) (t : ℕ)
    (H : MvPolynomial (Fin d) ↥(holomorphyRing S)) (hH : H ≠ 0)
    {D_H : Divisor k F} (hDH_nonneg : 0 ≤ D_H)
    (hDH_eval : ∀ a' : Fin d → riemannRochSpace D.1,
      (MvPolynomial.eval (riemannRochTupleToHolomorphy D.2 d a') H : F) ∈
        riemannRochSpace (D_H + H.totalDegree • D.1))
    (f₁ g₁ : Polynomial (MvPolynomial (Fin d) ↥(holomorphyRing S)))
    (M_X : ℕ) (hdeg_f₁ : f₁.natDegree ≤ M_X) (hdeg_g₁ : g₁.natDegree ≤ M_X)
    (BadLarge : Set (Fin (d + 1) → ↥(holomorphyRing S)))
    (hBad_spec : ∀ y ∈ BadLarge, ∃ (P : Place k F) (hP : P ∈ placesOfDegreeGe S t),
        Divisor.degree D.1 - C < P.degree ∧
        isGoodResidueRoot H f₁ g₁ (placesOfDegreeGe_subset S t hP) y) :
    let d₀ := (Divisor.degree D.1 - C).toNat
    let N_large := (Divisor.degree (D_H + H.totalDegree • D.1)).toNat / (d₀ + 1)
    let K₀ := (C + Module.finrank k (algebraicClosure k F)).toNat
    (Nat.card {a : Fin (d + 1) → riemannRochSpace D.1 //
        riemannRochTupleToHolomorphy D.2 (d + 1) a ∈ BadLarge} : ℝ) /
      ((Nat.card k : ℝ) ^ (Divisor.dim D.1 * (d + 1))) ≤
      ((H.totalDegree + N_large * (2 * M_X) * Nat.card k ^ K₀ : ℕ) : ℝ) /
        ((Nat.card k : ℝ) ^ Divisor.dim D.1) := by
  classical
  intro d₀ N_large K₀; have _ := finiteDimensional_riemannRochSpace hF D.1
  have _ : Finite (riemannRochSpace D.1) := Module.finite_of_finite k
  let _ : Fintype (riemannRochSpace D.1) := Fintype.ofFinite _; let q := Nat.card k
  let L_D : Finset ↥(holomorphyRing S) := Finset.univ.image (riemannRochToHolomorphy D.2)
  have hL_card : L_D.card = q ^ Divisor.dim D.1 := by
    rw [Finset.card_image_of_injective _ (riemannRochToHolomorphy_injective D.2),
      Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_riemannRochSpace hF D.1]
  let BaseZero := Finset.univ.filter fun a' : Fin d → riemannRochSpace D.1 ↦
    MvPolynomial.eval (riemannRochTupleToHolomorphy D.2 d a') H = 0
  have hBaseZero_card : BaseZero.card ≤ H.totalDegree * (q ^ Divisor.dim D.1) ^ (d - 1) := by
    let emb := riemannRochTupleToHolomorphy D.2 d; have hmap_sub : BaseZero.image emb ⊆
        (Fintype.piFinset fun _ : Fin d ↦ L_D).filter fun y' ↦ MvPolynomial.eval y' H = 0 := by
      intro y' hy'; obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hy'
      simp only [BaseZero, Finset.mem_filter, Finset.mem_univ, true_and] at ha'
      simp only [Finset.mem_filter, Fintype.mem_piFinset, L_D, Finset.mem_image, Finset.mem_univ,
        true_and]; exact ⟨fun i ↦ ⟨a' i, Subtype.ext (by simp [emb])⟩, ha'⟩
    have hsz := PaperLib.MvPolynomial.card_roots_le_totalDegree_mul_pow
      L_D (Finset.univ_nonempty.image _) hH le_rfl
    rw [hL_card] at hsz; have hinj_emb := riemannRochTupleToHolomorphy_injective D.2 d
    exact ((Finset.card_image_of_injective _ hinj_emb).symm.trans_le
      (Finset.card_le_card hmap_sub)).trans hsz
  let BaseNonzero := Finset.univ.filter fun a' : Fin d → riemannRochSpace D.1 ↦
    MvPolynomial.eval (riemannRochTupleToHolomorphy D.2 d a') H ≠ 0
  let goodFiber (a' : Fin d → riemannRochSpace D.1) : Finset (riemannRochSpace D.1) :=
    Finset.univ.filter fun a₀ ↦ riemannRochTupleToHolomorphy D.2 (d + 1) (Fin.cons a₀ a') ∈ BadLarge
  have hgoodFiber_card : ∀ a' ∈ BaseNonzero,
      (goodFiber a').card ≤ N_large * (2 * M_X) * q ^ K₀ := fun a' ha' ↦ by
    simp only [BaseNonzero, Finset.mem_filter, Finset.mem_univ, true_and] at ha'
    let y' := riemannRochTupleToHolomorphy D.2 d a'; let z : F := (MvPolynomial.eval y' H : F)
    have hz0 : z ≠ 0 := fun h0 ↦ ha' (Subtype.ext h0)
    have hz_mem : z ∈ riemannRochSpace (D_H + H.totalDegree • D.1) := hDH_eval a'
    have hDtot_nonneg : 0 ≤ D_H + H.totalDegree • D.1 :=
      add_nonneg hDH_nonneg (nsmul_nonneg (mem_divisorsSupportedOutside_iff.mp D.2).1 _)
    let B_deg := (Divisor.degree (D_H + H.totalDegree • D.1)).toNat
    let P_cand : Finset (Place k F) :=
      (Place.finite_setOf_degree_le hF B_deg).toFinset.filter fun P ↦
        ∃ (hP : P ∈ placesOfDegreeGe S t), Divisor.degree D.1 - C < P.degree ∧
          MvPolynomial.eval y' H ∈ holomorphyCenterIdeal (placesOfDegreeGe_subset S t hP)
    have hP_cand_card : P_cand.card ≤ N_large := by
      simpa [N_large] using card_places_deg_gt_of_mem_riemannRochSpace hF hDtot_nonneg hz0 hz_mem
        (d₀ := d₀) (e := 1) zero_lt_one P_cand
        (fun P hP ↦ by
          obtain ⟨_, hP_deg, _⟩ := (Finset.mem_filter.mp hP).2
          have h1 : (d₀ : ℤ) < P.degree := by
            dsimp only [d₀]; rwa [Int.toNat_of_nonneg (sub_nonneg.mpr hD_deg)]
          exact_mod_cast h1)
        (fun P hP ↦ by
          obtain ⟨hPt, _, hH_mem⟩ := (Finset.mem_filter.mp hP).2
          have hpos := (P.valuation_lt_one_iff_ord_pos hz0).mp
            ((mem_holomorphyCenterIdeal_iff (placesOfDegreeGe_subset S t hPt) _).mp hH_mem)
          omega)
    let fiberAtPlace (P : Place k F) : Finset (riemannRochSpace D.1) := if hPS : P ∈ S then
        let π := (holomorphyToResidueField hPS).toRingHom
        Finset.univ.filter fun a₀ : riemannRochSpace D.1 ↦ π (riemannRochToHolomorphy D.2 a₀) ∈
          polyUnionRoots ((f₁.map (MvPolynomial.eval y')).map π)
            ((g₁.map (MvPolynomial.eval y')).map π)
      else ∅
    have hfiberAtPlace_card : ∀ P ∈ P_cand, (fiberAtPlace P).card ≤ (2 * M_X) * q ^ K₀ := by
      intro P hP; obtain ⟨hPt, hP_deg, _⟩ := (Finset.mem_filter.mp hP).2
      have hPS : P ∈ S := placesOfDegreeGe_subset S t hPt
      dsimp only [fiberAtPlace]; rw [dite_eq_left hPS]
      have hdim_le : Divisor.dim (D.1 - AlgebraicGeometry.WeilDivisor.ofPoint P) ≤ K₀ := by
        have hdim := dim_le_max_zero_degree_add_finrank hF
          (D.1 - AlgebraicGeometry.WeilDivisor.ofPoint P)
        rw [Divisor.degree_sub, Divisor.degree_ofPoint P] at hdim
        exact Int.ofNat_le.mp (hdim.trans (by dsimp only [K₀]; omega))
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq,
        Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
          Finset.mem_coe.trans (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))))]
      exact card_fiber_polyUnionRoots_le hF D hPS
        ((f₁.map (MvPolynomial.eval y')).map (holomorphyToResidueField hPS).toRingHom)
        ((g₁.map (MvPolynomial.eval y')).map (holomorphyToResidueField hPS).toRingHom)
        (Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans hdeg_f₁))
        (Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans hdeg_g₁)) hdim_le
    have hgood_sub : goodFiber a' ⊆ P_cand.biUnion fiberAtPlace := by
      intro a₀ ha₀; simp only [goodFiber, Finset.mem_filter, Finset.mem_univ, true_and] at ha₀
      obtain ⟨P, hPt, hP_deg, hH_mem, hfg_or⟩ := hBad_spec _ ha₀
      have htail_eq : Fin.tail (riemannRochTupleToHolomorphy D.2 (d + 1) (Fin.cons a₀ a')) = y' :=
        funext fun i ↦ Subtype.ext (by simp [y', Fin.tail])
      have hzero_eq : riemannRochTupleToHolomorphy D.2 (d + 1) (Fin.cons a₀ a') 0 =
          riemannRochToHolomorphy D.2 a₀ := Subtype.ext (by simp)
      rw [htail_eq] at hH_mem hfg_or; rw [hzero_eq] at hfg_or
      have hPS : P ∈ S := placesOfDegreeGe_subset S t hPt; have hord : (1 : ℤ) ≤ P.ord z := by
        have hpos := (P.valuation_lt_one_iff_ord_pos hz0).mp
          ((mem_holomorphyCenterIdeal_iff hPS _).mp hH_mem); omega
      have hdeg_le_B : P.degree ≤ B_deg := by
        have hsum := sum_degree_mul_ord_le_degree_of_mem_riemannRochSpace hF hDtot_nonneg hz0 hz_mem
          (T := {P}) (fun Q hQ ↦ by rw [Finset.mem_singleton] at hQ; subst hQ; omega)
        simp only [Finset.sum_singleton] at hsum
        exact Int.ofNat_le.mp (by
          dsimp only [B_deg]; rw [Int.toNat_of_nonneg (Divisor.degree_nonneg hDtot_nonneg)]
          nlinarith)
      refine Finset.mem_biUnion.mpr ⟨P, by
        simp only [P_cand, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hdeg_le_B, hPt, hP_deg, hH_mem⟩, ?_⟩
      dsimp only [fiberAtPlace]; rw [dite_eq_left hPS]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hfg_or with ⟨hf_mem, hf_ne⟩ | ⟨hg_mem, hg_ne⟩
      · refine mem_polyUnionRoots_of_left hf_ne ?_
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
        rw [holomorphyCenterIdeal_def, RingHom.mem_ker] at hf_mem; exact hf_mem
      · refine mem_polyUnionRoots_of_right hg_ne ?_
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
        rw [holomorphyCenterIdeal_def, RingHom.mem_ker] at hg_mem; exact hg_mem
    exact ((Finset.card_le_card hgood_sub).trans
      (card_biUnion_fiber_le P_cand _ _ hfiberAtPlace_card)).trans
      (by simpa [mul_assoc] using Nat.mul_le_mul_right _ hP_cand_card)
  let AllBad := Finset.univ.filter fun a : Fin (d + 1) → riemannRochSpace D.1 ↦
    riemannRochTupleToHolomorphy D.2 (d + 1) a ∈ BadLarge
  let SetZero := BaseZero.biUnion fun a' ↦ Finset.univ.image fun a₀ : riemannRochSpace D.1 ↦
    Fin.cons (α := fun _ ↦ riemannRochSpace D.1) a₀ a'
  let SetNonzero := BaseNonzero.biUnion fun a' ↦
    (goodFiber a').image fun a₀ ↦ Fin.cons (α := fun _ ↦ riemannRochSpace D.1) a₀ a'
  have hAllBad_sub : AllBad ⊆ SetZero ∪ SetNonzero := fun a ha ↦ by
    simp only [AllBad, Finset.mem_filter, Finset.mem_univ, true_and] at ha; rw [Finset.mem_union]
    by_cases hH0 : MvPolynomial.eval (riemannRochTupleToHolomorphy D.2 d (Fin.tail a)) H = 0
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨Fin.tail a, by simp [BaseZero, hH0],
        Finset.mem_image.mpr ⟨a 0, Finset.mem_univ _, Fin.cons_self_tail a⟩⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨Fin.tail a, by simp [BaseNonzero, hH0],
        Finset.mem_image.mpr ⟨a 0, by
          simp only [goodFiber, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_self_tail]
          exact ha, Fin.cons_self_tail a⟩⟩)
  have hRR_card : (Finset.univ : Finset (riemannRochSpace D.1)).card = q ^ Divisor.dim D.1 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, natCard_riemannRochSpace hF D.1]
  have hSetZero_card : SetZero.card ≤ H.totalDegree * (q ^ Divisor.dim D.1) ^ d :=
    ((card_biUnion_fiber_le BaseZero _ (q ^ Divisor.dim D.1) fun _ _ ↦
      Finset.card_image_le.trans_eq hRR_card).trans
      (Nat.mul_le_mul_right _ hBaseZero_card)).trans_eq (by
        rw [show (q ^ Divisor.dim D.1) ^ d = (q ^ Divisor.dim D.1) ^ ((d - 1) + 1) by
          congr 1; omega, pow_succ]; ring)
  have hSetNonzero_card : SetNonzero.card ≤
      (N_large * (2 * M_X) * q ^ K₀) * (q ^ Divisor.dim D.1) ^ d := by
    have hBN : BaseNonzero.card ≤ (q ^ Divisor.dim D.1) ^ d := (Finset.card_filter_le _ _).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← Finset.card_univ, hRR_card])
    exact ((card_biUnion_fiber_le BaseNonzero _ _ fun a' ha' ↦
      Finset.card_image_le.trans (hgoodFiber_card a' ha')).trans
      (Nat.mul_le_mul_right _ hBN)).trans_eq (mul_comm _ _)
  have hAllBad_card : AllBad.card ≤
      (H.totalDegree + N_large * (2 * M_X) * q ^ K₀) * (q ^ Divisor.dim D.1) ^ d := by
    rw [add_mul]; exact ((Finset.card_le_card hAllBad_sub).trans
      (Finset.card_union_le _ _)).trans (Nat.add_le_add hSetZero_card hSetNonzero_card)
  have hcard_eq : Nat.card {a : Fin (d + 1) → riemannRochSpace D.1 //
      riemannRochTupleToHolomorphy D.2 (d + 1) a ∈ BadLarge} = AllBad.card := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ by simp [AllBad])
  rw [hcard_eq]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hAllBad_card) (by positivity)).trans_eq ?_
  rw [mul_add, mul_one, pow_add, ← pow_mul]; push_cast
  rw [mul_comm ((Nat.card k : ℝ) ^ (Divisor.dim D.1 * d))]
  exact mul_div_mul_right _ _
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := k)).ne' : (Nat.card k : ℝ) ≠ 0))
/-- Tail convergence of `∑'_{P ∈ placesOfDegreeGe S t} (Nat.card k)^(-2 * P.degree) → 0` as
`t → ∞`. -/
private theorem tendsto_tsum_placesOfDegreeGe_inv_sq [Finite k] (hF : IsFunctionField k F)
    (S : Set (Place k F)) :
    Filter.Tendsto
      (fun t : ℕ ↦ ∑' P : placesOfDegreeGe S t, ((Nat.card k : ℝ) ^ (2 * P.1.degree))⁻¹)
      Filter.atTop (𝓝 0) := by
  classical
  let g : S → ℝ := fun P ↦ ((Nat.card k : ℝ) ^ (2 * P.1.degree))⁻¹; have hg : Summable g :=
    (summable_inv_card_pow_mul_degree hF (le_rfl : 2 ≤ 2)).comp_injective Subtype.val_injective
  let H : ℕ → Finset S := fun t ↦
    ((finite_diff_placesOfDegreeGe hF S t).toFinset).subtype (fun P ↦ P ∈ S)
  have hmem_H : ∀ (t : ℕ) (P : S), P ∈ H t ↔ P.1.degree < t := fun t P ↦ by
    simp only [H, Finset.mem_subtype, Set.Finite.mem_toFinset, Set.mem_sdiff,
      mem_placesOfDegreeGe_iff, not_and, not_le]
    exact ⟨fun ⟨_, hlt⟩ ↦ hlt P.2, fun hlt ↦ ⟨P.2, fun _ ↦ hlt⟩⟩
  have hH_atTop : Filter.Tendsto H Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun K ↦ ⟨K.sup (fun P : S ↦ P.1.degree) + 1, fun t ht P hPK ↦ by
      rw [hmem_H]; exact (Finset.le_sup (f := fun Q : S ↦ Q.1.degree) hPK).trans_lt (by omega)⟩
  have hsplit : ∀ t : ℕ, (∑' P : placesOfDegreeGe S t, ((Nat.card k : ℝ) ^ (2 * P.1.degree))⁻¹) =
        (∑' P : S, g P) - ∑ P ∈ H t, g P := fun t ↦ by
    let eqv : placesOfDegreeGe S t ≃ {P : S // P ∉ (H t : Set S)} :=
      { toFun := fun P ↦ ⟨⟨P.1, (mem_placesOfDegreeGe_iff.mp P.2).1⟩, fun hmem ↦
          not_lt_of_ge (mem_placesOfDegreeGe_iff.mp P.2).2
            ((hmem_H t ⟨P.1, (mem_placesOfDegreeGe_iff.mp P.2).1⟩).mp hmem)⟩
        invFun := fun P ↦ ⟨P.1.1, mem_placesOfDegreeGe_iff.mpr
          ⟨P.1.2, not_lt.mp fun hlt ↦ P.2 ((hmem_H t P.1).mpr hlt)⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hcomp := hg.sum_add_tsum_compl (s := H t)
    change (∑' c : placesOfDegreeGe S t, g (eqv c).1) = _
    rw [eqv.tsum_eq (fun P ↦ g P.1)]; exact eq_sub_of_add_eq' hcomp
  simp_rw [hsplit]
  exact ((tendsto_const_nhds (x := ∑' P : S, g P)).sub (hg.hasSum.comp hH_atTop)).trans_eq
    (congrArg 𝓝 (sub_self _))
/-- Auxiliary bound when one of `f, g` is zero while `IsRelPrime` holds over `F`. -/
private theorem ekedahl_tendsto_of_eq_zero (hF : IsFunctionField k F)
    (S : Set (Place k F)) (d : ℕ)
    {f g : MvPolynomial (Fin d) ↥(holomorphyRing S)}
    (hcop : IsRelPrime (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) f)
      (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) g))
    (hzero : f = 0 ∨ g = 0) :
    Filter.Tendsto (fun t : ℕ ↦ upperDensity S d (commonRootBadSet S d f g t))
      Filter.atTop (𝓝 0) := by
  have huniv_const : ∀ u : MvPolynomial (Fin d) ↥(holomorphyRing S),
      IsUnit (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) u) →
      ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ (P : Place k F) (hP : P ∈ placesOfDegreeGe S t)
        (y : Fin d → ↥(holomorphyRing S)),
        MvPolynomial.eval y u ∉ holomorphyCenterIdeal (placesOfDegreeGe_subset S t hP) := by
    intro u hu; obtain ⟨v, hv⟩ := hu.exists_right_inv
    have huF0 : MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) u ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hv; exact zero_ne_one hv
    have hvF0 : v ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hv; exact zero_ne_one hv
    have hdeg_sum := MvPolynomial.totalDegree_mul_of_isDomain huF0 hvF0
    rw [hv, MvPolynomial.totalDegree_one] at hdeg_sum
    have heqC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega :
      (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) u).totalDegree = 0)
    have hu0 : u.coeff 0 ≠ 0 := fun h0 ↦ huF0 (by
      rwa [show (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) u).coeff 0 = 0 by
        rw [MvPolynomial.coeff_map, h0, map_zero], map_zero] at heqC)
    have heval : ∀ y : Fin d → ↥(holomorphyRing S), MvPolynomial.eval y u = u.coeff 0 := fun y ↦
      Subtype.ext (by
        have h1 := congrArg (MvPolynomial.eval fun i ↦ algebraMap ↥(holomorphyRing S) F (y i)) heqC
        rw [MvPolynomial.eval_map, MvPolynomial.eval_C, MvPolynomial.coeff_map] at h1
        have h2 := MvPolynomial.hom_eval₂ u (RingHom.id _)
          (algebraMap ↥(holomorphyRing S) F) y
        rw [RingHom.comp_id] at h2; exact h2.trans h1)
    obtain ⟨t₀, ht₀⟩ := exists_deg_bound_notMem_holomorphyCenterIdeal hF hu0
    exact ⟨t₀, fun t ht P hP y hmem ↦ ht₀ t ht P hP (heval y ▸ hmem)⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℕ, ∀ t ≥ t₀, commonRootBadSet S d f g t = ∅ := by
    rcases hzero with rfl | rfl
    · rw [map_zero, isRelPrime_zero_left] at hcop; obtain ⟨t₀, ht₀⟩ := huniv_const g hcop
      exact ⟨t₀, fun t ht ↦ Set.eq_empty_of_forall_notMem fun y hy ↦ by
        obtain ⟨P, hP, _, hg_mem⟩ := (mem_commonRootBadSet_iff).mp hy; exact ht₀ t ht P hP y hg_mem⟩
    · rw [map_zero, isRelPrime_zero_right] at hcop; obtain ⟨t₀, ht₀⟩ := huniv_const f hcop
      exact ⟨t₀, fun t ht ↦ Set.eq_empty_of_forall_notMem fun y hy ↦ by
        obtain ⟨P, hP, hf_mem, _⟩ := (mem_commonRootBadSet_iff).mp hy; exact ht₀ t ht P hP y hf_mem⟩
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩)
  dsimp only; rw [ht₀ t ht, upperDensity_empty]

/-- Inductive step `d → d + 1` (`1 ≤ d`) for Ekedahl's sieve. -/
private theorem ekedahl_inductive_step [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) {d : ℕ} (hd : 1 ≤ d)
    (ih : ∀ f₀ g₀ : MvPolynomial (Fin d) ↥(holomorphyRing S), IsRelPrime
        (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) f₀)
        (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) g₀) →
      Filter.Tendsto (fun t : ℕ ↦ upperDensity S d (commonRootBadSet S d f₀ g₀ t))
        Filter.atTop (𝓝 0))
    (f g : MvPolynomial (Fin (d + 1)) ↥(holomorphyRing S))
    (hcop : IsRelPrime (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) f)
      (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) g)) :
    Filter.Tendsto (fun t : ℕ ↦ upperDensity S (d + 1) (commonRootBadSet S (d + 1) f g t))
      Filter.atTop (𝓝 0) := by
  classical
  by_cases hf0 : f = 0; · exact ekedahl_tendsto_of_eq_zero hF S (d + 1) hcop (Or.inl hf0)
  by_cases hg0 : g = 0; · exact ekedahl_tendsto_of_eq_zero hF S (d + 1) hcop (Or.inr hg0)
  obtain ⟨E⟩ := exists_eliminationData hF hS_ne_univ f g hcop
  have hc_ne0 : ∀ (p : MvPolynomial (Fin (d + 1)) ↥(holomorphyRing S))
      (c : MvPolynomial (Fin d) ↥(holomorphyRing S))
      (q₁ : Polynomial (MvPolynomial (Fin d) ↥(holomorphyRing S))),
      p ≠ 0 → Polynomial.C (MvPolynomial.C (E.α ^ 2)) *
        MvPolynomial.finSuccEquiv (↥(holomorphyRing S)) d p = Polynomial.C c * q₁ → c ≠ 0 := by
    intro p c q₁ hp0 hfac hc0; rw [hc0, Polynomial.C_0, zero_mul, mul_eq_zero] at hfac
    rcases hfac with hC | hfin
    · exact E.hα0 (mul_self_eq_zero.mp (by
        simpa [pow_two] using congrArg (fun r : Polynomial (MvPolynomial (Fin d) _) ↦
          (r.coeff 0).coeff 0) hC))
    · exact hp0 ((MvPolynomial.finSuccEquiv _ d).injective (by simpa using hfin))
  let H : MvPolynomial (Fin d) ↥(holomorphyRing S) := E.c₁ * E.c₂ * E.h
  have hH0 : H ≠ 0 := mul_ne_zero
    (mul_ne_zero (hc_ne0 f E.c₁ E.f₁ hf0 E.hfac_f) (hc_ne0 g E.c₂ E.g₁ hg0 E.hfac_g)) E.hh0
  let liftTail (p q : MvPolynomial (Fin d) ↥(holomorphyRing S)) (t : ℕ) :=
    {y : Fin (d + 1) → ↥(holomorphyRing S) | Fin.tail y ∈ commonRootBadSet S d p q t}
  let GoodBad (t : ℕ) : Set (Fin (d + 1) → ↥(holomorphyRing S)) :=
    {y | ∃ (P : Place k F) (hP : P ∈ placesOfDegreeGe S t),
      isGoodResidueRoot H E.f₁ E.g₁ (placesOfDegreeGe_subset S t hP) y}
  have hsub_union : ∀ t : ℕ, commonRootBadSet S (d + 1) f g t ⊆
      liftTail E.c₁ E.c₂ t ∪ (liftTail E.a₁ E.b₁ t ∪ (liftTail E.a₂ E.b₂ t ∪ GoodBad t)) := by
    intro t y hy; obtain ⟨P, hP, hf_mem, hg_mem⟩ := (mem_commonRootBadSet_iff).mp hy
    let hPS := placesOfDegreeGe_subset S t hP; let π := (holomorphyToResidueField hPS).toRingHom
    have hker : ∀ z, z ∈ holomorphyCenterIdeal hPS ↔ π z = 0 := fun _ ↦ by
      rw [holomorphyCenterIdeal_def, RingHom.mem_ker]; rfl
    let y' := Fin.tail y; have hfac_eval : ∀ (p : MvPolynomial (Fin (d + 1)) ↥(holomorphyRing S))
        (c : MvPolynomial (Fin d) ↥(holomorphyRing S))
        (q₁ : Polynomial (MvPolynomial (Fin d) ↥(holomorphyRing S))),
        Polynomial.C (MvPolynomial.C (E.α ^ 2)) *
          MvPolynomial.finSuccEquiv (↥(holomorphyRing S)) d p = Polynomial.C c * q₁ →
        MvPolynomial.eval y p ∈ holomorphyCenterIdeal hPS →
        π (MvPolynomial.eval y' c) * π ((q₁.map (MvPolynomial.eval y')).eval (y 0)) = 0 :=
      fun p c q₁ hfac hp_mem ↦ by
      have h1 := congrArg (fun r : Polynomial (MvPolynomial (Fin d) _) ↦
        π ((r.map (MvPolynomial.eval y')).eval (y 0))) hfac
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
        MvPolynomial.eval_C, ← eval_eq_eval_map_finSuccEquiv p y, map_mul,
        (hker _).mp hp_mem, mul_zero, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_mul, Polynomial.eval_C, map_mul] at h1
      exact h1.symm
    rcases mul_eq_zero.mp (hfac_eval f E.c₁ E.f₁ E.hfac_f hf_mem) with hc₁P | hf₁P
    · rcases mul_eq_zero.mp (hfac_eval g E.c₂ E.g₁ E.hfac_g hg_mem) with hc₂P | hg₁P
      · exact Or.inl ((mem_commonRootBadSet_iff).mpr ⟨P, hP, (hker _).mpr hc₁P, (hker _).mpr hc₂P⟩)
      · by_cases hg1_zero : (E.g₁.map (MvPolynomial.eval y')).map π = 0
        · obtain ⟨ha₂, hb₂⟩ := E.hzero_g₁ π y' hg1_zero
          exact Or.inr (Or.inr (Or.inl ((mem_commonRootBadSet_iff).mpr
            ⟨P, hP, (hker _).mpr ha₂, (hker _).mpr hb₂⟩)))
        · refine Or.inr (Or.inr (Or.inr ⟨P, hP, ?_, Or.inr ⟨(hker _).mpr hg₁P, hg1_zero⟩⟩))
          rw [hker]; simp [H, y', hc₁P]
    · by_cases hf1_zero : (E.f₁.map (MvPolynomial.eval y')).map π = 0
      · obtain ⟨ha₁, hb₁⟩ := E.hzero_f₁ π y' hf1_zero
        exact Or.inr (Or.inl ((mem_commonRootBadSet_iff).mpr
          ⟨P, hP, (hker _).mpr ha₁, (hker _).mpr hb₁⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨P, hP, ?_, Or.inl ⟨(hker _).mpr hf₁P, hf1_zero⟩⟩))
        rw [hker]; simp only [H, map_mul, mul_eq_zero]
        rcases mul_eq_zero.mp (hfac_eval g E.c₂ E.g₁ E.hfac_g hg_mem) with hc₂P | hg₁P
        · exact Or.inl (Or.inr hc₂P)
        · right; have h1 := congrArg (fun r : Polynomial (MvPolynomial (Fin d) _) ↦
            π ((r.map (MvPolynomial.eval y')).eval (y 0))) E.hbezout
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, map_add, map_mul] at h1
          rw [hf₁P, hg₁P, mul_zero, mul_zero, add_zero] at h1; exact h1.symm
  have hGoodBad_tendsto :
      Filter.Tendsto (fun t : ℕ ↦ upperDensity S (d + 1) (GoodBad t)) Filter.atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := exists_deg_bound_dim_sub hF
    obtain ⟨D_H, hDH_nonneg, hDH_eval⟩ := exists_divisor_riemannRoch_eval hF H
    obtain ⟨t₀, ht₀⟩ := exists_deg_bound_map_residueField_ne_zero hF hH0
    obtain ⟨C_rr, C₀_rr, hRR_eq⟩ := exists_deg_bound_riemannRoch hF
    let M_X := max E.f₁.natDegree E.g₁.natDegree
    let K₀ := (C + Module.finrank k (algebraicClosure k F)).toNat
    let N_const := (Divisor.degree D_H + H.totalDegree * max 0 (C - 1)).toNat + H.totalDegree
    let tailSum : ℕ → ℝ := fun t ↦ ((H.totalDegree * (2 * M_X) : ℕ) : ℝ) *
      ∑' P : placesOfDegreeGe S t, ((Nat.card k : ℝ) ^ (2 * P.1.degree))⁻¹
    have hbound_t : ∀ t ≥ t₀, upperDensity S (d + 1) (GoodBad t) ≤ tailSum t := fun t ht ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let errTerm : ↥(divisorsSupportedOutside S) → ℝ := fun D ↦
        ((H.totalDegree + N_const * (2 * M_X) * Nat.card k ^ K₀ : ℕ) : ℝ) /
          ((Nat.card k : ℝ) ^ Divisor.dim D.1)
      have herr_tendsto : Filter.Tendsto errTerm Filter.atTop (𝓝 0) := by
        have hdim_atTop : Filter.Tendsto (fun D : ↥(divisorsSupportedOutside S) ↦ Divisor.dim D.1)
            Filter.atTop Filter.atTop := Filter.tendsto_atTop_atTop.mpr fun M ↦ by
          obtain ⟨D₀, hD₀⟩ := (eventually_degree_ge_divisorsSupportedOutside hF hS_ne_univ
            (max C_rr ((M : ℤ) - C₀_rr))).exists
          refine ⟨D₀, fun D hDD ↦ ?_⟩; have hdegD := hD₀.trans (Divisor.degree_le_of_le hDD)
          have hdimD := hRR_eq D.1 ((le_max_left _ _).trans hdegD)
          have h2 := (le_max_right C_rr ((M : ℤ) - C₀_rr)).trans hdegD; omega
        simpa [errTerm] using tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop_atTop_of_one_lt
            (by exact_mod_cast Finite.one_lt_card (α := k) : (1 : ℝ) < (Nat.card k : ℝ))).comp
            hdim_atTop)
      refine upperDensity_le_of_eventually_le ?_
      filter_upwards [herr_tendsto.eventually (Iio_mem_nhds hε),
        eventually_degree_ge_divisorsSupportedOutside hF hS_ne_univ (max C 1)] with D hD_err hD_deg1
      have hD_degC : C ≤ Divisor.degree D.1 := (le_max_left C 1).trans hD_deg1
      let BadSmall : Set (Fin (d + 1) → ↥(holomorphyRing S)) :=
        {y | ∃ (P : Place k F) (hP : P ∈ placesOfDegreeGe S t), C ≤ Divisor.degree D.1 - P.degree ∧
          isGoodResidueRoot H E.f₁ E.g₁ (placesOfDegreeGe_subset S t hP) y}
      let BadLarge : Set (Fin (d + 1) → ↥(holomorphyRing S)) :=
        {y | ∃ (P : Place k F) (hP : P ∈ placesOfDegreeGe S t), Divisor.degree D.1 - C < P.degree ∧
          isGoodResidueRoot H E.f₁ E.g₁ (placesOfDegreeGe_subset S t hP) y}
      have hGB_sub : GoodBad t ⊆ BadSmall ∪ BadLarge := fun y ⟨P, hP, hrest⟩ ↦ by
        rcases le_or_gt C (Divisor.degree D.1 - P.degree) with hle | hgt
        exacts [Or.inl ⟨P, hP, hle, hrest⟩, Or.inr ⟨P, hP, by omega, hrest⟩]
      let B_small : Finset (Place k F) :=
        (Place.finite_setOf_degree_le hF (Divisor.degree D.1 - C).toNat).toFinset.filter fun P ↦
          P ∈ placesOfDegreeGe S t ∧ C ≤ Divisor.degree D.1 - P.degree
      let BadAt (P : Place k F) : Set (Fin (d + 1) → ↥(holomorphyRing S)) :=
        if hPS : P ∈ S then {y | isGoodResidueRoot H E.f₁ E.g₁ hPS y} else ∅
      have hSmall_sub : BadSmall ⊆ ⋃ P ∈ B_small, BadAt P := fun y ⟨P, hPt, hP_deg, hrest⟩ ↦ by
        have hPS : P ∈ S := placesOfDegreeGe_subset S t hPt
        have hdeg_le : P.degree ≤ (Divisor.degree D.1 - C).toNat := Int.ofNat_le.mp (by
          rw [Int.toNat_of_nonneg (sub_nonneg.mpr hD_degC)]; omega)
        refine Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
        · simp only [B_small, Finset.mem_filter, Set.Finite.mem_toFinset]
          exact ⟨hdeg_le, hPt, hP_deg⟩
        · dsimp only [BadAt]; rw [dite_eq_left hPS]; exact hrest
      have hSmall_ratio : boxDensityRatio S (d + 1) BadSmall D ≤ tailSum t := by
        have hsumm : Summable fun P : placesOfDegreeGe S t ↦
            ((H.totalDegree * (2 * M_X) : ℕ) : ℝ) * ((Nat.card k : ℝ) ^ (2 * P.1.degree))⁻¹ :=
          ((summable_inv_card_pow_mul_degree hF (le_rfl : 2 ≤ 2)).comp_injective
            Subtype.val_injective).mul_left _
        have hfin_le : ∀ T : Finset (Place k F), boxDensityRatio S (d + 1) (⋃ P ∈ T, BadAt P) D ≤
            ∑ P ∈ T, boxDensityRatio S (d + 1) (BadAt P) D := fun T ↦ by
          induction T using Finset.induction_on with
          | empty => simp
          | insert P T' hPT' ihT =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert hPT']
            exact (boxDensityRatio_union_le hF S (d + 1) _ _ D).trans (add_le_add_right ihT _)
        let B_sub := B_small.subtype (fun P ↦ P ∈ placesOfDegreeGe S t)
        calc boxDensityRatio S (d + 1) BadSmall D
            ≤ ∑ P ∈ B_small, boxDensityRatio S (d + 1) (BadAt P) D :=
              (boxDensityRatio_mono hF hSmall_sub D).trans (hfin_le B_small)
          _ ≤ ∑ P ∈ B_small, ((H.totalDegree * (2 * M_X) : ℕ) : ℝ) *
                ((Nat.card k : ℝ) ^ (2 * P.degree))⁻¹ := Finset.sum_le_sum fun P hP ↦ by
              obtain ⟨hPt, hP_deg⟩ := (Finset.mem_filter.mp hP).2
              have hPS : P ∈ S := placesOfDegreeGe_subset S t hPt; rw [boxDensityRatio_def]
              simpa [div_eq_mul_inv] using box_ratio_small_place_le hF hC hd D hPS hP_deg H
                (ht₀ t ht P hPt) E.f₁ E.g₁ M_X (le_max_left _ _) (le_max_right _ _) (BadAt P)
                fun y hy ↦ by dsimp only [BadAt] at hy; rwa [dite_eq_left hPS] at hy
          _ = ∑ P ∈ B_sub, ((H.totalDegree * (2 * M_X) : ℕ) : ℝ) *
                ((Nat.card k : ℝ) ^ (2 * P.1.degree))⁻¹ :=
              (Finset.sum_bij (fun (P : placesOfDegreeGe S t) (_ : P ∈ B_sub) ↦ P.1)
                (fun P hP ↦ Finset.mem_subtype.mp hP) (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun P hP ↦ ⟨⟨P, (Finset.mem_filter.mp hP).2.1⟩, Finset.mem_subtype.mpr hP, rfl⟩)
                fun _ _ ↦ rfl).symm
          _ ≤ tailSum t := by
              simpa [tailSum, tsum_mul_left] using hsumm.sum_le_tsum B_sub fun P _ ↦ by positivity
      have hN_le : (Divisor.degree (D_H + H.totalDegree • D.1)).toNat /
          ((Divisor.degree D.1 - C).toNat + 1) ≤ N_const := by
        let d₀ := (Divisor.degree D.1 - C).toNat
        rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos d₀)]
        have hd₀_eq : (d₀ : ℤ) = Divisor.degree D.1 - C :=
          Int.toNat_of_nonneg (sub_nonneg.mpr hD_degC)
        have h1 : Divisor.degree (D_H + H.totalDegree • D.1) ≤ ((N_const * (d₀ + 1) : ℕ) : ℤ) := by
          rw [Divisor.degree_add, ← natCast_zsmul, Divisor.degree_zsmul]; push_cast [N_const]
          have hDH_nonneg_deg : 0 ≤ Divisor.degree D_H := Divisor.degree_nonneg hDH_nonneg
          have hnonneg_base : 0 ≤ Divisor.degree D_H + H.totalDegree * max 0 (C - 1) := by
            positivity
          rw [Int.toNat_of_nonneg hnonneg_base,
            show Divisor.degree D.1 = ((d₀ : ℤ) + 1) + (C - 1) by linarith]
          nlinarith [hDH_nonneg_deg, le_max_left (0 : ℤ) (C - 1), le_max_right (0 : ℤ) (C - 1),
            show (1 : ℤ) ≤ (d₀ : ℤ) + 1 by omega]
        exact (Int.toNat_le.mpr h1).trans (by rw [Nat.succ_eq_add_one]; nlinarith)
      have hLarge_ratio : boxDensityRatio S (d + 1) BadLarge D ≤ errTerm D := by
        rw [boxDensityRatio_def]
        refine (box_ratio_large_places_le hF hd D hD_degC t H hH0 hDH_nonneg (hDH_eval D)
          E.f₁ E.g₁ M_X (le_max_left _ _) (le_max_right _ _) BadLarge (fun _ hy ↦ hy)).trans
          (div_le_div_of_nonneg_right ?_ (by positivity))
        exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN_le)) _
      exact ((boxDensityRatio_mono hF hGB_sub D).trans
        (boxDensityRatio_union_le hF S (d + 1) BadSmall BadLarge D)).trans
        (add_le_add hSmall_ratio (hLarge_ratio.trans hD_err.le))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [tailSum] using tendsto_const_nhds.mul (tendsto_tsum_placesOfDegreeGe_inv_sq hF S))
      (Filter.Eventually.of_forall fun t ↦ upperDensity_nonneg hF S (d + 1) (GoodBad t))
      (Filter.eventually_atTop.mpr ⟨t₀, hbound_t⟩)
  have hproj_tendsto : ∀ (p q : MvPolynomial (Fin d) ↥(holomorphyRing S)),
      IsRelPrime (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) p)
        (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) q) →
      Filter.Tendsto (fun t : ℕ ↦ upperDensity S (d + 1)
        {y : Fin (d + 1) → ↥(holomorphyRing S) | Fin.tail y ∈ commonRootBadSet S d p q t})
        Filter.atTop (𝓝 0) := fun p q hpq ↦ by
    simp_rw [upperDensity_tail_shift_eq hF S d]; exact ih p q hpq
  have hsum_tendsto : Filter.Tendsto (fun t : ℕ ↦ upperDensity S (d + 1) (liftTail E.c₁ E.c₂ t) +
      (upperDensity S (d + 1) (liftTail E.a₁ E.b₁ t) +
        (upperDensity S (d + 1) (liftTail E.a₂ E.b₂ t) +
          upperDensity S (d + 1) (GoodBad t)))) Filter.atTop (𝓝 0) := by
    simpa [liftTail] using (hproj_tendsto E.c₁ E.c₂ E.hcop_c).add
      ((hproj_tendsto E.a₁ E.b₁ E.hcop_ab₁).add
        ((hproj_tendsto E.a₂ E.b₂ E.hcop_ab₂).add hGoodBad_tendsto))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto
    (Filter.Eventually.of_forall fun t ↦
      upperDensity_nonneg hF S (d + 1) (commonRootBadSet S (d + 1) f g t))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hu1 := upperDensity_union_le hF S (d + 1) (liftTail E.c₁ E.c₂ t)
    (liftTail E.a₁ E.b₁ t ∪ (liftTail E.a₂ E.b₂ t ∪ GoodBad t))
  have hu2 := upperDensity_union_le hF S (d + 1) (liftTail E.a₁ E.b₁ t)
    (liftTail E.a₂ E.b₂ t ∪ GoodBad t)
  have hu3 := upperDensity_union_le hF S (d + 1) (liftTail E.a₂ E.b₂ t) (GoodBad t)
  exact (upperDensity_mono hF (hsub_union t)).trans
    (hu1.trans (add_le_add_right (hu2.trans (add_le_add_right hu3 _)) _))
end Helpers
/-! ### Part 5: Ekedahl's sieve over holomorphy rings of global function fields -/
section MainTheorems
/-- **Ekedahl's sieve over holomorphy rings of global function fields**: for any proper subset
`S ≠ Set.univ` of places of a global function field `F / k` over a finite constant field `k`,
any `d ≥ 1`, and any two polynomials `f, g ∈ (holomorphyRing S)[x₀, …, x_{d-1}]` that are
relatively prime over `F`, the upper natural density of tuples in `(holomorphyRing S)^d` where
`f` and `g` share a common root modulo some place `P ∈ S` of degree `≥ t` tends to `0` as
`t → ∞`. -/
theorem ekedahl_tendsto_upperDensity_common_roots [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) (d : ℕ) (hd : 1 ≤ d)
    (f g : MvPolynomial (Fin d) ↥(holomorphyRing S))
    (hcop : IsRelPrime (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) f)
      (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) g)) :
    Filter.Tendsto (fun t : ℕ ↦ upperDensity S d (commonRootBadSet S d f g t))
      Filter.atTop (𝓝 0) := by
  induction d, hd using Nat.le_induction with
  | base => exact ekedahl_base_one hF hS_ne_univ f g hcop
  | succ m hm ih => exact ekedahl_inductive_step hF hS_ne_univ hm ih f g hcop
/-- `localTailSet` formulation of `ekedahl_tendsto_upperDensity_common_roots` in terms of
completion valuations at places `P ∈ S` of degree `≥ t`. -/
theorem ekedahl_tendsto_upperDensity_localTailSet_common_roots [Finite k] (hF : IsFunctionField k F)
    {S : Set (Place k F)} (hS_ne_univ : S ≠ Set.univ) (d : ℕ) (hd : 1 ≤ d)
    (f g : MvPolynomial (Fin d) ↥(holomorphyRing S))
    (hcop : IsRelPrime (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) f)
      (MvPolynomial.map (algebraMap ↥(holomorphyRing S) F) g)) :
    Filter.Tendsto (fun t : ℕ ↦ upperDensity S d
        (localTailSet S d (fun P ↦ {z : Fin d → P.completionPlace.integers |
            P.completionPlace.valuation (MvPolynomial.eval (fun i ↦ (z i : P.Completion))
                  (MvPolynomial.map (P.completionEmbedding.toRingHom.comp
                      (algebraMap ↥(holomorphyRing S) F : ↥(holomorphyRing S) →+* F)) f)) < 1 ∧
            P.completionPlace.valuation (MvPolynomial.eval (fun i ↦ (z i : P.Completion))
                  (MvPolynomial.map (P.completionEmbedding.toRingHom.comp
                      (algebraMap ↥(holomorphyRing S) F : ↥(holomorphyRing S) →+* F)) g)) < 1})
          t))
      Filter.atTop (𝓝 0) := by
  have hset : ∀ t : ℕ, localTailSet S d (fun P ↦ {z : Fin d → P.completionPlace.integers |
      P.completionPlace.valuation (MvPolynomial.eval (fun i ↦ (z i : P.Completion))
        (MvPolynomial.map (P.completionEmbedding.toRingHom.comp
          (algebraMap ↥(holomorphyRing S) F : ↥(holomorphyRing S) →+* F)) f)) < 1 ∧
      P.completionPlace.valuation (MvPolynomial.eval (fun i ↦ (z i : P.Completion))
        (MvPolynomial.map (P.completionEmbedding.toRingHom.comp
          (algebraMap ↥(holomorphyRing S) F : ↥(holomorphyRing S) →+* F)) g)) < 1}) t =
      commonRootBadSet S d f g t := fun t ↦ by
    ext y; simp only [mem_localTailSet_iff, mem_commonRootBadSet_iff]
    refine exists_congr fun P ↦ exists_congr fun hP ↦ ?_; let hPS := placesOfDegreeGe_subset S t hP
    have hval_eval : ∀ q : MvPolynomial (Fin d) ↥(holomorphyRing S),
        (P.completionPlace.valuation (MvPolynomial.eval
          (fun i ↦ (holomorphyToCompletionIntegersTuple hPS d y i : P.Completion))
          (MvPolynomial.map (P.completionEmbedding.toRingHom.comp
            (algebraMap ↥(holomorphyRing S) F : ↥(holomorphyRing S) →+* F)) q)) < 1) ↔
          MvPolynomial.eval y q ∈ holomorphyCenterIdeal hPS := fun q ↦ by
      have h1 : (fun i ↦ (holomorphyToCompletionIntegersTuple hPS d y i : P.Completion)) =
          fun i ↦ P.completionEmbedding (algebraMap ↥(holomorphyRing S) F (y i)) :=
        funext fun i ↦ by
          rw [holomorphyToCompletionIntegersTuple_apply, coe_holomorphyToCompletionIntegers]; rfl
      rw [h1, show MvPolynomial.eval
          (fun i ↦ P.completionEmbedding (algebraMap ↥(holomorphyRing S) F (y i)))
          (MvPolynomial.map (P.completionEmbedding.toRingHom.comp
            (algebraMap ↥(holomorphyRing S) F : ↥(holomorphyRing S) →+* F)) q) =
          P.completionEmbedding (algebraMap ↥(holomorphyRing S) F (MvPolynomial.eval y q)) by
        rw [MvPolynomial.eval_map]; exact (MvPolynomial.hom_eval₂ q (RingHom.id _)
          (P.completionEmbedding.toRingHom.comp
            (algebraMap ↥(holomorphyRing S) F : ↥(holomorphyRing S) →+* F)) y).symm,
        Place.completionPlace_valuation, Place.valuation_completionEmbedding,
        mem_holomorphyCenterIdeal_iff]; rfl
    change _ ∧ _ ↔ _; rw [hval_eval f, hval_eval g]
  simp_rw [hset]; exact ekedahl_tendsto_upperDensity_common_roots hF hS_ne_univ d hd f g hcop
end MainTheorems
end
end PaperLib.FunctionFieldDensity
