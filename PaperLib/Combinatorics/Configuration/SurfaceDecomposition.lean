module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import PaperLib.Combinatorics.Configuration.BezoutLines

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Square-Free Irreducible Surface Decomposition and Line Distribution in `ℝ³`

Develops the algebraic decomposition of nonzero real polynomials $f \in \mathbb{R}[X_0, X_1, X_2]$
into pairwise non-associate irreducible factors via unique factorization, establishing degree
additivity, linear plane-coefficient extraction, regular-point component uniqueness, and quadratic
Bézout bounds on critical lines and multi-component line incidence counts.

## Main definitions

No new public definitions are introduced; all public declarations are theorems formulated in
standard Mathlib and `PaperLib.Configuration` terms.

## Main results

- `PaperLib.Configuration.exists_plane_coeffs_of_totalDegree_eq_one`: any degree-$1$ polynomial in
  $\mathbb{R}[X_0, X_1, X_2]$ is an affine-linear form $a x_0 + b x_1 + c x_2 + d$ with
  $(a, b, c) \ne 0$.
- `PaperLib.Configuration.exists_pderiv_ne_zero_of_totalDegree_pos`: every polynomial of positive
  total degree over $\mathbb{R}$ has a nonzero partial derivative of strictly smaller total degree.
- `PaperLib.Configuration.not_dvd_of_totalDegree_lt`: a nonzero polynomial of strictly smaller total
  degree cannot be divisible by $f$.
- `PaperLib.Configuration.exists_squareFree_factors`: square-free irreducible factorization of any
  nonzero $f \in \mathbb{R}[X_0, X_1, X_2]$ preserving the real zero locus $Z(f)$.
- `PaperLib.Configuration.exists_mem_zeroSet_of_line_subset_prod`: every affine line contained in
  $Z(\prod_i g_i)$ is contained in $Z(g_i)$ for some factor $g_i$.
- `PaperLib.Configuration.unique_factor_of_regular_prod`: every regular point of $Z(\prod_i g_i)$
  belongs to a unique irreducible factor $Z(g_i)$, is regular on $Z(g_i)$, and forces every line of
  $Z(\prod_i g_i)$ through it to lie in $Z(g_i)$.
- `PaperLib.Configuration.card_crit_lines_prod_le`: a square-free surface of degree $D$ contains at
  most $D^2$ lines along which $\nabla f \equiv 0$.
- `PaperLib.Configuration.sum_card_factor_lines_le`: summing the number of lines of $\mathcal{L}$
  contained in each irreducible factor $Z(g_i)$ yields at most $|\mathcal{L}| + D^2$.

## References

- L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. (2) **181** (2015), no. 1, 155–190, doi:10.4007/annals.2015.181.1.2.
- L. Guth, *Polynomial Methods in Combinatorics*, University Lecture Series, vol. 64,
  Amer. Math. Soc., Providence, RI, 2016, Ch. 9–10, doi:10.1090/ulect/064.
-/

public section

namespace PaperLib.Configuration

open MvPolynomial

/-- Any polynomial `f ∈ ℝ[X₀, X₁, X₂]` of total degree `1` evaluates as an affine-linear form
`a * x 0 + b * x 1 + c * x 2 + d` with `(a, b, c) ≠ (0, 0, 0)`. -/
theorem exists_plane_coeffs_of_totalDegree_eq_one {f : MvPolynomial (Fin 3) ℝ}
    (hdeg : f.totalDegree = 1) :
    ∃ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      ∀ x : Fin 3 → ℝ, MvPolynomial.eval x f = a * x 0 + b * x 1 + c * x 2 + d := by
  let a := f.coeff (Finsupp.single 0 1)
  let b := f.coeff (Finsupp.single 1 1)
  let c := f.coeff (Finsupp.single 2 1)
  let d := f.coeff 0
  have hfeq : f = C d + C a * X 0 + C b * X 1 + C c * X 2 := by
    have hmon : ∀ (r : ℝ) (s : Fin 3 →₀ ℕ), C r * monomial s 1 = monomial s r := fun r s ↦ by
      rw [C_mul_monomial, mul_one]
    have hx0 : (X 0 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 0 1) 1 := rfl
    have hx1 : (X 1 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 1 1) 1 := rfl
    have hx2 : (X 2 : MvPolynomial (Fin 3) ℝ) = monomial (Finsupp.single 2 1) 1 := rfl
    rw [hx0, hx1, hx2]
    simp only [hmon]
    apply MvPolynomial.ext
    intro s
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_monomial]
    have hsum : s.sum (fun _ e ↦ e) = s 0 + s 1 + s 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
    by_cases hs : s 0 + s 1 + s 2 ≤ 1
    · have h0le : s 0 ≤ 1 := by omega
      have h1le : s 1 ≤ 1 := by omega
      have h2le : s 2 ≤ 1 := by omega
      have hs_eq :
          s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) + Finsupp.single 2 (s 2) := by
        ext i; fin_cases i <;> simp
      interval_cases h0 : s 0 <;> interval_cases h1 : s 1 <;> interval_cases h2 : s 2
      all_goals try omega
      all_goals
        rw [hs_eq]
        simp [a, b, c, d, Finsupp.ext_iff, Fin.forall_fin_succ]
    · have hnot : s ∉ f.support := by
        intro hmem
        have hle := MvPolynomial.le_totalDegree hmem
        rw [hsum, hdeg] at hle
        omega
      have hfs : f.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hnot
      have hne : ∀ t : Fin 3 →₀ ℕ, t 0 + t 1 + t 2 ≤ 1 → t ≠ s := fun t ht heq ↦ by
        subst heq; exact hs ht
      rw [hfs,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hne 0 (by simp))),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hne _ (by simp))),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hne _ (by simp))),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hne _ (by simp)))]
      ring
  refine ⟨a, b, c, d, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    rcases hall with ⟨ha, hb, hc⟩
    have hfC : f = C d := by rw [hfeq, ha, hb, hc]; simp
    have hd0 : f.totalDegree = 0 := by rw [hfC]; exact MvPolynomial.totalDegree_C d
    omega
  · intro x
    conv_lhs => rw [hfeq]
    simp only [map_add, map_mul, eval_C, eval_X]
    ring

/-- The total degree of a partial derivative is strictly smaller than that of a positive-degree
polynomial. -/
private lemma totalDegree_pderiv_lt_of_pos (m : Fin 3) {f : MvPolynomial (Fin 3) ℝ}
    (hpos : 0 < f.totalDegree) :
    (MvPolynomial.pderiv m f).totalDegree < f.totalDegree := by
  have hle : (MvPolynomial.pderiv m f).totalDegree ≤ f.totalDegree - 1 := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun s hs ↦ ?_
    have hcoeff : (MvPolynomial.pderiv m f).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.coeff_pderiv] at hcoeff
    have hmul_ne : f.coeff (s + Finsupp.single m 1) ≠ 0 := fun h ↦ by
      rw [h, zero_mul] at hcoeff; exact hcoeff rfl
    have hmem : s + Finsupp.single m 1 ∈ f.support := MvPolynomial.mem_support_iff.mpr hmul_ne
    have hdeg := MvPolynomial.le_totalDegree hmem
    have hsum : (s + Finsupp.single m 1).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) + 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
      simp [Finset.sum_ite_eq]
    omega
  omega

/-- Every polynomial `f ∈ ℝ[X₀, X₁, X₂]` of positive total degree has a nonzero partial derivative
of strictly smaller total degree. -/
theorem exists_pderiv_ne_zero_of_totalDegree_pos {f : MvPolynomial (Fin 3) ℝ}
    (hpos : 0 < f.totalDegree) :
    ∃ m : Fin 3, MvPolynomial.pderiv m f ≠ 0 ∧
      (MvPolynomial.pderiv m f).totalDegree < f.totalDegree := by
  have hsup : ∃ s ∈ f.support, 0 < s.sum (fun _ e ↦ e) := by
    by_contra hall
    push Not at hall
    have hle : f.totalDegree ≤ 0 := by
      rw [MvPolynomial.totalDegree]
      exact Finset.sup_le fun s hs ↦ Nat.le_zero.mpr (Nat.eq_zero_of_le_zero (hall s hs))
    omega
  rcases hsup with ⟨s, hs, hspos⟩
  have hex : ∃ m : Fin 3, 0 < s m := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hspos
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    omega
  rcases hex with ⟨m, hm⟩
  refine ⟨m, ?_, totalDegree_pderiv_lt_of_pos m hpos⟩
  intro hzero
  let t : Fin 3 →₀ ℕ := s - Finsupp.single m 1
  have ht : t + Finsupp.single m 1 = s := by
    ext i
    simp only [t, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases him : m = i
    · subst him; simp; omega
    · simp [him]
  have hc := congr_arg (fun p : MvPolynomial (Fin 3) ℝ ↦ p.coeff t) hzero
  simp only [MvPolynomial.coeff_pderiv, ht, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have hsm : ((t m : ℝ) + 1) ≠ 0 := by positivity
  have hfs : f.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  exact mul_ne_zero hfs hsm hc

/-- A nonzero polynomial `g` of strictly smaller total degree than `f` cannot be divisible by
`f`. -/
theorem not_dvd_of_totalDegree_lt {f g : MvPolynomial (Fin 3) ℝ} (hg : g ≠ 0)
    (hlt : g.totalDegree < f.totalDegree) : ¬(f ∣ g) := by
  rintro ⟨h, rfl⟩
  have hf : f ≠ 0 := left_ne_zero_of_mul hg
  have hh : h ≠ 0 := right_ne_zero_of_mul hg
  rw [MvPolynomial.totalDegree_mul_of_isDomain hf hh] at hlt
  omega

/-- Every irreducible polynomial in `ℝ[X₀, X₁, X₂]` has total degree at least `1`. -/
private lemma one_le_totalDegree_of_irreducible {g : MvPolynomial (Fin 3) ℝ} (hg : Irreducible g) :
    1 ≤ g.totalDegree := by
  by_contra h
  have h0 : g.totalDegree = 0 := by omega
  have hgC : g = C (g.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  have hc0 : g.coeff 0 ≠ 0 := by
    intro hc
    apply hg.ne_zero
    rw [hgC, hc, map_zero]
  exact hg.not_isUnit (by rw [hgC]; exact (IsUnit.mk0 _ hc0).map C)

/-- Total degree of a list product of nonzero polynomials equals the sum of their total degrees. -/
private lemma totalDegree_list_prod {fs : List (MvPolynomial (Fin 3) ℝ)}
    (hne : ∀ g ∈ fs, g ≠ 0) :
    fs.prod.totalDegree = (fs.map MvPolynomial.totalDegree).sum ∧ fs.prod ≠ 0 := by
  induction fs with
  | nil =>
      simp [MvPolynomial.totalDegree_one]
  | cons g gs ih =>
      have hg : g ≠ 0 := hne g (List.mem_cons_self ..)
      have hgs : ∀ h ∈ gs, h ≠ 0 := fun h hh ↦ hne h (List.mem_cons_of_mem g hh)
      rcases ih hgs with ⟨hdeg, hprod⟩
      refine ⟨?_, mul_ne_zero hg hprod⟩
      rw [List.prod_cons, MvPolynomial.totalDegree_mul_of_isDomain hg hprod, hdeg,
        List.map_cons, List.sum_cons]

/-- Deduplicate a list of irreducible polynomials up to associates. -/
private noncomputable def dedupAssoc :
    List (MvPolynomial (Fin 3) ℝ) → List (MvPolynomial (Fin 3) ℝ)
  | [] => []
  | g :: gs => by
      classical
      let rest := dedupAssoc gs
      exact if ∃ h ∈ rest, Associated g h then rest else g :: rest

private lemma dedupAssoc_sublist (l : List (MvPolynomial (Fin 3) ℝ)) :
    (dedupAssoc l).Sublist l := by
  classical
  induction l with
  | nil => simp [dedupAssoc]
  | cons g gs ih =>
      simp only [dedupAssoc]
      split_ifs
      · exact ih.trans (List.sublist_cons_self g gs)
      · exact ih.cons_cons g

private lemma dedupAssoc_pairwise {l : List (MvPolynomial (Fin 3) ℝ)}
    (hirr : ∀ g ∈ l, Irreducible g) :
    (dedupAssoc l).Pairwise (fun g h ↦ ¬(g ∣ h) ∧ ¬(h ∣ g)) := by
  classical
  induction l with
  | nil => simp [dedupAssoc]
  | cons g gs ih =>
      have hg : Irreducible g := hirr g (List.mem_cons_self ..)
      have hgs : ∀ h ∈ gs, Irreducible h := fun h hh ↦ hirr h (List.mem_cons_of_mem g hh)
      simp only [dedupAssoc]
      split_ifs with hex
      · exact ih hgs
      · refine List.pairwise_cons.mpr ⟨?_, ih hgs⟩
        intro h hh
        have hh_irr : Irreducible h := hgs h ((dedupAssoc_sublist gs).subset hh)
        have hna : ¬Associated g h := fun ha ↦ hex ⟨h, hh, ha⟩
        exact ⟨fun hdvd ↦ hna (hg.associated_of_dvd hh_irr hdvd),
          fun hdvd ↦ hna (hh_irr.associated_of_dvd hg hdvd).symm⟩

private lemma exists_associated_mem_dedupAssoc {l : List (MvPolynomial (Fin 3) ℝ)}
    {g : MvPolynomial (Fin 3) ℝ} (hg : g ∈ l) :
    ∃ h ∈ dedupAssoc l, Associated g h := by
  classical
  induction l with
  | nil => cases hg
  | cons a gs ih =>
      simp only [dedupAssoc]
      rcases List.mem_cons.mp hg with rfl | hmem
      · split_ifs with hex
        · exact hex
        · exact ⟨g, List.mem_cons_self .., Associated.refl g⟩
      · obtain ⟨h, hh, hassoc⟩ := ih hmem
        split_ifs
        · exact ⟨h, hh, hassoc⟩
        · exact ⟨h, List.mem_cons_of_mem a hh, hassoc⟩

private lemma eval_eq_zero_iff_of_associated {g h : MvPolynomial (Fin 3) ℝ}
    (hassoc : Associated g h) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x g = 0 ↔ MvPolynomial.eval x h = 0 := by
  rcases hassoc with ⟨u, rfl⟩
  have hu : MvPolynomial.eval x (u : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
    intro h0
    have hmul : (u : MvPolynomial (Fin 3) ℝ) * (↑u⁻¹ : MvPolynomial (Fin 3) ℝ) = 1 := u.mul_inv
    have h1 := congr_arg (MvPolynomial.eval x) hmul
    rw [map_mul, map_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  simp [map_mul, hu]

private lemma eval_list_prod_eq_zero_iff (fs : List (MvPolynomial (Fin 3) ℝ)) (x : Fin 3 → ℝ) :
    MvPolynomial.eval x fs.prod = 0 ↔ ∃ g ∈ fs, MvPolynomial.eval x g = 0 := by
  induction fs with
  | nil => simp
  | cons g gs ih =>
      rw [List.prod_cons, map_mul, mul_eq_zero, ih]
      constructor
      · rintro (h | ⟨k, hk, h0⟩)
        · exact ⟨g, List.mem_cons_self .., h⟩
        · exact ⟨k, List.mem_cons_of_mem g hk, h0⟩
      · rintro ⟨k, hk, h0⟩
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact Or.inl h0
        · exact Or.inr ⟨k, hk', h0⟩

/-- **Square-Free Irreducible Decomposition**: every nonzero `f ∈ ℝ[X₀, X₁, X₂]` admits a list
`fs` of pairwise non-associate irreducible factors of degree `≥ 1` whose product has total degree
equal to the sum of the factor degrees, at most `f.totalDegree`, and the exact same real zero
set as `f`. -/
theorem exists_squareFree_factors {f : MvPolynomial (Fin 3) ℝ} (hf : f ≠ 0) :
    ∃ fs : List (MvPolynomial (Fin 3) ℝ),
      (∀ g ∈ fs, Irreducible g ∧ 1 ≤ g.totalDegree) ∧
      fs.Pairwise (fun g h ↦ ¬(g ∣ h) ∧ ¬(h ∣ g)) ∧
      (fs.map MvPolynomial.totalDegree).sum = fs.prod.totalDegree ∧
      fs.prod.totalDegree ≤ f.totalDegree ∧
      fs.prod ≠ 0 ∧
      (∀ x : Fin 3 → ℝ, MvPolynomial.eval x fs.prod = 0 ↔ MvPolynomial.eval x f = 0) := by
  classical
  let raw : List (MvPolynomial (Fin 3) ℝ) := (UniqueFactorizationMonoid.factors f).toList
  have hraw_irr : ∀ g ∈ raw, Irreducible g := fun g hg ↦
    UniqueFactorizationMonoid.irreducible_of_factor g (Multiset.mem_toList.mp hg)
  have hraw_prod : Associated raw.prod f := by
    have hprod : raw.prod = (UniqueFactorizationMonoid.factors f).prod := by
      simp [raw]
    rw [hprod]
    exact UniqueFactorizationMonoid.factors_prod hf
  have hraw_ne : ∀ g ∈ raw, g ≠ 0 := fun g hg ↦ (hraw_irr g hg).ne_zero
  have hraw_deg : raw.prod.totalDegree = f.totalDegree := by
    rcases hraw_prod with ⟨u, hu⟩
    have hune : (u : MvPolynomial (Fin 3) ℝ) ≠ 0 := u.ne_zero
    have hu0 : (u : MvPolynomial (Fin 3) ℝ).totalDegree = 0 := by
      by_contra hpos
      have h1 : 0 < (u : MvPolynomial (Fin 3) ℝ).totalDegree := by omega
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hune (u⁻¹ : _).ne_zero
      rw [Units.mul_inv, MvPolynomial.totalDegree_one] at hmul
      omega
    rw [← hu, MvPolynomial.totalDegree_mul_of_isDomain (totalDegree_list_prod hraw_ne).2 hune,
      hu0, add_zero]
  let fs := dedupAssoc raw
  have hsub : fs.Sublist raw := dedupAssoc_sublist raw
  have hfs_irr : ∀ g ∈ fs, Irreducible g ∧ 1 ≤ g.totalDegree := fun g hg ↦ by
    have hi := hraw_irr g (hsub.subset hg)
    exact ⟨hi, one_le_totalDegree_of_irreducible hi⟩
  have hfs_ne : ∀ g ∈ fs, g ≠ 0 := fun g hg ↦ (hfs_irr g hg).1.ne_zero
  rcases totalDegree_list_prod hfs_ne with ⟨hdeg_sum, hprod_ne⟩
  rcases totalDegree_list_prod hraw_ne with ⟨hraw_sum, _⟩
  have hdeg_le : fs.prod.totalDegree ≤ f.totalDegree := by
    rw [hdeg_sum, ← hraw_deg, hraw_sum]
    exact List.Sublist.sum_le_sum (hsub.map MvPolynomial.totalDegree) (fun _ _ ↦ Nat.zero_le _)
  refine ⟨fs, hfs_irr, dedupAssoc_pairwise hraw_irr, hdeg_sum.symm, hdeg_le, hprod_ne, ?_⟩
  intro x
  rw [eval_list_prod_eq_zero_iff, ← eval_eq_zero_iff_of_associated hraw_prod x,
    eval_list_prod_eq_zero_iff]
  constructor
  · rintro ⟨g, hg, h0⟩
    exact ⟨g, hsub.subset hg, h0⟩
  · rintro ⟨g, hg, h0⟩
    obtain ⟨h, hh, hassoc⟩ := exists_associated_mem_dedupAssoc hg
    exact ⟨h, hh, (eval_eq_zero_iff_of_associated hassoc x).mp h0⟩

/-- If an affine line `ℓ ⊆ ℝ³` is contained in the zero set of a finite product `fs.prod`, then it
is contained in the zero set of some factor `g ∈ fs`. -/
theorem exists_mem_zeroSet_of_line_subset_prod {fs : List (MvPolynomial (Fin 3) ℝ)}
    {ℓ : Set (Fin 3 → ℝ)} (hℓ : IsAffineLine ℓ)
    (hsub : ∀ x ∈ ℓ, MvPolynomial.eval x fs.prod = 0) :
    ∃ g ∈ fs, ∀ x ∈ ℓ, MvPolynomial.eval x g = 0 := by
  classical
  by_contra hall
  push Not at hall
  rcases hℓ with ⟨p, v, hv, rfl⟩
  let bad : MvPolynomial (Fin 3) ℝ → Set ℝ := fun g ↦ {t : ℝ | MvPolynomial.eval (p + t • v) g = 0}
  have hfin_each : ∀ g ∈ fs, (bad g).Finite := by
    intro g hg
    obtain ⟨x, ⟨t₀, rfl⟩, hxne⟩ := hall g hg
    by_contra hinf
    -- Use `card_filter_zeroSet_le_totalDegree` on `g.totalDegree + 1` points
    have hfin_set : Set.Finite (bad g) := by
      have hinj : Function.Injective (fun t : ℝ ↦ p + t • v) := fun t₁ t₂ h ↦ by
        have hsub0 : (t₁ - t₂) • v = 0 := by
          ext i
          have hi := congrFun h i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          linarith
        rcases smul_eq_zero.mp hsub0 with ht | hv0
        · linarith
        · exact absurd hv0 hv
      by_contra hnotfin
      have hinf_t : (bad g).Infinite := hnotfin
      obtain ⟨S, hSsub, hScard⟩ := hinf_t.exists_subset_card_eq (g.totalDegree + 1)
      let P := S.image (fun t : ℝ ↦ p + t • v)
      have hPcard : P.card = g.totalDegree + 1 := by
        rw [Finset.card_image_of_injective _ hinj, hScard]
      have hPsub : ∀ x ∈ P, x ∈ ({x | ∃ t : ℝ, x = p + t • v} : Set (Fin 3 → ℝ)) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
        exact ⟨t, rfl⟩
      have hPvan : P.filter (fun x ↦ x ∈ ({x | ∃ t : ℝ, x = p + t • v} : Set (Fin 3 → ℝ)) ∧
          MvPolynomial.eval x g = 0) = P := by
        rw [Finset.filter_eq_self]
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        exact ⟨⟨t, rfl⟩, hSsub ht⟩
      have hnot : ¬ (∀ x ∈ ({x | ∃ t : ℝ, x = p + t • v} : Set (Fin 3 → ℝ)),
          MvPolynomial.eval x g = 0) := fun hall ↦ hxne (hall _ ⟨t₀, rfl⟩)
      have hle := IsAffineLine.card_filter_zeroSet_le_totalDegree
        (⟨p, v, hv, rfl⟩ : IsAffineLine {x | ∃ t : ℝ, x = p + t • v}) hnot P
      rw [hPvan, hPcard] at hle
      omega
    exact hinf hfin_set
  have hfin_union : (⋃ g ∈ fs, bad g).Finite :=
    fs.finite_toSet.biUnion fun g hg ↦ hfin_each g hg
  have huniv : Set.univ ⊆ ⋃ g ∈ fs, bad g := by
    intro t _
    have h0 : MvPolynomial.eval (p + t • v) fs.prod = 0 := hsub _ ⟨t, rfl⟩
    obtain ⟨g, hg, hgt⟩ := (eval_list_prod_eq_zero_iff fs (p + t • v)).mp h0
    exact Set.mem_iUnion₂.mpr ⟨g, hg, hgt⟩
  exact Set.infinite_univ (hfin_union.subset huniv)

/-- Product rule for partial derivatives of a list product of polynomials. -/
private lemma pderiv_list_prod (m : Fin 3) (fs : List (MvPolynomial (Fin 3) ℝ)) :
    MvPolynomial.pderiv m fs.prod =
      ∑ i : Fin fs.length,
        MvPolynomial.pderiv m (fs.get i) *
          (fs.eraseIdx i.val).prod := by
  induction fs with
  | nil => simp
  | cons g gs ih =>
      rw [List.prod_cons, MvPolynomial.pderiv_mul, ih]
      symm
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem, List.getElem_cons_zero,
        List.eraseIdx_cons_zero, List.getElem_cons_succ, List.eraseIdx_cons_succ, List.prod_cons,
        Fin.val_zero, Fin.val_succ]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma eval_eraseIdx_prod_eq_zero_of_ne {fs : List (MvPolynomial (Fin 3) ℝ)}
    {i j : Fin fs.length} (hij : i ≠ j) {x : Fin 3 → ℝ}
    (hj : MvPolynomial.eval x (fs.get j) = 0) :
    MvPolynomial.eval x (fs.eraseIdx i.val).prod = 0 := by
  rw [eval_list_prod_eq_zero_iff]
  refine ⟨fs.get j, ?_, hj⟩
  have hlen : (fs.eraseIdx i.val).length = fs.length - 1 := List.length_eraseIdx_of_lt i.isLt
  have hmem : fs[j.val] ∈ fs.eraseIdx i.val := by
    by_cases hlt : j.val < i.val
    · have hjlt : j.val < (fs.eraseIdx i.val).length := by omega
      have hget : (fs.eraseIdx i.val)[j.val]'hjlt = fs[j.val] :=
        List.getElem_eraseIdx_of_lt hjlt hlt
      rw [← hget]
      exact List.getElem_mem hjlt
    · have hgt : i.val < j.val := by
        have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        omega
      have hj1 : j.val - 1 < (fs.eraseIdx i.val).length := by omega
      have hget : (fs.eraseIdx i.val)[j.val - 1]'hj1 = fs[j.val] := by
        rw [List.getElem_eraseIdx_of_ge hj1 (by omega : i.val ≤ j.val - 1)]
        congr 1; omega
      rw [← hget]
      exact List.getElem_mem hj1
  simpa [List.get_eq_getElem] using hmem

/-- If two distinct factors in `fs` vanish at `x`, then `∇(fs.prod)(x) = 0`. -/
theorem pderiv_prod_eval_eq_zero_of_two_vanish {fs : List (MvPolynomial (Fin 3) ℝ)}
    {i j : Fin fs.length} (hij : i ≠ j) {x : Fin 3 → ℝ}
    (hi : MvPolynomial.eval x (fs.get i) = 0) (hj : MvPolynomial.eval x (fs.get j) = 0)
    (m : Fin 3) :
    MvPolynomial.eval x (MvPolynomial.pderiv m fs.prod) = 0 := by
  rw [pderiv_list_prod, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_mul]
  by_cases hki : k = i
  · subst hki
    rw [eval_eraseIdx_prod_eq_zero_of_ne hij hj, mul_zero]
  · rw [eval_eraseIdx_prod_eq_zero_of_ne hki hi, mul_zero]

/-- **Regular-Point Component Uniqueness**: at any regular point `x` of `Z(fs.prod)`, there is a
unique factor index `i` with `eval x (fs.get i) = 0`; moreover `x` is regular on `Z(fs.get i)`, and
every affine line `ℓ ⊆ Z(fs.prod)` passing through `x` is contained in `Z(fs.get i)`. -/
theorem unique_factor_of_regular_prod {fs : List (MvPolynomial (Fin 3) ℝ)} {x : Fin 3 → ℝ}
    (h0 : MvPolynomial.eval x fs.prod = 0)
    (hreg : ∃ m : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv m fs.prod) ≠ 0) :
    ∃ i : Fin fs.length,
      MvPolynomial.eval x (fs.get i) = 0 ∧
      (∀ j : Fin fs.length, MvPolynomial.eval x (fs.get j) = 0 → j = i) ∧
      (∃ m : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv m (fs.get i)) ≠ 0) ∧
      (∀ ℓ : Set (Fin 3 → ℝ), IsAffineLine ℓ → x ∈ ℓ →
        (∀ y ∈ ℓ, MvPolynomial.eval y fs.prod = 0) →
        ∀ y ∈ ℓ, MvPolynomial.eval y (fs.get i) = 0) := by
  obtain ⟨g, hg, hgx⟩ := (eval_list_prod_eq_zero_iff fs x).mp h0
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
  have huniq : ∀ j : Fin fs.length, MvPolynomial.eval x (fs.get j) = 0 → j = i := by
    intro j hjx
    by_contra hji
    rcases hreg with ⟨m, hm⟩
    exact hm (pderiv_prod_eval_eq_zero_of_two_vanish hji hjx hgx m)
  refine ⟨i, hgx, huniq, ?_, ?_⟩
  · rcases hreg with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    intro hpi
    apply hm
    rw [pderiv_list_prod, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_mul]
    by_cases hki : k = i
    · subst hki; rw [hpi, zero_mul]
    · rw [eval_eraseIdx_prod_eq_zero_of_ne hki hgx, mul_zero]
  · intro ℓ hℓ hxℓ hsub
    obtain ⟨h, hh, hℓh⟩ := exists_mem_zeroSet_of_line_subset_prod hℓ hsub
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hh
    have hji : j = i := huniq j (hℓh x hxℓ)
    subst hji
    exact hℓh

/-- Helper: on a list `fs` with pairwise non-divisible elements, distinct indices have non-divisible
elements. -/
private lemma pairwise_not_dvd_get {fs : List (MvPolynomial (Fin 3) ℝ)}
    (hpw : fs.Pairwise (fun g h ↦ ¬(g ∣ h) ∧ ¬(h ∣ g))) {i j : Fin fs.length} (hij : i ≠ j) :
    ¬(fs.get i ∣ fs.get j) := by
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (List.pairwise_iff_get.mp hpw i j hlt).1
  · exact (List.pairwise_iff_get.mp hpw j i hgt).2

/-- An irreducible polynomial `F` and a polynomial `G` not divisible by `F` share no irreducible
common factor. -/
private lemma coprime_of_irreducible_not_dvd {F G : MvPolynomial (Fin 3) ℝ}
    (hF : Irreducible F) (hndvd : ¬(F ∣ G)) :
    ∀ h : MvPolynomial (Fin 3) ℝ, Irreducible h → ¬(h ∣ F ∧ h ∣ G) := by
  rintro h hh ⟨hF_dvd, hG_dvd⟩
  have hassoc : Associated h F := hh.associated_of_dvd hF hF_dvd
  exact hndvd (hassoc.symm.dvd.trans hG_dvd)

/-- **Quadratic Critical-Line Bound**: a square-free surface `Z(fs.prod)` of total degree `D`
contains at most `D^2` affine lines along which all partial derivatives of `fs.prod` vanish. -/
theorem card_crit_lines_prod_le {fs : List (MvPolynomial (Fin 3) ℝ)}
    (hirr : ∀ g ∈ fs, Irreducible g ∧ 1 ≤ g.totalDegree)
    (hpw : fs.Pairwise (fun g h ↦ ¬(g ∣ h) ∧ ¬(h ∣ g)))
    (hsum : (fs.map MvPolynomial.totalDegree).sum = fs.prod.totalDegree)
    (L : Finset (Set (Fin 3 → ℝ)))
    (hL : ∀ ℓ ∈ L, IsAffineLine ℓ ∧ ∀ x ∈ ℓ, MvPolynomial.eval x fs.prod = 0)
    [DecidablePred fun ℓ : Set (Fin 3 → ℝ) ↦
      ∀ x ∈ ℓ, ∀ m : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv m fs.prod) = 0] :
    (L.filter fun ℓ ↦ ∀ x ∈ ℓ, ∀ m : Fin 3,
      MvPolynomial.eval x (MvPolynomial.pderiv m fs.prod) = 0).card ≤
    fs.prod.totalDegree ^ 2 := by
  classical
  let Lcrit := L.filter fun ℓ ↦ ∀ x ∈ ℓ, ∀ m : Fin 3,
    MvPolynomial.eval x (MvPolynomial.pderiv m fs.prod) = 0
  let Lpair : Fin fs.length → Fin fs.length → Finset (Set (Fin 3 → ℝ)) := fun i j ↦
    if i = j then
      L.filter fun ℓ ↦ (∀ x ∈ ℓ, MvPolynomial.eval x (fs.get i) = 0) ∧
        (∀ x ∈ ℓ, ∀ m : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv m (fs.get i)) = 0)
    else
      L.filter fun ℓ ↦ (∀ x ∈ ℓ, MvPolynomial.eval x (fs.get i) = 0) ∧
        (∀ x ∈ ℓ, MvPolynomial.eval x (fs.get j) = 0)
  have hcov : Lcrit ⊆ (Finset.univ ×ˢ Finset.univ).biUnion
      (fun p : Fin fs.length × Fin fs.length ↦ Lpair p.1 p.2) := by
    intro ℓ hℓ
    rcases Finset.mem_filter.mp hℓ with ⟨hℓL, hℓcrit⟩
    have ⟨hℓline, hℓprod⟩ := hL ℓ hℓL
    obtain ⟨g, hg, hℓg⟩ := exists_mem_zeroSet_of_line_subset_prod hℓline hℓprod
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
    by_cases hex : ∃ j : Fin fs.length, j ≠ i ∧ ∀ x ∈ ℓ, MvPolynomial.eval x (fs.get j) = 0
    · rcases hex with ⟨j, hji, hℓj⟩
      refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
      simp only [Lpair, Ne.symm hji, ↓reduceIte, Finset.mem_filter]
      exact ⟨hℓL, hℓg, hℓj⟩
    · push Not at hex
      refine Finset.mem_biUnion.mpr ⟨(i, i), Finset.mem_univ _, ?_⟩
      simp only [Lpair, ↓reduceIte, Finset.mem_filter]
      refine ⟨hℓL, hℓg, ?_⟩
      let Q : MvPolynomial (Fin 3) ℝ := (fs.eraseIdx i.val).prod
      have hQne : ∃ x ∈ ℓ, MvPolynomial.eval x Q ≠ 0 := by
        by_contra hQall
        push Not at hQall
        obtain ⟨h, hh, hℓh⟩ := exists_mem_zeroSet_of_line_subset_prod hℓline hQall
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp hh
        have hklt : k.val < (fs.eraseIdx i.val).length := k.isLt
        have hlen : (fs.eraseIdx i.val).length = fs.length - 1 := List.length_eraseIdx_of_lt i.isLt
        by_cases hlt : k.val < i.val
        · have hjlt : k.val < fs.length := by omega
          have hget : fs.get ⟨k.val, hjlt⟩ = h := by
            have he := List.getElem_eraseIdx_of_lt hklt hlt
            simpa [List.get_eq_getElem, he] using hk
          have hne_idx : (⟨k.val, hjlt⟩ : Fin fs.length) ≠ i :=
            Fin.ne_of_val_ne (by dsimp; omega)
          obtain ⟨x, hxℓ, hxne⟩ := hex ⟨k.val, hjlt⟩ hne_idx
          rw [hget] at hxne
          exact hxne (hℓh x hxℓ)
        · have hjlt : k.val + 1 < fs.length := by omega
          have hget : fs.get ⟨k.val + 1, hjlt⟩ = h := by
            have he := List.getElem_eraseIdx_of_ge hklt (by omega : i.val ≤ k.val)
            simpa [List.get_eq_getElem, he] using hk
          have hne_idx : (⟨k.val + 1, hjlt⟩ : Fin fs.length) ≠ i :=
            Fin.ne_of_val_ne (by dsimp; omega)
          obtain ⟨x, hxℓ, hxne⟩ := hex ⟨k.val + 1, hjlt⟩ hne_idx
          rw [hget] at hxne
          exact hxne (hℓh x hxℓ)
      intro x hxℓ m
      by_contra hne_x
      rcases hℓline with ⟨p, v, hv, rfl⟩
      have hinj : Function.Injective (fun t : ℝ ↦ p + t • v) := fun t₁ t₂ h ↦ by
        have hsub0 : (t₁ - t₂) • v = 0 := by
          ext k
          have hk := congrFun h k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
          linarith
        rcases smul_eq_zero.mp hsub0 with ht | hv0
        · linarith
        · exact absurd hv0 hv
      have hvan_prod : ∀ y ∈ ({y | ∃ t : ℝ, y = p + t • v} : Set (Fin 3 → ℝ)),
          MvPolynomial.eval y (MvPolynomial.pderiv m (fs.get i)) * MvPolynomial.eval y Q = 0 := by
        intro y hy
        have hcrit := hℓcrit y hy m
        rw [pderiv_list_prod, map_sum] at hcrit
        have hsum_eq :
            ∑ k : Fin fs.length,
              MvPolynomial.eval y (MvPolynomial.pderiv m (fs.get k) *
                (fs.eraseIdx k.val).prod) =
            MvPolynomial.eval y (MvPolynomial.pderiv m (fs.get i)) * MvPolynomial.eval y Q := by
          rw [Finset.sum_eq_single i]
          · rw [map_mul]
          · intro k _ hki
            rw [map_mul, eval_eraseIdx_prod_eq_zero_of_ne hki (hℓg y hy), mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsum_eq] at hcrit
        exact hcrit
      let N := Q.totalDegree + (MvPolynomial.pderiv m (fs.get i)).totalDegree + 1
      obtain ⟨S, _, hScard⟩ :=
        (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).exists_subset_card_eq N
      let P := S.image (fun t : ℝ ↦ p + t • v)
      have hPcard : P.card = N := by rw [Finset.card_image_of_injective _ hinj, hScard]
      have hPsub : ∀ y ∈ P, y ∈ ({y | ∃ t : ℝ, y = p + t • v} : Set (Fin 3 → ℝ)) := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
      have hPcov : P ⊆
          P.filter (fun y ↦ y ∈ ({y | ∃ t : ℝ, y = p + t • v} : Set (Fin 3 → ℝ)) ∧
            MvPolynomial.eval y Q = 0) ∪
          P.filter (fun y ↦ y ∈ ({y | ∃ t : ℝ, y = p + t • v} : Set (Fin 3 → ℝ)) ∧
            MvPolynomial.eval y (MvPolynomial.pderiv m (fs.get i)) = 0) := by
        intro y hy
        have hyℓ := hPsub y hy
        have hmul0 := hvan_prod y hyℓ
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases mul_eq_zero.mp hmul0 with h1 | h2
        · exact Or.inr ⟨hy, hyℓ, h1⟩
        · exact Or.inl ⟨hy, hyℓ, h2⟩
      have hnotQ : ¬(∀ y ∈ ({y | ∃ t : ℝ, y = p + t • v} : Set (Fin 3 → ℝ)),
          MvPolynomial.eval y Q = 0) := by
        rcases hQne with ⟨y₀, hy₀, hne₀⟩
        exact fun hall ↦ hne₀ (hall y₀ hy₀)
      have hnotD : ¬(∀ y ∈ ({y | ∃ t : ℝ, y = p + t • v} : Set (Fin 3 → ℝ)),
          MvPolynomial.eval y (MvPolynomial.pderiv m (fs.get i)) = 0) :=
        fun hall ↦ hne_x (hall x hxℓ)
      have hle1 := IsAffineLine.card_filter_zeroSet_le_totalDegree
        (⟨p, v, hv, rfl⟩ : IsAffineLine {y | ∃ t : ℝ, y = p + t • v}) hnotQ P
      have hle2 := IsAffineLine.card_filter_zeroSet_le_totalDegree
        (⟨p, v, hv, rfl⟩ : IsAffineLine {y | ∃ t : ℝ, y = p + t • v}) hnotD P
      have hle_tot : P.card ≤ Q.totalDegree + (MvPolynomial.pderiv m (fs.get i)).totalDegree := by
        calc P.card
            ≤ (P.filter (fun y ↦ y ∈ ({y | ∃ t : ℝ, y = p + t • v} : Set (Fin 3 → ℝ)) ∧
                  MvPolynomial.eval y Q = 0) ∪
                P.filter (fun y ↦ y ∈ ({y | ∃ t : ℝ, y = p + t • v} : Set (Fin 3 → ℝ)) ∧
                  MvPolynomial.eval y (MvPolynomial.pderiv m (fs.get i)) = 0)).card :=
              Finset.card_le_card hPcov
          _ ≤ (P.filter (fun y ↦ y ∈ ({y | ∃ t : ℝ, y = p + t • v} : Set (Fin 3 → ℝ)) ∧
                  MvPolynomial.eval y Q = 0)).card +
                (P.filter (fun y ↦ y ∈ ({y | ∃ t : ℝ, y = p + t • v} : Set (Fin 3 → ℝ)) ∧
                  MvPolynomial.eval y (MvPolynomial.pderiv m (fs.get i)) = 0)).card :=
              Finset.card_union_le _ _
          _ ≤ Q.totalDegree + (MvPolynomial.pderiv m (fs.get i)).totalDegree := add_le_add hle1 hle2
      omega
  have hpair_le : ∀ i j : Fin fs.length,
      (Lpair i j).card ≤ (fs.get i).totalDegree * (fs.get j).totalDegree := by
    intro i j
    have hi := hirr (fs.get i) (List.get_mem fs i)
    by_cases hij : i = j
    · subst hij
      simp only [Lpair, ↓reduceIte]
      obtain ⟨m, hm_ne, hm_lt⟩ := exists_pderiv_ne_zero_of_totalDegree_pos hi.2
      have hndvd : ¬(fs.get i ∣ MvPolynomial.pderiv m (fs.get i)) :=
        not_dvd_of_totalDegree_lt hm_ne hm_lt
      have hsub : L.filter (fun ℓ ↦ (∀ x ∈ ℓ, MvPolynomial.eval x (fs.get i) = 0) ∧
          (∀ x ∈ ℓ, ∀ m' : Fin 3, MvPolynomial.eval x (MvPolynomial.pderiv m' (fs.get i)) = 0)) ⊆
          L.filter (fun ℓ ↦ (∀ x ∈ ℓ, MvPolynomial.eval x (fs.get i) = 0) ∧
            (∀ x ∈ ℓ, MvPolynomial.eval x (MvPolynomial.pderiv m (fs.get i)) = 0)) := by
        intro ℓ hℓ
        rcases Finset.mem_filter.mp hℓ with ⟨hℓL, h1, h2⟩
        exact Finset.mem_filter.mpr ⟨hℓL, h1, fun x hx ↦ h2 x hx m⟩
      let S := L.filter (fun ℓ ↦ (∀ x ∈ ℓ, MvPolynomial.eval x (fs.get i) = 0) ∧
        (∀ x ∈ ℓ, MvPolynomial.eval x (MvPolynomial.pderiv m (fs.get i)) = 0))
      have hS_le :
          S.card ≤ (fs.get i).totalDegree * (MvPolynomial.pderiv m (fs.get i)).totalDegree :=
        card_common_lines_le_mul_totalDegree hi.1.ne_zero hm_ne
          (coprime_of_irreducible_not_dvd hi.1 hndvd)
          (fun ℓ hℓ ↦ (hL ℓ (Finset.mem_filter.mp hℓ).1).1)
          (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2.1)
          (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2.2)
      calc (L.filter _).card ≤ S.card := Finset.card_le_card hsub
        _ ≤ (fs.get i).totalDegree * (MvPolynomial.pderiv m (fs.get i)).totalDegree := hS_le
        _ ≤ (fs.get i).totalDegree * (fs.get i).totalDegree :=
            Nat.mul_le_mul_left _ (le_of_lt hm_lt)
    · simp only [Lpair, hij, ↓reduceIte]
      have hj := hirr (fs.get j) (List.get_mem fs j)
      have hndvd : ¬(fs.get i ∣ fs.get j) := pairwise_not_dvd_get hpw hij
      exact card_common_lines_le_mul_totalDegree hi.1.ne_zero hj.1.ne_zero
        (coprime_of_irreducible_not_dvd hi.1 hndvd)
        (fun ℓ hℓ ↦ (hL ℓ (Finset.mem_filter.mp hℓ).1).1)
        (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2.1)
        (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2.2)
  have hsum_fin : ∑ i : Fin fs.length, (fs.get i).totalDegree = fs.prod.totalDegree := by
    rw [← hsum, ← List.sum_ofFn]
    congr 1
    exact List.ext_get (by simp) (by intro n h1 h2; simp)
  have hLcrit_eq : (L.filter fun ℓ ↦ ∀ x ∈ ℓ, ∀ m : Fin 3,
      MvPolynomial.eval x (MvPolynomial.pderiv m fs.prod) = 0).card = Lcrit.card := by
    congr 1
  rw [hLcrit_eq]
  calc Lcrit.card
      ≤ ((Finset.univ ×ˢ Finset.univ).biUnion
          (fun p : Fin fs.length × Fin fs.length ↦ Lpair p.1 p.2)).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin fs.length)) ×ˢ (Finset.univ : Finset (Fin fs.length)),
          (Lpair p.1 p.2).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin fs.length)) ×ˢ (Finset.univ : Finset (Fin fs.length)),
          (fs.get p.1).totalDegree * (fs.get p.2).totalDegree :=
        Finset.sum_le_sum fun p _ ↦ hpair_le p.1 p.2
    _ = (∑ i : Fin fs.length, (fs.get i).totalDegree) *
          (∑ j : Fin fs.length, (fs.get j).totalDegree) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ = fs.prod.totalDegree ^ 2 := by rw [hsum_fin, sq]

/-- **Component Line-Distribution Bound**: for any finite set `L` of affine lines in `ℝ³` and any
square-free irreducible decomposition `fs`, summing the number of lines of `L` contained in each
factor `Z(fs.get i)` gives at most `L.card + fs.prod.totalDegree ^ 2`. -/
theorem sum_card_factor_lines_le {fs : List (MvPolynomial (Fin 3) ℝ)}
    (hirr : ∀ g ∈ fs, Irreducible g ∧ 1 ≤ g.totalDegree)
    (hpw : fs.Pairwise (fun g h ↦ ¬(g ∣ h) ∧ ¬(h ∣ g)))
    (hsum : (fs.map MvPolynomial.totalDegree).sum = fs.prod.totalDegree)
    (L : Finset (Set (Fin 3 → ℝ)))
    (hL : ∀ ℓ ∈ L, IsAffineLine ℓ)
    [∀ i : Fin fs.length, DecidablePred fun ℓ : Set (Fin 3 → ℝ) ↦
      ∀ x ∈ ℓ, MvPolynomial.eval x (fs.get i) = 0] :
    ∑ i : Fin fs.length, (L.filter fun ℓ ↦ ∀ x ∈ ℓ, MvPolynomial.eval x (fs.get i) = 0).card ≤
      L.card + fs.prod.totalDegree ^ 2 := by
  classical
  let Li : Fin fs.length → Finset (Set (Fin 3 → ℝ)) := fun i ↦
    L.filter fun ℓ ↦ ∀ x ∈ ℓ, MvPolynomial.eval x (fs.get i) = 0
  let Luniq : Fin fs.length → Finset (Set (Fin 3 → ℝ)) := fun i ↦
    (Li i).filter fun ℓ ↦ ∀ j : Fin fs.length, j ≠ i →
      ¬(∀ x ∈ ℓ, MvPolynomial.eval x (fs.get j) = 0)
  let Lsh : Fin fs.length → Finset (Set (Fin 3 → ℝ)) := fun i ↦
    (Li i).filter fun ℓ ↦ ∃ j : Fin fs.length, j ≠ i ∧
      ∀ x ∈ ℓ, MvPolynomial.eval x (fs.get j) = 0
  have hsplit : ∀ i : Fin fs.length, (Li i).card ≤ (Luniq i).card + (Lsh i).card := by
    intro i
    calc (Li i).card
        ≤ (Luniq i ∪ Lsh i).card := by
          refine Finset.card_le_card fun ℓ hℓ ↦ ?_
          rw [Finset.mem_union]
          by_cases hex : ∃ j : Fin fs.length, j ≠ i ∧
              ∀ x ∈ ℓ, MvPolynomial.eval x (fs.get j) = 0
          · exact Or.inr (Finset.mem_filter.mpr ⟨hℓ, hex⟩)
          · push Not at hex
            exact Or.inl (Finset.mem_filter.mpr ⟨hℓ, fun j hji ↦ by
              intro hall; obtain ⟨x, hx, hne⟩ := hex j hji; exact hne (hall x hx)⟩)
      _ ≤ (Luniq i).card + (Lsh i).card := Finset.card_union_le _ _
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin fs.length)) Luniq := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ℓ hℓi hℓj
    have h1 := (Finset.mem_filter.mp hℓi).2 j hij.symm
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓj).1).2
    exact h1 h2
  have huniq_sum : ∑ i : Fin fs.length, (Luniq i).card ≤ L.card := by
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card fun ℓ hℓ ↦ ?_
    rcases Finset.mem_biUnion.mp hℓ with ⟨i, _, hi⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  have hsh_le : ∀ i : Fin fs.length,
      (Lsh i).card ≤ ∑ j : Fin fs.length, (fs.get i).totalDegree * (fs.get j).totalDegree := by
    intro i
    have hi := hirr (fs.get i) (List.get_mem fs i)
    have hcov : Lsh i ⊆ (Finset.univ.erase i).biUnion (fun j : Fin fs.length ↦
        L.filter fun ℓ ↦ (∀ x ∈ ℓ, MvPolynomial.eval x (fs.get i) = 0) ∧
          (∀ x ∈ ℓ, MvPolynomial.eval x (fs.get j) = 0)) := by
      intro ℓ hℓ
      rcases Finset.mem_filter.mp hℓ with ⟨hℓi, j, hji, hℓj⟩
      rcases Finset.mem_filter.mp hℓi with ⟨hℓL, hℓi'⟩
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hℓL, hℓi', hℓj⟩
    calc (Lsh i).card
        ≤ ((Finset.univ.erase i).biUnion _).card := Finset.card_le_card hcov
      _ ≤ ∑ j ∈ Finset.univ.erase i, (L.filter fun ℓ ↦
            (∀ x ∈ ℓ, MvPolynomial.eval x (fs.get i) = 0) ∧
            (∀ x ∈ ℓ, MvPolynomial.eval x (fs.get j) = 0)).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.univ.erase i, (fs.get i).totalDegree * (fs.get j).totalDegree := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hj_irr := hirr (fs.get j) (List.get_mem fs j)
          exact card_common_lines_le_mul_totalDegree hi.1.ne_zero hj_irr.1.ne_zero
            (coprime_of_irreducible_not_dvd hi.1 (pairwise_not_dvd_get hpw hji.symm))
            (fun ℓ hℓ ↦ hL ℓ (Finset.mem_filter.mp hℓ).1)
            (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2.1)
            (fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2.2)
      _ ≤ ∑ j : Fin fs.length, (fs.get i).totalDegree * (fs.get j).totalDegree :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hsum_fin : ∑ i : Fin fs.length, (fs.get i).totalDegree = fs.prod.totalDegree := by
    rw [← hsum, ← List.sum_ofFn]
    congr 1
    exact List.ext_get (by simp) (by intro n h1 h2; simp)
  have hLi_eq : ∑ i : Fin fs.length,
      (L.filter fun ℓ ↦ ∀ x ∈ ℓ, MvPolynomial.eval x (fs.get i) = 0).card =
      ∑ i : Fin fs.length, (Li i).card := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
  rw [hLi_eq]
  calc ∑ i : Fin fs.length, (Li i).card
      ≤ ∑ i : Fin fs.length, ((Luniq i).card + (Lsh i).card) :=
        Finset.sum_le_sum fun i _ ↦ hsplit i
    _ = (∑ i : Fin fs.length, (Luniq i).card) + (∑ i : Fin fs.length, (Lsh i).card) :=
        Finset.sum_add_distrib
    _ ≤ L.card + ∑ i : Fin fs.length,
          ∑ j : Fin fs.length, (fs.get i).totalDegree * (fs.get j).totalDegree :=
        add_le_add huniq_sum (Finset.sum_le_sum fun i _ ↦ hsh_le i)
    _ = L.card + (∑ i : Fin fs.length, (fs.get i).totalDegree) *
          (∑ j : Fin fs.length, (fs.get j).totalDegree) := by
        rw [Finset.sum_mul_sum]
    _ = L.card + fs.prod.totalDegree ^ 2 := by rw [hsum_fin, sq]

end PaperLib.Configuration
