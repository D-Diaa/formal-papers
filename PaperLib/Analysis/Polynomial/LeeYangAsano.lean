module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Multi-Affine Polynomials, Asano–Ruelle Contractions, Schur Stability, and the Lee–Yang Theorem

This module develops the complex-analytic zero-freeness theory of multi-affine polynomials on the
open unit polydisc $\mathbb{D}^\iota = \{z : \iota \to \mathbb{C} \mid \forall i,\, \|z_i\| < 1\}$
under standard Lean axioms, including subset-expansion normal forms, Asano–Ruelle variable-pair
contractions, Hinkkanen's Schur-product stability theorem, Hurwitz coefficientwise limits of
zero-free multi-affine polynomials, and the classical Lee–Yang circle theorem for ferromagnetic
Ising partition polynomials.

## Main definitions

- `PaperLib.MultiAffine.openUnitPolydisc`: the open unit polydisc
  $\{z : \iota \to \mathbb{C} \mid \forall i,\, \|z_i\| < 1\}$.
- `PaperLib.MultiAffine.IsMultiAffine`: predicate that every variable has individual degree at most
  `1` in every support monomial of an `MvPolynomial`.
- `PaperLib.MultiAffine.subsetPoly`: the canonical multi-affine polynomial
  $\sum_{S \subseteq \iota} c(S) \prod_{i \in S} X_i$ associated to $c : \mathrm{Finset}\,\iota \to
  R$.
- `PaperLib.MultiAffine.asanoContract`: the Asano–Ruelle linear contraction sending $1 \mapsto 1$,
  $X_x X_y \mapsto X_w$, and $X_x, X_y \mapsto 0$.
- `PaperLib.MultiAffine.schurProduct`: the coefficientwise Schur (Hadamard) product of multivariate
  polynomials.
- `PaperLib.MultiAffine.ferromagneticIsingWeight` and
  `PaperLib.MultiAffine.leeYangFerromagneticPoly`: Boltzmann spin weights and partition polynomial
  of the Ising model.

## Main results

- `PaperLib.MultiAffine.asanoContract_zeroFree_openUnitPolydisc`: the Asano–Ruelle contraction lemma
  preserving nonvanishing on `openUnitPolydisc`.
- `PaperLib.MultiAffine.schurProduct_zeroFree_openUnitPolydisc`: Hinkkanen's theorem that the Schur
  product of two multi-affine polynomials zero-free on `openUnitPolydisc` remains zero-free on
  `openUnitPolydisc`.
- `PaperLib.MultiAffine.subsetPoly_zeroFree_of_tendsto`: Hurwitz polydisc limit theorem showing
  that a coefficientwise limit of multi-affine polynomials zero-free on `openUnitPolydisc` with
  nonzero constant term remains zero-free on `openUnitPolydisc`.
- `PaperLib.MultiAffine.leeYangFerromagneticPoly_zeroFree_openUnitPolydisc` and
  `PaperLib.MultiAffine.leeYangFerromagneticPoly_diag_zero_norm_eq_one`: the Lee–Yang polydisc and
  unit-circle theorems for ferromagnetic Ising models.

## References

- T. D. Lee and C. N. Yang, *Statistical theory of equations of state and phase transitions. II.
  Lattice gas and Ising model*, Phys. Rev. **87** (1952), 410–419, `doi:10.1103/PhysRev.87.410`.
- T. Asano, *Lee–Yang theorem and the Griffiths inequality for the anisotropic Heisenberg
  ferromagnet*, Phys. Rev. Lett. **24** (1970), 1409–1411, `doi:10.1103/PhysRevLett.24.1409`.
- D. Ruelle, *Extension of the Lee–Yang circle theorem*, Phys. Rev. Lett. **26** (1971), 303–304,
  `doi:10.1103/PhysRevLett.26.303`.
- A. Hinkkanen, *Schur products of certain polynomials*, in *L. V. Ahlfors Lectures*, Contemp. Math.
  (1993); J. Math. Anal. Appl. **168** (1992), `doi:10.1016/0022-247X(92)90198-M`.
-/

public section

namespace PaperLib.MultiAffine

open MvPolynomial

section OpenUnitPolydisc

/-- The open unit polydisc $\{z : \iota \to \mathbb{C} \mid \forall i,\, \|z_i\| < 1\}$. -/
def openUnitPolydisc (ι : Type*) : Set (ι → ℂ) := {z | ∀ i, ‖z i‖ < 1}

/-- Characterization of membership in `PaperLib.MultiAffine.openUnitPolydisc`. -/
theorem mem_openUnitPolydisc_iff {ι : Type*} {z : ι → ℂ} :
    z ∈ openUnitPolydisc ι ↔ ∀ i, ‖z i‖ < 1 := Iff.rfl

/-- The origin lies in the open unit polydisc. -/
theorem zero_mem_openUnitPolydisc (ι : Type*) : (0 : ι → ℂ) ∈ openUnitPolydisc ι :=
  fun _ ↦ by simp

/-- Uniformly scaling a point in `openUnitPolydisc ι` by `t : ℂ` with `‖t‖ ≤ 1` stays in
`openUnitPolydisc ι`. -/
theorem smul_mem_openUnitPolydisc {ι : Type*} {t : ℂ} (ht : ‖t‖ ≤ 1) {z : ι → ℂ}
    (hz : z ∈ openUnitPolydisc ι) : (fun i ↦ t * z i) ∈ openUnitPolydisc ι := fun i ↦ by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right ht (norm_nonneg (z i))).trans_lt (by simpa using hz i)

/-- Pullback of `openUnitPolydisc ι` along `f : κ → ι` stays in `openUnitPolydisc κ`. -/
theorem openUnitPolydisc_comp {ι κ : Type*} {z : ι → ℂ} (hz : z ∈ openUnitPolydisc ι)
    (f : κ → ι) : z ∘ f ∈ openUnitPolydisc κ := fun k ↦ hz (f k)

/-- Concatenating points in `openUnitPolydisc` stays in `openUnitPolydisc (ι ⊕ κ)`. -/
theorem openUnitPolydisc_sumElim {ι κ : Type*} {z₁ : ι → ℂ} {z₂ : κ → ℂ}
    (hz₁ : z₁ ∈ openUnitPolydisc ι) (hz₂ : z₂ ∈ openUnitPolydisc κ) :
    Sum.elim z₁ z₂ ∈ openUnitPolydisc (ι ⊕ κ) := by
  rintro (i | j) <;> [exact hz₁ i; exact hz₂ j]

end OpenUnitPolydisc

section MultiAffine

/-- A polynomial is multi-affine if every variable has degree `≤ 1` in each support monomial. -/
def IsMultiAffine {R σ : Type*} [CommSemiring R] (p : MvPolynomial σ R) : Prop :=
  ∀ m ∈ p.support, ∀ s, m s ≤ 1

/-- Characterization of `PaperLib.MultiAffine.IsMultiAffine`. -/
theorem isMultiAffine_iff {R σ : Type*} [CommSemiring R] {p : MvPolynomial σ R} :
    IsMultiAffine p ↔ ∀ m ∈ p.support, ∀ s, m s ≤ 1 := Iff.rfl

/-- `IsMultiAffine` coincides with membership in `MvPolynomial.restrictDegree σ R 1`. -/
theorem isMultiAffine_iff_mem_restrictDegree {R σ : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} : IsMultiAffine p ↔ p ∈ restrictDegree σ R 1 :=
  (mem_restrictDegree σ p 1).symm

/-- The zero polynomial is multi-affine. -/
theorem isMultiAffine_zero {R σ : Type*} [CommSemiring R] :
    IsMultiAffine (0 : MvPolynomial σ R) := by
  simp [isMultiAffine_iff]

/-- A monomial whose exponent vector is bounded by `1` in every coordinate is multi-affine. -/
theorem isMultiAffine_monomial {R σ : Type*} [CommSemiring R] {m : σ →₀ ℕ}
    (hm : ∀ s, m s ≤ 1) (r : R) : IsMultiAffine (monomial m r) := fun _ hn s ↦ by
  classical simpa [Finset.mem_singleton.mp (support_monomial_subset hn)] using hm s

/-- Every constant polynomial is multi-affine. -/
theorem isMultiAffine_C {R σ : Type*} [CommSemiring R] (c : R) :
    IsMultiAffine (C c : MvPolynomial σ R) := by
  rw [C_apply]; exact isMultiAffine_monomial (fun _ ↦ by simp) c

/-- The unit polynomial `1` is multi-affine. -/
theorem isMultiAffine_one {R σ : Type*} [CommSemiring R] :
    IsMultiAffine (1 : MvPolynomial σ R) := isMultiAffine_C 1

/-- Every indeterminate `X s` is multi-affine. -/
theorem isMultiAffine_X {R σ : Type*} [CommSemiring R] (s : σ) :
    IsMultiAffine (X s : MvPolynomial σ R) := by
  rw [X]; exact isMultiAffine_monomial (fun t ↦ by
    classical rw [Finsupp.single_apply]; split_ifs <;> simp) 1

/-- Multi-affineness is closed under addition. -/
theorem IsMultiAffine.add {R σ : Type*} [CommSemiring R] {p q : MvPolynomial σ R}
    (hp : IsMultiAffine p) (hq : IsMultiAffine q) : IsMultiAffine (p + q) :=
  (mem_restrictDegree σ _ 1).mp <| Submodule.add_mem _
    ((mem_restrictDegree σ _ 1).mpr hp) ((mem_restrictDegree σ _ 1).mpr hq)

/-- Left multiplication by a constant preserves multi-affineness. -/
theorem IsMultiAffine.mul_C_left {R σ : Type*} [CommSemiring R] (c : R) {p : MvPolynomial σ R}
    (hp : IsMultiAffine p) : IsMultiAffine (C c * p) := by
  rw [C_mul', isMultiAffine_iff_mem_restrictDegree]
  exact Submodule.smul_mem _ c ((mem_restrictDegree σ _ 1).mpr hp)

/-- Negation preserves multi-affineness. -/
theorem IsMultiAffine.neg {R σ : Type*} [CommRing R] {p : MvPolynomial σ R}
    (hp : IsMultiAffine p) : IsMultiAffine (-p) :=
  (mem_restrictDegree σ _ 1).mp <| Submodule.neg_mem _ ((mem_restrictDegree σ _ 1).mpr hp)

/-- Subtraction preserves multi-affineness. -/
theorem IsMultiAffine.sub {R σ : Type*} [CommRing R] {p q : MvPolynomial σ R}
    (hp : IsMultiAffine p) (hq : IsMultiAffine q) : IsMultiAffine (p - q) :=
  (mem_restrictDegree σ _ 1).mp <| Submodule.sub_mem _
    ((mem_restrictDegree σ _ 1).mpr hp) ((mem_restrictDegree σ _ 1).mpr hq)

/-- Finite sums of multi-affine polynomials are multi-affine. -/
theorem isMultiAffine_sum {R σ α : Type*} [CommSemiring R] (s : Finset α)
    (f : α → MvPolynomial σ R) (hf : ∀ a ∈ s, IsMultiAffine (f a)) :
    IsMultiAffine (∑ a ∈ s, f a) := (mem_restrictDegree σ _ 1).mp <|
  Submodule.sum_mem _ fun a ha ↦ (mem_restrictDegree σ _ 1).mpr (hf a ha)

/-- Renaming variables along an injective map preserves multi-affineness. -/
theorem IsMultiAffine.rename_of_injective {R σ τ : Type*} [CommSemiring R] {f : σ → τ}
    (hf : Function.Injective f) {p : MvPolynomial σ R} (hp : IsMultiAffine p) :
    IsMultiAffine (rename f p) := fun m hm t ↦ by
  classical rw [support_rename_of_injective hf, Finset.mem_image] at hm
  obtain ⟨n, hn, rfl⟩ := hm; by_cases ht : t ∈ Set.range f
  · obtain ⟨s, rfl⟩ := ht; simpa [hf] using hp n hn s
  · simp [Finsupp.mapDomain_of_notMem_range n t ht]

/-- The product of two multi-affine polynomials on disjoint variable sets is multi-affine. -/
theorem IsMultiAffine.mul_of_disjoint {R σ : Type*} [CommSemiring R] {p q : MvPolynomial σ R}
    (hp : IsMultiAffine p) (hq : IsMultiAffine q) (hdisj : Disjoint p.vars q.vars) :
    IsMultiAffine (p * q) := fun m hm s ↦ by
  classical obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  by_cases hsp : s ∈ p.vars
  · simpa [Finsupp.notMem_support_iff.mp fun h ↦
      Finset.disjoint_left.mp hdisj hsp (support_subset_vars_of_mem_support hb h)] using hp a ha s
  · simpa [Finsupp.notMem_support_iff.mp fun h ↦
      hsp (support_subset_vars_of_mem_support ha h)] using hq b hb s

private lemma prod_X_eq_monomial {R ι : Type*} [CommSemiring R] (S : Finset ι) :
    (∏ i ∈ S, (X i : MvPolynomial ι R)) = monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
  classical induction S using Finset.induction_on with
  | empty => simp [← one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, mul_one]

private lemma sum_single_one_apply {ι : Type*} [DecidableEq ι] (S : Finset ι) (j : ι) :
    (∑ i ∈ S, Finsupp.single i (1 : ℕ)) j = if j ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih, Finsupp.single_apply]
    exact (eq_or_ne j a).elim (fun h ↦ by subst h; simp [ha]) (fun h ↦ by simp [h, h.symm])

private lemma sum_single_one_support {ι : Type*} (S : Finset ι) :
    (∑ i ∈ S, Finsupp.single i (1 : ℕ)).support = S := by
  classical
  ext j; rw [Finsupp.mem_support_iff, sum_single_one_apply]; split_ifs with h <;> simp [h]

private lemma sum_single_one_eq_of_le_one {ι : Type*} {m : ι →₀ ℕ} (hm : ∀ i, m i ≤ 1) :
    (∑ i ∈ m.support, Finsupp.single i (1 : ℕ)) = m := by
  classical
  refine Finsupp.ext fun j ↦ ?_; rw [sum_single_one_apply]; split_ifs with h
  · exact Nat.le_antisymm (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)) (hm j)
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-- The canonical multi-affine polynomial associated to `c : Finset ι → R`. -/
noncomputable def subsetPoly {R ι : Type*} [CommSemiring R] [Fintype ι]
    (c : Finset ι → R) : MvPolynomial ι R := ∑ S : Finset ι, C (c S) * ∏ i ∈ S, X i

private lemma subsetPoly_eq_sum_monomial {R ι : Type*} [CommSemiring R] [Fintype ι]
    (c : Finset ι → R) :
    subsetPoly c = ∑ S : Finset ι, monomial (∑ i ∈ S, Finsupp.single i 1) (c S) := by
  classical rw [subsetPoly]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [prod_X_eq_monomial, C_mul_monomial, mul_one]

/-- Evaluation of `PaperLib.MultiAffine.subsetPoly c` at `z : ι → R`. -/
@[simp] theorem eval_subsetPoly {R ι : Type*} [CommSemiring R] [Fintype ι] (c : Finset ι → R)
    (z : ι → R) : eval z (subsetPoly c) = ∑ S : Finset ι, c S * ∏ i ∈ S, z i := by
  simp [subsetPoly]

/-- Evaluation of `PaperLib.MultiAffine.subsetPoly c` at `0` recovers `c ∅`. -/
theorem eval_zero_subsetPoly {R ι : Type*} [CommSemiring R] [Fintype ι]
    (c : Finset ι → R) : eval 0 (subsetPoly c) = c ∅ := by
  rw [eval_subsetPoly, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    rw [Finset.prod_eq_zero hi (by simp), mul_zero]
  · intro h; exact (h (Finset.mem_univ ∅)).elim

/-- Coefficient of `PaperLib.MultiAffine.subsetPoly c` at a multi-affine exponent `m : ι →₀ ℕ`. -/
theorem coeff_subsetPoly_of_le_one {R ι : Type*} [CommSemiring R] [Fintype ι]
    (c : Finset ι → R) {m : ι →₀ ℕ} (hm : ∀ i, m i ≤ 1) :
    (subsetPoly c).coeff m = c m.support := by
  classical
  rw [subsetPoly_eq_sum_monomial, coeff_sum]; simp_rw [coeff_monomial]
  rw [Finset.sum_eq_single m.support] <;> [simp [sum_single_one_eq_of_le_one hm];
    exact fun S _ hS ↦ ite_eq_right_iff.mpr fun h ↦
      (hS (by rw [← h, sum_single_one_support])).elim;
    exact fun h ↦ (h (Finset.mem_univ _)).elim]

/-- Coefficient of `PaperLib.MultiAffine.subsetPoly c` vanishes outside multi-affine exponents. -/
theorem coeff_subsetPoly_eq_zero {R ι : Type*} [CommSemiring R] [Fintype ι]
    (c : Finset ι → R) {m : ι →₀ ℕ} (hm : ¬ ∀ i, m i ≤ 1) : (subsetPoly c).coeff m = 0 := by
  classical
  rw [subsetPoly_eq_sum_monomial, coeff_sum]; simp_rw [coeff_monomial]
  refine Finset.sum_eq_zero fun S _ ↦ ite_eq_right_iff.mpr fun hEq ↦ False.elim (hm fun i ↦ ?_)
  rw [← hEq, sum_single_one_apply]; split_ifs <;> omega

/-- Coefficient of `PaperLib.MultiAffine.subsetPoly c` on the subset indicator monomial of `S`. -/
@[simp] theorem coeff_subsetPoly {R ι : Type*} [CommSemiring R] [Fintype ι] (c : Finset ι → R)
    (S : Finset ι) : (subsetPoly c).coeff (∑ i ∈ S, Finsupp.single i 1) = c S := by
  classical rw [coeff_subsetPoly_of_le_one c
    (fun i ↦ by rw [sum_single_one_apply]; split_ifs <;> omega), sum_single_one_support]

/-- Every `PaperLib.MultiAffine.subsetPoly c` is multi-affine. -/
theorem isMultiAffine_subsetPoly {R ι : Type*} [CommSemiring R] [Fintype ι]
    (c : Finset ι → R) : IsMultiAffine (subsetPoly c) := fun _ hm ↦ by
  by_contra h; exact (mem_support_iff.mp hm) (coeff_subsetPoly_eq_zero c h)

/-- Every multi-affine polynomial over a finite variable type equals its `subsetPoly`. -/
theorem IsMultiAffine.eq_subsetPoly {R ι : Type*} [CommSemiring R] [Fintype ι]
    {p : MvPolynomial ι R} (hp : IsMultiAffine p) :
    p = subsetPoly (fun S ↦ p.coeff (∑ i ∈ S, Finsupp.single i 1)) := by
  ext m; by_cases hm : ∀ i, m i ≤ 1
  · rw [coeff_subsetPoly_of_le_one _ hm, sum_single_one_eq_of_le_one hm]
  · rw [coeff_subsetPoly_eq_zero _ hm]; exact notMem_support_iff.mp fun h ↦ hm (hp m h)

/-- Injectivity equivalence for `PaperLib.MultiAffine.subsetPoly`. -/
theorem subsetPoly_eq_iff {R ι : Type*} [CommSemiring R] [Fintype ι] {c₁ c₂ : Finset ι → R} :
    subsetPoly c₁ = subsetPoly c₂ ↔ c₁ = c₂ := ⟨fun h ↦ funext fun S ↦ by
  simpa using congrArg (fun p ↦ p.coeff (∑ i ∈ S, Finsupp.single i 1)) h, fun h ↦ by rw [h]⟩

end MultiAffine

section HurwitzPolydiscLimit

private lemma exists_radius_gt_one_mul_lt_one {ι : Type*} [Finite ι] {z : ι → ℂ}
    (hz : z ∈ openUnitPolydisc ι) : ∃ R : ℝ, 1 < R ∧ ∀ i, R * ‖z i‖ < 1 := by
  cases nonempty_fintype ι
  by_cases hne : Nonempty ι
  · let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖z i‖)
    have hM_lt : M < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hz i
    have hle_M : ∀ i, ‖z i‖ ≤ M := fun i ↦ Finset.le_sup' (fun j ↦ ‖z j‖) (Finset.mem_univ i)
    by_cases hM0 : M ≤ 0
    · refine ⟨2, by norm_num, fun i ↦ ?_⟩
      have hz0 : ‖z i‖ = 0 := le_antisymm ((hle_M i).trans hM0) (norm_nonneg _)
      simp [hz0]
    · push Not at hM0
      refine ⟨(1 + M) / (2 * M), ?_, fun i ↦ ?_⟩
      · rw [one_lt_div (by positivity)]; linarith
      · calc (1 + M) / (2 * M) * ‖z i‖
            ≤ (1 + M) / (2 * M) * M :=
              mul_le_mul_of_nonneg_left (hle_M i) (by positivity)
          _ = (1 + M) / 2 := by field_simp [hM0.ne']
          _ < 1 := by linarith
  · refine ⟨2, by norm_num, fun i ↦ (hne ⟨i⟩).elim⟩

/-- **Hurwitz polydisc limit theorem for multi-affine subset polynomials**: if `c a` converges
coefficientwise to `c₀` along a filter `l`, `subsetPoly (c a)` is frequently zero-free on
`openUnitPolydisc ι`, and `c₀ ∅ ≠ 0`, then `subsetPoly c₀` is zero-free on `openUnitPolydisc ι`. -/
theorem subsetPoly_zeroFree_of_tendsto {α ι : Type*} [Fintype ι] {l : Filter α}
    {c : α → Finset ι → ℂ} {c₀ : Finset ι → ℂ}
    (htend : ∀ S : Finset ι, Filter.Tendsto (fun a ↦ c a S) l (nhds (c₀ S)))
    (hzeroFree : ∃ᶠ a in l, ∀ z ∈ openUnitPolydisc ι, eval z (subsetPoly (c a)) ≠ 0)
    (hc₀ : c₀ ∅ ≠ 0) :
    ∀ z ∈ openUnitPolydisc ι, eval z (subsetPoly c₀) ≠ 0 := by
  intro z hz
  obtain ⟨R, hR1, hRz⟩ := exists_radius_gt_one_mul_lt_one hz
  have hR0 : 0 < R := zero_lt_one.trans hR1
  let Ω : Set ℂ := Metric.ball 0 R
  let F : α → ℂ → ℂ := fun a t ↦ eval (fun i ↦ t * z i) (subsetPoly (c a))
  let g : ℂ → ℂ := fun t ↦ eval (fun i ↦ t * z i) (subsetPoly c₀)
  have ht_mem : ∀ t ∈ Ω, (fun i ↦ t * z i) ∈ openUnitPolydisc ι := fun t ht i ↦ by
    have htR : ‖t‖ < R := by simpa [Ω, Metric.mem_ball] using ht
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right htR.le (norm_nonneg (z i))).trans_lt (hRz i)
  have hdiff : ∀ a, DifferentiableOn ℂ (F a) Ω := fun a ↦ by
    have hprod_diff : ∀ S : Finset ι, Differentiable ℂ (fun t : ℂ ↦ ∏ i ∈ S, (t * z i)) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons i S hi ih =>
        simp_rw [Finset.prod_cons]
        exact (differentiable_id.mul_const (z i)).mul ih
    have hsum_diff : ∀ s : Finset (Finset ι),
        Differentiable ℂ (fun t : ℂ ↦ ∑ S ∈ s, c a S * ∏ i ∈ S, (t * z i)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons S s hS ih =>
        simp_rw [Finset.sum_cons]
        exact ((differentiable_const (c a S)).mul (hprod_diff S)).add ih
    have hd : Differentiable ℂ (F a) := by
      have hfun : F a = fun t : ℂ ↦ ∑ S ∈ Finset.univ, c a S * ∏ i ∈ S, (t * z i) := by
        ext t; simp [F, eval_subsetPoly]
      rw [hfun]
      exact hsum_diff Finset.univ
    exact hd.differentiableOn
  have hunif : TendstoUniformlyOn F g l Ω := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hsum_tend : Filter.Tendsto (fun a ↦ ∑ S : Finset ι, ‖c a S - c₀ S‖) l (nhds 0) := by
      suffices ∀ s : Finset (Finset ι),
          Filter.Tendsto (fun a ↦ ∑ S ∈ s, ‖c a S - c₀ S‖) l (nhds 0) from this Finset.univ
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using tendsto_const_nhds
      | cons S s hS ih =>
        simp_rw [Finset.sum_cons]
        have hnorm0 : Filter.Tendsto (fun a ↦ ‖c a S - c₀ S‖) l (nhds 0) := by
          rw [← norm_zero (E := ℂ)]
          exact Filter.Tendsto.norm (by simpa using (htend S).sub_const (c₀ S))
        simpa only [add_zero] using hnorm0.add ih
    filter_upwards [(Metric.tendsto_nhds.mp hsum_tend) ε hε] with a ha t ht
    rw [Real.dist_0_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at ha
    rw [dist_comm, dist_eq_norm]
    have hdiff_eq : F a t - g t =
        ∑ S : Finset ι, (c a S - c₀ S) * ∏ i ∈ S, (t * z i) := by
      simp only [F, g, eval_subsetPoly, ← Finset.sum_sub_distrib, sub_mul]
    have hprod_le : ∀ S' : Finset ι, (∏ i ∈ S', ‖t * z i‖) ≤ 1 := by
      intro S'
      induction S' using Finset.cons_induction with
      | empty => simp
      | cons i S' hi ih =>
        rw [Finset.prod_cons]
        have h0 : 0 ≤ ∏ j ∈ S', ‖t * z j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
        exact (mul_le_mul (ht_mem t ht i).le ih h0 zero_le_one).trans_eq (one_mul 1)
    rw [hdiff_eq]
    refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt (Finset.sum_le_sum fun S _ ↦ ?_) ha)
    rw [norm_mul, norm_prod]
    exact (mul_le_mul_of_nonneg_left (hprod_le S) (norm_nonneg _)).trans_eq (mul_one _)
  have hne : ∃ᶠ a in l, ∀ t ∈ Ω, F a t ≠ 0 :=
    hzeroFree.mono fun a ha t ht ↦ ha _ (ht_mem t ht)
  have hhur := TauCeti.hurwitz Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (Filter.Eventually.of_forall hdiff) hunif.tendstoLocallyUniformlyOn hne
  rcases hhur with hall | hzero
  · have h1 : (1 : ℂ) ∈ Ω := by simpa [Ω, Metric.mem_ball] using hR1
    simpa [g] using hall 1 h1
  · have h0 : (0 : ℂ) ∈ Ω := Metric.mem_ball_self hR0
    have hg0 : g 0 = c₀ ∅ := by
      dsimp only [g]
      simpa [show (fun i : ι ↦ (0 : ℂ) * z i) = 0 from funext fun _ ↦ zero_mul _] using
        eval_zero_subsetPoly c₀
    exact (hc₀ (hg0 ▸ hzero 0 h0)).elim

end HurwitzPolydiscLimit

section AsanoContraction

/-- Asano–Ruelle contraction of `(x, y)` into `w` on `MvPolynomial σ R`. -/
noncomputable def asanoContract {R σ : Type*} [CommSemiring R]
    (x y w : σ) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ p.support, if m x = 0 ∧ m y = 0 then monomial m (p.coeff m) else
    if m x = 1 ∧ m y = 1 then monomial ((m.erase x).erase y + Finsupp.single w 1) (p.coeff m)
    else 0

private lemma asanoContract_eq_finsupp_sum {R σ : Type*} [CommSemiring R]
    (x y w : σ) (p : MvPolynomial σ R) :
    asanoContract x y w p = (AddMonoidAlgebra.coeff p).sum (fun m r ↦
      if m x = 0 ∧ m y = 0 then monomial m r else if m x = 1 ∧ m y = 1 then
        monomial ((m.erase x).erase y + Finsupp.single w 1) r else 0) := by
  rw [asanoContract, sum_def]

/-- Asano contraction maps `0` to `0`. -/
@[simp] theorem asanoContract_zero {R σ : Type*} [CommSemiring R] (x y w : σ) :
    asanoContract x y w (0 : MvPolynomial σ R) = 0 := by simp [asanoContract]

/-- Action of `PaperLib.MultiAffine.asanoContract` on a single monomial. -/
theorem asanoContract_monomial {R σ : Type*} [CommSemiring R] (x y w : σ)
    (m : σ →₀ ℕ) (r : R) : asanoContract x y w (monomial m r) =
      if m x = 0 ∧ m y = 0 then monomial m r else if m x = 1 ∧ m y = 1 then
        monomial ((m.erase x).erase y + Finsupp.single w 1) r else 0 := by
  rw [asanoContract_eq_finsupp_sum]; change (Finsupp.single m r).sum _ = _
  rw [Finsupp.sum_single_index]; split_ifs <;> simp

/-- Additivity of `PaperLib.MultiAffine.asanoContract`. -/
theorem asanoContract_add {R σ : Type*} [CommSemiring R] (x y w : σ)
    (p q : MvPolynomial σ R) :
    asanoContract x y w (p + q) = asanoContract x y w p + asanoContract x y w q := by
  rw [asanoContract_eq_finsupp_sum, asanoContract_eq_finsupp_sum, asanoContract_eq_finsupp_sum]
  change (AddMonoidAlgebra.coeff p + AddMonoidAlgebra.coeff q).sum _ = _
  rw [Finsupp.sum_add_index'] <;> [intro m; intro m r₁ r₂] <;> split_ifs <;> simp [map_add]

/-- Constant-scalar linearity of `PaperLib.MultiAffine.asanoContract`. -/
theorem asanoContract_C_mul {R σ : Type*} [CommSemiring R] (x y w : σ)
    (c : R) (p : MvPolynomial σ R) :
    asanoContract x y w (C c * p) = C c * asanoContract x y w p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, asanoContract_add, asanoContract_add, hp, hq, mul_add]
  | monomial m r =>
    rw [C_mul_monomial, asanoContract_monomial, asanoContract_monomial]
    split_ifs <;> simp [C_mul_monomial]

/-- Asano contraction commutes with finite sums. -/
theorem asanoContract_sum {R σ α : Type*} [CommSemiring R] (x y w : σ)
    (s : Finset α) (f : α → MvPolynomial σ R) :
    asanoContract x y w (∑ a ∈ s, f a) = ∑ a ∈ s, asanoContract x y w (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, asanoContract_add, ih]

/-- Asano contraction preserves `IsMultiAffine` whenever `w = x`, `w = y`, or `w ∉ p.vars`. -/
theorem IsMultiAffine.asanoContract {R σ : Type*} [CommSemiring R]
    {x y w : σ} {p : MvPolynomial σ R} (hp : IsMultiAffine p)
    (hw : w = x ∨ w = y ∨ w ∉ p.vars) : IsMultiAffine (asanoContract x y w p) := by
  classical
  rw [MultiAffine.asanoContract]; refine isMultiAffine_sum p.support _ fun m hm ↦ ?_
  split_ifs with h0 h1
  · exact isMultiAffine_monomial (hp m hm) _
  · refine isMultiAffine_monomial (fun s ↦ ?_) _; rw [Finsupp.add_apply]
    by_cases hsw : s = w
    · subst hsw; rcases hw with rfl | rfl | hw <;>
        simp [Finsupp.erase_apply, mem_support_notMem_vars_zero hm, *]
    · simp only [Finsupp.single_apply, Ne.symm hsw, ite_false, add_zero, Finsupp.erase_apply]
      split_ifs <;> simp [hp m hm s]
  · exact isMultiAffine_zero

private lemma monomial_split_pair {R σ : Type*} [CommSemiring R] {x y : σ} (hxy : x ≠ y)
    (m : σ →₀ ℕ) (r : R) : monomial m r =
      monomial ((m.erase x).erase y) r * (X x : MvPolynomial σ R) ^ m x * X y ^ m y := by
  classical
  have hm : m = (m.erase x).erase y + Finsupp.single x (m x) + Finsupp.single y (m y) := by
    ext s; simp only [Finsupp.add_apply, Finsupp.erase_apply, Finsupp.single_apply]
    by_cases hsx : s = x
    · subst hsx; simp [hxy, hxy.symm]
    · by_cases hsy : s = y <;> [subst hsy; simp [hsx, hsy, Ne.symm hsx, Ne.symm hsy]]
      simp [Ne.symm hsx]
  nth_rw 1 [hm]; rw [monomial_add_single, monomial_add_single]

private lemma eval_erase_pair_diag {σ : Type*} [DecidableEq σ] (x y : σ) (z : σ → ℂ)
    (t : ℂ) (m : σ →₀ ℕ) (r : ℂ) :
    eval (fun s ↦ if s = x ∨ s = y then t else z s) (monomial ((m.erase x).erase y) r) =
      eval z (monomial ((m.erase x).erase y) r) := by
  simp only [eval_monomial]; congr 1; refine Finsupp.prod_congr fun s hs ↦ ?_
  have hsx : s ≠ x := fun h ↦ by
    subst h; simp only [Finsupp.mem_support_iff, Finsupp.erase_apply] at hs
    split_ifs at hs <;> simp at hs
  have hsy : s ≠ y := fun h ↦ by subst h; simp at hs
  simp [hsx, hsy]

private lemma quadratic_eval_ne_zero_of_roots_outside {A B D w : ℂ} (hA : A ≠ 0) (hw : ‖w‖ < 1)
    (hquad : ∀ t : ℂ, ‖t‖ < 1 → A + B * t + D * t ^ 2 ≠ 0) : A + D * w ≠ 0 := by
  intro hAD; have hD : D ≠ 0 := by rintro rfl; exact hA (by simpa using hAD)
  let q1 := Polynomial.C B * Polynomial.X + Polynomial.C A
  let q := Polynomial.C D * Polynomial.X ^ 2 + q1
  have hq_eval (t : ℂ) : q.eval t = A + B * t + D * t ^ 2 := by simp [q, q1]; ring
  have hdeg : q1.degree < (Polynomial.C D * Polynomial.X ^ 2).degree := by
    have h1 : q1.degree ≤ 1 := (Polynomial.degree_add_le _ _).trans <|
      max_le (Polynomial.degree_C_mul_X_le B) (Polynomial.degree_C_le.trans (by simp))
    rw [Polynomial.degree_C_mul_X_pow 2 hD]; exact h1.trans_lt (by norm_num)
  have hnatDeg : q.natDegree = 2 := by dsimp only [q]; rw [
    Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_C_mul_X_pow 2 D hD]
  have hlead : q.leadingCoeff = D := by dsimp only [q]; rw [add_comm,
    Polynomial.leadingCoeff_add_of_degree_lt hdeg, Polynomial.leadingCoeff_C_mul_X_pow]
  have hsplits : q.Splits := IsAlgClosed.splits q
  obtain ⟨t₁, t₂, hroots⟩ := Multiset.card_eq_two.mp
    (by rw [Polynomial.splits_iff_card_roots.mp hsplits, hnatDeg])
  have h0 : A = D * (t₁ * t₂) := by
    have hq0 := congrArg (Polynomial.eval 0) (show q = Polynomial.C D *
        ((Polynomial.X - Polynomial.C t₁) * (Polynomial.X - Polynomial.C t₂)) by
      conv_lhs => rw [hsplits.eq_prod_roots, hlead, hroots]; simp)
    rw [hq_eval 0] at hq0; simp at hq0; linear_combination hq0
  have hlt1 : ‖t₁‖ < 1 ∨ ‖t₂‖ < 1 := by
    by_contra! hge
    have h12 : t₁ * t₂ = -w := sub_eq_zero.mp <| (mul_eq_zero.mp
      (by linear_combination -h0 + hAD : D * (t₁ * t₂ - (-w)) = 0)).resolve_left hD
    linarith [one_le_mul_of_one_le_of_one_le hge.1 hge.2,
      (by simpa [← norm_mul, h12, norm_neg] using hw : ‖t₁‖ * ‖t₂‖ < 1)]
  rcases hlt1 with h | h <;> exact hquad _ h (hq_eval _ ▸ (Polynomial.mem_roots
    (fun hq0 ↦ by have := hnatDeg; simp [hq0] at this)).mp (by rw [hroots]; simp))

/-- **Asano–Ruelle lemma**: multi-affine nonvanishing on `openUnitPolydisc` under contraction. -/
theorem asanoContract_zeroFree_openUnitPolydisc {σ : Type*} {x y : σ}
    (hxy : x ≠ y) (w : σ) {p : MvPolynomial σ ℂ} (hp : IsMultiAffine p)
    (hp0 : ∀ z ∈ openUnitPolydisc σ, eval z p ≠ 0) :
    ∀ z ∈ openUnitPolydisc σ, eval z (asanoContract x y w p) ≠ 0 := by
  classical
  intro z hz
  let zDiag : ℂ → σ → ℂ := fun t s ↦ if s = x ∨ s = y then t else z s
  have hzDiag (t : ℂ) (ht : ‖t‖ < 1) : zDiag t ∈ openUnitPolydisc σ := fun s ↦ by
    dsimp only [zDiag]; split_ifs <;> [exact ht; exact hz s]
  let aTerm : (σ →₀ ℕ) → ℂ := fun m ↦ eval z (monomial ((m.erase x).erase y) (p.coeff m))
  let A := ∑ m ∈ p.support, if m x = 0 ∧ m y = 0 then aTerm m else 0
  let B := ∑ m ∈ p.support, if (m x = 1 ∧ m y = 0) ∨ (m x = 0 ∧ m y = 1) then aTerm m else 0
  let D := ∑ m ∈ p.support, if m x = 1 ∧ m y = 1 then aTerm m else 0
  have hevDiag (t : ℂ) : eval (zDiag t) p = A + B * t + D * t ^ 2 := by
    conv_lhs => rw [p.as_sum, map_sum]
    simp only [A, B, D, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hms := congrArg (eval (zDiag t)) (monomial_split_pair hxy m (p.coeff m))
    rw [map_mul, map_mul, map_pow, map_pow, eval_X, eval_X,
      eval_erase_pair_diag x y z t m (p.coeff m),
      show zDiag t x = t by simp [zDiag], show zDiag t y = t by simp [zDiag]] at hms
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hp m hm x) with hx | hx <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hp m hm y) with hy | hy <;>
      simp [hms, aTerm, hx, hy]; ring
  rw [show eval z (asanoContract x y w p) = A + D * z w by
    rw [asanoContract, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hp m hm x) with hx0 | hx1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hp m hm y) with hy0 | hy1
    · rw [Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr hx0),
        Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.mpr hy0)] at *
      simp [aTerm, hx0, hy0]
    · simp [hx0, hy1]
    · simp [hx1, hy0]
    · simp only [hx1, hy1, one_ne_zero, and_self, ite_false, ite_true, zero_add]
      rw [monomial_add_single, map_mul, pow_one, eval_X]]
  exact quadratic_eval_ne_zero_of_roots_outside
    (by simpa [hevDiag 0] using hp0 (zDiag 0) (hzDiag 0 (by simp))) (hz w) fun t ht ↦ by
      simpa [hevDiag t] using hp0 (zDiag t) (hzDiag t ht)

/-- Contracting `(x, y)` into `x` preserves multi-affineness and polydisc zero-freeness. -/
theorem asanoContract_self_zeroFree_openUnitPolydisc {σ : Type*} {x y : σ}
    (hxy : x ≠ y) {p : MvPolynomial σ ℂ} (hp : IsMultiAffine p)
    (hp0 : ∀ z ∈ openUnitPolydisc σ, eval z p ≠ 0) : IsMultiAffine (asanoContract x y x p) ∧
      ∀ z ∈ openUnitPolydisc σ, eval z (asanoContract x y x p) ≠ 0 :=
  ⟨hp.asanoContract (Or.inl rfl), asanoContract_zeroFree_openUnitPolydisc hxy x hp hp0⟩

/-- Contracting `(Sum.inr 0, Sum.inr 1)` into `Sum.inl w` and restricting via `killCompl`. -/
theorem asanoContract_pair_killCompl_zeroFree_openUnitPolydisc {σ : Type*}
    (w : σ) {p : MvPolynomial (σ ⊕ Fin 2) ℂ} (hp : IsMultiAffine p)
    (hp0 : ∀ z ∈ openUnitPolydisc (σ ⊕ Fin 2), eval z p ≠ 0) : ∀ z ∈ openUnitPolydisc σ,
      eval z ((asanoContract (Sum.inr 0) (Sum.inr 1) (Sum.inl w) p).killCompl
        Sum.inl_injective) ≠ 0 := fun z hz ↦ by
  classical
  have heval : (eval z).comp (killCompl Sum.inl_injective).toRingHom =
      eval (Sum.elim z (0 : Fin 2 → ℂ)) :=
    ringHom_ext (fun r ↦ by simp) fun s ↦ by
      rcases s with i | j
      · change eval z (killCompl Sum.inl_injective (X (Sum.inl i))) = _
        rw [← rename_X Sum.inl i, killCompl_rename_app]; simp
      · change eval z (killCompl Sum.inl_injective (X (Sum.inr j))) = _; simp [killCompl]
  rw [show eval z ((asanoContract (Sum.inr 0) (Sum.inr 1) (Sum.inl w) p).killCompl
      Sum.inl_injective) = eval (Sum.elim z 0) _ from RingHom.congr_fun heval _]
  exact asanoContract_zeroFree_openUnitPolydisc
    (show (Sum.inr (0 : Fin 2) : σ ⊕ Fin 2) ≠ Sum.inr 1 by simp) (Sum.inl w) hp hp0
    (Sum.elim z 0) (openUnitPolydisc_sumElim hz (zero_mem_openUnitPolydisc (Fin 2)))

end AsanoContraction

section SchurProduct

/-- The coefficientwise Schur (Hadamard) product of multivariate polynomials. -/
noncomputable def schurProduct {R σ : Type*} [CommSemiring R]
    (a b : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ a.support, monomial m (a.coeff m * b.coeff m)

/-- Coefficientwise formula for `PaperLib.MultiAffine.schurProduct`. -/
@[simp] theorem coeff_schurProduct {R σ : Type*} [CommSemiring R] (a b : MvPolynomial σ R)
    (m : σ →₀ ℕ) : (schurProduct a b).coeff m = a.coeff m * b.coeff m := by
  classical
  rw [schurProduct, coeff_sum]; simp_rw [coeff_monomial]
  by_cases hm : m ∈ a.support
  · rw [Finset.sum_eq_single m] <;>
      [simp; exact fun n _ h ↦ (by simp [h]); exact fun h ↦ (h hm).elim]
  · rw [notMem_support_iff.mp hm, zero_mul]
    exact Finset.sum_eq_zero fun n hn ↦ by simp [show n ≠ m from fun h ↦ hm (h ▸ hn)]

/-- Commutativity of `PaperLib.MultiAffine.schurProduct`. -/
theorem schurProduct_comm {R σ : Type*} [CommSemiring R] (a b : MvPolynomial σ R) :
    schurProduct a b = schurProduct b a := by ext m; simp [mul_comm]

/-- Associativity of `PaperLib.MultiAffine.schurProduct`. -/
theorem schurProduct_assoc {R σ : Type*} [CommSemiring R] (a b c : MvPolynomial σ R) :
    schurProduct (schurProduct a b) c = schurProduct a (schurProduct b c) := by
  ext m; simp [mul_assoc]

/-- Left distributivity of `PaperLib.MultiAffine.schurProduct`. -/
theorem schurProduct_add_left {R σ : Type*} [CommSemiring R] (a b c : MvPolynomial σ R) :
    schurProduct (a + b) c = schurProduct a c + schurProduct b c := by ext m; simp [add_mul]

/-- Right distributivity of `PaperLib.MultiAffine.schurProduct`. -/
theorem schurProduct_add_right {R σ : Type*} [CommSemiring R] (a b c : MvPolynomial σ R) :
    schurProduct a (b + c) = schurProduct a b + schurProduct a c := by ext m; simp [mul_add]

/-- The Schur product with a multi-affine polynomial is multi-affine. -/
theorem IsMultiAffine.schurProduct_left {R σ : Type*} [CommSemiring R]
    {a b : MvPolynomial σ R} (ha : IsMultiAffine a) : IsMultiAffine (schurProduct a b) :=
  fun m hm s ↦ ha m (mem_support_iff.mpr (left_ne_zero_of_mul (by
    rw [mem_support_iff, coeff_schurProduct] at hm; exact hm))) s

/-- Schur product on `PaperLib.MultiAffine.subsetPoly` acts pointwise on subset coefficients. -/
@[simp] theorem schurProduct_subsetPoly {R ι : Type*} [CommSemiring R] [Fintype ι]
    (c d : Finset ι → R) :
    schurProduct (subsetPoly c) (subsetPoly d) = subsetPoly (fun S ↦ c S * d S) := by
  classical
  ext m; rw [coeff_schurProduct]
  by_cases hm : ∀ i, m i ≤ 1 <;> [simp [coeff_subsetPoly_of_le_one _ hm];
    simp [coeff_subsetPoly_eq_zero _ hm]]

/-- Subset-expansion formula for the Schur product of two multi-affine polynomials. -/
theorem schurProduct_eq_subsetPoly {R ι : Type*} [CommSemiring R] [Fintype ι]
    {a b : MvPolynomial ι R} (ha : IsMultiAffine a) (hb : IsMultiAffine b) :
    schurProduct a b = subsetPoly (fun S ↦
      a.coeff (∑ i ∈ S, Finsupp.single i 1) * b.coeff (∑ i ∈ S, Finsupp.single i 1)) := by
  conv_lhs => rw [ha.eq_subsetPoly, hb.eq_subsetPoly, schurProduct_subsetPoly]

private noncomputable def pairContracted {R σ : Type*} [CommSemiring R] [DecidableEq σ]
    (a b : MvPolynomial σ R) (T : Finset σ) : MvPolynomial (σ ⊕ σ) R :=
  ∑ m₁ ∈ a.support, ∑ m₂ ∈ b.support, if ∀ i ∈ T, m₁ i = m₂ i then
    monomial (m₁.mapDomain Sum.inl + (m₂.filter (· ∉ T)).mapDomain Sum.inr)
      (a.coeff m₁ * b.coeff m₂) else 0

private lemma pairContracted_empty {R σ : Type*} [CommSemiring R] [DecidableEq σ]
    (a b : MvPolynomial σ R) : pairContracted a b ∅ = rename Sum.inl a * rename Sum.inr b := by
  have hren (f : σ → σ ⊕ σ) (p : MvPolynomial σ R) : rename f p =
      ∑ m ∈ p.support, monomial (m.mapDomain f) (p.coeff m) := by
    nth_rw 1 [p.as_sum]; rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [rename_monomial]
  rw [pairContracted, hren Sum.inl a, hren Sum.inr b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
  rw [show m₂.filter (· ∉ (∅ : Finset σ)) = m₂ by ext; simp]; simp [monomial_mul_monomial]

private lemma pairContracted_insert {R σ : Type*} [CommSemiring R] [DecidableEq σ]
    {a b : MvPolynomial σ R} (ha : IsMultiAffine a) (hb : IsMultiAffine b)
    (T : Finset σ) {i₀ : σ} (hi₀ : i₀ ∉ T) :
    asanoContract (Sum.inl i₀) (Sum.inr i₀) (Sum.inl i₀) (pairContracted a b T) =
      pairContracted a b (insert i₀ T) := by
  rw [pairContracted, pairContracted, asanoContract_sum]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_; rw [asanoContract_sum]
  refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
  by_cases hT : ∀ i ∈ T, m₁ i = m₂ i
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hT).elim), asanoContract_monomial]
    simp only [Finset.forall_mem_insert, eq_true hT, and_true]
    let m : (σ ⊕ σ) →₀ ℕ := m₁.mapDomain Sum.inl + (m₂.filter (· ∉ T)).mapDomain Sum.inr
    have hml : m (Sum.inl i₀) = m₁ i₀ := by simp [m,
      Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.mapDomain_of_notMem_range]
    have hmr : m (Sum.inr i₀) = m₂ i₀ := by simp [m, hi₀,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (ha m₁ hm₁ i₀) with h10 | h11 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb m₂ hm₂ i₀) with h20 | h21
    · rw [hml, hmr, h10, h20]; simp only [and_self, ↓reduceIte]
      rw [show m₂.filter (· ∉ insert i₀ T) = m₂.filter (· ∉ T) by
        ext s; by_cases hsi : s = i₀ <;> simp [Finsupp.filter_apply, hsi, h20]]
    · rw [hml, hmr, h10, h21]; simp
    · rw [hml, hmr, h11, h20]; simp
    · rw [hml, hmr, h11, h21]; simp only [one_ne_zero, and_self, ↓reduceIte]
      rw [show (m.erase (Sum.inl i₀)).erase (Sum.inr i₀) + Finsupp.single (Sum.inl i₀) 1 =
          m₁.mapDomain Sum.inl + (m₂.filter (· ∉ insert i₀ T)).mapDomain Sum.inr by
        ext (j | j) <;> by_cases hji : j = i₀ <;> simp [m, hji, h11,
          Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
          Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
          Finsupp.mapDomain_of_notMem_range, Finsupp.filter_apply]]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hT h).elim), ite_eq_right_iff.mpr (fun h ↦
      (hT fun i hi ↦ h i (Finset.mem_insert_of_mem hi)).elim), asanoContract_zero]

private lemma pairContracted_vars_union {R σ : Type*} [CommSemiring R] [DecidableEq σ]
    (a b : MvPolynomial σ R) :
    pairContracted a b (a.vars ∪ b.vars) = rename Sum.inl (schurProduct a b) := by
  rw [pairContracted, show (rename Sum.inl (schurProduct a b) : MvPolynomial (σ ⊕ σ) R) =
      ∑ m₁ ∈ a.support, monomial (m₁.mapDomain Sum.inl) (a.coeff m₁ * b.coeff m₁) by
    rw [schurProduct, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [rename_monomial]]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  have hmatch (m₂ : σ →₀ ℕ) (hm₂ : m₂ ∈ b.support) :
      (∀ i ∈ a.vars ∪ b.vars, m₁ i = m₂ i) ↔ m₂ = m₁ :=
    ⟨fun h ↦ Finsupp.ext fun i ↦ (em (i ∈ a.vars ∪ b.vars)).elim (fun hi ↦ (h i hi).symm)
      fun hi ↦ (mem_support_notMem_vars_zero hm₂ fun h' ↦ hi (Finset.mem_union_right _ h')).trans
        (mem_support_notMem_vars_zero hm₁ fun h' ↦ hi (Finset.mem_union_left _ h')).symm,
      fun h _ _ ↦ h ▸ rfl⟩
  have hfilt (m₂ : σ →₀ ℕ) (hm₂ : m₂ ∈ b.support) : m₂.filter (· ∉ a.vars ∪ b.vars) = 0 := by
    ext i; rw [Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply, ite_eq_right_iff]
    exact fun hi ↦ mem_support_notMem_vars_zero hm₂ fun h' ↦ hi (Finset.mem_union_right _ h')
  by_cases hm₁b : m₁ ∈ b.support
  · rw [Finset.sum_eq_single m₁] <;> [rw [ite_eq_left_iff.mpr (fun h ↦ (h (fun _ _ ↦ rfl)).elim),
      hfilt m₁ hm₁b, Finsupp.mapDomain_zero, add_zero];
      exact fun m₂ hm₂ hne ↦ ite_eq_right_iff.mpr fun h ↦ (hne ((hmatch m₂ hm₂).mp h)).elim;
      exact fun h ↦ (h hm₁b).elim]
  · rw [notMem_support_iff.mp hm₁b, mul_zero, map_zero]
    exact Finset.sum_eq_zero fun m₂ hm₂ ↦ ite_eq_right_iff.mpr fun h ↦
      (hm₁b ((hmatch m₂ hm₂).mp h ▸ hm₂)).elim

/-- **Hinkkanen's theorem**: Schur product preserves multi-affine zero-freeness on polydiscs. -/
theorem schurProduct_zeroFree_openUnitPolydisc {σ : Type*} {a b : MvPolynomial σ ℂ}
    (ha : IsMultiAffine a) (hb : IsMultiAffine b)
    (ha0 : ∀ z ∈ openUnitPolydisc σ, eval z a ≠ 0)
    (hb0 : ∀ z ∈ openUnitPolydisc σ, eval z b ≠ 0) :
    ∀ z ∈ openUnitPolydisc σ, eval z (schurProduct a b) ≠ 0 := by
  classical
  have hstep : ∀ T : Finset σ, IsMultiAffine (pairContracted a b T) ∧
      ∀ z ∈ openUnitPolydisc (σ ⊕ σ), eval z (pairContracted a b T) ≠ 0 := fun T ↦ by
    induction T using Finset.induction_on with
    | empty =>
      rw [pairContracted_empty]
      refine ⟨(ha.rename_of_injective Sum.inl_injective).mul_of_disjoint
        (hb.rename_of_injective Sum.inr_injective) ?_, fun z hz ↦ ?_⟩
      · rw [Finset.disjoint_left]; rintro s hsa hsb
        obtain ⟨i, _, rfl⟩ := mem_vars_rename _ _ hsa
        obtain ⟨j, _, hEq⟩ := mem_vars_rename _ _ hsb; cases hEq
      · rw [map_mul, eval_rename, eval_rename]
        exact mul_ne_zero (ha0 _ (openUnitPolydisc_comp hz Sum.inl))
          (hb0 _ (openUnitPolydisc_comp hz Sum.inr))
    | insert i₀ T hi₀ ih =>
      rw [← pairContracted_insert ha hb T hi₀]
      exact asanoContract_self_zeroFree_openUnitPolydisc (by simp) ih.1 ih.2
  intro z hz
  have hz' := (hstep (a.vars ∪ b.vars)).2 (Sum.elim z 0)
    (openUnitPolydisc_sumElim hz (zero_mem_openUnitPolydisc σ))
  rwa [pairContracted_vars_union, eval_rename, Sum.elim_comp_inl] at hz'

end SchurProduct

section LeeYang

/-- Ferromagnetic Ising edge weight for spin subset `S : Finset ι` and couplings `J`. -/
noncomputable def ferromagneticIsingWeight {ι : Type*} [Fintype ι] [LinearOrder ι]
    (J : ι → ι → ℝ) (S : Finset ι) : ℝ :=
  Real.exp (∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2),
    J p.1 p.2 * ((if p.1 ∈ S then (1 : ℝ) else 0) - 1 / 2) *
      ((if p.2 ∈ S then (1 : ℝ) else 0) - 1 / 2))

/-- Every ferromagnetic Ising weight is strictly positive. -/
theorem ferromagneticIsingWeight_pos {ι : Type*} [Fintype ι] [LinearOrder ι]
    (J : ι → ι → ℝ) (S : Finset ι) : 0 < ferromagneticIsingWeight J S := by
  rw [ferromagneticIsingWeight]; exact Real.exp_pos _

/-- Spin-flip symmetry of `PaperLib.MultiAffine.ferromagneticIsingWeight`. -/
theorem ferromagneticIsingWeight_compl {ι : Type*} [Fintype ι] [LinearOrder ι]
    (J : ι → ι → ℝ) (S : Finset ι) :
    ferromagneticIsingWeight J (Finset.univ \ S) = ferromagneticIsingWeight J S := by
  rw [ferromagneticIsingWeight, ferromagneticIsingWeight]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;> simp [h1, h2] <;> ring

/-- The classical Lee–Yang ferromagnetic Ising partition polynomial in `MvPolynomial ι ℂ`. -/
noncomputable def leeYangFerromagneticPoly {ι : Type*} [Fintype ι] [LinearOrder ι]
    (J : ι → ι → ℝ) : MvPolynomial ι ℂ := subsetPoly fun S ↦ (ferromagneticIsingWeight J S : ℂ)

/-- `PaperLib.MultiAffine.leeYangFerromagneticPoly J` is multi-affine. -/
theorem isMultiAffine_leeYangFerromagneticPoly {ι : Type*} [Fintype ι] [LinearOrder ι]
    (J : ι → ι → ℝ) : IsMultiAffine (leeYangFerromagneticPoly J) := by
  rw [leeYangFerromagneticPoly]; exact isMultiAffine_subsetPoly _

/-- Two-spin edge zero-freeness: $\mathrm{e}^{K/4}(1 + xy) + \mathrm{e}^{-K/4}(x + y) \ne 0$. -/
theorem twoSpin_edge_eval_ne_zero {K : ℝ} (hK : 0 ≤ K) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    (Real.exp (K / 4) : ℂ) * (1 + x * y) + (Real.exp (-K / 4) : ℂ) * (x + y) ≠ 0 := by
  set a : ℝ := Real.exp (K / 4); set b : ℝ := Real.exp (-K / 4)
  have ha_pos : 0 < a := Real.exp_pos _; have hb_pos : 0 < b := Real.exp_pos _
  have hba : b ≤ a := Real.exp_le_exp.mpr (by linarith)
  have habx_ne : (a : ℂ) + (b : ℂ) * x ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb_pos.le,
      Real.norm_of_nonneg ha_pos.le] at hn
    linarith [(mul_le_mul_of_nonneg_right hba (norm_nonneg x)).trans_lt
      (mul_lt_mul_of_pos_left hx ha_pos)]
  have hnorm_le : ‖(b : ℂ) + (a : ℂ) * x‖ ≤ ‖(a : ℂ) + (b : ℂ) * x‖ := by
    have hdiff : Complex.normSq ((a : ℂ) + (b : ℂ) * x) -
        Complex.normSq ((b : ℂ) + (a : ℂ) * x) = (a ^ 2 - b ^ 2) * (1 - Complex.normSq x) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hnx : 0 ≤ 1 - Complex.normSq x := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg x]
    simpa [Complex.norm_def] using Real.sqrt_le_sqrt
      (by linarith [mul_nonneg (sub_nonneg.mpr (sq_le_sq' (by linarith) hba)) hnx] :
        Complex.normSq ((b : ℂ) + (a : ℂ) * x) ≤ Complex.normSq ((a : ℂ) + (b : ℂ) * x))
  intro hev; have hlt : ‖y * ((b : ℂ) + (a : ℂ) * x)‖ < ‖-((a : ℂ) + (b : ℂ) * x)‖ := by
    rw [norm_mul, norm_neg]; exact (mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg y)).trans_lt
      (by simpa using mul_lt_mul_of_pos_right hy (norm_pos_iff.mpr habx_ne))
  rw [show y * ((b : ℂ) + (a : ℂ) * x) = -((a : ℂ) + (b : ℂ) * x) by
    linear_combination hev] at hlt; exact lt_irrefl _ hlt

/-- The product $\prod_i (1 + X_i)$ equals `subsetPoly (fun _ ↦ 1)`. -/
theorem prod_one_add_X_eq_subsetPoly {R ι : Type*} [CommSemiring R] [Fintype ι] :
    (∏ i : ι, (1 + X i : MvPolynomial ι R)) = subsetPoly (fun _ ↦ 1) := by
  rw [Finset.prod_one_add, subsetPoly]; simp

private noncomputable def edgeFactorPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (K : ℝ) : MvPolynomial ι ℂ :=
  subsetPoly fun S ↦ (Real.exp (K * ((if i ∈ S then (1 : ℝ) else 0) - 1 / 2) *
    ((if j ∈ S then (1 : ℝ) else 0) - 1 / 2)) : ℂ)

private lemma sum_powerset_insert {α : Type*} [DecidableEq α] {x : α} {s : Finset α}
    (hx : x ∉ s) (f : Finset α → ℂ) :
    ∑ S ∈ (insert x s).powerset, f S = ∑ S ∈ s.powerset, (f S + f (insert x S)) := by
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, Finset.sum_add_distrib]
  · intro u hu v hv huv; ext y; by_cases hy : y = x
    · subst hy; exact iff_of_false (fun h ↦ hx (Finset.mem_powerset.mp hu h))
        (fun h ↦ hx (Finset.mem_powerset.mp hv h))
    · simpa [hy] using congrArg (y ∈ ·) huv
  · rw [Finset.disjoint_left]; intro u hu him; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp him
    exact hx (Finset.mem_powerset.mp hu (Finset.mem_insert_self x v))

private lemma edgeFactorPoly_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) (K : ℝ) (u : ι → ℂ) :
    eval u (edgeFactorPoly i j K) = ((Real.exp (K / 4) : ℂ) * (1 + u i * u j) +
        (Real.exp (-K / 4) : ℂ) * (u i + u j)) *
      ∏ k ∈ (Finset.univ.erase i).erase j, (1 + u k) := by
  let s₀ : Finset ι := (Finset.univ.erase i).erase j
  have h₀ : i ∉ insert j s₀ ∧ j ∉ s₀ := by simp [s₀, hij]
  have huniv : Finset.univ = insert i (insert j s₀) := by
    ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [s₀, hki, hkj]
  rw [edgeFactorPoly, eval_subsetPoly]
  conv_lhs =>
    rw [← Finset.powerset_univ, huniv, sum_powerset_insert h₀.1, sum_powerset_insert h₀.2]
  let e : Finset ι → ℂ := fun S ↦ (Real.exp (K * ((if i ∈ S then (1 : ℝ) else 0) - 1 / 2) *
    ((if j ∈ S then (1 : ℝ) else 0) - 1 / 2)) : ℂ)
  have hterm : ∀ T ∈ s₀.powerset,
      (e T * ∏ k ∈ T, u k + e (insert i T) * ∏ k ∈ insert i T, u k +
        (e (insert j T) * ∏ k ∈ insert j T, u k +
          e (insert i (insert j T)) * ∏ k ∈ insert i (insert j T), u k)) =
      ((Real.exp (K / 4) : ℂ) * (1 + u i * u j) +
        (Real.exp (-K / 4) : ℂ) * (u i + u j)) * ∏ k ∈ T, u k := fun T hT ↦ by
    have hiT : i ∉ T := fun h ↦ h₀.1 (Finset.mem_insert_of_mem (Finset.mem_powerset.mp hT h))
    have hjT : j ∉ T := fun h ↦ h₀.2 (Finset.mem_powerset.mp hT h)
    simp only [e, hiT, hjT, hij, hij.symm, Finset.mem_insert, false_or, or_false, ↓reduceIte,
      Finset.prod_insert hiT, Finset.prod_insert hjT,
      Finset.prod_insert (show i ∉ insert j T by simp [hij, hiT])]
    rw [show K * ((0 : ℝ) - 1 / 2) * ((0 : ℝ) - 1 / 2) = K / 4 by ring,
      show K * ((1 : ℝ) - 1 / 2) * ((0 : ℝ) - 1 / 2) = -K / 4 by ring,
      show K * ((0 : ℝ) - 1 / 2) * ((1 : ℝ) - 1 / 2) = -K / 4 by ring,
      show K * ((1 : ℝ) - 1 / 2) * ((1 : ℝ) - 1 / 2) = K / 4 by ring]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.prod_one_add]

private lemma edgeFactorPoly_zeroFree {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) {K : ℝ} (hK : 0 ≤ K) :
    ∀ u ∈ openUnitPolydisc ι, eval u (edgeFactorPoly i j K) ≠ 0 := fun u hu ↦ by
  rw [edgeFactorPoly_eval hij K u]
  refine mul_ne_zero (twoSpin_edge_eval_ne_zero hK (hu i) (hu j))
    (Finset.prod_ne_zero_iff.mpr fun k _ hk ↦ ?_)
  linarith [hu k, show ‖u k‖ = 1 by simp [eq_neg_of_add_eq_zero_right hk]]

/-- **Lee–Yang polydisc theorem**: if `0 ≤ J i j` for `i < j`, `leeYangFerromagneticPoly J` is
zero-free on `openUnitPolydisc ι`. -/
theorem leeYangFerromagneticPoly_zeroFree_openUnitPolydisc {ι : Type*} [Fintype ι]
    [LinearOrder ι] {J : ι → ι → ℝ} (hJ : ∀ i j, i < j → 0 ≤ J i j) :
    ∀ u ∈ openUnitPolydisc ι, eval u (leeYangFerromagneticPoly J) ≠ 0 := by
  let partialPoly : Finset (ι × ι) → MvPolynomial ι ℂ := fun T ↦ subsetPoly fun S ↦
    (Real.exp (∑ p ∈ T, J p.1 p.2 * ((if p.1 ∈ S then (1 : ℝ) else 0) - 1 / 2) *
      ((if p.2 ∈ S then (1 : ℝ) else 0) - 1 / 2)) : ℂ)
  have hstep : ∀ T : Finset (ι × ι), (∀ p ∈ T, p.1 < p.2) →
      ∀ u ∈ openUnitPolydisc ι, eval u (partialPoly T) ≠ 0 := fun T hT ↦ by
    induction T using Finset.induction_on with
    | empty =>
      intro u hu; rw [show partialPoly ∅ = ∏ i : ι, (1 + X i : MvPolynomial ι ℂ) by
        simp [partialPoly, prod_one_add_X_eq_subsetPoly], map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i _ hi ↦ ?_
      simp only [map_add, map_one, eval_X] at hi
      linarith [hu i, show ‖u i‖ = 1 by simp [eq_neg_of_add_eq_zero_right hi]]
    | insert e T he ih =>
      have he_lt : e.1 < e.2 := hT e (Finset.mem_insert_self e T)
      rw [show partialPoly (insert e T) =
          schurProduct (edgeFactorPoly e.1 e.2 (J e.1 e.2)) (partialPoly T) by
        dsimp only [partialPoly]; rw [edgeFactorPoly, schurProduct_subsetPoly, subsetPoly_eq_iff]
        ext S; rw [Finset.sum_insert he, Real.exp_add, Complex.ofReal_mul]]
      exact schurProduct_zeroFree_openUnitPolydisc (isMultiAffine_subsetPoly _)
        (isMultiAffine_subsetPoly _) (edgeFactorPoly_zeroFree he_lt.ne (hJ e.1 e.2 he_lt))
        (ih fun p hp ↦ hT p (Finset.mem_insert_of_mem hp))
  simpa [leeYangFerromagneticPoly, ferromagneticIsingWeight, partialPoly] using
    hstep (Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2)) fun p hp ↦ (Finset.mem_filter.mp hp).2

/-- Palindromic reflection identity for `PaperLib.MultiAffine.leeYangFerromagneticPoly J`. -/
theorem leeYangFerromagneticPoly_diag_eval_compl {ι : Type*} [Fintype ι] [LinearOrder ι]
    (J : ι → ι → ℝ) {z : ℂ} (hz : z ≠ 0) :
    eval (fun _ ↦ z) (leeYangFerromagneticPoly J) =
      z ^ Fintype.card ι * eval (fun _ ↦ z⁻¹) (leeYangFerromagneticPoly J) := by
  rw [leeYangFerromagneticPoly, eval_subsetPoly, eval_subsetPoly, Finset.mul_sum]
  refine Finset.sum_bijective (fun S : Finset ι ↦ Finset.univ \ S) ?_ (fun S ↦ by simp) ?_
  · refine ⟨fun S₁ S₂ h ↦ ?_, fun S ↦ ⟨Finset.univ \ S, by ext i; simp⟩⟩
    ext i; exact not_iff_not.mp (by simpa using iff_of_eq (congrArg (i ∈ ·) h))
  · intro S _; rw [Finset.prod_const, Finset.prod_const, ferromagneticIsingWeight_compl,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, mul_left_comm,
      show z ^ Fintype.card ι = z ^ (Fintype.card ι - S.card) * z ^ S.card by
        rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_univ S)], inv_pow, mul_assoc]
    congr 1; field_simp [pow_ne_zero (Fintype.card ι - S.card) hz]

/-- **Classical Lee–Yang circle theorem**: every diagonal zero has unit modulus `‖z‖ = 1`. -/
theorem leeYangFerromagneticPoly_diag_zero_norm_eq_one {ι : Type*} [Fintype ι] [LinearOrder ι]
    {J : ι → ι → ℝ} (hJ : ∀ i j, i < j → 0 ≤ J i j) {z : ℂ}
    (hz : eval (fun _ ↦ z) (leeYangFerromagneticPoly J) = 0) : ‖z‖ = 1 := by
  have hge : 1 ≤ ‖z‖ := by by_contra! hlt; exact
    leeYangFerromagneticPoly_zeroFree_openUnitPolydisc hJ (fun _ ↦ z) (fun _ ↦ hlt) hz
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hge
  have hinv_le : 1 ≤ ‖z⁻¹‖ := by
    by_contra! hlt
    rw [leeYangFerromagneticPoly_diag_eval_compl J hz0] at hz
    exact (mul_eq_zero.mp hz).elim (pow_ne_zero _ hz0)
      (leeYangFerromagneticPoly_zeroFree_openUnitPolydisc hJ (fun _ ↦ z⁻¹) (fun _ ↦ hlt))
  rw [norm_inv] at hinv_le; have hmul := mul_le_mul_of_nonneg_right hinv_le (norm_nonneg z)
  rw [one_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)] at hmul; linarith

end LeeYang

section Witnesses

private lemma sum_finset_fin2 (g : Finset (Fin 2) → ℂ) :
    ∑ S : Finset (Fin 2), g S = g ∅ + g {0} + g {1} + g {0, 1} := by
  have hsub : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [hsub, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private theorem exists_nonconstant_schurProduct_zeroFree_openUnitPolydisc :
    ∃ a b : MvPolynomial (Fin 2) ℂ, IsMultiAffine a ∧ IsMultiAffine b ∧
      (∀ z ∈ openUnitPolydisc (Fin 2), eval z a ≠ 0) ∧
      (∀ z ∈ openUnitPolydisc (Fin 2), eval z b ≠ 0) ∧
      (∀ z ∈ openUnitPolydisc (Fin 2), eval z (schurProduct a b) ≠ 0) ∧
      (schurProduct a b).coeff (Finsupp.single 0 1) ≠ 0 := by
  let c₁ : Finset (Fin 2) → ℂ := fun S ↦ (1 / 2 : ℂ) ^ S.card
  let c₂ : Finset (Fin 2) → ℂ :=
    fun S ↦ if S = ∅ then 1 else if S = {0} ∨ S = {1} then 1 / 3 else 0
  have ha0 : ∀ z ∈ openUnitPolydisc (Fin 2), eval z (subsetPoly c₁) ≠ 0 := fun z hz ↦ by
    rw [show eval z (subsetPoly c₁) = (1 + (1 / 2 : ℂ) * z 0) * (1 + (1 / 2 : ℂ) * z 1) by
      rw [eval_subsetPoly, sum_finset_fin2]
      simp [c₁, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]; ring]
    have hfac (k : Fin 2) : 1 + (1 / 2 : ℂ) * z k ≠ 0 := fun h ↦ by
      have hn := congrArg norm (eq_neg_of_add_eq_zero_right h)
      rw [norm_mul, norm_neg, norm_one, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hn
      linarith [hz k]
    exact mul_ne_zero (hfac 0) (hfac 1)
  have hb0 : ∀ z ∈ openUnitPolydisc (Fin 2), eval z (subsetPoly c₂) ≠ 0 := fun z hz ↦ by
    have hc01 : ({0, 1} : Finset (Fin 2)) ≠ ∅ ∧ ({0, 1} : Finset (Fin 2)) ≠ {0} ∧
        ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
    rw [eval_subsetPoly, sum_finset_fin2]; simp only [c₂, ↓reduceIte, Finset.prod_empty, mul_one,
      Finset.singleton_ne_empty, or_true, true_or, Finset.prod_singleton, hc01.1, hc01.2.1,
      hc01.2.2, or_self, zero_mul, add_zero]
    intro h0; have htri := norm_add_le ((1 / 3 : ℂ) * z 0) ((1 / 3 : ℂ) * z 1)
    rw [show (1 / 3 : ℂ) * z 0 + (1 / 3 : ℂ) * z 1 = -1 by linear_combination h0, norm_neg,
      norm_one, norm_mul, norm_mul, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num] at htri
    linarith [hz 0, hz 1]
  refine ⟨subsetPoly c₁, subsetPoly c₂, isMultiAffine_subsetPoly c₁, isMultiAffine_subsetPoly c₂,
    ha0, hb0, schurProduct_zeroFree_openUnitPolydisc (isMultiAffine_subsetPoly c₁)
      (isMultiAffine_subsetPoly c₂) ha0 hb0, ?_⟩
  rw [coeff_schurProduct, show Finsupp.single (0 : Fin 2) 1 =
    ∑ i ∈ ({0} : Finset (Fin 2)), Finsupp.single i 1 by simp, coeff_subsetPoly, coeff_subsetPoly]
  norm_num [c₁, c₂]

private theorem exists_not_schurProduct_zeroFree_of_not_isMultiAffine :
    ∃ p : MvPolynomial (Fin 1) ℂ, ¬ IsMultiAffine p ∧
      (∀ z ∈ openUnitPolydisc (Fin 1), eval z p ≠ 0) ∧
      ∃ z ∈ openUnitPolydisc (Fin 1), eval z (schurProduct p p) = 0 := by
  let p : MvPolynomial (Fin 1) ℂ := (1 + X 0) ^ 2
  have hX0sq : (X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℂ) =
      monomial (Finsupp.single 0 2) 1 := by
    rw [sq, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add]
  have hp_eq : p = monomial 0 1 + monomial (Finsupp.single 0 1) 2 +
      monomial (Finsupp.single 0 2) 1 := by
    rw [← show C (2 : ℂ) * X (0 : Fin 1) = monomial (Finsupp.single 0 1) 2 by
      rw [X, C_mul_monomial, mul_one], ← hX0sq, ← one_def]; simp only [p, map_ofNat]; ring
  have hp_coeff (m : Fin 1 →₀ ℕ) : p.coeff m = (if m = 0 then 1 else 0) +
      (if m = Finsupp.single 0 1 then 2 else 0) + (if m = Finsupp.single 0 2 then 1 else 0) := by
    rw [hp_eq]; simp [coeff_one, coeff_monomial, eq_comm]
  have hne : Finsupp.single (0 : Fin 1) 1 ≠ Finsupp.single 0 2 ∧
      (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 ∧ (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 :=
    ⟨(Finsupp.single_injective 0).ne (by decide), (Finsupp.single_ne_zero.mpr (by decide)).symm,
      (Finsupp.single_ne_zero.mpr (by decide)).symm⟩
  refine ⟨p, fun hp ↦ absurd (hp (Finsupp.single 0 2)
    (mem_support_iff.mpr <| by rw [hp_coeff]; simp) 0) (by simp), fun z hz ↦ by
    simp only [p, map_pow, map_add, map_one, eval_X, ne_eq, pow_eq_zero_iff', not_and]
    intro h0 _; have hnorm : ‖z 0‖ = 1 := by simp [eq_neg_of_add_eq_zero_right h0]
    linarith [hz 0], ?_⟩
  let t : ℝ := -2 + Real.sqrt 3
  refine ⟨fun _ ↦ (t : ℂ), fun _ ↦ by
    have h1 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_lt] using
      ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩, ?_⟩
  have hsp : schurProduct p p = 1 + C (4 : ℂ) * X 0 + X 0 ^ 2 := by
    rw [one_def, show C (4 : ℂ) * X (0 : Fin 1) = monomial (Finsupp.single 0 1) 4 by
      rw [X, C_mul_monomial, mul_one], hX0sq]; ext m; simp only [coeff_schurProduct, hp_coeff]
    by_cases hm0 : m = 0 <;> by_cases hm1 : m = Finsupp.single 0 1 <;>
      by_cases hm2 : m = Finsupp.single 0 2 <;> simp [hm0, hm1, hm2, hne.1, hne.2.1, hne.2.2,
        hne.1.symm, hne.2.1.symm, hne.2.2.symm, coeff_one, coeff_monomial, eq_comm] <;> norm_num
  rw [hsp]; simp only [map_add, map_one, map_mul, map_pow, eval_C, eval_X]
  simpa using congrArg ((↑) : ℝ → ℂ) (show (1 : ℝ) + 4 * t + t ^ 2 = 0 by
    dsimp only [t]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])

private theorem exists_antiferromagnetic_leeYang_zero_in_openUnitPolydisc :
    let J : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ -4
    ∃ u ∈ openUnitPolydisc (Fin 2), eval u (leeYangFerromagneticPoly J) = 0 := by
  intro J; let r := Real.exp 2; have hr1 : 1 < r := Real.one_lt_exp_iff.mpr (by norm_num)
  let s := Real.sqrt (r ^ 2 - 1); have hs_sq : s ^ 2 = r ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  let t := r - s; have ht : 0 < t ∧ t < 1 := by
    have : t * (r + s) = 1 := by dsimp only [t]; linarith [hs_sq]
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨fun _ ↦ (-t : ℂ), fun _ ↦ by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2, ?_⟩
  rw [leeYangFerromagneticPoly, eval_subsetPoly, sum_finset_fin2]
  have hedges : (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2)) = {(0, 1)} := by decide
  have hweight (S : Finset (Fin 2)) : ferromagneticIsingWeight J S =
      if (0 : Fin 2) ∈ S ↔ (1 : Fin 2) ∈ S then Real.exp (-1) else Real.exp 1 := by
    rw [ferromagneticIsingWeight, hedges, Finset.sum_singleton]
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
      simp [J, h0, h1] <;> ring_nf
  rw [show ferromagneticIsingWeight J ∅ = Real.exp (-1) by simp [hweight],
    show ferromagneticIsingWeight J {0} = Real.exp 1 by simp [hweight],
    show ferromagneticIsingWeight J {1} = Real.exp 1 by simp [hweight],
    show ferromagneticIsingWeight J {0, 1} = Real.exp (-1) by simp [hweight],
    Finset.prod_empty, Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
  have hreal : Real.exp (-1) * (1 + t ^ 2) - 2 * Real.exp 1 * t = 0 := by
    rw [show Real.exp 1 = Real.exp (-1) * r by dsimp only [r]; rw [← Real.exp_add]; norm_num]
    linear_combination Real.exp (-1) *
      (by dsimp only [t]; nlinarith [hs_sq] : 1 + t ^ 2 - 2 * r * t = 0)
  have hcast : (Real.exp (-1) : ℂ) * 1 + (Real.exp 1 : ℂ) * (-t : ℂ) +
      (Real.exp 1 : ℂ) * (-t : ℂ) + (Real.exp (-1) : ℂ) * ((-t : ℂ) * (-t : ℂ)) =
      ((Real.exp (-1) * (1 + t ^ 2) - 2 * Real.exp 1 * t : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, hreal, Complex.ofReal_zero]

end Witnesses

end PaperLib.MultiAffine
