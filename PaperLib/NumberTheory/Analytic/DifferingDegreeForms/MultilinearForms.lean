module

public import PaperLib.NumberTheory.DifferingDegreeForms.Defs

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Iterated Forward Differences and Multilinear Forms of Homogeneous Polynomials

This module develops the multilinearization of homogeneous polynomials via iterated forward
differences needed for the Browning--Heath-Brown minor-arc subdivision lemma (T. D. Browning and
D. R. Heath-Brown, *Forms in many variables and differing degrees*, J. Eur. Math. Soc. 19 (2017),
no. 2, 357--394, Lemma 6.1) following Birch's method (B. J. Birch, *Forms in many variables*,
Proc. Roy. Soc. Ser. A 265 (1961/62), 245--263):

- Single and iterated forward difference operators `fwdDiff` and `fwdDiffList`, together with
  linearity, permutation invariance, and homomorphism intertwining.
- Product-of-linear-forms forward difference identities: vanishing above degree, exact top-degree
  expansion, diagonal factorial evaluation, and uniform box bounds.
- The symmetric `d`-linear form `polyMultilinearForm` associated to a homogeneous polynomial
  `G ∈ R[X_0, …, X_{n-1}]`, total symmetry, coordinate additivity and scalar homogeneity, the exact
  `(d - 1)`-fold difference representation for a degree-`d` form, the diagonal gradient identity
  `Φ_G(v, …, v, e_j) = (d - 1)! * ∂_j G(v)`, and uniform box bounds on iterated differences and
  multilinear forms.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `PaperLib.NumberTheory.DifferingDegreeForms.fwdDiff`,
  `PaperLib.NumberTheory.DifferingDegreeForms.fwdDiffList`: single and iterated forward difference
  operators.
- `PaperLib.NumberTheory.DifferingDegreeForms.polyMultilinearForm`: symmetric multilinear form
  associated to a homogeneous polynomial via iterated forward differences.
- `PaperLib.NumberTheory.DifferingDegreeForms.fwdDiffList_eval_homog_deg_sub_one`: exact affine
  representation of the `(d - 1)`-th forward difference of a degree-`d` form.
- `PaperLib.NumberTheory.DifferingDegreeForms.polyMultilinearForm_diag_single`: diagonal gradient
  identity `Φ_G(v, …, v, e_j) = (d - 1)! * ∂_j G(v)`.
- `PaperLib.NumberTheory.DifferingDegreeForms.exists_fwdDiffList_eval_bound`,
  `PaperLib.NumberTheory.DifferingDegreeForms.exists_polyMultilinearForm_bound`: uniform box bounds
  on iterated forward differences and multilinear forms.

## References

- B. J. Birch, *Forms in many variables*, Proc. Roy. Soc. Ser. A **265** (1961/62), 245--263,
  Section 2--3. DOI: `10.1098/rspa.1962.0007`.
- T. D. Browning and D. R. Heath-Brown, *Forms in many variables and differing degrees*,
  J. Eur. Math. Soc. **19** (2017), no. 2, 357--394, Lemma 6.1. DOI: `10.4171/jems/668`.
-/

public section

open Finset MvPolynomial

namespace PaperLib.NumberTheory.Analytic.DifferingDegreeForms

/-! ### 1. Iterated forward differences -/

/-- Forward difference operator `(Δ_h f)(x) = f(x + h) - f(x)`. -/
def fwdDiff {α M : Type*} [Add α] [Sub M] (h : α) (f : α → M) (x : α) : M :=
  f (x + h) - f x

/-- Iterated forward difference along a list of shift vectors `vs`. -/
def fwdDiffList {α M : Type*} [Add α] [Sub M] : List α → (α → M) → α → M
  | [], f, x => f x
  | h :: hs, f, x => fwdDiffList hs (fwdDiff h f) x

theorem fwdDiff_def {α M : Type*} [Add α] [Sub M] (h : α) (f : α → M) (x : α) :
    fwdDiff h f x = f (x + h) - f x := by rfl

@[simp]
theorem fwdDiffList_nil {α M : Type*} [Add α] [Sub M] (f : α → M) (x : α) :
    fwdDiffList [] f x = f x := by rfl

@[simp]
theorem fwdDiffList_cons {α M : Type*} [Add α] [Sub M] (h : α) (hs : List α) (f : α → M) (x : α) :
    fwdDiffList (h :: hs) f x = fwdDiffList hs (fwdDiff h f) x := by rfl

theorem fwdDiffList_append {α M : Type*} [Add α] [Sub M] (u v : List α) (f : α → M) (x : α) :
    fwdDiffList (u ++ v) f x = fwdDiffList v (fwdDiffList u f) x := by
  induction u generalizing f with
  | nil => rfl
  | cons h hs ih => exact ih (fwdDiff h f)

theorem fwdDiff_add {α M : Type*} [Add α] [AddCommGroup M] (h : α) (f g : α → M) (x : α) :
    fwdDiff h (fun y ↦ f y + g y) x = fwdDiff h f x + fwdDiff h g x := by
  simp only [fwdDiff_def]; abel

theorem fwdDiff_sub {α M : Type*} [Add α] [AddCommGroup M] (h : α) (f g : α → M) (x : α) :
    fwdDiff h (fun y ↦ f y - g y) x = fwdDiff h f x - fwdDiff h g x := by
  simp only [fwdDiff_def]; abel

theorem fwdDiff_const {α M : Type*} [Add α] [AddCommGroup M] (h : α) (c : M) (x : α) :
    fwdDiff h (fun _ ↦ c) x = 0 := by
  simp [fwdDiff_def]

theorem fwdDiff_mul_left {α R : Type*} [Add α] [Ring R] (h : α) (c : R) (f : α → R) (x : α) :
    fwdDiff h (fun y ↦ c * f y) x = c * fwdDiff h f x := by
  simp only [fwdDiff_def, mul_sub]

theorem fwdDiff_comm {α M : Type*} [AddCommSemigroup α] [AddCommGroup M]
    (h₁ h₂ : α) (f : α → M) (x : α) :
    fwdDiff h₁ (fwdDiff h₂ f) x = fwdDiff h₂ (fwdDiff h₁ f) x := by
  simp only [fwdDiff_def]
  have h : x + h₁ + h₂ = x + h₂ + h₁ := by rw [add_assoc, add_comm h₁ h₂, ← add_assoc]
  rw [h]; abel

theorem fwdDiff_map {α M N : Type*} [Add α] [AddCommGroup M] [AddCommGroup N]
    (φ : M →+ N) (h : α) (f : α → M) (x : α) :
    fwdDiff h (fun y ↦ φ (f y)) x = φ (fwdDiff h f x) := by
  simp [fwdDiff_def]

theorem fwdDiffList_add {α M : Type*} [Add α] [AddCommGroup M]
    (vs : List α) (f g : α → M) (x : α) :
    fwdDiffList vs (fun y ↦ f y + g y) x = fwdDiffList vs f x + fwdDiffList vs g x := by
  induction vs generalizing f g with
  | nil => rfl
  | cons h hs ih =>
    have hf : fwdDiff h (fun y ↦ f y + g y) = fun y ↦ fwdDiff h f y + fwdDiff h g y := by
      funext y; exact fwdDiff_add h f g y
    rw [fwdDiffList_cons, hf, ih]
    rfl

theorem fwdDiffList_sub {α M : Type*} [Add α] [AddCommGroup M]
    (vs : List α) (f g : α → M) (x : α) :
    fwdDiffList vs (fun y ↦ f y - g y) x = fwdDiffList vs f x - fwdDiffList vs g x := by
  induction vs generalizing f g with
  | nil => rfl
  | cons h hs ih =>
    have hf : fwdDiff h (fun y ↦ f y - g y) = fun y ↦ fwdDiff h f y - fwdDiff h g y := by
      funext y; exact fwdDiff_sub h f g y
    rw [fwdDiffList_cons, hf, ih]
    rfl

theorem fwdDiffList_zero {α M : Type*} [Add α] [AddCommGroup M] (vs : List α) (x : α) :
    fwdDiffList vs (fun _ ↦ (0 : M)) x = 0 := by
  induction vs with
  | nil => rfl
  | cons h hs ih =>
    have hf : fwdDiff h (fun _ : α ↦ (0 : M)) = fun _ ↦ 0 := by
      funext y; exact fwdDiff_const h 0 y
    rw [fwdDiffList_cons, hf, ih]

theorem fwdDiffList_sum {α M ι : Type*} [Add α] [AddCommGroup M]
    (vs : List α) (s : Finset ι) (f : ι → α → M) (x : α) :
    fwdDiffList vs (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, fwdDiffList vs (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fwdDiffList_zero]
  | insert a s ha ih =>
    have hf : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      funext y; exact sum_insert ha
    rw [hf, fwdDiffList_add, ih, sum_insert ha]

theorem fwdDiffList_mul_left {α R : Type*} [Add α] [Ring R]
    (vs : List α) (c : R) (f : α → R) (x : α) :
    fwdDiffList vs (fun y ↦ c * f y) x = c * fwdDiffList vs f x := by
  induction vs generalizing f with
  | nil => rfl
  | cons h hs ih =>
    have hf : fwdDiff h (fun y ↦ c * f y) = fun y ↦ c * fwdDiff h f y := by
      funext y; exact fwdDiff_mul_left h c f y
    rw [fwdDiffList_cons, hf, ih]
    rfl

theorem fwdDiffList_map {α M N : Type*} [Add α] [AddCommGroup M] [AddCommGroup N]
    (φ : M →+ N) (vs : List α) (f : α → M) (x : α) :
    fwdDiffList vs (fun y ↦ φ (f y)) x = φ (fwdDiffList vs f x) := by
  induction vs generalizing f with
  | nil => rfl
  | cons h hs ih =>
    have hf : fwdDiff h (fun y ↦ φ (f y)) = fun y ↦ φ (fwdDiff h f y) := by
      funext y; exact fwdDiff_map φ h f y
    rw [fwdDiffList_cons, hf, ih]
    rfl

theorem fwdDiffList_map_ringHom {α R S : Type*} [Add α] [Ring R] [Ring S]
    (φ : R →+* S) (vs : List α) (f : α → R) (x : α) :
    fwdDiffList vs (fun y ↦ φ (f y)) x = φ (fwdDiffList vs f x) := by
  induction vs generalizing f with
  | nil => rfl
  | cons h hs ih =>
    have hf : fwdDiff h (fun y ↦ φ (f y)) = fun y ↦ φ (fwdDiff h f y) := by
      funext y; simp [fwdDiff_def]
    rw [fwdDiffList_cons, hf, ih]
    rfl

theorem fwdDiffList_comp_add {α β M : Type*} [Add α] [Add β] [Sub M]
    (ψ : α → β) (hψ : ∀ x y, ψ (x + y) = ψ x + ψ y)
    (vs : List α) (f : β → M) (x : α) :
    fwdDiffList vs (fun y ↦ f (ψ y)) x = fwdDiffList (vs.map ψ) f (ψ x) := by
  induction vs generalizing f with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.map_cons, fwdDiffList_cons]
    have hf : fwdDiff h (fun y ↦ f (ψ y)) = fun y ↦ fwdDiff (ψ h) f (ψ y) := by
      funext y; simp only [fwdDiff_def, hψ]
    rw [hf, ih (fwdDiff (ψ h) f)]

theorem fwdDiffList_perm {α M : Type*} [AddCommSemigroup α] [AddCommGroup M]
    {u v : List α} (hp : u.Perm v) (f : α → M) (x : α) :
    fwdDiffList u f x = fwdDiffList v f x := by
  induction hp generalizing f with
  | nil => rfl
  | cons h _ ih => exact ih (fwdDiff h f)
  | swap h₁ h₂ l =>
    simp only [fwdDiffList_cons]
    have hc : fwdDiff h₁ (fwdDiff h₂ f) = fwdDiff h₂ (fwdDiff h₁ f) := by
      funext y; exact fwdDiff_comm h₁ h₂ f y
    rw [hc]
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

/-! ### 2. Forward differences of products of linear forms -/

section ProductLinear

theorem fwdDiff_prod_linear {α R ι : Type*} [AddMonoid α] [CommRing R] [DecidableEq ι]
    (L : ι → α →+ R) (s : Finset ι) (h x : α) :
    fwdDiff h (fun y ↦ ∏ i ∈ s, L i y) x =
      ∑ T ∈ s.ssubsets, (∏ i ∈ s \ T, L i h) * (∏ i ∈ T, L i x) := by
  rw [fwdDiff_def]
  have hadd : (∏ i ∈ s, L i (x + h)) =
      ∑ T ∈ s.powerset, (∏ i ∈ T, L i x) * (∏ i ∈ s \ T, L i h) := by
    have h1 : (∏ i ∈ s, L i (x + h)) = ∏ i ∈ s, (L i x + L i h) :=
      prod_congr rfl fun i _ ↦ map_add (L i) x h
    rw [h1, Finset.prod_add]
  rw [hadd]
  have hs_mem : s ∈ s.powerset := mem_powerset.mpr Subset.rfl
  rw [← Finset.add_sum_erase _ _ hs_mem]
  have hs_term : (∏ i ∈ s, L i x) * (∏ i ∈ s \ s, L i h) = ∏ i ∈ s, L i x := by simp
  rw [hs_term, add_sub_cancel_left]
  have herase : s.powerset.erase s = s.ssubsets := by
    ext T
    simp only [mem_erase, mem_powerset, mem_ssubsets, Finset.ssubset_iff_subset_ne, and_comm]
  rw [herase]
  refine sum_congr rfl fun T _ ↦ mul_comm _ _

theorem fwdDiffList_prod_linear_eq_zero_of_lt {α R ι : Type*} [AddMonoid α] [CommRing R]
    (L : ι → α →+ R) (vs : List α) :
    ∀ (s : Finset ι), #s < vs.length → ∀ x : α,
      fwdDiffList vs (fun y ↦ ∏ i ∈ s, L i y) x = 0 := by
  classical
  induction vs with
  | nil => intro s hs; simp at hs
  | cons h hs ih =>
    intro s hlt x
    rw [fwdDiffList_cons]
    have hf : fwdDiff h (fun y ↦ ∏ i ∈ s, L i y) =
        fun y ↦ ∑ T ∈ s.ssubsets, (∏ i ∈ s \ T, L i h) * (∏ i ∈ T, L i y) := by
      funext y; exact fwdDiff_prod_linear L s h y
    rw [hf, fwdDiffList_sum]
    refine sum_eq_zero fun T hT ↦ ?_
    rw [fwdDiffList_mul_left]
    have hTlt : #T < #s := card_lt_card (mem_ssubsets.mp hT)
    have hTlen : #T < hs.length := by simp only [List.length_cons] at hlt; omega
    rw [ih T hTlen x, mul_zero]

theorem fwdDiffList_prod_linear_cons_eq_sum {α R ι : Type*} [AddMonoid α] [CommRing R]
    [DecidableEq ι] (L : ι → α →+ R) (h : α) (hs : List α) (s : Finset ι)
    (hcard : #s = hs.length + 1) (x : α) :
    fwdDiffList (h :: hs) (fun y ↦ ∏ i ∈ s, L i y) x =
      ∑ a ∈ s, L a h * fwdDiffList hs (fun y ↦ ∏ i ∈ s.erase a, L i y) x := by
  rw [fwdDiffList_cons]
  have hf : fwdDiff h (fun y ↦ ∏ i ∈ s, L i y) =
      fun y ↦ ∑ T ∈ s.ssubsets, (∏ i ∈ s \ T, L i h) * (∏ i ∈ T, L i y) := by
    funext y; exact fwdDiff_prod_linear L s h y
  rw [hf, fwdDiffList_sum]
  have hsplit : (∑ T ∈ s.ssubsets,
      fwdDiffList hs (fun y ↦ (∏ i ∈ s \ T, L i h) * (∏ i ∈ T, L i y)) x) =
      ∑ T ∈ s.ssubsets.filter (fun T ↦ #T = hs.length),
        fwdDiffList hs (fun y ↦ (∏ i ∈ s \ T, L i h) * (∏ i ∈ T, L i y)) x := by
    symm
    refine sum_subset (filter_subset _ _) fun T hT hnot ↦ ?_
    have hTlt : #T < #s := card_lt_card (mem_ssubsets.mp hT)
    have hne : #T ≠ hs.length := fun heq ↦ hnot (mem_filter.mpr ⟨hT, heq⟩)
    have hTlen : #T < hs.length := by omega
    rw [fwdDiffList_mul_left, fwdDiffList_prod_linear_eq_zero_of_lt L hs T hTlen x, mul_zero]
  rw [hsplit]
  symm
  refine sum_bij (fun a _ ↦ s.erase a) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
    (fun T hT ↦ ?_) (fun a ha ↦ ?_)
  · refine mem_filter.mpr ⟨mem_ssubsets.mpr (erase_ssubset ha), ?_⟩
    rw [card_erase_of_mem ha]; omega
  · by_contra hne
    have hmem : a₁ ∈ s.erase a₂ := mem_erase.mpr ⟨hne, ha₁⟩
    rw [← heq] at hmem
    exact (mem_erase.mp hmem).1 rfl
  · rcases mem_filter.mp hT with ⟨hTss, hTcard⟩
    have hsub : T ⊆ s := (mem_ssubsets.mp hTss).subset
    have hdiff_card : #(s \ T) = 1 := by
      rw [Finset.card_sdiff_of_subset hsub]; omega
    obtain ⟨a, ha_eq⟩ := card_eq_one.mp hdiff_card
    have ha_s : a ∈ s := (mem_sdiff.mp (ha_eq ▸ mem_singleton_self a)).1
    refine ⟨a, ha_s, ?_⟩
    ext b
    simp only [mem_erase]
    constructor
    · rintro ⟨hba, hbs⟩
      by_contra hbT
      have : b ∈ s \ T := mem_sdiff.mpr ⟨hbs, hbT⟩
      rw [ha_eq, mem_singleton] at this
      exact hba this
    · intro hbT
      refine ⟨?_, hsub hbT⟩
      rintro rfl
      exact (mem_sdiff.mp (ha_eq ▸ mem_singleton_self b)).2 hbT
  · rw [fwdDiffList_mul_left]
    have hsdiff : s \ s.erase a = {a} := by
      ext b
      simp only [mem_sdiff, mem_erase, mem_singleton, not_and]
      constructor
      · rintro ⟨hbs, hnot⟩
        by_contra hba
        exact hnot hba hbs
      · rintro rfl
        exact ⟨ha, fun h _ ↦ h rfl⟩
    rw [hsdiff, prod_singleton]

private lemma fwdDiffList_prod_linear_replicate {α R ι : Type*} [AddMonoid α] [CommRing R]
    (L : ι → α →+ R) :
    ∀ (k : ℕ) (s : Finset ι), #s = k → ∀ (v x : α),
      fwdDiffList (List.replicate k v) (fun y ↦ ∏ i ∈ s, L i y) x =
        (k.factorial : R) * ∏ i ∈ s, L i v := by
  classical
  intro k
  induction k with
  | zero =>
    intro s hs v x
    rw [card_eq_zero.mp hs]; simp
  | succ m ih =>
    intro s hs v x
    rw [List.replicate_succ, fwdDiffList_prod_linear_cons_eq_sum L v (List.replicate m v) s
      (by simp [hs]) x]
    have hterm : ∀ a ∈ s,
        L a v * fwdDiffList (List.replicate m v) (fun y ↦ ∏ i ∈ s.erase a, L i y) x =
          (m.factorial : R) * ∏ i ∈ s, L i v := fun a ha ↦ by
      rw [ih (s.erase a) (by rw [card_erase_of_mem ha]; omega) v x,
        ← mul_left_comm, mul_prod_erase s (fun i ↦ L i v) ha]
    rw [sum_congr rfl hterm, sum_const, hs, nsmul_eq_mul, Nat.factorial_succ]
    push_cast; ring

private lemma fwdDiffList_prod_linear_add_first {α R ι : Type*} [AddMonoid α] [CommRing R]
    (L : ι → α →+ R) (h₁ h₂ : α) (hs : List α) (s : Finset ι)
    (hcard : #s = hs.length + 1) (x : α) :
    fwdDiffList ((h₁ + h₂) :: hs) (fun y ↦ ∏ i ∈ s, L i y) x =
      fwdDiffList (h₁ :: hs) (fun y ↦ ∏ i ∈ s, L i y) x +
        fwdDiffList (h₂ :: hs) (fun y ↦ ∏ i ∈ s, L i y) x := by
  classical
  rw [fwdDiffList_prod_linear_cons_eq_sum L (h₁ + h₂) hs s hcard x,
    fwdDiffList_prod_linear_cons_eq_sum L h₁ hs s hcard x,
    fwdDiffList_prod_linear_cons_eq_sum L h₂ hs s hcard x, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ by rw [map_add, add_mul]

private lemma fwdDiffList_prod_linear_smul_first {α R S ι : Type*} [AddCommGroup α]
    [CommRing R] [CommRing S] [Module R α] [Algebra R S]
    (L : ι → α →ₗ[R] S) (c : R) (h : α) (hs : List α) (s : Finset ι)
    (hcard : #s = hs.length + 1) (x : α) :
    fwdDiffList ((c • h) :: hs) (fun y ↦ ∏ i ∈ s, L i y) x =
      algebraMap R S c * fwdDiffList (h :: hs) (fun y ↦ ∏ i ∈ s, L i y) x := by
  classical
  let L' : ι → α →+ S := fun i ↦ (L i).toAddMonoidHom
  change fwdDiffList ((c • h) :: hs) (fun y ↦ ∏ i ∈ s, L' i y) x =
    algebraMap R S c * fwdDiffList (h :: hs) (fun y ↦ ∏ i ∈ s, L' i y) x
  rw [fwdDiffList_prod_linear_cons_eq_sum L' (c • h) hs s hcard x,
    fwdDiffList_prod_linear_cons_eq_sum L' h hs s hcard x, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  change (L a) (c • h) * _ = algebraMap R S c * ((L a) h * _)
  rw [map_smul, Algebra.smul_def, mul_assoc]

private lemma fwdDiffList_prod_linear_bound_exact {n ι : Type*}
    (idx : ι → n) (vs : List (n → ℤ)) :
    ∀ (s : Finset ι), #s = vs.length →
      ∀ (B : (n → ℤ) → ℝ), (∀ v ∈ vs, 0 ≤ B v ∧ ∀ j, |(v j : ℝ)| ≤ B v) →
      ∀ (x : n → ℤ),
        |((fwdDiffList vs (fun y ↦ ∏ i ∈ s, y (idx i)) x : ℤ) : ℝ)| ≤
          ((#s).factorial : ℝ) * (vs.map B).prod := by
  classical
  let L : ι → (n → ℤ) →+ ℤ := fun i ↦ Pi.evalAddMonoidHom (fun _ : n ↦ ℤ) (idx i)
  induction vs with
  | nil =>
    intro s hs B _ x
    rw [card_eq_zero.mp hs]; simp
  | cons h hs ih =>
    intro s hs_card B hB x
    have hcard : #s = hs.length + 1 := by simpa using hs_card
    have heq := fwdDiffList_prod_linear_cons_eq_sum L h hs s hcard x
    change |((fwdDiffList (h :: hs) (fun y ↦ ∏ i ∈ s, L i y) x : ℤ) : ℝ)| ≤ _
    rw [heq, Int.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hBh := hB h (List.mem_cons_self ..)
    have hBhs : ∀ v ∈ hs, 0 ≤ B v ∧ ∀ j, |(v j : ℝ)| ≤ B v :=
      fun v hv ↦ hB v (List.mem_cons_of_mem h hv)
    have hterm : ∀ a ∈ s,
        |((L a h * fwdDiffList hs (fun y ↦ ∏ i ∈ s.erase a, L i y) x : ℤ) : ℝ)| ≤
          ((hs.length).factorial : ℝ) * (B h * (hs.map B).prod) := fun a ha ↦ by
      rw [Int.cast_mul, abs_mul]
      have h1 : |(L a h : ℝ)| ≤ B h := hBh.2 (idx a)
      have hcard_er : #(s.erase a) = hs.length := by rw [card_erase_of_mem ha]; omega
      have h2 : |((fwdDiffList hs (fun y ↦ ∏ i ∈ s.erase a, L i y) x : ℤ) : ℝ)| ≤
          ((hs.length).factorial : ℝ) * (hs.map B).prod := by
        simpa [L, hcard_er] using ih (s.erase a) hcard_er B hBhs x
      have hmul := mul_le_mul h1 h2 (abs_nonneg _) hBh.1
      linarith
    calc
      ∑ a ∈ s, |((L a h * fwdDiffList hs (fun y ↦ ∏ i ∈ s.erase a, L i y) x : ℤ) : ℝ)| ≤
          ∑ _a ∈ s, ((hs.length).factorial : ℝ) * (B h * (hs.map B).prod) :=
        sum_le_sum hterm
      _ = (#s : ℝ) * (((hs.length).factorial : ℝ) * (B h * (hs.map B).prod)) := by
        rw [sum_const, nsmul_eq_mul]
      _ = ((#s).factorial : ℝ) * ((h :: hs).map B).prod := by
        rw [List.map_cons, List.prod_cons, hcard, Nat.factorial_succ]
        push_cast; ring

private lemma fwdDiffList_prod_linear_bound_box {n ι : Type*}
    (idx : ι → n) (vs : List (n → ℤ)) :
    ∀ (s : Finset ι), vs.length ≤ #s →
      ∀ (B : (n → ℤ) → ℝ) (R : ℝ), 0 ≤ R →
      (∀ v ∈ vs, 0 ≤ B v ∧ B v ≤ R ∧ ∀ j, |(v j : ℝ)| ≤ B v) →
      ∀ (x : n → ℤ), (∀ j, |(x j : ℝ)| ≤ R) →
        |((fwdDiffList vs (fun y ↦ ∏ i ∈ s, y (idx i)) x : ℤ) : ℝ)| ≤
          ((2 : ℝ) ^ #s) ^ vs.length * (vs.map B).prod * R ^ (#s - vs.length) := by
  classical
  let L : ι → (n → ℤ) →+ ℤ := fun i ↦ Pi.evalAddMonoidHom (fun _ : n ↦ ℤ) (idx i)
  induction vs with
  | nil =>
    intro s _ B R hR _ x hx
    simp only [fwdDiffList_nil, List.length_nil, pow_zero, List.map_nil, List.prod_nil, mul_one,
      Nat.sub_zero, one_mul, Int.cast_prod, abs_prod]
    calc
      ∏ i ∈ s, |(x (idx i) : ℝ)| ≤ ∏ _i ∈ s, R :=
        Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hx (idx i))
      _ = R ^ #s := prod_const R
  | cons h hs ih =>
    intro s hle B R hR hB x hx
    have hBh := hB h (List.mem_cons_self ..)
    have hBhs : ∀ v ∈ hs, 0 ≤ B v ∧ B v ≤ R ∧ ∀ j, |(v j : ℝ)| ≤ B v :=
      fun v hv ↦ hB v (List.mem_cons_of_mem h hv)
    change |((fwdDiffList (h :: hs) (fun y ↦ ∏ i ∈ s, L i y) x : ℤ) : ℝ)| ≤ _
    rw [fwdDiffList_cons]
    have hf : fwdDiff h (fun y ↦ ∏ i ∈ s, L i y) =
        fun y ↦ ∑ T ∈ s.ssubsets, (∏ i ∈ s \ T, L i h) * (∏ i ∈ T, L i y) := by
      funext y; exact fwdDiff_prod_linear L s h y
    rw [hf, fwdDiffList_sum, Int.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hBprod_nn : 0 ≤ (hs.map B).prod :=
      List.prod_nonneg fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨v, hv, rfl⟩
        exact (hBhs v hv).1
    have hterm : ∀ T ∈ s.ssubsets,
        |((fwdDiffList hs (fun y ↦ (∏ i ∈ s \ T, L i h) * (∏ i ∈ T, L i y)) x : ℤ) : ℝ)| ≤
          ((2 : ℝ) ^ #s) ^ hs.length * (B h * (hs.map B).prod) *
            R ^ (#s - (hs.length + 1)) := fun T hT ↦ by
      rw [fwdDiffList_mul_left, Int.cast_mul, abs_mul]
      by_cases hTlen : hs.length ≤ #T
      · have hTss : T ⊂ s := mem_ssubsets.mp hT
        have hTlt : #T < #s := card_lt_card hTss
        have hsdiff_card : #(s \ T) = #s - #T := Finset.card_sdiff_of_subset hTss.subset
        have h1 : |((∏ i ∈ s \ T, L i h : ℤ) : ℝ)| ≤ B h * R ^ (#s - #T - 1) := by
          rw [Int.cast_prod, abs_prod]
          calc
            ∏ i ∈ s \ T, |(h (idx i) : ℝ)| ≤ ∏ _i ∈ s \ T, B h :=
              Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hBh.2.2 (idx i))
            _ = (B h) ^ (#s - #T) := by rw [prod_const, hsdiff_card]
            _ = B h * (B h) ^ (#s - #T - 1) := by
              conv_lhs => rw [show #s - #T = (#s - #T - 1) + 1 by omega, pow_succ']
            _ ≤ B h * R ^ (#s - #T - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBh.1 hBh.2.1 _) hBh.1
        have h2 : |((fwdDiffList hs (fun y ↦ ∏ i ∈ T, L i y) x : ℤ) : ℝ)| ≤
            ((2 : ℝ) ^ #T) ^ hs.length * (hs.map B).prod * R ^ (#T - hs.length) :=
          ih T hTlen B R hR hBhs x hx
        have h2' : ((2 : ℝ) ^ #T) ^ hs.length ≤ ((2 : ℝ) ^ #s) ^ hs.length :=
          pow_le_pow_left₀ (by positivity)
            (pow_le_pow_right₀ (by norm_num) hTlt.le) _
        have h2'' : |((fwdDiffList hs (fun y ↦ ∏ i ∈ T, L i y) x : ℤ) : ℝ)| ≤
            ((2 : ℝ) ^ #s) ^ hs.length * (hs.map B).prod * R ^ (#T - hs.length) := by
          refine h2.trans ?_; gcongr
        have hmul := mul_le_mul h1 h2'' (abs_nonneg _) (by have := hBh.1; positivity)
        have hexp : R ^ (#s - #T - 1) * R ^ (#T - hs.length) = R ^ (#s - (hs.length + 1)) := by
          rw [← pow_add]; congr 1; omega
        calc
          |((∏ i ∈ s \ T, L i h : ℤ) : ℝ)| *
              |((fwdDiffList hs (fun y ↦ ∏ i ∈ T, L i y) x : ℤ) : ℝ)| ≤
              (B h * R ^ (#s - #T - 1)) *
                (((2 : ℝ) ^ #s) ^ hs.length * (hs.map B).prod * R ^ (#T - hs.length)) := hmul
          _ = ((2 : ℝ) ^ #s) ^ hs.length * (B h * (hs.map B).prod) *
                (R ^ (#s - #T - 1) * R ^ (#T - hs.length)) := by ring
          _ = ((2 : ℝ) ^ #s) ^ hs.length * (B h * (hs.map B).prod) *
                R ^ (#s - (hs.length + 1)) := by rw [hexp]
      · have hlt : #T < hs.length := not_le.mp hTlen
        rw [fwdDiffList_prod_linear_eq_zero_of_lt L hs T hlt x, Int.cast_zero, abs_zero, mul_zero]
        have := hBh.1
        positivity
    have hcard_ss : (#s.ssubsets : ℝ) ≤ (2 : ℝ) ^ #s := by
      have hsub_pow : s.ssubsets ⊆ s.powerset := fun T hT ↦
        mem_powerset.mpr (mem_ssubsets.mp hT).subset
      have hle_card : #s.ssubsets ≤ #s.powerset := card_le_card hsub_pow
      rw [card_powerset] at hle_card
      exact_mod_cast hle_card
    calc
      ∑ T ∈ s.ssubsets,
          |((fwdDiffList hs (fun y ↦ (∏ i ∈ s \ T, L i h) * (∏ i ∈ T, L i y)) x : ℤ) : ℝ)| ≤
          ∑ _T ∈ s.ssubsets,
            (((2 : ℝ) ^ #s) ^ hs.length * (B h * (hs.map B).prod) *
              R ^ (#s - (hs.length + 1))) := sum_le_sum hterm
      _ = (#s.ssubsets : ℝ) * (((2 : ℝ) ^ #s) ^ hs.length * (B h * (hs.map B).prod) *
            R ^ (#s - (hs.length + 1))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ #s * (((2 : ℝ) ^ #s) ^ hs.length * (B h * (hs.map B).prod) *
            R ^ (#s - (hs.length + 1))) := by
        refine mul_le_mul_of_nonneg_right hcard_ss ?_
        have := hBh.1
        positivity
      _ = ((2 : ℝ) ^ #s) ^ (h :: hs).length * ((h :: hs).map B).prod *
            R ^ (#s - (h :: hs).length) := by
        simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
        ring

end ProductLinear

/-! ### 3. Monomial expansion and multilinear forms of homogeneous polynomials -/

section HomogeneousPolys

theorem exists_monomial_eq_prod_X {R : Type*} [CommSemiring R] {n : ℕ}
    (s : Fin n →₀ ℕ) :
    ∃ idx : Fin (Finsupp.degree s) → Fin n,
      (MvPolynomial.monomial s (1 : R) : MvPolynomial (Fin n) R) =
        ∏ a : Fin (Finsupp.degree s), MvPolynomial.X (idx a) := by
  induction s using Finsupp.induction with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp
  | single_add j e s _ _ ih =>
    rcases ih with ⟨idx, hidx⟩
    have hdeg : Finsupp.degree (Finsupp.single j e + s) = e + Finsupp.degree s := by
      rw [map_add, Finsupp.degree_single]
    let e_fin : Fin (Finsupp.degree (Finsupp.single j e + s)) ≃ Fin e ⊕ Fin (Finsupp.degree s) :=
      (finCongr hdeg).trans finSumFinEquiv.symm
    refine ⟨fun a ↦ Sum.elim (fun _ ↦ j) idx (e_fin a), ?_⟩
    have hprod : (∏ a : Fin (Finsupp.degree (Finsupp.single j e + s)),
        (X (Sum.elim (fun _ ↦ j) idx (e_fin a)) : MvPolynomial (Fin n) R)) =
        (∏ _a : Fin e, (X j : MvPolynomial (Fin n) R)) *
          (∏ b : Fin (Finsupp.degree s), (X (idx b) : MvPolynomial (Fin n) R)) := by
      rw [← Equiv.prod_comp e_fin.symm]
      simp only [Equiv.apply_symm_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hprod, prod_const, card_univ, Fintype.card_fin, ← hidx, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]

private lemma pderiv_finset_prod_X {R ι : Type*} [CommRing R] [DecidableEq ι] {n : ℕ}
    (j : Fin n) (t : Finset ι) (idx : ι → Fin n) :
    pderiv j (∏ a ∈ t, (X (idx a) : MvPolynomial (Fin n) R)) =
      ∑ a ∈ t, (if idx a = j then (1 : MvPolynomial (Fin n) R) else 0) *
        ∏ b ∈ t.erase a, X (idx b) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha, pderiv_mul, pderiv_X, ih, mul_sum, sum_insert ha, erase_insert ha]
    congr 1
    · congr 1
      by_cases h : idx a = j
      · subst h; simp
      · simp [h]
    · refine sum_congr rfl fun b hb ↦ ?_
      have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
      rw [erase_insert_of_ne hba.symm, prod_insert (fun h ↦ ha (mem_of_mem_erase h))]
      ring

theorem list_ofFn_snoc_finCongr {α : Type*} {d : ℕ} (hd : 1 ≤ d)
    (h : Fin (d - 1) → α) (w : α) :
    List.ofFn (Fin.snoc h w ∘ finCongr (show d = (d - 1) + 1 by omega)) =
      List.ofFn h ++ [w] := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi₁ hi₂
    have hid : i < d := by simpa using hi₁
    by_cases hlt : i < d - 1
    · rw [List.getElem_ofFn, Function.comp_apply, List.getElem_append_left (by simpa using hlt)]
      have : finCongr (show d = (d - 1) + 1 by omega) ⟨i, hid⟩ = Fin.castSucc ⟨i, hlt⟩ := rfl
      rw [this, Fin.snoc_castSucc, List.getElem_ofFn]
    · have heq : i = d - 1 := by omega
      subst heq
      rw [List.getElem_ofFn, Function.comp_apply, List.getElem_append_right (by simp)]
      have : finCongr (show d = (d - 1) + 1 by omega) ⟨d - 1, hid⟩ = Fin.last (d - 1) := rfl
      rw [this, Fin.snoc_last]; simp

/-- The symmetric `d`-linear form associated to a polynomial `G ∈ R[X_0, …, X_{n-1}]`, defined via
the `d`-fold iterated forward difference at `0`. -/
def polyMultilinearForm {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n d : ℕ}
    (G : MvPolynomial (Fin n) R) (v : Fin d → Fin n → S) : S :=
  fwdDiffList (List.ofFn v) (fun x ↦ aeval x G) 0

theorem polyMultilinearForm_def {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n d : ℕ}
    (G : MvPolynomial (Fin n) R) (v : Fin d → Fin n → S) :
    polyMultilinearForm G v = fwdDiffList (List.ofFn v) (fun x ↦ aeval x G) 0 := by rfl

/-- Total symmetry of `polyMultilinearForm` under arbitrary permutations of its `d` arguments. -/
theorem polyMultilinearForm_perm {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n d : ℕ}
    (G : MvPolynomial (Fin n) R) (σ : Equiv.Perm (Fin d)) (v : Fin d → Fin n → S) :
    polyMultilinearForm G (v ∘ σ) = polyMultilinearForm G v := by
  rw [polyMultilinearForm_def, polyMultilinearForm_def]
  have hperm : (List.ofFn (v ∘ σ)).Perm (List.ofFn v) := by
    have h1 : (List.ofFn (v ∘ σ)).Perm ((List.finRange d).map (v ∘ σ)) := by
      rw [List.ofFn_eq_map]
    have h2 : (List.ofFn v).Perm ((List.finRange d).map v) := by
      rw [List.ofFn_eq_map]
    refine h1.trans (List.Perm.trans ?_ h2.symm)
    rw [← List.map_map]
    refine List.Perm.map v ?_
    have hnodup₁ : ((List.finRange d).map σ).Nodup :=
      (List.nodup_finRange d).map σ.injective
    have hnodup₂ : (List.finRange d).Nodup := List.nodup_finRange d
    exact (List.perm_ext_iff_of_nodup hnodup₁ hnodup₂).mpr fun i ↦ by
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨σ.symm i, σ.apply_symm_apply i⟩
  exact fwdDiffList_perm hperm (fun x ↦ aeval x G) 0

/-- Forward differences of order strictly greater than `k` annihilate every homogeneous polynomial
of degree `k`. -/
theorem fwdDiffList_aeval_eq_zero_of_gt {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n k : ℕ} {F : MvPolynomial (Fin n) R} (hF : F.IsHomogeneous k)
    (vs : List (Fin n → S)) (hgt : k < vs.length) (x : Fin n → S) :
    fwdDiffList vs (fun y ↦ aeval y F) x = 0 := by
  have hsum : (fun y : Fin n → S ↦ aeval y F) =
      fun y ↦ ∑ s ∈ F.support, aeval y (monomial s (F.coeff s)) := by
    funext y; conv_lhs => rw [F.as_sum]; rw [map_sum]
  rw [hsum, fwdDiffList_sum]
  refine sum_eq_zero fun s hs ↦ ?_
  have hdeg : Finsupp.degree s = k := by
    rw [Finsupp.degree_eq_weight_one]; exact hF (mem_support_iff.mp hs)
  obtain ⟨idx, hidx⟩ := exists_monomial_eq_prod_X (R := R) s
  have hmon : monomial s (F.coeff s) = C (F.coeff s) * monomial s (1 : R) := by
    rw [C_mul_monomial, mul_one]
  have hfn : (fun y : Fin n → S ↦ aeval y (monomial s (F.coeff s))) =
      fun y ↦ algebraMap R S (F.coeff s) *
        ∏ a ∈ (Finset.univ : Finset (Fin (Finsupp.degree s))),
          (Pi.evalAddMonoidHom (fun _ : Fin n ↦ S) (idx a)) y := by
    funext y
    rw [hmon, map_mul, aeval_C, hidx, map_prod]
    congr 1
    refine prod_congr rfl fun a _ ↦ by simp
  rw [hfn, fwdDiffList_mul_left]
  have hcard : #(Finset.univ : Finset (Fin (Finsupp.degree s))) < vs.length := by
    rw [card_univ, Fintype.card_fin, hdeg]; exact hgt
  rw [fwdDiffList_prod_linear_eq_zero_of_lt _ vs _ hcard x, mul_zero]

/-- Specialization of `fwdDiffList_aeval_eq_zero_of_gt` to integer evaluation `eval`. -/
theorem fwdDiffList_eval_eq_zero_of_gt {n k : ℕ} {F : MvPolynomial (Fin n) ℤ}
    (hF : F.IsHomogeneous k) (vs : List (Fin n → ℤ)) (hgt : k < vs.length) (x : Fin n → ℤ) :
    fwdDiffList vs (fun y ↦ eval y F) x = 0 :=
  fwdDiffList_aeval_eq_zero_of_gt hF vs hgt x

private lemma list_ofFn_update_swap {α : Type*} {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → α) (i : Fin d) (w : α) :
    let σ : Equiv.Perm (Fin d) := Equiv.swap i ⟨0, hd⟩
    let rest : Fin (d - 1) → α := fun j ↦ v (σ ⟨j.val + 1, by omega⟩)
    List.ofFn ((Function.update v i w) ∘ σ) = w :: List.ofFn rest := by
  intro σ rest
  apply List.ext_getElem
  · simp; omega
  · intro k hk₁ hk₂
    rcases k with _ | j
    · simp [σ]
    · simp only [List.length_ofFn] at hk₁
      simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_cons_succ]
      have hne : σ ⟨j + 1, hk₁⟩ ≠ i := by
        intro h
        have := congrArg σ h
        simp [σ] at this
      rw [Function.update_of_ne hne]

private lemma exists_homog_monomial_decomp {R : Type*} [CommRing R] {n d : ℕ}
    {G : MvPolynomial (Fin n) R} (hG : G.IsHomogeneous d) {s : Fin n →₀ ℕ} (hs : s ∈ G.support) :
    Finsupp.degree s = d ∧
      ∃ idx : Fin (Finsupp.degree s) → Fin n,
        monomial s (1 : R) = ∏ a : Fin (Finsupp.degree s), X (idx a) ∧
        monomial s (G.coeff s) = C (G.coeff s) * monomial s (1 : R) := by
  have hdeg : Finsupp.degree s = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hG (mem_support_iff.mp hs)
  obtain ⟨idx, hidx⟩ := exists_monomial_eq_prod_X (R := R) s
  exact ⟨hdeg, idx, hidx, by rw [C_mul_monomial, mul_one]⟩

/-- Additivity of `polyMultilinearForm G` in any chosen coordinate `i : Fin d`. -/
theorem polyMultilinearForm_update_add {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n d : ℕ} {G : MvPolynomial (Fin n) R} (hG : G.IsHomogeneous d)
    (v : Fin d → Fin n → S) (i : Fin d) (u₁ u₂ : Fin n → S) :
    polyMultilinearForm G (Function.update v i (u₁ + u₂)) =
      polyMultilinearForm G (Function.update v i u₁) +
        polyMultilinearForm G (Function.update v i u₂) := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i)
  let σ : Equiv.Perm (Fin d) := Equiv.swap i ⟨0, hd⟩
  have hperm : ∀ w : Fin n → S,
      polyMultilinearForm G (Function.update v i w) =
        polyMultilinearForm G ((Function.update v i w) ∘ σ) := fun w ↦
    (polyMultilinearForm_perm G σ _).symm
  rw [hperm (u₁ + u₂), hperm u₁, hperm u₂, polyMultilinearForm_def, polyMultilinearForm_def,
    polyMultilinearForm_def, list_ofFn_update_swap hd v i (u₁ + u₂),
    list_ofFn_update_swap hd v i u₁, list_ofFn_update_swap hd v i u₂]
  let rest : Fin (d - 1) → Fin n → S := fun j ↦ v (σ ⟨j.val + 1, by omega⟩)
  have hsum : (fun y : Fin n → S ↦ aeval y G) =
      fun y ↦ ∑ s ∈ G.support, aeval y (monomial s (G.coeff s)) := by
    funext y; conv_lhs => rw [G.as_sum]; rw [map_sum]
  rw [hsum, fwdDiffList_sum, fwdDiffList_sum, fwdDiffList_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hdeg, idx, hidx, hmon⟩ := exists_homog_monomial_decomp hG hs
  have hfn : (fun y : Fin n → S ↦ aeval y (monomial s (G.coeff s))) =
      fun y ↦ algebraMap R S (G.coeff s) *
        ∏ a ∈ (Finset.univ : Finset (Fin (Finsupp.degree s))),
          (Pi.evalAddMonoidHom (fun _ : Fin n ↦ S) (idx a)) y := by
    funext y
    rw [hmon, map_mul, aeval_C, hidx, map_prod]
    congr 1
    refine prod_congr rfl fun a _ ↦ by simp
  rw [hfn, fwdDiffList_mul_left, fwdDiffList_mul_left, fwdDiffList_mul_left, ← mul_add]
  congr 1
  refine fwdDiffList_prod_linear_add_first _ u₁ u₂ (List.ofFn rest) _ ?_ 0
  rw [card_univ, Fintype.card_fin, hdeg, List.length_ofFn]; omega

/-- Scalar homogeneity of `polyMultilinearForm G` in any chosen coordinate `i : Fin d`. -/
theorem polyMultilinearForm_update_smul {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n d : ℕ} {G : MvPolynomial (Fin n) R} (hG : G.IsHomogeneous d)
    (v : Fin d → Fin n → S) (i : Fin d) (c : S) (u : Fin n → S) :
    polyMultilinearForm G (Function.update v i (c • u)) =
      c * polyMultilinearForm G (Function.update v i u) := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i)
  let σ : Equiv.Perm (Fin d) := Equiv.swap i ⟨0, hd⟩
  have hperm : ∀ w : Fin n → S,
      polyMultilinearForm G (Function.update v i w) =
        polyMultilinearForm G ((Function.update v i w) ∘ σ) := fun w ↦
    (polyMultilinearForm_perm G σ _).symm
  rw [hperm (c • u), hperm u, polyMultilinearForm_def, polyMultilinearForm_def,
    list_ofFn_update_swap hd v i (c • u), list_ofFn_update_swap hd v i u]
  let rest : Fin (d - 1) → Fin n → S := fun j ↦ v (σ ⟨j.val + 1, by omega⟩)
  have hsum : (fun y : Fin n → S ↦ aeval y G) =
      fun y ↦ ∑ s ∈ G.support, aeval y (monomial s (G.coeff s)) := by
    funext y; conv_lhs => rw [G.as_sum]; rw [map_sum]
  rw [hsum, fwdDiffList_sum, fwdDiffList_sum, mul_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hdeg, idx, hidx, hmon⟩ := exists_homog_monomial_decomp hG hs
  have hfn : (fun y : Fin n → S ↦ aeval y (monomial s (G.coeff s))) =
      fun y ↦ algebraMap R S (G.coeff s) *
        ∏ a ∈ (Finset.univ : Finset (Fin (Finsupp.degree s))),
          (LinearMap.proj (R := S) (idx a)) y := by
    funext y
    rw [hmon, map_mul, aeval_C, hidx, map_prod]
    congr 1
    refine prod_congr rfl fun a _ ↦ by simp
  rw [hfn, fwdDiffList_mul_left, fwdDiffList_mul_left, mul_left_comm]
  congr 1
  have hsm := fwdDiffList_prod_linear_smul_first (R := S) (S := S)
    (fun a : Fin (Finsupp.degree s) ↦ LinearMap.proj (R := S) (idx a)) c u (List.ofFn rest)
    Finset.univ (by rw [card_univ, Fintype.card_fin, hdeg, List.length_ofFn]; omega) 0
  simpa using hsm

/-- Exact decomposition of the `(d - 1)`-fold forward difference of a homogeneous degree-`d`
integer form `G`: it is affine in `x` with linear coefficients given by `polyMultilinearForm G`. -/
theorem fwdDiffList_eval_homog_deg_sub_one {n d : ℕ} (hd : 1 ≤ d)
    {G : MvPolynomial (Fin n) ℤ} (hG : G.IsHomogeneous d)
    (h : Fin (d - 1) → Fin n → ℤ) (x : Fin n → ℤ) :
    fwdDiffList (List.ofFn h) (fun y ↦ eval y G) x =
      (∑ j : Fin n, x j * polyMultilinearForm G
        (Fin.snoc h (Pi.single j 1) ∘ finCongr (show d = (d - 1) + 1 by omega))) +
        fwdDiffList (List.ofFn h) (fun y ↦ eval y G) 0 := by
  let g : (Fin n → ℤ) → ℤ := fun y ↦
    fwdDiffList (List.ofFn h) (fun z ↦ eval z G) y -
      fwdDiffList (List.ofFn h) (fun z ↦ eval z G) 0
  have hg0 : g 0 = 0 := sub_self _
  have hg_add : ∀ u v : Fin n → ℤ, g (u + v) = g u + g v := fun u v ↦ by
    have hvan : fwdDiffList (List.ofFn h ++ [u, v]) (fun z ↦ eval z G) 0 = 0 :=
      fwdDiffList_eval_eq_zero_of_gt hG _ (by simp; omega) 0
    rw [fwdDiffList_append] at hvan
    simp only [fwdDiffList_cons, fwdDiffList_nil, fwdDiff_def, zero_add] at hvan
    rw [add_comm v u] at hvan
    dsimp [g]; linarith
  let gHom : (Fin n → ℤ) →+ ℤ :=
    { toFun := g
      map_zero' := hg0
      map_add' := hg_add }
  have hx_decomp : x = ∑ j : Fin n, x j • (Pi.single j (1 : ℤ) : Fin n → ℤ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hgx : g x = ∑ j : Fin n, x j * g (Pi.single j 1) := by
    change gHom x = _
    conv_lhs => rw [hx_decomp]
    rw [map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul]; rfl
  have hge : ∀ j : Fin n, g (Pi.single j 1) =
      polyMultilinearForm G
        (Fin.snoc h (Pi.single j 1) ∘ finCongr (show d = (d - 1) + 1 by omega)) := fun j ↦ by
    rw [polyMultilinearForm_def, list_ofFn_snoc_finCongr hd, fwdDiffList_append]
    simp [g, fwdDiff_def]
  have heq : fwdDiffList (List.ofFn h) (fun y ↦ eval y G) x =
      g x + fwdDiffList (List.ofFn h) (fun y ↦ eval y G) 0 := by dsimp [g]; ring
  rw [heq, hgx]
  congr 1
  refine sum_congr rfl fun j _ ↦ by rw [hge j]

/-- **Diagonal gradient identity**: for a homogeneous polynomial `G` of degree `d ≥ 1`,
`Φ_G(v, …, v, e_j) = (d - 1)! * ∂_j G(v)`. -/
theorem polyMultilinearForm_diag_single {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n d : ℕ} (hd : 1 ≤ d) {G : MvPolynomial (Fin n) R} (hG : G.IsHomogeneous d)
    (v : Fin n → S) (j : Fin n) :
    polyMultilinearForm G
        (Fin.snoc (fun _ : Fin (d - 1) ↦ v) (Pi.single j 1) ∘
          finCongr (show d = (d - 1) + 1 by omega)) =
      ((d - 1).factorial : S) * aeval v (pderiv j G) := by
  rw [polyMultilinearForm_def, list_ofFn_snoc_finCongr hd, List.ofFn_const]
  have hperm : (List.replicate (d - 1) v ++ [Pi.single j 1]).Perm
      (Pi.single j 1 :: List.replicate (d - 1) v) := List.perm_append_singleton _ _
  rw [fwdDiffList_perm hperm]
  have hsum : (fun y : Fin n → S ↦ aeval y G) =
      fun y ↦ ∑ s ∈ G.support, aeval y (monomial s (G.coeff s)) := by
    funext y; conv_lhs => rw [G.as_sum]; rw [map_sum]
  rw [hsum, fwdDiffList_sum]
  conv_rhs => rw [G.as_sum, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hdeg, idx, hidx, hmon⟩ := exists_homog_monomial_decomp hG hs
  let L : Fin (Finsupp.degree s) → (Fin n → S) →+ S :=
    fun a ↦ Pi.evalAddMonoidHom (fun _ : Fin n ↦ S) (idx a)
  have hfn : (fun y : Fin n → S ↦ aeval y (monomial s (G.coeff s))) =
      fun y ↦ algebraMap R S (G.coeff s) * ∏ a : Fin (Finsupp.degree s), L a y := by
    funext y
    rw [hmon, map_mul, aeval_C, hidx, map_prod]
    congr 1
    refine prod_congr rfl fun a _ ↦ by simp [L]
  rw [hfn, fwdDiffList_mul_left]
  have hcard : #(Finset.univ : Finset (Fin (Finsupp.degree s))) =
      (List.replicate (d - 1) v).length + 1 := by
    rw [card_univ, Fintype.card_fin, hdeg, List.length_replicate]; omega
  rw [fwdDiffList_prod_linear_cons_eq_sum L (Pi.single j 1) (List.replicate (d - 1) v)
    Finset.univ hcard 0]
  have hrep : ∀ a ∈ (Finset.univ : Finset (Fin (Finsupp.degree s))),
      L a (Pi.single j 1) *
        fwdDiffList (List.replicate (d - 1) v) (fun y ↦ ∏ b ∈ univ.erase a, L b y) 0 =
      ((d - 1).factorial : S) *
        ((if idx a = j then (1 : S) else 0) * ∏ b ∈ univ.erase a, v (idx b)) := fun a ha ↦ by
    have hcer : #(univ.erase a) = d - 1 := by
      rw [card_erase_of_mem ha, card_univ, Fintype.card_fin, hdeg]
    rw [fwdDiffList_prod_linear_replicate L (d - 1) (univ.erase a) hcer v 0]
    have hsing : L a (Pi.single j (1 : S)) = if idx a = j then (1 : S) else 0 := by
      simp [L, Pi.single_apply]
    rw [hsing]; simp only [L, Pi.evalAddMonoidHom_apply]; ring
  rw [sum_congr rfl hrep, ← mul_sum, mul_left_comm]
  congr 1
  rw [hmon, hidx, pderiv_C_mul, pderiv_finset_prod_X, map_mul, aeval_C, map_sum]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, map_prod]
  congr 1
  · by_cases hja : idx a = j <;> simp [hja]
  · refine prod_congr rfl fun b _ ↦ by simp

/-- Uniform box bound for iterated forward differences of a homogeneous integer polynomial `F` of
degree `k`: for `m ≤ k`, `|Δ_{v_1, …, v_m} F(x)| ≤ C * (∏ B(v_i)) * R ^ (k - m)`. -/
theorem exists_fwdDiffList_eval_bound {n k : ℕ} {F : MvPolynomial (Fin n) ℤ}
    (hF : F.IsHomogeneous k) (m : ℕ) (hm : m ≤ k) :
    ∃ C > 0, ∀ (vs : List (Fin n → ℤ)) (B : (Fin n → ℤ) → ℝ) (R : ℝ) (x : Fin n → ℤ),
      vs.length = m → 0 ≤ R →
      (∀ v ∈ vs, 0 ≤ B v ∧ B v ≤ R ∧ ∀ j, |(v j : ℝ)| ≤ B v) →
      (∀ j, |(x j : ℝ)| ≤ R) →
      |((fwdDiffList vs (fun y ↦ eval y F) x : ℤ) : ℝ)| ≤ C * (vs.map B).prod * R ^ (k - m) := by
  let C₀ : ℝ := (∑ s ∈ F.support, |(F.coeff s : ℝ)|) * ((2 : ℝ) ^ k) ^ m + 1
  refine ⟨C₀, by positivity, fun vs B R x hlen hR hB hx ↦ ?_⟩
  have hsum : (fun y : Fin n → ℤ ↦ eval y F) =
      fun y ↦ ∑ s ∈ F.support, eval y (monomial s (F.coeff s)) := by
    funext y; conv_lhs => rw [F.as_sum]; rw [map_sum]
  rw [hsum, fwdDiffList_sum, Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ s ∈ F.support,
      |((fwdDiffList vs (fun y ↦ eval y (monomial s (F.coeff s))) x : ℤ) : ℝ)| ≤
        |(F.coeff s : ℝ)| * (((2 : ℝ) ^ k) ^ m * (vs.map B).prod * R ^ (k - m)) := fun s hs ↦ by
    have hdeg : Finsupp.degree s = k := by
      rw [Finsupp.degree_eq_weight_one]; exact hF (mem_support_iff.mp hs)
    obtain ⟨idx, hidx⟩ := exists_monomial_eq_prod_X (R := ℤ) s
    have hmon : monomial s (F.coeff s) = C (F.coeff s) * monomial s (1 : ℤ) := by
      rw [C_mul_monomial, mul_one]
    have hfn : (fun y : Fin n → ℤ ↦ eval y (monomial s (F.coeff s))) =
        fun y ↦ F.coeff s * ∏ a ∈ (Finset.univ : Finset (Fin (Finsupp.degree s))), y (idx a) := by
      funext y
      rw [hmon, map_mul, eval_C, hidx, map_prod]
      congr 1
      refine prod_congr rfl fun a _ ↦ by simp
    rw [hfn, fwdDiffList_mul_left, Int.cast_mul, abs_mul]
    have hcard : #(Finset.univ : Finset (Fin (Finsupp.degree s))) = k := by
      rw [card_univ, Fintype.card_fin, hdeg]
    have hbd := fwdDiffList_prod_linear_bound_box idx vs Finset.univ
      (by omega) B R hR hB x hx
    rw [hcard, hlen] at hbd
    exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
  have hBprod_nn : 0 ≤ (vs.map B).prod :=
    List.prod_nonneg fun r hr ↦ by
      rcases List.mem_map.mp hr with ⟨v, hv, rfl⟩
      exact (hB v hv).1
  calc
    ∑ s ∈ F.support, |((fwdDiffList vs (fun y ↦ eval y (monomial s (F.coeff s))) x : ℤ) : ℝ)| ≤
        ∑ s ∈ F.support,
          |(F.coeff s : ℝ)| * (((2 : ℝ) ^ k) ^ m * (vs.map B).prod * R ^ (k - m)) :=
      sum_le_sum hterm
    _ = ((∑ s ∈ F.support, |(F.coeff s : ℝ)|) * ((2 : ℝ) ^ k) ^ m) *
          (vs.map B).prod * R ^ (k - m) := by rw [← sum_mul]; ring
    _ ≤ C₀ * (vs.map B).prod * R ^ (k - m) := by
      have hle : (∑ s ∈ F.support, |(F.coeff s : ℝ)|) * ((2 : ℝ) ^ k) ^ m ≤ C₀ := by
        dsimp [C₀]; linarith
      have hnn : 0 ≤ (vs.map B).prod * R ^ (k - m) := by positivity
      calc
        ((∑ s ∈ F.support, |(F.coeff s : ℝ)|) * ((2 : ℝ) ^ k) ^ m) *
            (vs.map B).prod * R ^ (k - m) =
            ((∑ s ∈ F.support, |(F.coeff s : ℝ)|) * ((2 : ℝ) ^ k) ^ m) *
              ((vs.map B).prod * R ^ (k - m)) := by ring
        _ ≤ C₀ * ((vs.map B).prod * R ^ (k - m)) := mul_le_mul_of_nonneg_right hle hnn
        _ = C₀ * (vs.map B).prod * R ^ (k - m) := by ring

/-- Uniform bound on the integer multilinear form `polyMultilinearForm G (Fin.snoc h e_j)` for a
homogeneous degree-`d` form `G`: `|Φ_G(h, e_j)| ≤ C * H ^ (d - 1)` whenever `|h i a| ≤ H`. -/
theorem exists_polyMultilinearForm_bound {n d : ℕ} (hd : 1 ≤ d)
    {G : MvPolynomial (Fin n) ℤ} (hG : G.IsHomogeneous d) :
    ∃ C > 0, ∀ (H : ℝ) (h : Fin (d - 1) → Fin n → ℤ) (j : Fin n),
      0 ≤ H → (∀ i a, |(h i a : ℝ)| ≤ H) →
      |((polyMultilinearForm G
        (Fin.snoc h (Pi.single j 1) ∘ finCongr (show d = (d - 1) + 1 by omega)) : ℤ) : ℝ)| ≤
        C * H ^ (d - 1) := by
  let C₀ : ℝ := (∑ s ∈ G.support, |(G.coeff s : ℝ)|) * (d.factorial : ℝ) + 1
  refine ⟨C₀, by positivity, fun H h j hH hh ↦ ?_⟩
  rw [polyMultilinearForm_def, list_ofFn_snoc_finCongr hd]
  have hsum : (fun y : Fin n → ℤ ↦ eval y G) =
      fun y ↦ ∑ s ∈ G.support, eval y (monomial s (G.coeff s)) := by
    funext y; conv_lhs => rw [G.as_sum]; rw [map_sum]
  change |((fwdDiffList (List.ofFn h ++ [Pi.single j 1]) (fun y ↦ eval y G) 0 : ℤ) : ℝ)| ≤ _
  rw [hsum, fwdDiffList_sum, Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ s ∈ G.support,
      |((fwdDiffList (List.ofFn h ++ [Pi.single j 1])
        (fun y ↦ eval y (monomial s (G.coeff s))) 0 : ℤ) : ℝ)| ≤
        |(G.coeff s : ℝ)| * ((d.factorial : ℝ) * H ^ (d - 1)) := fun s hs ↦ by
    have hdeg : Finsupp.degree s = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hG (mem_support_iff.mp hs)
    obtain ⟨idx, hidx⟩ := exists_monomial_eq_prod_X (R := ℤ) s
    have hmon : monomial s (G.coeff s) = C (G.coeff s) * monomial s (1 : ℤ) := by
      rw [C_mul_monomial, mul_one]
    have hfn : (fun y : Fin n → ℤ ↦ eval y (monomial s (G.coeff s))) =
        fun y ↦ G.coeff s * ∏ a ∈ (Finset.univ : Finset (Fin (Finsupp.degree s))), y (idx a) := by
      funext y
      rw [hmon, map_mul, eval_C, hidx, map_prod]
      congr 1
      refine prod_congr rfl fun a _ ↦ by simp
    rw [hfn, fwdDiffList_mul_left, Int.cast_mul, abs_mul]
    have hperm : (List.ofFn h ++ [Pi.single j 1]).Perm (Pi.single j 1 :: List.ofFn h) :=
      List.perm_append_singleton _ _
    rw [fwdDiffList_perm hperm]
    let L : Fin (Finsupp.degree s) → (Fin n → ℤ) →+ ℤ :=
      fun a ↦ Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℤ) (idx a)
    have hcard : #(Finset.univ : Finset (Fin (Finsupp.degree s))) = (List.ofFn h).length + 1 := by
      rw [card_univ, Fintype.card_fin, hdeg, List.length_ofFn]; omega
    have hcons := fwdDiffList_prod_linear_cons_eq_sum L (Pi.single j 1) (List.ofFn h)
      Finset.univ hcard 0
    change |(G.coeff s : ℝ)| *
      |((fwdDiffList (Pi.single j 1 :: List.ofFn h)
        (fun y ↦ ∏ a ∈ Finset.univ, L a y) 0 : ℤ) : ℝ)| ≤ _
    rw [hcons, Int.cast_sum]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
    have hsub : ∀ a ∈ (Finset.univ : Finset (Fin (Finsupp.degree s))),
        |((L a (Pi.single j 1) *
          fwdDiffList (List.ofFn h) (fun y ↦ ∏ b ∈ univ.erase a, L b y) 0 : ℤ) : ℝ)| ≤
          ((d - 1).factorial : ℝ) * H ^ (d - 1) := fun a ha ↦ by
      rw [Int.cast_mul, abs_mul]
      have h1 : |(L a (Pi.single j 1) : ℝ)| ≤ 1 := by
        have hsing : L a (Pi.single j (1 : ℤ)) = if idx a = j then (1 : ℤ) else 0 := by
          simp [L, Pi.single_apply]
        rw [hsing]
        split_ifs <;> norm_num
      have hcer : #(univ.erase a) = (List.ofFn h).length := by
        rw [card_erase_of_mem ha, card_univ, Fintype.card_fin, hdeg, List.length_ofFn]
      have h2 := fwdDiffList_prod_linear_bound_exact idx (List.ofFn h) (univ.erase a) hcer
        (fun _ ↦ H) (fun v hv ↦ by
          rcases List.mem_ofFn.mp hv with ⟨i, rfl⟩
          exact ⟨hH, hh i⟩) 0
      rw [hcer, List.length_ofFn] at h2
      have hprodH : ((List.ofFn h).map (fun _ ↦ H)).prod = H ^ (d - 1) := by
        rw [List.map_const', List.length_ofFn, List.prod_replicate]
      rw [hprodH] at h2
      calc
        |(L a (Pi.single j 1) : ℝ)| *
            |((fwdDiffList (List.ofFn h) (fun y ↦ ∏ b ∈ univ.erase a, L b y) 0 : ℤ) : ℝ)| ≤
            1 * (((d - 1).factorial : ℝ) * H ^ (d - 1)) :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = ((d - 1).factorial : ℝ) * H ^ (d - 1) := one_mul _
    calc
      ∑ a : Fin (Finsupp.degree s),
          |((L a (Pi.single j 1) *
            fwdDiffList (List.ofFn h) (fun y ↦ ∏ b ∈ univ.erase a, L b y) 0 : ℤ) : ℝ)| ≤
          ∑ _a : Fin (Finsupp.degree s), ((d - 1).factorial : ℝ) * H ^ (d - 1) :=
        sum_le_sum hsub
      _ = (d : ℝ) * (((d - 1).factorial : ℝ) * H ^ (d - 1)) := by
        rw [sum_const, card_univ, Fintype.card_fin, hdeg, nsmul_eq_mul]
      _ = (d.factorial : ℝ) * H ^ (d - 1) := by
        have hfac : d * (d - 1).factorial = d.factorial :=
          Nat.mul_factorial_pred (by omega : d ≠ 0)
        rw [← mul_assoc, ← Nat.cast_mul, hfac]
  calc
    ∑ s ∈ G.support,
        |((fwdDiffList (List.ofFn h ++ [Pi.single j 1])
          (fun y ↦ eval y (monomial s (G.coeff s))) 0 : ℤ) : ℝ)| ≤
        ∑ s ∈ G.support, |(G.coeff s : ℝ)| * ((d.factorial : ℝ) * H ^ (d - 1)) :=
      sum_le_sum hterm
    _ = ((∑ s ∈ G.support, |(G.coeff s : ℝ)|) * (d.factorial : ℝ)) * H ^ (d - 1) := by
      rw [← sum_mul]; ring
    _ ≤ C₀ * H ^ (d - 1) := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hH _)
      dsimp [C₀]; linarith

end HomogeneousPolys

end PaperLib.NumberTheory.Analytic.DifferingDegreeForms
