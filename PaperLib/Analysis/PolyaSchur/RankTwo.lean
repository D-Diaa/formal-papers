module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.Analysis.PolyaSchur.Basic

import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import PaperLib.Analysis.Interlacing.Obreschkoff

/-!
# Symmetric Root Interlacing and Rank-at-Most-Two Hyperbolicity Preservers

Symmetric nondecreasing root interlacing (`Polynomial.ListInterlaces`,
`Polynomial.HasSymmetricInterlacingRoots`), Obreschkoff's bidirectional linear-combination
characterization (`Polynomial.hasSymmetricInterlacingRoots_iff_splits_linearCombination`), and the
rank-at-most-two interlacing operator family (`Polynomial.rankTwoOp`,
`Polynomial.IsRankAtMostTwoInterlacingOp`) appearing as case (a) of the Borcea–Brändén
classification.

## Main declarations

* `Polynomial.ListInterlaces`, `Polynomial.HasSymmetricInterlacingRoots`: symmetric root
  interlacing for univariate real polynomials (including `0` by convention).
* `Polynomial.hasSymmetricInterlacingRoots_iff_splits_linearCombination`,
  `Polynomial.HasSymmetricInterlacingRoots.splits_linearCombination`: Obreschkoff's theorem in
  symmetric form
  (`HasSymmetricInterlacingRoots P R ↔ ∀ a b : ℝ, IsRealHyperbolic (C a * P + C b * R)`).
* `Polynomial.hasSymmetricInterlacingRoots_of_eq_prod`,
  `Polynomial.hasSymmetricInterlacingRoots_of_strictlyInterlacing`: explicit linear-factorization
  constructors for symmetric root interlacing.
* `Polynomial.rankTwoOp`, `Polynomial.IsRankAtMostTwoInterlacingOp`,
  `Polynomial.finrank_range_rankTwoOp_le_two`,
  `Polynomial.rank_range_le_two_of_isRankAtMostTwoInterlacingOp`,
  `Polynomial.isHyperbolicityPreserver_rankTwoOp`,
  `Polynomial.isHyperbolicityPreserver_of_isRankAtMostTwoInterlacingOp`: rank-at-most-two
  interlacing operators, range-dimension bounds (`≤ 2` in both `Module.finrank` and cardinal
  `Module.rank`), and unconditional standard Lean axioms hyperbolicity preservation.
* `Polynomial.not_isHyperbolicityPreserver_of_not_hasSymmetricInterlacingRoots`,
  `Polynomial.not_isHyperbolicityPreserver_rankTwoOp_X_sq_sub_one`: converse failure of
  hyperbolicity preservation when `(P, R)` do not interlace and `(α, β)` surject onto `ℝ²` on
  linear polynomials.
-/

@[expose] public section

namespace Polynomial

/-- Two lists of real numbers satisfy `ListInterlaces l₁ l₂` if `l₁.length` is `l₂.length` or
`l₂.length + 1`, and their entries alternate in nondecreasing order
`l₁[0] ≤ l₂[0] ≤ l₁[1] ≤ l₂[1] ≤ ⋯`. -/
def ListInterlaces (l₁ l₂ : List ℝ) : Prop :=
  (l₁.length = l₂.length ∨ l₁.length = l₂.length + 1) ∧
    (∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i] ≤ l₂[i]) ∧
    (∀ (i : ℕ) (h₂ : i < l₂.length) (h₁ : i + 1 < l₁.length), l₂[i] ≤ l₁[i + 1])

theorem listInterlaces_def (l₁ l₂ : List ℝ) :
    ListInterlaces l₁ l₂ =
      ((l₁.length = l₂.length ∨ l₁.length = l₂.length + 1) ∧
        (∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i] ≤ l₂[i]) ∧
        (∀ (i : ℕ) (h₂ : i < l₂.length) (h₁ : i + 1 < l₁.length), l₂[i] ≤ l₁[i + 1])) := rfl

@[simp, grind =] theorem listInterlaces_iff {l₁ l₂ : List ℝ} :
    ListInterlaces l₁ l₂ ↔
      (l₁.length = l₂.length ∨ l₁.length = l₂.length + 1) ∧
        (∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i] ≤ l₂[i]) ∧
        (∀ (i : ℕ) (h₂ : i < l₂.length) (h₁ : i + 1 < l₁.length), l₂[i] ≤ l₁[i + 1]) := Iff.rfl

/-- Two univariate real polynomials have symmetrically interlacing roots if both are real
hyperbolic and either one vanishes identically or their nondecreasing sorted root lists (counted
with multiplicity) interlace in either order. -/
def HasSymmetricInterlacingRoots (P R : ℝ[X]) : Prop :=
  IsRealHyperbolic P ∧ IsRealHyperbolic R ∧
    (P = 0 ∨ R = 0 ∨
      ListInterlaces (P.roots.sort (· ≤ ·)) (R.roots.sort (· ≤ ·)) ∨
      ListInterlaces (R.roots.sort (· ≤ ·)) (P.roots.sort (· ≤ ·)))

theorem hasSymmetricInterlacingRoots_def (P R : ℝ[X]) :
    HasSymmetricInterlacingRoots P R =
      (IsRealHyperbolic P ∧ IsRealHyperbolic R ∧
        (P = 0 ∨ R = 0 ∨
          ListInterlaces (P.roots.sort (· ≤ ·)) (R.roots.sort (· ≤ ·)) ∨
          ListInterlaces (R.roots.sort (· ≤ ·)) (P.roots.sort (· ≤ ·)))) := rfl

@[simp, grind =] theorem hasSymmetricInterlacingRoots_iff {P R : ℝ[X]} :
    HasSymmetricInterlacingRoots P R ↔
      IsRealHyperbolic P ∧ IsRealHyperbolic R ∧
        (P = 0 ∨ R = 0 ∨
          ListInterlaces (P.roots.sort (· ≤ ·)) (R.roots.sort (· ≤ ·)) ∨
          ListInterlaces (R.roots.sort (· ≤ ·)) (P.roots.sort (· ≤ ·))) := Iff.rfl

/-- Symmetric root interlacing is symmetric. -/
theorem HasSymmetricInterlacingRoots.symm {P R : ℝ[X]} (h : HasSymmetricInterlacingRoots P R) :
    HasSymmetricInterlacingRoots R P :=
  ⟨h.2.1, h.1, by rcases h.2.2 with rfl | rfl | hPR | hRP <;> tauto⟩

private lemma pairwise_le_of_step {l : List ℝ}
    (hstep : ∀ k (hk : k + 1 < l.length), l[k] ≤ l[k + 1]) : l.Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hmono : ∀ n (hn : i + n < l.length), l[i] ≤ l[i + n] := fun n ↦ by
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih => intro hn; exact (ih (by omega)).trans (hstep (i + n) hn)
  simpa [Nat.add_sub_of_le hij.le] using hmono (j - i) (by omega)

private lemma ListInterlaces.pairwise_left {l₁ l₂ : List ℝ} (h : ListInterlaces l₁ l₂) :
    l₁.Pairwise (· ≤ ·) :=
  pairwise_le_of_step fun k hk ↦ by
    have hk₂ : k < l₂.length := by rcases h.1 with hlen | hlen <;> omega
    exact (h.2.1 k (by omega) hk₂).trans (h.2.2 k hk₂ hk)

private lemma ListInterlaces.pairwise_right {l₁ l₂ : List ℝ} (h : ListInterlaces l₁ l₂) :
    l₂.Pairwise (· ≤ ·) :=
  pairwise_le_of_step fun k hk ↦ by
    have hk₁ : k + 1 < l₁.length := by rcases h.1 with hlen | hlen <;> omega
    exact (h.2.2 k (by omega) hk₁).trans (h.2.1 (k + 1) hk₁ hk)

private lemma multiset_sort_coe_of_pairwise {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) :
    (l : Multiset ℝ).sort (· ≤ ·) = l := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm)
    (Multiset.pairwise_sort (l : Multiset ℝ) (· ≤ ·)) hl ?_
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq]

private lemma reverse_roots_sort_le_eq_sortedRootsDesc (f : ℝ[X]) :
    (f.roots.sort (· ≤ ·)).reverse = f.sortedRootsDesc := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
    ?_ (pairwise_ge_sortedRootsDesc f) ?_
  · simpa using (Multiset.pairwise_sort f.roots (· ≤ ·)).reverse
  · rw [← Multiset.coe_eq_coe, Multiset.coe_reverse, Multiset.sort_eq, coe_sortedRootsDesc]

private lemma roots_sort_le_eq_reverse_sortedRootsDesc (f : ℝ[X]) :
    f.roots.sort (· ≤ ·) = f.sortedRootsDesc.reverse := by
  rw [← reverse_roots_sort_le_eq_sortedRootsDesc, List.reverse_reverse]

private lemma listInterlaces_roots_iff_hasInterlacingRoots {P R : ℝ[X]} :
    ListInterlaces (P.roots.sort (· ≤ ·)) (R.roots.sort (· ≤ ·)) ∨
      ListInterlaces (R.roots.sort (· ≤ ·)) (P.roots.sort (· ≤ ·)) ↔
      P.HasInterlacingRoots R ∨ R.HasInterlacingRoots P := by
  have haux : ∀ f g : ℝ[X],
      ListInterlaces (f.roots.sort (· ≤ ·)) (g.roots.sort (· ≤ ·)) →
        f.HasInterlacingRoots g ∨ g.HasInterlacingRoots f := fun f g h ↦ by
    rw [roots_sort_le_eq_reverse_sortedRootsDesc f,
      roots_sort_le_eq_reverse_sortedRootsDesc g] at h
    rcases h with ⟨hlen, h1, h2⟩
    simp only [List.length_reverse] at hlen h1 h2
    rcases hlen with heq | hsucc
    · refine Or.inl ⟨Or.inl heq.symm, fun i hi hi' ↦ ?_, fun i hi hi' ↦ ?_⟩
      · have := h1 (f.sortedRootsDesc.length - 1 - i) (by omega) (by omega)
        have hidx1 : f.sortedRootsDesc.length - 1 - (f.sortedRootsDesc.length - 1 - i) = i := by
          omega
        have hidx2 : g.sortedRootsDesc.length - 1 - (f.sortedRootsDesc.length - 1 - i) = i := by
          omega
        simpa only [List.getElem_reverse, hidx1, hidx2] using this
      · have := h2 (f.sortedRootsDesc.length - 2 - i) (by omega) (by omega)
        have hidx1 : g.sortedRootsDesc.length - 1 - (f.sortedRootsDesc.length - 2 - i) = i + 1 := by
          omega
        have hidx2 : f.sortedRootsDesc.length - 1 - (f.sortedRootsDesc.length - 2 - i + 1) = i := by
          omega
        simpa only [List.getElem_reverse, hidx1, hidx2] using this
    · refine Or.inr ⟨Or.inr hsucc, fun i hi hi' ↦ ?_, fun i hi hi' ↦ ?_⟩
      · have := h2 (g.sortedRootsDesc.length - 1 - i) (by omega) (by omega)
        have hidx1 : g.sortedRootsDesc.length - 1 - (g.sortedRootsDesc.length - 1 - i) = i := by
          omega
        have hidx2 : f.sortedRootsDesc.length - 1 - (g.sortedRootsDesc.length - 1 - i + 1) = i := by
          omega
        simpa only [List.getElem_reverse, hidx1, hidx2] using this
      · have := h1 (g.sortedRootsDesc.length - 1 - i) (by omega) (by omega)
        have hidx1 : f.sortedRootsDesc.length - 1 - (g.sortedRootsDesc.length - 1 - i) = i + 1 := by
          omega
        have hidx2 : g.sortedRootsDesc.length - 1 - (g.sortedRootsDesc.length - 1 - i) = i := by
          omega
        simpa only [List.getElem_reverse, hidx1, hidx2] using this
  have hrev : ∀ f g : ℝ[X], f.HasInterlacingRoots g →
      ListInterlaces (f.roots.sort (· ≤ ·)) (g.roots.sort (· ≤ ·)) ∨
        ListInterlaces (g.roots.sort (· ≤ ·)) (f.roots.sort (· ≤ ·)) := fun f g h ↦ by
    rw [roots_sort_le_eq_reverse_sortedRootsDesc f,
      roots_sort_le_eq_reverse_sortedRootsDesc g]
    rcases h with ⟨hlen, h1, h2⟩
    rcases hlen with heq | hsucc
    · refine Or.inl ⟨Or.inl (by simp [heq]), fun i hi hi' ↦ ?_, fun i hi hi' ↦ ?_⟩
      · simp only [List.length_reverse] at hi hi'
        have := h1 (f.sortedRootsDesc.length - 1 - i) (by omega) (by omega)
        have hidx : g.sortedRootsDesc.length - 1 - i = f.sortedRootsDesc.length - 1 - i := by
          omega
        simpa only [List.getElem_reverse, hidx] using this
      · simp only [List.length_reverse] at hi hi'
        have := h2 (f.sortedRootsDesc.length - 2 - i) (by omega) (by omega)
        have hidx1 : g.sortedRootsDesc.length - 1 - i = f.sortedRootsDesc.length - 2 - i + 1 := by
          omega
        have hidx2 : f.sortedRootsDesc.length - 1 - (i + 1) = f.sortedRootsDesc.length - 2 - i := by
          omega
        simpa only [List.getElem_reverse, hidx1, hidx2] using this
    · refine Or.inr ⟨Or.inr (by simp [hsucc]), fun i hi hi' ↦ ?_, fun i hi hi' ↦ ?_⟩
      · simp only [List.length_reverse] at hi hi'
        have := h2 (f.sortedRootsDesc.length - 1 - i) (by omega) (by omega)
        have hidx1 : g.sortedRootsDesc.length - 1 - i = f.sortedRootsDesc.length - 1 - i + 1 := by
          omega
        simpa only [List.getElem_reverse, hidx1] using this
      · simp only [List.length_reverse] at hi hi'
        have := h1 (f.sortedRootsDesc.length - 1 - i) (by omega) (by omega)
        have hidx2 : g.sortedRootsDesc.length - 1 - (i + 1) = f.sortedRootsDesc.length - 1 - i := by
          omega
        simpa only [List.getElem_reverse, hidx2] using this
  exact ⟨fun h ↦ h.elim (haux P R) fun hRP ↦ (haux R P hRP).symm,
    fun h ↦ h.elim (hrev P R) fun hRP ↦ (hrev R P hRP).symm⟩

/-- **Obreschkoff's Theorem** (full symmetric equivalence): two polynomials `P, R ∈ ℝ[X]` have
symmetrically interlacing roots if and only if every real linear combination `a P + b R` is real
hyperbolic. -/
theorem hasSymmetricInterlacingRoots_iff_splits_linearCombination {P R : ℝ[X]} :
    HasSymmetricInterlacingRoots P R ↔
      ∀ a b : ℝ, IsRealHyperbolic (C a * P + C b * R) := by
  rw [hasSymmetricInterlacingRoots_iff, listInterlaces_roots_iff_hasInterlacingRoots]
  refine ⟨fun ⟨hP, hR, h⟩ a b ↦ ?_, fun hcomb ↦ ?_⟩
  · by_cases hP0 : P = 0
    · subst hP0; simpa using isRealHyperbolic_C_mul b hR
    by_cases hR0 : R = 0
    · subst hR0; simpa using isRealHyperbolic_C_mul a hP
    rcases h with rfl | rfl | hPR | hRP
    · exact (hP0 rfl).elim
    · exact (hR0 rfl).elim
    · exact (splits_linearCombination_iff_hasInterlacingRoots_or hP0 hR0 hP hR).mpr (Or.inl hPR) a b
    · exact (splits_linearCombination_iff_hasInterlacingRoots_or hP0 hR0 hP hR).mpr (Or.inr hRP) a b
  · have hP : IsRealHyperbolic P := by simpa using hcomb 1 0
    have hR : IsRealHyperbolic R := by simpa using hcomb 0 1
    refine ⟨hP, hR, ?_⟩
    by_cases hP0 : P = 0
    · exact Or.inl hP0
    by_cases hR0 : R = 0
    · exact Or.inr (Or.inl hR0)
    exact Or.inr (Or.inr
      ((splits_linearCombination_iff_hasInterlacingRoots_or hP0 hR0 hP hR).mp hcomb))

/-- **Obreschkoff's Theorem** (forward linear combination direction). -/
theorem HasSymmetricInterlacingRoots.splits_linearCombination {P R : ℝ[X]}
    (h : HasSymmetricInterlacingRoots P R) (a b : ℝ) :
    IsRealHyperbolic (C a * P + C b * R) :=
  hasSymmetricInterlacingRoots_iff_splits_linearCombination.mp h a b

/-- Constructor for `HasSymmetricInterlacingRoots` from explicit linear factorizations with
interlacing root lists. -/
theorem hasSymmetricInterlacingRoots_of_eq_prod {P R : ℝ[X]} {cP cR : ℝ} {lP lR : List ℝ}
    (hcP : cP ≠ 0) (hcR : cR ≠ 0)
    (hP : P = C cP * (lP.map (X - C ·)).prod)
    (hR : R = C cR * (lR.map (X - C ·)).prod)
    (hinter : ListInterlaces lP lR) : HasSymmetricInterlacingRoots P R := by
  have haux : ∀ (f : ℝ[X]) (c : ℝ) (l : List ℝ), c ≠ 0 → f = C c * (l.map (X - C ·)).prod →
      IsRealHyperbolic f ∧ f.roots = (l : Multiset ℝ) := fun f c l hc hf ↦
    ⟨hf ▸ isRealHyperbolic_C_mul c (Splits.listProd fun q hq ↦ by
        obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq; exact isRealHyperbolic_X_sub_C r),
      by rw [hf, ← Multiset.prod_coe, ← Multiset.map_coe, roots_C_mul _ hc,
        roots_multiset_prod_X_sub_C]⟩
  obtain ⟨hP_hyp, hrootsP⟩ := haux P cP lP hcP hP
  obtain ⟨hR_hyp, hrootsR⟩ := haux R cR lR hcR hR
  refine ⟨hP_hyp, hR_hyp, Or.inr (Or.inr (Or.inl ?_))⟩
  rw [hrootsP, hrootsR, multiset_sort_coe_of_pairwise hinter.pairwise_left,
    multiset_sort_coe_of_pairwise hinter.pairwise_right]
  exact hinter

/-- Constructor for `HasSymmetricInterlacingRoots` when `P` has `m + 1` simple roots and `R` has
`m` simple roots that strictly interlace (`α i < β i < α (i + 1)`). -/
theorem hasSymmetricInterlacingRoots_of_strictlyInterlacing {m : ℕ} {P R : ℝ[X]} {cP cR : ℝ}
    {α : Fin (m + 1) → ℝ} {β : Fin m → ℝ}
    (hcP : cP ≠ 0) (hcR : cR ≠ 0)
    (hP : P = C cP * ∏ i : Fin (m + 1), (X - C (α i)))
    (hR : R = C cR * ∏ i : Fin m, (X - C (β i)))
    (hinter : ∀ i : Fin m, α i.castSucc < β i ∧ β i < α i.succ) :
    HasSymmetricInterlacingRoots P R := by
  refine hasSymmetricInterlacingRoots_of_eq_prod hcP hcR (lP := List.ofFn α) (lR := List.ofFn β)
    (by rw [hP, List.map_ofFn, List.prod_ofFn]; rfl)
    (by rw [hR, List.map_ofFn, List.prod_ofFn]; rfl)
    ⟨Or.inr (by simp), fun i h₁ h₂ ↦ ?_, fun i h₂ h₁ ↦ ?_⟩
  · simp only [List.length_ofFn] at h₁ h₂
    rw [List.getElem_ofFn, List.getElem_ofFn]; exact (hinter ⟨i, h₂⟩).1.le
  · simp only [List.length_ofFn] at h₁ h₂
    rw [List.getElem_ofFn, List.getElem_ofFn]; exact (hinter ⟨i, h₂⟩).2.le

/-- `X ^ 2 - 1` and `1` do not have symmetrically interlacing roots (non-tautology witness). -/
theorem not_hasSymmetricInterlacingRoots_X_sq_sub_one_one :
    ¬ HasSymmetricInterlacingRoots (X ^ 2 - 1) 1 := by
  intro h
  have hcomb := h.splits_linearCombination 1 2
  have heq : C 1 * (X ^ 2 - 1) + C 2 * (1 : ℝ[X]) = X ^ 2 + 1 := by
    simp only [C_1, one_mul, mul_one, C_ofNat]; ring
  rw [heq] at hcomb
  exact not_isRealHyperbolic_X_sq_add_one hcomb

/-- The rank-at-most-two linear operator `f ↦ α(f) P + β(f) R` on `ℝ[X]` associated to linear
functionals `α, β : ℝ[X] →ₗ[ℝ] ℝ` and polynomials `P, R ∈ ℝ[X]`. -/
noncomputable def rankTwoOp (α β : ℝ[X] →ₗ[ℝ] ℝ) (P R : ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  α.smulRight P + β.smulRight R

theorem rankTwoOp_def (α β : ℝ[X] →ₗ[ℝ] ℝ) (P R : ℝ[X]) :
    rankTwoOp α β P R = α.smulRight P + β.smulRight R := rfl

/-- Evaluating `rankTwoOp α β P R` at `f` yields `α(f) • P + β(f) • R`. -/
@[simp, grind =] theorem rankTwoOp_apply (α β : ℝ[X] →ₗ[ℝ] ℝ) (P R f : ℝ[X]) :
    rankTwoOp α β P R f = α f • P + β f • R :=
  rfl

/-- The range of `rankTwoOp α β P R` has `ℝ`-dimension at most `2`. -/
theorem finrank_range_rankTwoOp_le_two (α β : ℝ[X] →ₗ[ℝ] ℝ) (P R : ℝ[X]) :
    Module.finrank ℝ (LinearMap.range (rankTwoOp α β P R)) ≤ 2 := by
  let ψ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ[X] :=
    { toFun := fun u ↦ u 0 • P + u 1 • R
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := fun c u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  let φ : ℝ[X] →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun f ↦ ![α f, β f]
      map_add' := fun f g ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c f ↦ by
        ext i
        fin_cases i <;> simp }
  have hcomp : rankTwoOp α β P R = ψ ∘ₗ φ := by
    ext f
    simp [ψ, φ]
  rw [hcomp]
  calc
    Module.finrank ℝ (LinearMap.range (ψ ∘ₗ φ)) ≤ Module.finrank ℝ (LinearMap.range ψ) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range φ ψ)
    _ ≤ Module.finrank ℝ (Fin 2 → ℝ) := LinearMap.finrank_range_le ψ
    _ = 2 := Module.finrank_fin_fun ℝ

/-- Every operator `rankTwoOp α β P R` built from polynomials `P, R` with symmetrically
interlacing roots is a hyperbolicity preserver, unconditionally by Obreschkoff's theorem. -/
theorem isHyperbolicityPreserver_rankTwoOp (α β : ℝ[X] →ₗ[ℝ] ℝ) {P R : ℝ[X]}
    (hPR : HasSymmetricInterlacingRoots P R) :
    IsHyperbolicityPreserver (rankTwoOp α β P R) := fun f _ ↦ by
  simpa only [rankTwoOp_apply, smul_eq_C_mul] using hPR.splits_linearCombination (α f) (β f)

/-- A linear operator `T : ℝ[X] →ₗ[ℝ] ℝ[X]` is a rank-at-most-two interlacing operator if it has
the form `f ↦ α(f) P + β(f) R` for linear functionals `α, β` and polynomials `P, R` with
symmetrically interlacing roots. -/
def IsRankAtMostTwoInterlacingOp (T : ℝ[X] →ₗ[ℝ] ℝ[X]) : Prop :=
  ∃ (α β : ℝ[X] →ₗ[ℝ] ℝ) (P R : ℝ[X]), HasSymmetricInterlacingRoots P R ∧ T = rankTwoOp α β P R

theorem isRankAtMostTwoInterlacingOp_def (T : ℝ[X] →ₗ[ℝ] ℝ[X]) :
    IsRankAtMostTwoInterlacingOp T =
      (∃ (α β : ℝ[X] →ₗ[ℝ] ℝ) (P R : ℝ[X]),
        HasSymmetricInterlacingRoots P R ∧ T = rankTwoOp α β P R) := rfl

@[simp, grind =] theorem isRankAtMostTwoInterlacingOp_iff {T : ℝ[X] →ₗ[ℝ] ℝ[X]} :
    IsRankAtMostTwoInterlacingOp T ↔
      ∃ (α β : ℝ[X] →ₗ[ℝ] ℝ) (P R : ℝ[X]),
        HasSymmetricInterlacingRoots P R ∧ T = rankTwoOp α β P R := Iff.rfl

/-- Every rank-at-most-two interlacing operator has range of `ℝ`-dimension at most `2`. -/
theorem finrank_range_le_two_of_isRankAtMostTwoInterlacingOp {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hT : IsRankAtMostTwoInterlacingOp T) :
    Module.finrank ℝ (LinearMap.range T) ≤ 2 := by
  obtain ⟨α, β, P, R, -, rfl⟩ := hT
  exact finrank_range_rankTwoOp_le_two α β P R

/-- Every rank-at-most-two interlacing operator has cardinal `ℝ`-rank at most `2`. -/
theorem rank_range_le_two_of_isRankAtMostTwoInterlacingOp {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hT : IsRankAtMostTwoInterlacingOp T) :
    Module.rank ℝ (LinearMap.range T) ≤ 2 := by
  obtain ⟨α, β, P, R, -, rfl⟩ := hT
  let ψ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ[X] :=
    { toFun := fun u ↦ u 0 • P + u 1 • R
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  let φ : ℝ[X] →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun f ↦ ![α f, β f]
      map_add' := fun f g ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c f ↦ by ext i; fin_cases i <;> simp }
  have hcomp : rankTwoOp α β P R = ψ ∘ₗ φ := by ext f; simp [ψ, φ]
  rw [hcomp]
  calc
    Module.rank ℝ (LinearMap.range (ψ ∘ₗ φ)) ≤ Module.rank ℝ (LinearMap.range ψ) :=
      Submodule.rank_mono (LinearMap.range_comp_le_range φ ψ)
    _ ≤ Module.rank ℝ (Fin 2 → ℝ) := rank_range_le ψ
    _ = 2 := by simp

/-- Every rank-at-most-two interlacing operator preserves hyperbolicity (base case (under standard
  Lean axioms) of
the Borcea–Brändén classification). -/
theorem isHyperbolicityPreserver_of_isRankAtMostTwoInterlacingOp {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hT : IsRankAtMostTwoInterlacingOp T) :
    IsHyperbolicityPreserver T := by
  obtain ⟨α, β, P, R, hPR, rfl⟩ := hT
  exact isHyperbolicityPreserver_rankTwoOp α β hPR

/-- Converse failure for rank-two operators: if `P` and `R` do not have symmetrically interlacing
roots and `(c₀, c₁) ↦ (α (C c₀ + C c₁ * X), β (C c₀ + C c₁ * X))` is surjective onto `ℝ × ℝ`,
then `rankTwoOp α β P R` is NOT a hyperbolicity preserver. -/
theorem not_isHyperbolicityPreserver_of_not_hasSymmetricInterlacingRoots
    {α β : ℝ[X] →ₗ[ℝ] ℝ} {P R : ℝ[X]}
    (hPR : ¬ HasSymmetricInterlacingRoots P R)
    (hsurj : Function.Surjective fun c : ℝ × ℝ ↦
      (α (C c.1 + C c.2 * X), β (C c.1 + C c.2 * X))) :
    ¬ IsHyperbolicityPreserver (rankTwoOp α β P R) := by
  intro hpres
  apply hPR
  rw [hasSymmetricInterlacingRoots_iff_splits_linearCombination]
  intro a b
  obtain ⟨⟨c₀, c₁⟩, hc⟩ := hsurj (a, b)
  have hdeg : (C c₀ + C c₁ * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le c₁ X).trans (by simp)))
  have himg := hpres (C c₀ + C c₁ * X) (isRealHyperbolic_of_natDegree_le_one hdeg)
  have ha : α (C c₀ + C c₁ * X) = a := congrArg Prod.fst hc
  have hb : β (C c₀ + C c₁ * X) = b := congrArg Prod.snd hc
  simpa only [rankTwoOp_apply, ha, hb, smul_eq_C_mul] using himg

/-- Hypothesis-sharpness witness for rank-two operators: the real hyperbolic polynomials
`X ^ 2 - 1` and `1` do not interlace, and the rank-two operator
`f ↦ f.coeff 0 • (X ^ 2 - 1) + f.coeff 1 • 1` is NOT a hyperbolicity preserver
(it maps the real hyperbolic linear polynomial `2 * X + 1` to `X ^ 2 + 1`). -/
theorem not_isHyperbolicityPreserver_rankTwoOp_X_sq_sub_one :
    ¬ IsHyperbolicityPreserver (rankTwoOp (lcoeff ℝ 0) (lcoeff ℝ 1) (X ^ 2 - 1) 1) := by
  refine not_isHyperbolicityPreserver_of_not_hasSymmetricInterlacingRoots
    not_hasSymmetricInterlacingRoots_X_sq_sub_one_one fun ⟨a, b⟩ ↦ ⟨(a, b), ?_⟩
  ext <;> simp [coeff_X]

end Polynomial

