module

public import PaperLib.RingTheory.FilteredAlgebra.Basic.Degree
public import PaperLib.RingTheory.FilteredAlgebra.Basic.Exhaustive
public import PaperLib.RingTheory.FilteredAlgebra.Basic.Lifting
public import PaperLib.RingTheory.WeylAlgebra.Simplicity

/-!
# The Multivariate Bernstein Filtration and Commutator Degree Drop

This module defines the multivariate Bernstein filtration `WeylAlgebra.bernsteinFiltration k σ` on
`WeylAlgebra k σ` (`ℬ_m = (1 ⊔ span (generators k σ)) ^ m`), proves its generator-power
characterization, ring-filtration structure, and exhaustivity over any commutative ring `k`, and
establishes the commutator degree drop by `2` (`WeylAlgebra.lie_mem_bernsteinFiltration_sub_two`,
`WeylAlgebra.hasCommutatorDegree_bernsteinFiltration`), making the Bernstein filtration an
almost-commutative filtration whose associated graded ring is commutative.

## Main declarations

- `WeylAlgebra.bernsteinFiltration`, `WeylAlgebra.bernsteinFiltration_def`,
  `WeylAlgebra.XMonomial_mul_DMonomial_mem_bernsteinFiltration`,
  `WeylAlgebra.X_mem_bernsteinFiltration_one`, `WeylAlgebra.D_mem_bernsteinFiltration_one`,
  `WeylAlgebra.bernsteinFiltration_mono`, `WeylAlgebra.monotone_bernsteinFiltration`,
  `WeylAlgebra.bernsteinFiltration_zero`, `WeylAlgebra.bernsteinFiltration_one`,
  `WeylAlgebra.bernsteinFiltration_eq_pow_generators`, `WeylAlgebra.bernsteinFiltration_mul_le`:
  multivariate Bernstein filtration and generator-power characterization.
- `WeylAlgebra.instGradedOneBernsteinFiltration`, `WeylAlgebra.instGradedMulBernsteinFiltration`,
  `WeylAlgebra.instGradedMonoidBernsteinFiltration`,
  `WeylAlgebra.instIsRingFiltrationBernsteinFiltration`,
  `WeylAlgebra.instIsExhaustiveBernsteinFiltration`: graded-monoid, ring-filtration, and
  exhaustivity instances.
- `WeylAlgebra.lie_eq_zero_of_bernsteinFiltration`,
  `WeylAlgebra.lie_mem_bernsteinFiltration_sub_two`,
  `WeylAlgebra.hasCommutatorDegree_bernsteinFiltration`,
  `WeylAlgebra.instIsAlmostCommutativeBernsteinFiltration`: commutator degree drop by `2` and
  almost-commutativity of the Bernstein filtration.
-/

public section

namespace WeylAlgebra

section BernsteinFiltrationRing

variable (k σ : Type*) [CommRing k]

/-- The `m`-th step `ℬ_m(k, σ)` of the multivariate Bernstein filtration on `WeylAlgebra k σ`,
spanned over `k` by all normally ordered monomials `XMonomial k α * DMonomial k β` of total weight
`(α.sum fun _ d ↦ d) + (β.sum fun _ d ↦ d) ≤ m`. -/
noncomputable def bernsteinFiltration (m : ℕ) : Submodule k (WeylAlgebra k σ) :=
  Submodule.span k {w | ∃ α β : σ →₀ ℕ,
    (α.sum fun _ d ↦ d) + (β.sum fun _ d ↦ d) ≤ m ∧ w = XMonomial k α * DMonomial k β}

/-- Definitional expansion of `WeylAlgebra.bernsteinFiltration`. -/
theorem bernsteinFiltration_def (m : ℕ) :
    bernsteinFiltration k σ m = Submodule.span k {w | ∃ α β : σ →₀ ℕ,
      (α.sum fun _ d ↦ d) + (β.sum fun _ d ↦ d) ≤ m ∧ w = XMonomial k α * DMonomial k β} := by rfl

variable {k σ}

/-- Any normally ordered monomial `XMonomial k α * DMonomial k β` of total weight at most `m`
belongs to `bernsteinFiltration k σ m`. -/
theorem XMonomial_mul_DMonomial_mem_bernsteinFiltration {α β : σ →₀ ℕ} {m : ℕ}
    (h : (α.sum fun _ d ↦ d) + (β.sum fun _ d ↦ d) ≤ m) :
    XMonomial k α * DMonomial k β ∈ bernsteinFiltration k σ m :=
  Submodule.subset_span ⟨α, β, h, rfl⟩

/-- Every coordinate generator `X k i` belongs to `bernsteinFiltration k σ 1`. -/
theorem X_mem_bernsteinFiltration_one (i : σ) : X k i ∈ bernsteinFiltration k σ 1 :=
  (show X k i = XMonomial k (Finsupp.single i 1) * DMonomial k 0 by simp) ▸
    XMonomial_mul_DMonomial_mem_bernsteinFiltration (by simp)

/-- Every differential generator `D k i` belongs to `bernsteinFiltration k σ 1`. -/
theorem D_mem_bernsteinFiltration_one (i : σ) : D k i ∈ bernsteinFiltration k σ 1 :=
  (show D k i = XMonomial k 0 * DMonomial k (Finsupp.single i 1) by simp) ▸
    XMonomial_mul_DMonomial_mem_bernsteinFiltration (by simp)

/-- Monotonicity of `bernsteinFiltration k σ`. -/
@[gcongr, mono]
theorem bernsteinFiltration_mono {m n : ℕ} (h : m ≤ n) :
    bernsteinFiltration k σ m ≤ bernsteinFiltration k σ n :=
  Submodule.span_mono fun _ ⟨α, β, hab, hw⟩ ↦ ⟨α, β, hab.trans h, hw⟩

/-- `bernsteinFiltration k σ` is monotone in the filtration degree `m : ℕ`. -/
theorem monotone_bernsteinFiltration : Monotone (bernsteinFiltration k σ) :=
  fun _ _ h ↦ bernsteinFiltration_mono h

private lemma finsupp_eq_zero_of_sum_eq_zero {α : σ →₀ ℕ} (h : (α.sum fun _ d ↦ d) = 0) :
    α = 0 := by
  ext i; change α i = 0; by_contra hi
  have hle : α i ≤ α.sum fun _ d ↦ d :=
    Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hi)
  omega

/-- Level `0` of `bernsteinFiltration k σ` is the scalar submodule `1`. -/
@[simp, grind =]
theorem bernsteinFiltration_zero : bernsteinFiltration k σ 0 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [bernsteinFiltration_def, Submodule.span_le]
    rintro _ ⟨α, β, h0, rfl⟩
    rw [finsupp_eq_zero_of_sum_eq_zero (α := α) (by omega),
      finsupp_eq_zero_of_sum_eq_zero (α := β) (by omega), XMonomial_zero, DMonomial_zero, mul_one]
    exact Submodule.one_le.mp le_rfl
  · rw [Submodule.one_le, show (1 : WeylAlgebra k σ) = XMonomial k 0 * DMonomial k 0 by simp]
    exact XMonomial_mul_DMonomial_mem_bernsteinFiltration (by simp)

private lemma pow_mem_submodule_pow {S : Submodule k (WeylAlgebra k σ)} {w : WeylAlgebra k σ}
    (hw : w ∈ S) (d : ℕ) : w ^ d ∈ S ^ d := by
  induction d with
  | zero => rw [pow_zero, pow_zero]; exact Submodule.one_le.mp le_rfl
  | succ d ih => rw [pow_succ, pow_succ]; exact Submodule.mul_mem_mul ih hw

private lemma monomial_mem_pow_generators (M : (σ →₀ ℕ) → WeylAlgebra k σ) (g : σ → WeylAlgebra k σ)
    (h0 : M 0 = 1) (hadd : ∀ α β, M (α + β) = M α * M β)
    (hsingle : ∀ i d, M (Finsupp.single i d) = g i ^ d)
    (hg : ∀ i, g i ∈ generators k σ) (α : σ →₀ ℕ) :
    M α ∈ (1 ⊔ Submodule.span k (generators k σ)) ^ (α.sum fun _ d ↦ d) := by
  classical
  induction α using Finsupp.induction with
  | zero => rw [h0, Finsupp.sum_zero_index, pow_zero]; exact Submodule.one_le.mp le_rfl
  | single_add i d α _ _ ih =>
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
      pow_add, hadd, hsingle]
    exact Submodule.mul_mem_mul
      (pow_mem_submodule_pow (Submodule.mem_sup_right (Submodule.subset_span (hg i))) d) ih

private lemma pow_generators_mono {m n : ℕ} (h : m ≤ n) :
    ((1 : Submodule k (WeylAlgebra k σ)) ⊔ Submodule.span k (generators k σ)) ^ m ≤
      (1 ⊔ Submodule.span k (generators k σ)) ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; clear h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, pow_succ]
    exact ih.trans fun x hx ↦ by
      simpa only [mul_one] using Submodule.mul_mem_mul hx
        (Submodule.mem_sup_left (Submodule.one_le.mp le_rfl))

private lemma sum_add_single_one (α : σ →₀ ℕ) (i : σ) :
    ((α + Finsupp.single i 1).sum fun _ d ↦ d) = (α.sum fun _ d ↦ d) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]

private lemma sum_sub_single_one_le (α : σ →₀ ℕ) (i : σ) :
    ((α - Finsupp.single i 1).sum fun _ d ↦ d) ≤ α.sum fun _ d ↦ d := by
  classical
  have hsub : (α - Finsupp.single i 1).support ⊆ α.support := fun j hj ↦ by
    have hj' := Finsupp.mem_support_iff.mp hj; rw [Finsupp.tsub_apply] at hj'
    exact Finsupp.mem_support_iff.mpr (by omega)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _).trans
    (Finset.sum_le_sum fun j _ ↦ by rw [Finsupp.tsub_apply]; exact Nat.sub_le _ _)

private lemma D_mul_XMonomial_mem_bernsteinFiltration (i : σ) (α β : σ →₀ ℕ) {m : ℕ}
    (h : (α.sum fun _ d ↦ d) + (β.sum fun _ d ↦ d) ≤ m) :
    D k i * (XMonomial k α * DMonomial k β) ∈ bernsteinFiltration k σ (m + 1) := by
  have hsub := sum_sub_single_one_le α i; have hadd := sum_add_single_one β i
  have hcomm : D k i * XMonomial k α =
      XMonomial k α * D k i + (α i : k) • XMonomial k (α - Finsupp.single i 1) := by
    conv_lhs => rw [show XMonomial k α = ofMvPolynomialX k σ (MvPolynomial.monomial α 1) by simp]
    rw [D_mul_ofMvPolynomialX, MvPolynomial.pderiv_monomial, one_mul,
      ofMvPolynomialX_monomial, ofMvPolynomialX_monomial, one_smul]
  rw [← mul_assoc, hcomm, add_mul, mul_assoc,
    show D k i * DMonomial k β = DMonomial k (β + Finsupp.single i 1) by
      rw [add_comm, DMonomial_add, DMonomial_single, pow_one], smul_mul_assoc]
  exact Submodule.add_mem _ (XMonomial_mul_DMonomial_mem_bernsteinFiltration (by omega))
    (Submodule.smul_mem _ _ (XMonomial_mul_DMonomial_mem_bernsteinFiltration (by omega)))

private lemma gen_mul_mem_bernsteinFiltration_succ {g w : WeylAlgebra k σ} {m : ℕ}
    (hg : g ∈ (1 : Submodule k (WeylAlgebra k σ)) ⊔ Submodule.span k (generators k σ))
    (hw : w ∈ bernsteinFiltration k σ m) :
    g * w ∈ bernsteinFiltration k σ (m + 1) := by
  rcases Submodule.mem_sup.mp hg with ⟨_, hg₁, g₂, hg₂, rfl⟩
  rcases Submodule.mem_one.mp hg₁ with ⟨r, rfl⟩
  rw [add_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.add_mem _ (bernsteinFiltration_mono (Nat.le_succ m) (Submodule.smul_mem _ r hw))
    (Submodule.span_induction (p := fun u _ ↦ u * w ∈ bernsteinFiltration k σ (m + 1)) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
      (fun c _ _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hg₂)
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · refine Submodule.span_induction (p := fun v _ ↦ X k i * v ∈ bernsteinFiltration k σ (m + 1))
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c _ _ hv ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hv) hw
    rintro _ ⟨α, β, hab, rfl⟩
    have hadd := sum_add_single_one α i
    rw [← mul_assoc, show X k i * XMonomial k α = XMonomial k (α + Finsupp.single i 1) by
      rw [add_comm, XMonomial_add, XMonomial_single, pow_one]]
    exact XMonomial_mul_DMonomial_mem_bernsteinFiltration (by omega)
  · refine Submodule.span_induction (p := fun v _ ↦ D k i * v ∈ bernsteinFiltration k σ (m + 1))
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c _ _ hv ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hv) hw
    rintro _ ⟨α, β, hab, rfl⟩
    exact D_mul_XMonomial_mem_bernsteinFiltration i α β hab

/-- Word-power characterization of `bernsteinFiltration`: step `m` equals the `m`-th power of
`1 ⊔ Submodule.span k (generators k σ)`. -/
theorem bernsteinFiltration_eq_pow_generators (m : ℕ) :
    bernsteinFiltration k σ m = (1 ⊔ Submodule.span k (generators k σ)) ^ m := by
  refine le_antisymm ?_ ?_
  · rw [bernsteinFiltration_def, Submodule.span_le]
    rintro _ ⟨α, β, hab, rfl⟩
    refine pow_generators_mono hab ?_; rw [pow_add]
    exact Submodule.mul_mem_mul
      (monomial_mem_pow_generators (XMonomial k) (X k) (XMonomial_zero k) (XMonomial_add (k := k))
        (XMonomial_single (k := k)) X_mem_generators α)
      (monomial_mem_pow_generators (DMonomial k) (D k) (DMonomial_zero k) (DMonomial_add (k := k))
        (DMonomial_single (k := k)) D_mem_generators β)
  · induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Submodule.mul_le]
      exact fun _ hg _ hw ↦ gen_mul_mem_bernsteinFiltration_succ hg (ih hw)

/-- Step `1` of `bernsteinFiltration k σ` equals `1 ⊔ Submodule.span k (generators k σ)`. -/
theorem bernsteinFiltration_one :
    bernsteinFiltration k σ 1 = 1 ⊔ Submodule.span k (generators k σ) := by
  rw [bernsteinFiltration_eq_pow_generators, pow_one]

/-- Multiplicativity of `bernsteinFiltration`: `ℬ_p * ℬ_q ≤ ℬ_{p + q}`. -/
theorem bernsteinFiltration_mul_le (p q : ℕ) :
    bernsteinFiltration k σ p * bernsteinFiltration k σ q ≤ bernsteinFiltration k σ (p + q) := by
  rw [bernsteinFiltration_eq_pow_generators, bernsteinFiltration_eq_pow_generators,
    bernsteinFiltration_eq_pow_generators, ← pow_add]

/-- Graded-one instance on `bernsteinFiltration k σ`. -/
instance instGradedOneBernsteinFiltration : SetLike.GradedOne (bernsteinFiltration k σ) where
  one_mem := by rw [bernsteinFiltration_zero]; exact Submodule.one_le.mp le_rfl

/-- Graded-multiplication instance on `bernsteinFiltration k σ`. -/
instance instGradedMulBernsteinFiltration : SetLike.GradedMul (bernsteinFiltration k σ) where
  mul_mem {i j _ _} hx hy := bernsteinFiltration_mul_le i j (Submodule.mul_mem_mul hx hy)

/-- `SetLike.GradedMonoid` instance on `bernsteinFiltration k σ`. -/
instance instGradedMonoidBernsteinFiltration : SetLike.GradedMonoid (bernsteinFiltration k σ) where

/-- `IsRingFiltration` instance on `bernsteinFiltration k σ` with `Algebra.Filtration.prev`. -/
instance instIsRingFiltrationBernsteinFiltration :
    IsRingFiltration (bernsteinFiltration k σ)
      (Algebra.Filtration.prev (bernsteinFiltration k σ)) :=
  Algebra.Filtration.isRingFiltration monotone_bernsteinFiltration

/-- Exhaustivity of `bernsteinFiltration k σ` over any commutative ring `k`. -/
instance instIsExhaustiveBernsteinFiltration :
    Algebra.Filtration.IsExhaustive (bernsteinFiltration k σ) := by
  refine (Algebra.Filtration.isExhaustive_iff_forall_exists_mem
    monotone_bernsteinFiltration).mpr fun w ↦ ?_
  obtain ⟨c, rfl⟩ := pbwLinearMap_surjective k σ w
  induction c using MvPolynomial.induction_on' with
  | monomial β p =>
    induction p using MvPolynomial.induction_on' with
    | monomial α r =>
      refine ⟨(α.sum fun _ d ↦ d) + (β.sum fun _ d ↦ d), ?_⟩
      rw [pbwLinearMap_monomial, ofMvPolynomialX_monomial, Algebra.smul_mul_assoc]
      exact Submodule.smul_mem _ r (XMonomial_mul_DMonomial_mem_bernsteinFiltration le_rfl)
    | add _ _ ih₁ ih₂ =>
      obtain ⟨m₁, hm₁⟩ := ih₁; obtain ⟨m₂, hm₂⟩ := ih₂
      refine ⟨max m₁ m₂, ?_⟩
      rw [map_add (MvPolynomial.monomial β), map_add]
      exact Submodule.add_mem _ (bernsteinFiltration_mono (le_max_left _ _) hm₁)
        (bernsteinFiltration_mono (le_max_right _ _) hm₂)
  | add _ _ ih₁ ih₂ =>
    obtain ⟨m₁, hm₁⟩ := ih₁; obtain ⟨m₂, hm₂⟩ := ih₂
    refine ⟨max m₁ m₂, ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (bernsteinFiltration_mono (le_max_left _ _) hm₁)
      (bernsteinFiltration_mono (le_max_right _ _) hm₂)

end BernsteinFiltrationRing

section CommutatorDrop

variable {k σ : Type*} [CommRing k]
private lemma lie_generators_mem_zero {g h : WeylAlgebra k σ}
    (hg : g ∈ generators k σ) (hh : h ∈ generators k σ) :
    ⁅g, h⁆ ∈ bernsteinFiltration k σ 0 := by
  rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hh with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [Ring.lie_def, X_mul_X i j, sub_self]; exact zero_mem _
  · rcases eq_or_ne i j with rfl | hij
    · rw [Ring.lie_def, D_mul_X_self, sub_add_cancel_left, bernsteinFiltration_zero]
      exact neg_mem (Submodule.one_le.mp le_rfl)
    · rw [Ring.lie_def, D_mul_X_of_ne hij.symm, sub_self]; exact zero_mem _
  · rcases eq_or_ne i j with rfl | hij
    · rw [Ring.lie_def, D_mul_X_sub_X_mul_D_self, bernsteinFiltration_zero]
      exact Submodule.one_le.mp le_rfl
    · rw [Ring.lie_def, D_mul_X_of_ne hij, sub_self]; exact zero_mem _
  · rw [Ring.lie_def, D_mul_D i j, sub_self]; exact zero_mem _

private lemma lie_step_one_step_one {g h : WeylAlgebra k σ}
    (hg : g ∈ bernsteinFiltration k σ 1) (hh : h ∈ bernsteinFiltration k σ 1) :
    ⁅g, h⁆ ∈ bernsteinFiltration k σ 0 := by
  rw [bernsteinFiltration_one, Submodule.mem_sup] at hg hh
  rcases hg with ⟨g₁, hg₁, g₂, hg₂, rfl⟩; rcases hh with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
  rcases Submodule.mem_one.mp hg₁ with ⟨r, rfl⟩; rcases Submodule.mem_one.mp hh₁ with ⟨s, rfl⟩
  have hexp : ⁅algebraMap k (WeylAlgebra k σ) r + g₂,
      algebraMap k (WeylAlgebra k σ) s + h₂⁆ = ⁅g₂, h₂⁆ := by
    have hl1 := Algebra.commutes r (algebraMap k (WeylAlgebra k σ) s)
    have hl2 := Algebra.commutes r h₂; have hr := (Algebra.commutes s g₂).symm
    simp only [Ring.lie_def, add_mul, mul_add, hl1, hl2, hr]; abel
  rw [hexp]
  refine Submodule.span_induction (p := fun u _ ↦ ⁅u, h₂⁆ ∈ bernsteinFiltration k σ 0) ?_
    (by simp [Ring.lie_def])
    (fun u₁ u₂ _ _ ih₁ ih₂ ↦ (show ⁅u₁ + u₂, h₂⁆ = ⁅u₁, h₂⁆ + ⁅u₂, h₂⁆ by
      simp only [Ring.lie_def, add_mul, mul_add]; abel) ▸ add_mem ih₁ ih₂)
    (fun c u _ ih ↦ (show ⁅c • u, h₂⁆ = c • ⁅u, h₂⁆ by
      simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]) ▸
      Submodule.smul_mem _ c ih) hg₂
  intro u hu
  exact Submodule.span_induction (p := fun v _ ↦ ⁅u, v⁆ ∈ bernsteinFiltration k σ 0)
    (fun _ hv ↦ lie_generators_mem_zero hu hv) (by simp [Ring.lie_def])
    (fun v₁ v₂ _ _ ih₁ ih₂ ↦ (show ⁅u, v₁ + v₂⁆ = ⁅u, v₁⁆ + ⁅u, v₂⁆ by
      simp only [Ring.lie_def, mul_add, add_mul]; abel) ▸ add_mem ih₁ ih₂)
    (fun c v _ ih ↦ (show ⁅u, c • v⁆ = c • ⁅u, v⁆ by
      simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]) ▸
      Submodule.smul_mem _ c ih) hh₂

/-- Commutator vanishing when `p = 0`, `q = 0`, or `p + q ≤ 1`: elements of `ℬ_p` and `ℬ_q`
commute. -/
theorem lie_eq_zero_of_bernsteinFiltration {p q : ℕ} (hpq : p = 0 ∨ q = 0 ∨ p + q ≤ 1)
    {u v : WeylAlgebra k σ} (hu : u ∈ bernsteinFiltration k σ p)
    (hv : v ∈ bernsteinFiltration k σ q) : ⁅u, v⁆ = 0 := by
  have h0 : p = 0 ∨ q = 0 := by omega
  rcases h0 with rfl | rfl
  · rcases Submodule.mem_one.mp (bernsteinFiltration_zero (k := k) (σ := σ) ▸ hu) with ⟨r, rfl⟩
    rw [Ring.lie_def, Algebra.commutes, sub_self]
  · rcases Submodule.mem_one.mp (bernsteinFiltration_zero (k := k) (σ := σ) ▸ hv) with ⟨r, rfl⟩
    rw [Ring.lie_def, ← Algebra.commutes, sub_self]

/-- Commutator degree drop by `2`: if `u ∈ bernsteinFiltration k σ p` and
`v ∈ bernsteinFiltration k σ q`, then `⁅u, v⁆ ∈ bernsteinFiltration k σ (p + q - 2)`. -/
theorem lie_mem_bernsteinFiltration_sub_two {p q : ℕ} {u v : WeylAlgebra k σ}
    (hu : u ∈ bernsteinFiltration k σ p) (hv : v ∈ bernsteinFiltration k σ q) :
    ⁅u, v⁆ ∈ bernsteinFiltration k σ (p + q - 2) := by
  have hpow_succ : ∀ n : ℕ, bernsteinFiltration k σ (n + 1) =
      bernsteinFiltration k σ 1 * bernsteinFiltration k σ n := fun n ↦ by
    rw [bernsteinFiltration_eq_pow_generators, bernsteinFiltration_eq_pow_generators,
      bernsteinFiltration_eq_pow_generators, pow_succ', pow_one]
  induction p generalizing u with
  | zero => rw [lie_eq_zero_of_bernsteinFiltration (Or.inl rfl) hu hv]; exact zero_mem _
  | succ p ihp =>
    rw [hpow_succ p] at hu
    refine Submodule.mul_induction_on hu
      (C := fun w ↦ ⁅w, v⁆ ∈ bernsteinFiltration k σ (p + 1 + q - 2)) (fun g hg a ha ↦ ?_)
      (fun x y hx hy ↦ (show ⁅x + y, v⁆ = ⁅x, v⁆ + ⁅y, v⁆ by
        simp only [Ring.lie_def, add_mul, mul_add]; abel) ▸ add_mem hx hy)
    rw [show ⁅g * a, v⁆ = g * ⁅a, v⁆ + ⁅g, v⁆ * a by simp only [Ring.lie_def]; noncomm_ring]
    refine add_mem ?_ ?_
    · rcases eq_or_ne p 0 with rfl | hp0
      · rw [lie_eq_zero_of_bernsteinFiltration (Or.inl rfl) ha hv, mul_zero]; exact zero_mem _
      · rcases eq_or_ne q 0 with rfl | hq0
        · rw [lie_eq_zero_of_bernsteinFiltration (Or.inr (Or.inl rfl)) ha hv, mul_zero]
          exact zero_mem _
        · rw [show p + 1 + q - 2 = 1 + (p + q - 2) by omega]
          exact SetLike.mul_mem_graded hg (ihp ha)
    · have hgv : ∀ m : ℕ, ∀ w ∈ bernsteinFiltration k σ m,
          ⁅g, w⁆ ∈ bernsteinFiltration k σ (m - 1) := by
        intro m; induction m with
        | zero =>
          intro w hw; rw [lie_eq_zero_of_bernsteinFiltration (Or.inr (Or.inl rfl)) hg hw]
          exact zero_mem _
        | succ m ihm =>
          intro w hw; rw [hpow_succ m] at hw
          refine Submodule.mul_induction_on hw (C := fun z ↦ ⁅g, z⁆ ∈ bernsteinFiltration k σ m)
            (fun h hh b hb ↦ ?_) (fun x y hx hy ↦ (show ⁅g, x + y⁆ = ⁅g, x⁆ + ⁅g, y⁆ by
              simp only [Ring.lie_def, mul_add, add_mul]; abel) ▸ add_mem hx hy)
          rw [show ⁅g, h * b⁆ = ⁅g, h⁆ * b + h * ⁅g, b⁆ by simp only [Ring.lie_def]; noncomm_ring]
          refine add_mem
            (by simpa only [zero_add] using SetLike.mul_mem_graded (lie_step_one_step_one hg hh) hb)
            ?_
          rcases eq_or_ne m 0 with rfl | hm0
          · rw [lie_eq_zero_of_bernsteinFiltration (Or.inr (Or.inl rfl)) hg hb, mul_zero]
            exact zero_mem _
          · rw [show m = 1 + (m - 1) by omega]; exact SetLike.mul_mem_graded hh (ihm b hb)
      rcases eq_or_ne q 0 with rfl | hq0
      · rw [lie_eq_zero_of_bernsteinFiltration (Or.inr (Or.inl rfl)) hg hv, zero_mul]
        exact zero_mem _
      · rw [show p + 1 + q - 2 = (q - 1) + p by omega]
        exact SetLike.mul_mem_graded (hgv q v hv) ha

/-- `bernsteinFiltration k σ` has commutator degree `2`. -/
theorem hasCommutatorDegree_bernsteinFiltration :
    Algebra.Filtration.HasCommutatorDegree (bernsteinFiltration k σ) 2 :=
  (Algebra.Filtration.hasCommutatorDegree_iff _ _).mpr ⟨by omega, fun {_ _ _ _} hu hv ↦
    ⟨fun hij ↦ lie_eq_zero_of_bernsteinFiltration (Or.inr (Or.inr (by omega))) hu hv,
      fun _ ↦ lie_mem_bernsteinFiltration_sub_two hu hv⟩⟩

/-- `bernsteinFiltration k σ` is an almost-commutative filtration, making
`Algebra.Filtration.AssociatedGraded (bernsteinFiltration k σ)` a `CommRing`. -/
instance instIsAlmostCommutativeBernsteinFiltration :
    Algebra.Filtration.IsAlmostCommutative (bernsteinFiltration k σ) :=
  hasCommutatorDegree_bernsteinFiltration.isAlmostCommutative

end CommutatorDrop

end WeylAlgebra
