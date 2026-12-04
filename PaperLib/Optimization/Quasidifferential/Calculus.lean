module

public import PaperLib.Optimization.Quasidifferential.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Combination
import Mathlib.Basic.Real.Pointwise

/-!
# Quasidifferential Calculus Rules and Support-Function Algebra

Algebraic and lattice calculus rules for quasidifferentials in real normed and Hilbert spaces,
building on `PaperLib.Optimization.Quasidifferential.Defs`:

1. **Weak-* compact and convex set algebra**: closure of `IsWeakStarCompact` under scalar
   multiplication, finite Minkowski sums, binary unions of convex hulls, and finite unions of
   convex hulls via continuous images of simplex products in `WeakDual ℝ E`; support-function
   identities (`sSup` and `sInf` of evaluation functionals) for singletons, negation, scalar
   multiplication, addition, subtraction, finite sums, and convex hulls; and convex set
   arithmetic (`K + K = 2 • K`, `K - (-K) = 2 • K`, `(-K) - K = (-2) • K`).
2. **Normed-space quasidifferential calculus**: rules for Fréchet-differentiable functions,
   nonnegative and nonpositive scalar multiplication, negation, addition, subtraction, finite sums,
   finite maxima and minima (`finset_sup'`, `finset_inf'`, binary `max`/`min`), absolute value,
   and positive part.
3. **Hilbert-space inner quasidifferential calculus**: corresponding `HasInnerQuasidiffAt` rules
   for `HasFDerivAt`, `HasGradientAt`, scalar multiplication, sums/differences, finite extrema,
   absolute value, and positive part, transported via
   `hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt`.
4. **Non-vacuity witness**: computation of the inner quasidifferential of
   `x ↦ max (|x 0| - x 1) 0` at `0` on `EuclideanSpace ℝ (Fin 2)` using the calculus rules.

## Main declarations

- `VariationalAnalysis.IsWeakStarCompact.smul`, `VariationalAnalysis.isWeakStarCompact_finset_sum`,
  `VariationalAnalysis.isWeakStarCompact_convexHull_union`,
  `VariationalAnalysis.isWeakStarCompact_convexHull_biUnion`.
- `VariationalAnalysis.sSup_eval_convexHull_biUnion`,
  `VariationalAnalysis.convex_add_self_eq_two_smul`.
- `HasFDerivAt.hasQuasidiffAt_left`, `HasFDerivAt.hasQuasidiffAt_right`,
  `HasFDerivAt.hasQuasidiffAt_split`.
- `VariationalAnalysis.HasQuasidiffAt.const_mul_nonneg`,
  `VariationalAnalysis.HasQuasidiffAt.const_mul_nonpos`, `VariationalAnalysis.HasQuasidiffAt.neg`,
  `VariationalAnalysis.HasQuasidiffAt.add`, `VariationalAnalysis.HasQuasidiffAt.sub`,
  `VariationalAnalysis.HasQuasidiffAt.finset_sum`,
  `VariationalAnalysis.HasQuasidiffAt.finset_sup'`,
  `VariationalAnalysis.HasQuasidiffAt.finset_inf'`,
  `VariationalAnalysis.HasQuasidiffAt.abs_zero`,
  `VariationalAnalysis.HasQuasidiffAt.abs_fderiv_sub_zero`,
  `VariationalAnalysis.HasQuasidiffAt.posPart_zero`.
- `HasFDerivAt.hasInnerQuasidiffAt_left`, `VariationalAnalysis.HasInnerQuasidiffAt.finset_sup'`,
  `VariationalAnalysis.HasInnerQuasidiffAt.finset_inf'`,
  `VariationalAnalysis.HasInnerQuasidiffAt.abs_gradient_sub_zero`,
  `VariationalAnalysis.HasInnerQuasidiffAt.posPart_zero`.
- `VariationalAnalysis.euclidean_fin_two_posPart_abs_sub_witness`.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Weak-* Compact and Convex Set Algebra -/

section SetAlgebra

private lemma set_zero_eq_singleton {G : Type*} [Zero G] : (0 : Set G) = ({0} : Set G) :=
  rfl

private lemma set_nonempty_finset_sum {ι G : Type*} [AddCommMonoid G] (s : Finset ι)
    {K : ι → Set G} (hK : ∀ i ∈ s, (K i).Nonempty) : (∑ i ∈ s, K i).Nonempty := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, Set.mem_zero.2 rfl⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hK a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))

private lemma convex_finset_sum {ι G : Type*} [AddCommMonoid G] [Module ℝ G] (s : Finset ι)
    {K : ι → Set G} (hK : ∀ i ∈ s, Convex ℝ (K i)) : Convex ℝ (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, set_zero_eq_singleton]
    exact convex_singleton 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hK a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))

private lemma set_neg_add {G : Type*} [AddCommGroup G] (A B : Set G) : -(A + B) = -A + -B := by
  ext x
  simp only [Set.mem_neg, Set.mem_add]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨-a, by simpa using ha, -b, by simpa using hb, by
      calc -a + -b = -(a + b) := (neg_add a b).symm
        _ = -(-x) := by rw [hab]
        _ = x := neg_neg x⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, ha, -b, hb, (neg_add a b).symm⟩

private lemma set_finset_sum_neg {ι G : Type*} [AddCommGroup G] (s : Finset ι) (K : ι → Set G) :
    (∑ i ∈ s, -K i) = -(∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [set_zero_eq_singleton]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, set_neg_add]

private lemma set_neg_sub {G : Type*} [AddCommGroup G] (A B : Set G) : -(A - B) = -A - -B := by
  rw [sub_eq_add_neg, set_neg_add, ← sub_eq_add_neg]

private lemma set_neg_union {G : Type*} [Neg G] (A B : Set G) : -(A ∪ B) = -A ∪ -B := by
  ext x; simp [Set.mem_neg]

private lemma set_neg_convexHull {G : Type*} [AddCommGroup G] [Module ℝ G] (S : Set G) :
    -(convexHull ℝ S) = convexHull ℝ (-S) := by
  have him : ∀ T : Set G, -T = (-LinearMap.id : G →ₗ[ℝ] G) '' T := fun T ↦ by
    ext x
    simp only [Set.mem_neg, Set.mem_image, LinearMap.neg_apply, LinearMap.id_coe, id_eq]
    constructor
    · intro hx; exact ⟨-x, hx, neg_neg x⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [him S, him (convexHull ℝ S), LinearMap.image_convexHull]

private lemma set_neg_smul_two {G : Type*} [AddCommGroup G] [Module ℝ G] (K : Set G) :
    (-2 : ℝ) • K = -((2 : ℝ) • K) := by
  ext x
  simp only [Set.mem_smul_set, Set.mem_neg]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, by rw [neg_smul, neg_neg]⟩
  · rintro ⟨v, hv, hv_eq⟩
    refine ⟨v, hv, ?_⟩
    calc (-2 : ℝ) • v = -((2 : ℝ) • v) := neg_smul 2 v
      _ = -(-x) := by rw [hv_eq]
      _ = x := neg_neg x

private lemma set_sub_sub_self_eq_sub_two_smul {G : Type*} [AddCommGroup G] [Module ℝ G]
    {A B : Set G} (hB : Convex ℝ B) : (A - B) - B = A - (2 : ℝ) • B := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← set_neg_add, sub_eq_add_neg]
  have h2 : B + B = (2 : ℝ) • B := by
    simpa [one_add_one_eq_two, one_smul] using (hB.add_smul zero_le_one zero_le_one).symm
  rw [h2]

/-- Convex self-sum identity: if `K` is convex over `ℝ`, then `K + K = (2 : ℝ) • K`. -/
theorem convex_add_self_eq_two_smul {G : Type*} [AddCommGroup G] [Module ℝ G] {K : Set G}
    (hK : Convex ℝ K) : K + K = (2 : ℝ) • K := by
  simpa [one_add_one_eq_two, one_smul] using (hK.add_smul zero_le_one zero_le_one).symm

/-- Convex self-difference identity: if `K` is convex over `ℝ`, then `K - (-K) = (2 : ℝ) • K`. -/
theorem convex_sub_neg_self_eq_two_smul {G : Type*} [AddCommGroup G] [Module ℝ G] {K : Set G}
    (hK : Convex ℝ K) : K - (-K) = (2 : ℝ) • K := by
  rw [sub_eq_add_neg, neg_neg]
  exact convex_add_self_eq_two_smul hK

private lemma convex_neg_sub_self_eq_neg_two_smul {G : Type*} [AddCommGroup G] [Module ℝ G]
    {K : Set G} (hK : Convex ℝ K) : (-K) - K = (-2 : ℝ) • K := by
  rw [sub_eq_add_neg, ← set_neg_add, convex_add_self_eq_two_smul hK, set_neg_smul_two]

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar multiplication preserves weak-* compactness in `StrongDual ℝ E`. -/
theorem IsWeakStarCompact.smul {K : Set (StrongDual ℝ E)} (hK : IsWeakStarCompact K) (c : ℝ) :
    IsWeakStarCompact (c • K) := by
  have heq : StrongDual.toWeakDual '' (c • K) = c • (StrongDual.toWeakDual '' K) := by
    ext ξ
    simp only [Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨StrongDual.toWeakDual v, ⟨v, hv, rfl⟩, (map_smul _ c v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨c • v, ⟨v, hv, rfl⟩, map_smul _ c v⟩
  rw [isWeakStarCompact_iff, heq]
  exact IsCompact.smul c hK

/-- Finite Minkowski sums preserve weak-* compactness in `StrongDual ℝ E`. -/
theorem isWeakStarCompact_finset_sum {ι : Type*} (s : Finset ι) {K : ι → Set (StrongDual ℝ E)}
    (hK : ∀ i ∈ s, IsWeakStarCompact (K i)) : IsWeakStarCompact (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, set_zero_eq_singleton]
    exact isWeakStarCompact_singleton 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hK a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))

/-- Finite unions preserve weak-* compactness in `StrongDual ℝ E`. -/
theorem isWeakStarCompact_biUnion {ι : Type*} (s : Finset ι) {K : ι → Set (StrongDual ℝ E)}
    (hK : ∀ i ∈ s, IsWeakStarCompact (K i)) : IsWeakStarCompact (⋃ i ∈ s, K i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact isWeakStarCompact_empty
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hK a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_apply {α β γ : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (t : Finset γ) (f : γ → α → β) (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ t, f i a) := by
  classical
  induction t using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The convex hull of a finite union of nonempty convex weak-* compact subsets of
`StrongDual ℝ E` is weak-* compact, realized as the continuous image of
`stdSimplex ℝ s × Set.univ.pi ...` in `WeakDual ℝ E`. -/
theorem isWeakStarCompact_convexHull_biUnion {ι : Type*} (s : Finset ι)
    {K : ι → Set (StrongDual ℝ E)}
    (hK : ∀ i ∈ s, (K i).Nonempty ∧ Convex ℝ (K i) ∧ IsWeakStarCompact (K i)) :
    IsWeakStarCompact (convexHull ℝ (⋃ i ∈ s, K i)) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let W : s → Set (WeakDual ℝ E) := fun i ↦ StrongDual.toWeakDual '' K i.1
  have hW_ne : ∀ i : s, (W i).Nonempty := fun i ↦ (hK i.1 i.2).1.image _
  have hW_conv : ∀ i : s, Convex ℝ (W i) := fun i ↦
    (hK i.1 i.2).2.1.linear_image (StrongDual.toWeakDual (𝕜 := ℝ) (E := E)).toLinearMap
  have hW_comp : ∀ i : s, IsCompact (W i) := fun i ↦ (hK i.1 i.2).2.2
  let Δ : Set (s → ℝ) := (⋂ i : s, { f | 0 ≤ f i }) ∩ { f | ∑ i : s, f i = 1 }
  have hΔ_closed : IsClosed Δ :=
    (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finset_sum_apply Finset.univ (fun i (f : s → ℝ) ↦ f i)
        fun i _ ↦ continuous_apply i) continuous_const)
  have hΔ_sub : Δ ⊆ Set.univ.pi (fun _ : s ↦ Set.Icc (0 : ℝ) 1) := by
    intro f hf i _
    have h0 : ∀ j : s, 0 ≤ f j := fun j ↦ Set.mem_iInter.1 hf.1 j
    refine ⟨h0 i, ?_⟩
    calc f i ≤ ∑ j : s, f j := Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)
      _ = 1 := hf.2
  have hΔ_comp : IsCompact Δ :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hΔ_closed hΔ_sub
  let P : Set ((s → ℝ) × (s → WeakDual ℝ E)) := Δ ×ˢ Set.univ.pi (fun i ↦ W i)
  have hP_comp : IsCompact P := hΔ_comp.prod (isCompact_univ_pi hW_comp)
  let Φ : (s → ℝ) × (s → WeakDual ℝ E) → WeakDual ℝ E := fun p ↦ ∑ i : s, p.1 i • p.2 i
  have hΦ_cont : Continuous Φ := continuous_finset_sum_apply Finset.univ
    (fun (i : s) (p : (s → ℝ) × (s → WeakDual ℝ E)) ↦ p.1 i • p.2 i) fun i _ ↦
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have him_eq : StrongDual.toWeakDual '' convexHull ℝ (⋃ i ∈ s, K i) = Φ '' P := by
    change (StrongDual.toWeakDual (𝕜 := ℝ) (E := E)).toLinearMap ''
        convexHull ℝ (⋃ i ∈ s, K i) = Φ '' P
    rw [LinearMap.image_convexHull, Set.image_iUnion₂]
    refine Subset.antisymm (convexHull_min ?_ ?_) ?_
    · intro y hy
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hy
      rcases hy with ⟨i₀, hi₀, ξ, hξ, rfl⟩
      choose η₀ hη₀ using hW_ne
      refine ⟨(Pi.single ⟨i₀, hi₀⟩ (1 : ℝ), fun j ↦ if j = ⟨i₀, hi₀⟩ then StrongDual.toWeakDual ξ
        else η₀ j), ⟨⟨Set.mem_iInter.2 fun j ↦ ?_, ?_⟩, fun j _ ↦ ?_⟩, ?_⟩
      · by_cases hj : j = ⟨i₀, hi₀⟩
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      · simp
      · dsimp only; split_ifs with hj
        · subst hj; exact ⟨ξ, hξ, rfl⟩
        · exact hη₀ j
      · dsimp [Φ]
        rw [Finset.sum_eq_single ⟨i₀, hi₀⟩]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · rintro _ ⟨⟨lam₁, ξ₁⟩, ⟨hlam₁, hξ₁⟩, rfl⟩ _ ⟨⟨lam₂, ξ₂⟩, ⟨hlam₂, hξ₂⟩, rfl⟩ a b ha hb hab
      choose ξ₀ hξ₀ using hW_ne
      let lam : s → ℝ := fun i ↦ a * lam₁ i + b * lam₂ i
      have hlam1_nonneg : ∀ i : s, 0 ≤ lam₁ i := fun i ↦ Set.mem_iInter.1 hlam₁.1 i
      have hlam2_nonneg : ∀ i : s, 0 ≤ lam₂ i := fun i ↦ Set.mem_iInter.1 hlam₂.1 i
      have hlam_mem : lam ∈ Δ := by
        refine ⟨Set.mem_iInter.2 fun i ↦
          add_nonneg (mul_nonneg ha (hlam1_nonneg i)) (mul_nonneg hb (hlam2_nonneg i)), ?_⟩
        simp only [lam, Set.mem_ofPred_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
          show ∑ x : s, lam₁ x = 1 from hlam₁.2, show ∑ x : s, lam₂ x = 1 from hlam₂.2, mul_one]
        exact hab
      let ξ : s → WeakDual ℝ E := fun i ↦ if lam i = 0 then ξ₀ i else
        ((a * lam₁ i) / lam i) • ξ₁ i + ((b * lam₂ i) / lam i) • ξ₂ i
      have hξ_mem : ξ ∈ Set.univ.pi (fun i ↦ W i) := fun i _ ↦ by
        dsimp only [ξ]
        split_ifs with h0
        · exact hξ₀ i
        · have hpos : 0 < lam i :=
            lt_of_le_of_ne (Set.mem_iInter.1 hlam_mem.1 i) (Ne.symm h0)
          refine hW_conv i (hξ₁ i trivial) (hξ₂ i trivial)
            (div_nonneg (mul_nonneg ha (hlam1_nonneg i)) hpos.le)
            (div_nonneg (mul_nonneg hb (hlam2_nonneg i)) hpos.le) ?_
          rw [← add_div, div_self h0]
      refine ⟨(lam, ξ), ⟨hlam_mem, hξ_mem⟩, ?_⟩
      dsimp only [Φ]
      have hterm : ∀ i : s, lam i • ξ i = (a * lam₁ i) • ξ₁ i + (b * lam₂ i) • ξ₂ i := fun i ↦ by
        dsimp only [ξ]
        split_ifs with h0
        · have h1 : a * lam₁ i = 0 := by
            have ha1 := mul_nonneg ha (hlam1_nonneg i)
            have hb2 := mul_nonneg hb (hlam2_nonneg i)
            dsimp [lam] at h0; linarith
          have h2 : b * lam₂ i = 0 := by
            have ha1 := mul_nonneg ha (hlam1_nonneg i)
            have hb2 := mul_nonneg hb (hlam2_nonneg i)
            dsimp [lam] at h0; linarith
          rw [h0, h1, h2, zero_smul, zero_smul, zero_smul, add_zero]
        · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
      simp_rw [hterm, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    · rintro _ ⟨⟨lam, ξ⟩, ⟨hlam, hξ⟩, rfl⟩
      dsimp only [Φ]
      rw [← Finset.univ.centerMass_eq_of_sum_1 _ hlam.2]
      refine Finset.centerMass_mem_convexHull Finset.univ (fun i _ ↦ Set.mem_iInter.1 hlam.1 i)
        (hlam.2.symm ▸ zero_lt_one) fun i _ ↦ ?_
      exact Set.mem_biUnion i.2 (hξ i trivial)
  rw [isWeakStarCompact_iff, him_eq]
  exact hP_comp.image hΦ_cont

/-- The convex hull of the union of two nonempty convex weak-* compact sets is weak-* compact. -/
theorem isWeakStarCompact_convexHull_union {K₁ K₂ : Set (StrongDual ℝ E)}
    (hK₁_ne : K₁.Nonempty) (hK₁_conv : Convex ℝ K₁) (hK₁ : IsWeakStarCompact K₁)
    (hK₂_ne : K₂.Nonempty) (hK₂_conv : Convex ℝ K₂) (hK₂ : IsWeakStarCompact K₂) :
    IsWeakStarCompact (convexHull ℝ (K₁ ∪ K₂)) := by
  have hunion : (⋃ b ∈ ({false, true} : Finset Bool), cond b K₁ K₂) = K₁ ∪ K₂ := by
    ext v
    simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, Set.mem_union,
      exists_prop, Bool.exists_bool, Bool.cond_false, Bool.cond_true]
    tauto
  rw [← hunion]
  refine isWeakStarCompact_convexHull_biUnion ({false, true} : Finset Bool) fun b _ ↦ ?_
  cases b
  · exact ⟨hK₂_ne, hK₂_conv, hK₂⟩
  · exact ⟨hK₁_ne, hK₁_conv, hK₁⟩

end SetAlgebra

/-! ### Support-Function Identities -/

section SupportFunctions

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sSup_eval_singleton (v : StrongDual ℝ E) (g : E) :
    sSup ((fun u : StrongDual ℝ E ↦ u g) '' ({v} : Set (StrongDual ℝ E))) = v g := by
  simp

private lemma sInf_eval_singleton (v : StrongDual ℝ E) (g : E) :
    sInf ((fun u : StrongDual ℝ E ↦ u g) '' ({v} : Set (StrongDual ℝ E))) = v g := by
  simp

private lemma image_eval_neg (K : Set (StrongDual ℝ E)) (g : E) :
    (fun v : StrongDual ℝ E ↦ v g) '' (-K) = -((fun v : StrongDual ℝ E ↦ v g) '' K) := by
  ext r
  simp only [Set.mem_image, Set.mem_neg]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨-v, hv, by simp⟩
  · rintro ⟨v, hv, hv_eq⟩
    refine ⟨-v, by simpa using hv, ?_⟩
    simp only [neg_apply]
    linarith

private lemma sSup_eval_neg (K : Set (StrongDual ℝ E)) (g : E) :
    sSup ((fun v : StrongDual ℝ E ↦ v g) '' (-K)) =
      -sInf ((fun v : StrongDual ℝ E ↦ v g) '' K) := by
  rw [image_eval_neg, Real.sSup_neg]

private lemma sInf_eval_neg (K : Set (StrongDual ℝ E)) (g : E) :
    sInf ((fun v : StrongDual ℝ E ↦ v g) '' (-K)) =
      -sSup ((fun v : StrongDual ℝ E ↦ v g) '' K) := by
  rw [image_eval_neg, Real.sInf_neg]

private lemma image_eval_smul (c : ℝ) (K : Set (StrongDual ℝ E)) (g : E) :
    (fun v : StrongDual ℝ E ↦ v g) '' (c • K) = c • ((fun v : StrongDual ℝ E ↦ v g) '' K) := by
  ext r
  simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v g, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨c • v, ⟨v, hv, rfl⟩, rfl⟩

private lemma sSup_eval_smul_nonneg (K : Set (StrongDual ℝ E)) {c : ℝ} (hc : 0 ≤ c) (g : E) :
    sSup ((fun v : StrongDual ℝ E ↦ v g) '' (c • K)) =
      c * sSup ((fun v : StrongDual ℝ E ↦ v g) '' K) := by
  rw [image_eval_smul, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

private lemma sInf_eval_smul_nonneg (K : Set (StrongDual ℝ E)) {c : ℝ} (hc : 0 ≤ c) (g : E) :
    sInf ((fun v : StrongDual ℝ E ↦ v g) '' (c • K)) =
      c * sInf ((fun v : StrongDual ℝ E ↦ v g) '' K) := by
  rw [image_eval_smul, Real.sInf_smul_of_nonneg hc, smul_eq_mul]

private lemma sSup_eval_smul_nonpos (K : Set (StrongDual ℝ E)) {c : ℝ} (hc : c ≤ 0) (g : E) :
    sSup ((fun v : StrongDual ℝ E ↦ v g) '' (c • K)) =
      c * sInf ((fun v : StrongDual ℝ E ↦ v g) '' K) := by
  rw [image_eval_smul, Real.sSup_smul_of_nonpos hc, smul_eq_mul]

private lemma sInf_eval_smul_nonpos (K : Set (StrongDual ℝ E)) {c : ℝ} (hc : c ≤ 0) (g : E) :
    sInf ((fun v : StrongDual ℝ E ↦ v g) '' (c • K)) =
      c * sSup ((fun v : StrongDual ℝ E ↦ v g) '' K) := by
  rw [image_eval_smul, Real.sInf_smul_of_nonpos hc, smul_eq_mul]

private lemma image_eval_add (K₁ K₂ : Set (StrongDual ℝ E)) (g : E) :
    (fun v : StrongDual ℝ E ↦ v g) '' (K₁ + K₂) =
      ((fun v : StrongDual ℝ E ↦ v g) '' K₁) + ((fun v : StrongDual ℝ E ↦ v g) '' K₂) := by
  ext r
  simp only [Set.mem_image, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, rfl⟩
    exact ⟨v₁ g, ⟨v₁, hv₁, rfl⟩, v₂ g, ⟨v₂, hv₂, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, rfl⟩
    exact ⟨v₁ + v₂, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, rfl⟩

/-- Additivity of the `sSup` support function on nonempty weak-* compact sets. -/
theorem sSup_eval_add {K₁ K₂ : Set (StrongDual ℝ E)}
    (hK₁_ne : K₁.Nonempty) (hK₁ : IsWeakStarCompact K₁)
    (hK₂_ne : K₂.Nonempty) (hK₂ : IsWeakStarCompact K₂) (g : E) :
    sSup ((fun v : StrongDual ℝ E ↦ v g) '' (K₁ + K₂)) =
      sSup ((fun v : StrongDual ℝ E ↦ v g) '' K₁) +
        sSup ((fun v : StrongDual ℝ E ↦ v g) '' K₂) := by
  rw [image_eval_add]
  exact csSup_add (hK₁_ne.image _) (hK₁.bddAbove_eval g) (hK₂_ne.image _) (hK₂.bddAbove_eval g)

/-- Additivity of the `sInf` support function on nonempty weak-* compact sets. -/
theorem sInf_eval_add {K₁ K₂ : Set (StrongDual ℝ E)}
    (hK₁_ne : K₁.Nonempty) (hK₁ : IsWeakStarCompact K₁)
    (hK₂_ne : K₂.Nonempty) (hK₂ : IsWeakStarCompact K₂) (g : E) :
    sInf ((fun v : StrongDual ℝ E ↦ v g) '' (K₁ + K₂)) =
      sInf ((fun v : StrongDual ℝ E ↦ v g) '' K₁) +
        sInf ((fun v : StrongDual ℝ E ↦ v g) '' K₂) := by
  rw [image_eval_add]
  exact csInf_add (hK₁_ne.image _) (hK₁.bddBelow_eval g) (hK₂_ne.image _) (hK₂.bddBelow_eval g)

/-- Subtraction identity for the `sSup` support function on nonempty weak-* compact sets. -/
theorem sSup_eval_sub {K₁ K₂ : Set (StrongDual ℝ E)}
    (hK₁_ne : K₁.Nonempty) (hK₁ : IsWeakStarCompact K₁)
    (hK₂_ne : K₂.Nonempty) (hK₂ : IsWeakStarCompact K₂) (g : E) :
    sSup ((fun v : StrongDual ℝ E ↦ v g) '' (K₁ - K₂)) =
      sSup ((fun v : StrongDual ℝ E ↦ v g) '' K₁) -
        sInf ((fun v : StrongDual ℝ E ↦ v g) '' K₂) := by
  rw [sub_eq_add_neg, sSup_eval_add hK₁_ne hK₁ hK₂_ne.neg hK₂.neg, sSup_eval_neg, sub_eq_add_neg]

/-- Subtraction identity for the `sInf` support function on nonempty weak-* compact sets. -/
theorem sInf_eval_sub {K₁ K₂ : Set (StrongDual ℝ E)}
    (hK₁_ne : K₁.Nonempty) (hK₁ : IsWeakStarCompact K₁)
    (hK₂_ne : K₂.Nonempty) (hK₂ : IsWeakStarCompact K₂) (g : E) :
    sInf ((fun v : StrongDual ℝ E ↦ v g) '' (K₁ - K₂)) =
      sInf ((fun v : StrongDual ℝ E ↦ v g) '' K₁) -
        sSup ((fun v : StrongDual ℝ E ↦ v g) '' K₂) := by
  rw [sub_eq_add_neg, sInf_eval_add hK₁_ne hK₁ hK₂_ne.neg hK₂.neg, sInf_eval_neg, sub_eq_add_neg]

/-- Finite-sum additivity of the `sSup` support function on nonempty weak-* compact sets. -/
theorem sSup_eval_finset_sum {ι : Type*} (s : Finset ι) {K : ι → Set (StrongDual ℝ E)}
    (hKne : ∀ i ∈ s, (K i).Nonempty) (hK : ∀ i ∈ s, IsWeakStarCompact (K i)) (g : E) :
    sSup ((fun v : StrongDual ℝ E ↦ v g) '' (∑ i ∈ s, K i)) =
      ∑ i ∈ s, sSup ((fun v : StrongDual ℝ E ↦ v g) '' K i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [set_zero_eq_singleton]
  | @insert a s ha ih =>
    have hs_ne : (∑ i ∈ s, K i).Nonempty :=
      set_nonempty_finset_sum s fun i hi ↦ hKne i (Finset.mem_insert_of_mem hi)
    have hs_comp : IsWeakStarCompact (∑ i ∈ s, K i) :=
      isWeakStarCompact_finset_sum s fun i hi ↦ hK i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      sSup_eval_add (hKne a (Finset.mem_insert_self a s)) (hK a (Finset.mem_insert_self a s))
        hs_ne hs_comp,
      ih (fun i hi ↦ hKne i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))]

/-- Finite-sum additivity of the `sInf` support function on nonempty weak-* compact sets. -/
theorem sInf_eval_finset_sum {ι : Type*} (s : Finset ι) {K : ι → Set (StrongDual ℝ E)}
    (hKne : ∀ i ∈ s, (K i).Nonempty) (hK : ∀ i ∈ s, IsWeakStarCompact (K i)) (g : E) :
    sInf ((fun v : StrongDual ℝ E ↦ v g) '' (∑ i ∈ s, K i)) =
      ∑ i ∈ s, sInf ((fun v : StrongDual ℝ E ↦ v g) '' K i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [set_zero_eq_singleton]
  | @insert a s ha ih =>
    have hs_ne : (∑ i ∈ s, K i).Nonempty :=
      set_nonempty_finset_sum s fun i hi ↦ hKne i (Finset.mem_insert_of_mem hi)
    have hs_comp : IsWeakStarCompact (∑ i ∈ s, K i) :=
      isWeakStarCompact_finset_sum s fun i hi ↦ hK i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      sInf_eval_add (hKne a (Finset.mem_insert_self a s)) (hK a (Finset.mem_insert_self a s))
        hs_ne hs_comp,
      ih (fun i hi ↦ hKne i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))]

private def evalLM (g : E) : StrongDual ℝ E →ₗ[ℝ] ℝ where
  toFun v := v g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Taking the convex hull preserves the `sSup` support function of a nonempty weak-* compact
set. -/
theorem sSup_eval_convexHull {K : Set (StrongDual ℝ E)}
    (hKne : K.Nonempty) (hK : IsWeakStarCompact K) (g : E) :
    sSup ((fun v : StrongDual ℝ E ↦ v g) '' convexHull ℝ K) =
      sSup ((fun v : StrongDual ℝ E ↦ v g) '' K) := by
  let S : Set ℝ := (fun v : StrongDual ℝ E ↦ v g) '' K
  have hS_ne : S.Nonempty := hKne.image _
  have hS_bdd : BddAbove S := hK.bddAbove_eval g
  have him : (fun v : StrongDual ℝ E ↦ v g) '' convexHull ℝ K = convexHull ℝ S :=
    (evalLM g).image_convexHull K
  have hconv_sub : convexHull ℝ S ⊆ Set.Iic (sSup S) :=
    convexHull_min (fun _ hr ↦ le_csSup hS_bdd hr) (convex_Iic _)
  have hconv_bdd : BddAbove (convexHull ℝ S) := ⟨sSup S, fun _ hr ↦ hconv_sub hr⟩
  rw [him]
  refine le_antisymm ?_ ?_
  · exact csSup_le hS_ne.convexHull fun _ hr ↦ hconv_sub hr
  · exact csSup_le_csSup hconv_bdd hS_ne (subset_convexHull ℝ S)

/-- Taking the convex hull preserves the `sInf` support function of a nonempty weak-* compact
set. -/
theorem sInf_eval_convexHull {K : Set (StrongDual ℝ E)}
    (hKne : K.Nonempty) (hK : IsWeakStarCompact K) (g : E) :
    sInf ((fun v : StrongDual ℝ E ↦ v g) '' convexHull ℝ K) =
      sInf ((fun v : StrongDual ℝ E ↦ v g) '' K) := by
  have heq : sInf ((fun v : StrongDual ℝ E ↦ v g) '' convexHull ℝ K) =
      -sSup ((fun v : StrongDual ℝ E ↦ v g) '' convexHull ℝ (-K)) := by
    rw [← set_neg_convexHull, sSup_eval_neg, neg_neg]
  rw [heq, sSup_eval_convexHull hKne.neg hK.neg, sSup_eval_neg, neg_neg]

/-- Support function of the convex hull of a binary union of nonempty weak-* compact sets. -/
theorem sSup_eval_convexHull_union {K₁ K₂ : Set (StrongDual ℝ E)}
    (hK₁_ne : K₁.Nonempty) (hK₁ : IsWeakStarCompact K₁)
    (hK₂_ne : K₂.Nonempty) (hK₂ : IsWeakStarCompact K₂) (g : E) :
    sSup ((fun v : StrongDual ℝ E ↦ v g) '' convexHull ℝ (K₁ ∪ K₂)) =
      max (sSup ((fun v : StrongDual ℝ E ↦ v g) '' K₁))
        (sSup ((fun v : StrongDual ℝ E ↦ v g) '' K₂)) := by
  rw [sSup_eval_convexHull (hK₁_ne.mono Set.subset_union_left) (hK₁.union hK₂), Set.image_union]
  exact csSup_union (hK₁.bddAbove_eval g) (hK₁_ne.image _) (hK₂.bddAbove_eval g) (hK₂_ne.image _)

/-- `sInf` support function of the convex hull of a binary union of nonempty weak-* compact sets. -/
theorem sInf_eval_convexHull_union {K₁ K₂ : Set (StrongDual ℝ E)}
    (hK₁_ne : K₁.Nonempty) (hK₁ : IsWeakStarCompact K₁)
    (hK₂_ne : K₂.Nonempty) (hK₂ : IsWeakStarCompact K₂) (g : E) :
    sInf ((fun v : StrongDual ℝ E ↦ v g) '' convexHull ℝ (K₁ ∪ K₂)) =
      min (sInf ((fun v : StrongDual ℝ E ↦ v g) '' K₁))
        (sInf ((fun v : StrongDual ℝ E ↦ v g) '' K₂)) := by
  rw [sInf_eval_convexHull (hK₁_ne.mono Set.subset_union_left) (hK₁.union hK₂), Set.image_union]
  exact csInf_union (hK₁.bddBelow_eval g) (hK₁_ne.image _) (hK₂.bddBelow_eval g) (hK₂_ne.image _)

/-- Support function of the convex hull of a nonempty finite union of nonempty weak-* compact
sets. -/
theorem sSup_eval_convexHull_biUnion {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {K : ι → Set (StrongDual ℝ E)}
    (hKne : ∀ i ∈ s, (K i).Nonempty) (hK : ∀ i ∈ s, IsWeakStarCompact (K i)) (g : E) :
    sSup ((fun v : StrongDual ℝ E ↦ v g) '' convexHull ℝ (⋃ i ∈ s, K i)) =
      s.sup' hs (fun i ↦ sSup ((fun v : StrongDual ℝ E ↦ v g) '' K i)) := by
  obtain ⟨i₀, hi₀⟩ := id hs
  have hU_ne : (⋃ i ∈ s, K i).Nonempty := (hKne i₀ hi₀).mono (Set.subset_biUnion_of_mem hi₀)
  have hU_comp : IsWeakStarCompact (⋃ i ∈ s, K i) := isWeakStarCompact_biUnion s hK
  rw [sSup_eval_convexHull hU_ne hU_comp, Set.image_iUnion₂]
  have hU_bdd : BddAbove (⋃ i ∈ s, (fun v : StrongDual ℝ E ↦ v g) '' K i) := by
    refine ⟨s.sup' hs (fun i ↦ sSup ((fun v : StrongDual ℝ E ↦ v g) '' K i)), ?_⟩
    intro r hr
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hr
    rcases hr with ⟨i, hi, v, hv, rfl⟩
    exact (le_csSup ((hK i hi).bddAbove_eval g) ⟨v, hv, rfl⟩).trans
      (Finset.le_sup' (fun j ↦ sSup ((fun v : StrongDual ℝ E ↦ v g) '' K j)) hi)
  refine le_antisymm ?_ ?_
  · refine csSup_le (by simpa using hU_ne) ?_
    intro r hr
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hr
    rcases hr with ⟨i, hi, v, hv, rfl⟩
    exact (le_csSup ((hK i hi).bddAbove_eval g) ⟨v, hv, rfl⟩).trans
      (Finset.le_sup' (fun j ↦ sSup ((fun v : StrongDual ℝ E ↦ v g) '' K j)) hi)
  · refine Finset.sup'_le hs _ fun i hi ↦ ?_
    exact csSup_le_csSup hU_bdd ((hKne i hi).image _)
      (Set.subset_biUnion_of_mem (u := fun j ↦ (fun v : StrongDual ℝ E ↦ v g) '' K j) hi)

/-- `sInf` support function of the convex hull of a nonempty finite union of nonempty weak-*
compact sets. -/
theorem sInf_eval_convexHull_biUnion {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {K : ι → Set (StrongDual ℝ E)}
    (hKne : ∀ i ∈ s, (K i).Nonempty) (hK : ∀ i ∈ s, IsWeakStarCompact (K i)) (g : E) :
    sInf ((fun v : StrongDual ℝ E ↦ v g) '' convexHull ℝ (⋃ i ∈ s, K i)) =
      s.inf' hs (fun i ↦ sInf ((fun v : StrongDual ℝ E ↦ v g) '' K i)) := by
  obtain ⟨i₀, hi₀⟩ := id hs
  have hU_ne : (⋃ i ∈ s, K i).Nonempty := (hKne i₀ hi₀).mono (Set.subset_biUnion_of_mem hi₀)
  have hU_comp : IsWeakStarCompact (⋃ i ∈ s, K i) := isWeakStarCompact_biUnion s hK
  rw [sInf_eval_convexHull hU_ne hU_comp, Set.image_iUnion₂]
  have hU_bdd : BddBelow (⋃ i ∈ s, (fun v : StrongDual ℝ E ↦ v g) '' K i) := by
    refine ⟨s.inf' hs (fun i ↦ sInf ((fun v : StrongDual ℝ E ↦ v g) '' K i)), ?_⟩
    intro r hr
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hr
    rcases hr with ⟨i, hi, v, hv, rfl⟩
    exact (Finset.inf'_le (fun j ↦ sInf ((fun v : StrongDual ℝ E ↦ v g) '' K j)) hi).trans
      (csInf_le ((hK i hi).bddBelow_eval g) ⟨v, hv, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hs _ fun i hi ↦ ?_
    exact csInf_le_csInf hU_bdd ((hKne i hi).image _)
      (Set.subset_biUnion_of_mem (u := fun j ↦ (fun v : StrongDual ℝ E ↦ v g) '' K j) hi)
  · refine le_csInf (by simpa using hU_ne) ?_
    intro r hr
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hr
    rcases hr with ⟨i, hi, v, hv, rfl⟩
    exact (Finset.inf'_le (fun j ↦ sInf ((fun v : StrongDual ℝ E ↦ v g) '' K j)) hi).trans
      (csInf_le ((hK i hi).bddBelow_eval g) ⟨v, hv, rfl⟩)

end SupportFunctions

/-! ### Normed-Space Quasidifferential Calculus -/

section NormedCalculus

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasRightDirDeriv_tendsto_add_smul {φ : E → ℝ} {x g : E} {d : ℝ}
    (h : HasRightDirDeriv φ x g d) :
    Tendsto (fun α : ℝ ↦ φ (x + α • g)) (𝓝[>] 0) (𝓝 (φ x)) := by
  have hmul : Tendsto (fun α : ℝ ↦ ((φ (x + α • g) - φ x) / α) * α) (𝓝[>] 0) (𝓝 (d * 0)) :=
    (hasRightDirDeriv_iff.1 h).mul (continuous_id.continuousWithinAt.tendsto)
  rw [mul_zero] at hmul
  have hsub : Tendsto (fun α : ℝ ↦ φ (x + α • g) - φ x) (𝓝[>] 0) (𝓝 0) := by
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact div_mul_cancel₀ _ hα.ne'
  simpa using hsub.add_const (φ x)

private lemma tendsto_finset_sup' {ι α : Type*} {s : Finset ι} (hs : s.Nonempty)
    {l : Filter α} {f : ι → α → ℝ} {d : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (d i))) :
    Tendsto (fun a ↦ s.sup' hs (fun i ↦ f i a)) l (𝓝 (s.sup' hs d)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | @cons a s ha hs_ne ih =>
    have hf_s : ∀ i ∈ s, Tendsto (f i) l (𝓝 (d i)) := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hcongr : (fun x ↦ (Finset.cons a s ha).sup' ⟨a, Finset.mem_cons_self a s⟩
        (fun i ↦ f i x)) = fun x ↦ max (f a x) (s.sup' hs_ne (fun i ↦ f i x)) := by
      ext x; rw [Finset.sup'_cons hs_ne]
    rw [hcongr, Finset.sup'_cons hs_ne]
    exact (hf a (Finset.mem_cons_self a s)).max (ih hf_s)

/-- Splitting calculus rule for a Fréchet-differentiable function: for any scalar `c : ℝ`,
`[{c • f'}, {(1 - c) • f'}]` is a quasidifferential of `φ` at `x`. -/
theorem _root_.HasFDerivAt.hasQuasidiffAt_split {φ : E → ℝ} {f' : StrongDual ℝ E} {x : E}
    (hf : HasFDerivAt φ f' x) (c : ℝ) :
    HasQuasidiffAt φ x {c • f'} {(1 - c) • f'} := by
  refine ⟨⟨_, rfl⟩, convex_singleton _, isWeakStarCompact_singleton _,
    ⟨_, rfl⟩, convex_singleton _, isWeakStarCompact_singleton _, fun g ↦ ?_⟩
  rw [sSup_eval_singleton, sInf_eval_singleton]
  have hsum : (c • f') g + ((1 - c) • f') g = f' g := by
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [hsum]
  exact hf.hasRightDirDeriv g

/-- Left quasidifferential representation of a Fréchet-differentiable function: `[{f'}, {0}]`. -/
theorem _root_.HasFDerivAt.hasQuasidiffAt_left {φ : E → ℝ} {f' : StrongDual ℝ E} {x : E}
    (hf : HasFDerivAt φ f' x) : HasQuasidiffAt φ x {f'} {0} := by
  simpa using hf.hasQuasidiffAt_split 1

/-- Right quasidifferential representation of a Fréchet-differentiable function: `[{0}, {f'}]`. -/
theorem _root_.HasFDerivAt.hasQuasidiffAt_right {φ : E → ℝ} {f' : StrongDual ℝ E} {x : E}
    (hf : HasFDerivAt φ f' x) : HasQuasidiffAt φ x {0} {f'} := by
  simpa using hf.hasQuasidiffAt_split 0

/-- Every constant function has quasidifferential `[{0}, {0}]` at any point. -/
theorem hasQuasidiffAt_const (c : ℝ) (x : E) :
    HasQuasidiffAt (fun _ : E ↦ c) x {0} {0} :=
  (hasFDerivAt_const c x).hasQuasidiffAt_left

/-- Nonnegative scalar multiplication rule for quasidifferentials: for `0 ≤ c`,
`D(c * φ)(x) = [c • K_m, c • K_p]`. -/
theorem HasQuasidiffAt.const_mul_nonneg {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (hφ : HasQuasidiffAt φ x K_m K_p) {c : ℝ} (hc : 0 ≤ c) :
    HasQuasidiffAt (fun y ↦ c * φ y) x (c • K_m) (c • K_p) := by
  refine ⟨hφ.subdiff_nonempty.smul_set, hφ.subdiff_convex.smul c,
    hφ.subdiff_isWeakStarCompact.smul c,
    hφ.superdiff_nonempty.smul_set, hφ.superdiff_convex.smul c,
    hφ.superdiff_isWeakStarCompact.smul c, fun g ↦ ?_⟩
  rw [sSup_eval_smul_nonneg _ hc, sInf_eval_smul_nonneg _ hc, ← mul_add]
  exact (hφ.hasRightDirDeriv g).const_mul c

/-- Nonpositive scalar multiplication rule for quasidifferentials: for `c ≤ 0`,
`D(c * φ)(x) = [c • K_p, c • K_m]`. -/
theorem HasQuasidiffAt.const_mul_nonpos {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (hφ : HasQuasidiffAt φ x K_m K_p) {c : ℝ} (hc : c ≤ 0) :
    HasQuasidiffAt (fun y ↦ c * φ y) x (c • K_p) (c • K_m) := by
  refine ⟨hφ.superdiff_nonempty.smul_set, hφ.superdiff_convex.smul c,
    hφ.superdiff_isWeakStarCompact.smul c,
    hφ.subdiff_nonempty.smul_set, hφ.subdiff_convex.smul c,
    hφ.subdiff_isWeakStarCompact.smul c, fun g ↦ ?_⟩
  rw [sSup_eval_smul_nonpos _ hc, sInf_eval_smul_nonpos _ hc, add_comm, ← mul_add]
  exact (hφ.hasRightDirDeriv g).const_mul c

/-- Negation rule for quasidifferentials: `D(-φ)(x) = [-K_p, -K_m]`. -/
theorem HasQuasidiffAt.neg {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (hφ : HasQuasidiffAt φ x K_m K_p) :
    HasQuasidiffAt (fun y ↦ -φ y) x (-K_p) (-K_m) := by
  refine ⟨hφ.superdiff_nonempty.neg, hφ.superdiff_convex.neg, hφ.superdiff_isWeakStarCompact.neg,
    hφ.subdiff_nonempty.neg, hφ.subdiff_convex.neg, hφ.subdiff_isWeakStarCompact.neg, fun g ↦ ?_⟩
  rw [sSup_eval_neg, sInf_eval_neg, add_comm, ← neg_add]
  exact (hφ.hasRightDirDeriv g).neg

/-- Addition rule for quasidifferentials: `D(φ₁ + φ₂)(x) = [K_m₁ + K_m₂, K_p₁ + K_p₂]`. -/
theorem HasQuasidiffAt.add {φ₁ φ₂ : E → ℝ} {x : E}
    {K_m₁ K_p₁ K_m₂ K_p₂ : Set (StrongDual ℝ E)}
    (h₁ : HasQuasidiffAt φ₁ x K_m₁ K_p₁) (h₂ : HasQuasidiffAt φ₂ x K_m₂ K_p₂) :
    HasQuasidiffAt (fun y ↦ φ₁ y + φ₂ y) x (K_m₁ + K_m₂) (K_p₁ + K_p₂) := by
  refine ⟨h₁.subdiff_nonempty.add h₂.subdiff_nonempty, h₁.subdiff_convex.add h₂.subdiff_convex,
    h₁.subdiff_isWeakStarCompact.add h₂.subdiff_isWeakStarCompact,
    h₁.superdiff_nonempty.add h₂.superdiff_nonempty, h₁.superdiff_convex.add h₂.superdiff_convex,
    h₁.superdiff_isWeakStarCompact.add h₂.superdiff_isWeakStarCompact, fun g ↦ ?_⟩
  rw [sSup_eval_add h₁.subdiff_nonempty h₁.subdiff_isWeakStarCompact
        h₂.subdiff_nonempty h₂.subdiff_isWeakStarCompact,
      sInf_eval_add h₁.superdiff_nonempty h₁.superdiff_isWeakStarCompact
        h₂.superdiff_nonempty h₂.superdiff_isWeakStarCompact,
      add_add_add_comm]
  exact (h₁.hasRightDirDeriv g).add (h₂.hasRightDirDeriv g)

/-- Subtraction rule for quasidifferentials: `D(φ₁ - φ₂)(x) = [K_m₁ - K_p₂, K_p₁ - K_m₂]`. -/
theorem HasQuasidiffAt.sub {φ₁ φ₂ : E → ℝ} {x : E}
    {K_m₁ K_p₁ K_m₂ K_p₂ : Set (StrongDual ℝ E)}
    (h₁ : HasQuasidiffAt φ₁ x K_m₁ K_p₁) (h₂ : HasQuasidiffAt φ₂ x K_m₂ K_p₂) :
    HasQuasidiffAt (fun y ↦ φ₁ y - φ₂ y) x (K_m₁ - K_p₂) (K_p₁ - K_m₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Finite-sum rule for quasidifferentials:
`D(∑ i ∈ s, φ i)(x) = [∑ i ∈ s, K_m i, ∑ i ∈ s, K_p i]`. -/
theorem HasQuasidiffAt.finset_sum {ι : Type*} (s : Finset ι) {φ : ι → E → ℝ} {x : E}
    {K_m K_p : ι → Set (StrongDual ℝ E)}
    (hφ : ∀ i ∈ s, HasQuasidiffAt (φ i) x (K_m i) (K_p i)) :
    HasQuasidiffAt (fun y ↦ ∑ i ∈ s, φ i y) x (∑ i ∈ s, K_m i) (∑ i ∈ s, K_p i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [set_zero_eq_singleton]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

/-- Finite-maximum rule for quasidifferentials: letting `P` be the active index set achieving
`s.sup' hs (fun j ↦ φ j x)`, the maximum `y ↦ s.sup' hs (fun k ↦ φ k y)` has quasidifferential
`[convexHull ℝ (⋃ k ∈ P, K_m k - ∑ i ∈ P.erase k, K_p i), ∑ i ∈ P, K_p i]` at `x`. -/
theorem HasQuasidiffAt.finset_sup' {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    {φ : ι → E → ℝ} {x : E} {K_m K_p : ι → Set (StrongDual ℝ E)}
    (hφ : ∀ i ∈ s, HasQuasidiffAt (φ i) x (K_m i) (K_p i)) :
    let P : Finset ι :=
      @Finset.filter ι (fun k ↦ φ k x = s.sup' hs (fun j ↦ φ j x)) (Classical.decPred _) s
    HasQuasidiffAt (fun y ↦ s.sup' hs (fun k ↦ φ k y)) x
      (convexHull ℝ (⋃ k ∈ P, K_m k - ∑ i ∈ P.erase k, K_p i)) (∑ i ∈ P, K_p i) := by
  classical
  intro P
  let M : ℝ := s.sup' hs (fun j ↦ φ j x)
  have hP_sub : P ⊆ s := Finset.filter_subset _ _
  have hP_mem_iff : ∀ {k : ι}, k ∈ P ↔ k ∈ s ∧ φ k x = M := by
    intro k
    change k ∈ @Finset.filter ι (fun j ↦ φ j x = M) (Classical.decPred _) s ↔ _
    rw [Finset.mem_filter]
  obtain ⟨k₀, hk₀_s, hk₀_eq⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ φ j x)
  have hk₀_P : k₀ ∈ P := hP_mem_iff.2 ⟨hk₀_s, hk₀_eq.symm⟩
  have hP_ne : P.Nonempty := ⟨k₀, hk₀_P⟩
  let A : ι → Set (StrongDual ℝ E) := fun k ↦ K_m k - ∑ i ∈ P.erase k, K_p i
  have hA_props : ∀ k ∈ P, (A k).Nonempty ∧ Convex ℝ (A k) ∧ IsWeakStarCompact (A k) := by
    intro k hk
    have hks : k ∈ s := hP_sub hk
    have hsum_ne : (∑ i ∈ P.erase k, K_p i).Nonempty := set_nonempty_finset_sum _ fun i hi ↦
      (hφ i (hP_sub (Finset.erase_subset k P hi))).superdiff_nonempty
    have hsum_conv : Convex ℝ (∑ i ∈ P.erase k, K_p i) := convex_finset_sum _ fun i hi ↦
      (hφ i (hP_sub (Finset.erase_subset k P hi))).superdiff_convex
    have hsum_comp : IsWeakStarCompact (∑ i ∈ P.erase k, K_p i) :=
      isWeakStarCompact_finset_sum _ fun i hi ↦
        (hφ i (hP_sub (Finset.erase_subset k P hi))).superdiff_isWeakStarCompact
    dsimp only [A]
    refine ⟨(hφ k hks).subdiff_nonempty.sub hsum_ne, ?_, ?_⟩
    · rw [sub_eq_add_neg]; exact (hφ k hks).subdiff_convex.add hsum_conv.neg
    · rw [sub_eq_add_neg]; exact (hφ k hks).subdiff_isWeakStarCompact.add hsum_comp.neg
  have hU_ne : (⋃ k ∈ P, A k).Nonempty :=
    (hA_props k₀ hk₀_P).1.mono (Set.subset_biUnion_of_mem hk₀_P)
  have hP_sup_ne : (∑ i ∈ P, K_p i).Nonempty :=
    set_nonempty_finset_sum P fun i hi ↦ (hφ i (hP_sub hi)).superdiff_nonempty
  have hP_sup_conv : Convex ℝ (∑ i ∈ P, K_p i) :=
    convex_finset_sum P fun i hi ↦ (hφ i (hP_sub hi)).superdiff_convex
  have hP_sup_comp : IsWeakStarCompact (∑ i ∈ P, K_p i) :=
    isWeakStarCompact_finset_sum P fun i hi ↦ (hφ i (hP_sub hi)).superdiff_isWeakStarCompact
  refine ⟨hU_ne.convexHull, convex_convexHull ℝ _, isWeakStarCompact_convexHull_biUnion P hA_props,
    hP_sup_ne, hP_sup_conv, hP_sup_comp, fun g ↦ ?_⟩
  have hcont_ray : ∀ j ∈ s, Tendsto (fun α : ℝ ↦ φ j (x + α • g)) (𝓝[>] 0) (𝓝 (φ j x)) :=
    fun j hj ↦ hasRightDirDeriv_tendsto_add_smul ((hφ j hj).hasRightDirDeriv g)
  have hev_lt : ∀ j ∈ s, j ∉ P →
      ∀ᶠ α in 𝓝[>] (0 : ℝ), φ j (x + α • g) < φ k₀ (x + α • g) := fun j hj hjP ↦ by
    have hlt : φ j x < φ k₀ x := by
      rw [← hk₀_eq]
      exact lt_of_le_of_ne (Finset.le_sup' (fun i ↦ φ i x) hj) fun heq ↦
        hjP (hP_mem_iff.2 ⟨hj, heq⟩)
    exact (hcont_ray j hj).eventually_lt (hcont_ray k₀ hk₀_s) hlt
  have hev_all : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ j ∈ s, j ∉ P → φ j (x + α • g) < φ k₀ (x + α • g) := by
    have hev_fin : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ j ∈ s \ P, φ j (x + α • g) < φ k₀ (x + α • g) :=
      (Finset.eventually_all _).2 fun j hj ↦
        hev_lt j (Finset.mem_sdiff.1 hj).1 (Finset.mem_sdiff.1 hj).2
    filter_upwards [hev_fin] with α hα j hj hjP
    exact hα j (Finset.mem_sdiff.2 ⟨hj, hjP⟩)
  have hev_quot : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      (s.sup' hs (fun k ↦ φ k (x + α • g)) - M) / α =
        P.sup' hP_ne (fun k ↦ (φ k (x + α • g) - φ k x) / α) := by
    filter_upwards [hev_all, self_mem_nhdsWithin] with α hα (hα_pos : 0 < α)
    have hsup_eq : s.sup' hs (fun k ↦ φ k (x + α • g)) =
        P.sup' hP_ne (fun k ↦ φ k (x + α • g)) := by
      refine le_antisymm ?_ (Finset.sup'_mono (fun k ↦ φ k (x + α • g)) hP_sub hP_ne)
      refine Finset.sup'_le hs _ fun j hj ↦ ?_
      by_cases hjP : j ∈ P
      · exact Finset.le_sup' (fun k ↦ φ k (x + α • g)) hjP
      · exact (hα j hj hjP).le.trans (Finset.le_sup' (fun k ↦ φ k (x + α • g)) hk₀_P)
    rw [hsup_eq]
    have hsub_sup : P.sup' hP_ne (fun k ↦ φ k (x + α • g)) - M =
        P.sup' hP_ne (fun k ↦ φ k (x + α • g) - φ k x) := by
      have hconst : P.sup' hP_ne (fun k ↦ φ k (x + α • g)) - M =
          P.sup' hP_ne (fun k ↦ φ k (x + α • g) - M) := by
        have hm := (map_finset_sup' (OrderIso.addRight (-M)) hP_ne
          (fun k ↦ φ k (x + α • g))).symm
        simp only [Function.comp_def, OrderIso.addRight_apply, ← sub_eq_add_neg] at hm
        exact hm.symm
      rw [hconst]
      refine Finset.sup'_congr hP_ne rfl fun k hk ↦ ?_
      rw [(hP_mem_iff.1 hk).2]
    rw [hsub_sup]
    have hd := map_finset_sup' (OrderIso.mulLeft₀ α⁻¹ (inv_pos.2 hα_pos)) hP_ne
      (fun k ↦ φ k (x + α • g) - φ k x)
    simp only [Function.comp_def, OrderIso.mulLeft₀_apply, ← div_eq_inv_mul] at hd
    exact hd
  let d : ι → ℝ := fun k ↦
    sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m k) +
      sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p k)
  have htend : Tendsto (fun α : ℝ ↦ P.sup' hP_ne (fun k ↦ (φ k (x + α • g) - φ k x) / α))
      (𝓝[>] 0) (𝓝 (P.sup' hP_ne d)) :=
    tendsto_finset_sup' hP_ne fun k hk ↦
      hasRightDirDeriv_iff.1 ((hφ k (hP_sub hk)).hasRightDirDeriv g)
  have hlim_eq : P.sup' hP_ne d =
      sSup ((fun v : StrongDual ℝ E ↦ v g) '' convexHull ℝ (⋃ k ∈ P, A k)) +
        sInf ((fun w : StrongDual ℝ E ↦ w g) '' (∑ i ∈ P, K_p i)) := by
    have hsup_A : sSup ((fun v : StrongDual ℝ E ↦ v g) '' convexHull ℝ (⋃ k ∈ P, A k)) =
        P.sup' hP_ne (fun k ↦ sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m k) -
          ∑ i ∈ P.erase k, sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p i)) := by
      rw [sSup_eval_convexHull_biUnion hP_ne (fun k hk ↦ (hA_props k hk).1)
        (fun k hk ↦ (hA_props k hk).2.2)]
      refine Finset.sup'_congr hP_ne rfl fun k hk ↦ ?_
      have hsum_ne : (∑ i ∈ P.erase k, K_p i).Nonempty := set_nonempty_finset_sum _ fun i hi ↦
        (hφ i (hP_sub (Finset.erase_subset k P hi))).superdiff_nonempty
      have hsum_comp : IsWeakStarCompact (∑ i ∈ P.erase k, K_p i) :=
        isWeakStarCompact_finset_sum _ fun i hi ↦
          (hφ i (hP_sub (Finset.erase_subset k P hi))).superdiff_isWeakStarCompact
      dsimp only [A]
      rw [sSup_eval_sub (hφ k (hP_sub hk)).subdiff_nonempty
          (hφ k (hP_sub hk)).subdiff_isWeakStarCompact hsum_ne hsum_comp,
        sInf_eval_finset_sum _
          (fun i hi ↦ (hφ i (hP_sub (Finset.erase_subset k P hi))).superdiff_nonempty)
          (fun i hi ↦ (hφ i (hP_sub (Finset.erase_subset k P hi))).superdiff_isWeakStarCompact)]
    have hinf_P : sInf ((fun w : StrongDual ℝ E ↦ w g) '' (∑ i ∈ P, K_p i)) =
        ∑ i ∈ P, sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p i) :=
      sInf_eval_finset_sum P (fun i hi ↦ (hφ i (hP_sub hi)).superdiff_nonempty)
        (fun i hi ↦ (hφ i (hP_sub hi)).superdiff_isWeakStarCompact) g
    rw [hsup_A, hinf_P]
    let C : ℝ := ∑ i ∈ P, sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p i)
    have hshift : P.sup' hP_ne (fun k ↦
        sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m k) -
          ∑ i ∈ P.erase k, sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p i)) + C =
        P.sup' hP_ne (fun k ↦
          (sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m k) -
            ∑ i ∈ P.erase k, sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p i)) + C) := by
      have hm := (map_finset_sup' (OrderIso.addRight C) hP_ne (fun k ↦
        sSup ((fun v : StrongDual ℝ E ↦ v g) '' K_m k) -
          ∑ i ∈ P.erase k, sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p i))).symm
      simp only [Function.comp_def, OrderIso.addRight_apply] at hm
      exact hm.symm
    rw [hshift]
    refine Finset.sup'_congr hP_ne rfl fun k hk ↦ ?_
    have hsplit : C = sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p k) +
        ∑ i ∈ P.erase k, sInf ((fun w : StrongDual ℝ E ↦ w g) '' K_p i) := by
      dsimp only [C]
      exact (Finset.add_sum_erase P _ hk).symm
    dsimp only [d]
    linarith
  rw [hasRightDirDeriv_iff, ← hlim_eq]
  exact htend.congr' (hev_quot.mono fun _ h ↦ h.symm)

private lemma finset_sup'_neg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    s.sup' hs (fun k ↦ -f k) = -s.inf' hs f := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | @cons a s ha hs_ne ih =>
    rw [Finset.sup'_cons hs_ne, Finset.inf'_cons hs_ne, ih, max_neg_neg]

/-- Finite-minimum rule for quasidifferentials: letting `Q` be the active index set achieving
`s.inf' hs (fun j ↦ φ j x)`, the minimum `y ↦ s.inf' hs (fun k ↦ φ k y)` has quasidifferential
`[∑ j ∈ Q, K_m j, convexHull ℝ (⋃ k ∈ Q, K_p k - ∑ j ∈ Q.erase k, K_m j)]` at `x`. -/
theorem HasQuasidiffAt.finset_inf' {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    {φ : ι → E → ℝ} {x : E} {K_m K_p : ι → Set (StrongDual ℝ E)}
    (hφ : ∀ i ∈ s, HasQuasidiffAt (φ i) x (K_m i) (K_p i)) :
    let Q : Finset ι :=
      @Finset.filter ι (fun k ↦ φ k x = s.inf' hs (fun j ↦ φ j x)) (Classical.decPred _) s
    HasQuasidiffAt (fun y ↦ s.inf' hs (fun k ↦ φ k y)) x
      (∑ j ∈ Q, K_m j)
      (convexHull ℝ (⋃ k ∈ Q, K_p k - ∑ j ∈ Q.erase k, K_m j)) := by
  classical
  intro Q
  have hneg_sup : ∀ y : E, s.sup' hs (fun k ↦ -φ k y) = -s.inf' hs (fun k ↦ φ k y) := fun y ↦
    finset_sup'_neg hs (fun k ↦ φ k y)
  have hQ_eq : Q = @Finset.filter ι
      (fun k ↦ -φ k x = s.sup' hs (fun j ↦ -φ j x)) (Classical.decPred _) s := by
    ext k
    change k ∈ @Finset.filter ι (fun j ↦ φ j x = s.inf' hs (fun i ↦ φ i x))
        (Classical.decPred _) s ↔
      k ∈ @Finset.filter ι (fun j ↦ -φ j x = s.sup' hs (fun i ↦ -φ i x))
        (Classical.decPred _) s
    rw [Finset.mem_filter, Finset.mem_filter, hneg_sup x, neg_inj]
  have hsup := (HasQuasidiffAt.finset_sup' hs (φ := fun k y ↦ -φ k y)
    (K_m := fun k ↦ -K_p k) (K_p := fun k ↦ -K_m k) fun i hi ↦ (hφ i hi).neg).neg
  have hfun : (fun y ↦ -s.sup' hs (fun k ↦ -φ k y)) = fun y ↦ s.inf' hs (fun k ↦ φ k y) := by
    ext y; rw [hneg_sup y, neg_neg]
  have hsub : -(∑ j ∈ Q, -K_m j) = ∑ j ∈ Q, K_m j := by
    rw [set_finset_sum_neg, neg_neg]
  have hsuper : -convexHull ℝ (⋃ k ∈ Q, -K_p k - ∑ j ∈ Q.erase k, -K_m j) =
      convexHull ℝ (⋃ k ∈ Q, K_p k - ∑ j ∈ Q.erase k, K_m j) := by
    have heq_union : (⋃ k ∈ Q, -K_p k - ∑ j ∈ Q.erase k, -K_m j) =
        -(⋃ k ∈ Q, K_p k - ∑ j ∈ Q.erase k, K_m j) := by
      ext v
      simp only [Set.mem_iUnion, Set.mem_neg, exists_prop]
      constructor
      · rintro ⟨k, hk, hv⟩
        refine ⟨k, hk, ?_⟩
        rw [set_finset_sum_neg, ← set_neg_sub] at hv
        exact hv
      · rintro ⟨k, hk, hv⟩
        refine ⟨k, hk, ?_⟩
        rw [set_finset_sum_neg, ← set_neg_sub]
        exact hv
    rw [heq_union, ← set_neg_convexHull, neg_neg]
  change HasQuasidiffAt _ _ _ _ at hsup
  rw [← hQ_eq, hfun, hsub, hsuper] at hsup
  exact hsup

/-- Binary maximum rule when `φ₂ x < φ₁ x`: `D(max φ₁ φ₂)(x) = [K_m₁, K_p₁]`. -/
theorem HasQuasidiffAt.sup_gt {φ₁ φ₂ : E → ℝ} {x : E}
    {K_m₁ K_p₁ K_m₂ K_p₂ : Set (StrongDual ℝ E)}
    (h₁ : HasQuasidiffAt φ₁ x K_m₁ K_p₁) (h₂ : HasQuasidiffAt φ₂ x K_m₂ K_p₂)
    (hgt : φ₂ x < φ₁ x) :
    HasQuasidiffAt (fun y ↦ max (φ₁ y) (φ₂ y)) x K_m₁ K_p₁ := by
  refine ⟨h₁.subdiff_nonempty, h₁.subdiff_convex, h₁.subdiff_isWeakStarCompact,
    h₁.superdiff_nonempty, h₁.superdiff_convex, h₁.superdiff_isWeakStarCompact, fun g ↦ ?_⟩
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), φ₂ (x + α • g) < φ₁ (x + α • g) :=
    (hasRightDirDeriv_tendsto_add_smul (h₂.hasRightDirDeriv g)).eventually_lt
      (hasRightDirDeriv_tendsto_add_smul (h₁.hasRightDirDeriv g)) hgt
  rw [hasRightDirDeriv_iff]
  refine (hasRightDirDeriv_iff.1 (h₁.hasRightDirDeriv g)).congr' ?_
  filter_upwards [hev] with α hα
  rw [max_eq_left hα.le, max_eq_left hgt.le]

/-- Binary maximum rule when `φ₁ x < φ₂ x`: `D(max φ₁ φ₂)(x) = [K_m₂, K_p₂]`. -/
theorem HasQuasidiffAt.sup_lt {φ₁ φ₂ : E → ℝ} {x : E}
    {K_m₁ K_p₁ K_m₂ K_p₂ : Set (StrongDual ℝ E)}
    (h₁ : HasQuasidiffAt φ₁ x K_m₁ K_p₁) (h₂ : HasQuasidiffAt φ₂ x K_m₂ K_p₂)
    (hlt : φ₁ x < φ₂ x) :
    HasQuasidiffAt (fun y ↦ max (φ₁ y) (φ₂ y)) x K_m₂ K_p₂ := by
  simpa [max_comm] using h₂.sup_gt h₁ hlt

/-- Binary maximum rule when `φ₁ x = φ₂ x`:
`D(max φ₁ φ₂)(x) = [convexHull ℝ ((K_m₁ - K_p₂) ∪ (K_m₂ - K_p₁)), K_p₁ + K_p₂]`. -/
theorem HasQuasidiffAt.sup_eq {φ₁ φ₂ : E → ℝ} {x : E}
    {K_m₁ K_p₁ K_m₂ K_p₂ : Set (StrongDual ℝ E)}
    (h₁ : HasQuasidiffAt φ₁ x K_m₁ K_p₁) (h₂ : HasQuasidiffAt φ₂ x K_m₂ K_p₂)
    (heq : φ₁ x = φ₂ x) :
    HasQuasidiffAt (fun y ↦ max (φ₁ y) (φ₂ y)) x
      (convexHull ℝ ((K_m₁ - K_p₂) ∪ (K_m₂ - K_p₁))) (K_p₁ + K_p₂) := by
  classical
  let s : Finset Bool := {false, true}
  have hs : s.Nonempty := ⟨true, by simp [s]⟩
  let φ : Bool → E → ℝ := fun b ↦ cond b φ₁ φ₂
  let K_m : Bool → Set (StrongDual ℝ E) := fun b ↦ cond b K_m₁ K_m₂
  let K_p : Bool → Set (StrongDual ℝ E) := fun b ↦ cond b K_p₁ K_p₂
  have hqd := HasQuasidiffAt.finset_sup' hs (φ := φ) (x := x) (K_m := K_m) (K_p := K_p) fun b _ ↦ by
    cases b <;> assumption
  have hP : @Finset.filter Bool (fun k ↦ φ k x = s.sup' hs (fun j ↦ φ j x))
      (Classical.decPred _) s = s := by
    ext b
    simp only [Finset.mem_filter, s, φ]
    cases b <;> simp [heq]
  have hfun : (fun y ↦ s.sup' hs (fun k ↦ φ k y)) = fun y ↦ max (φ₁ y) (φ₂ y) := by
    ext y
    refine le_antisymm (Finset.sup'_le hs _ fun b _ ↦ ?_) (max_le ?_ ?_)
    · cases b <;> simp [φ]
    · have hmem : true ∈ s := by simp [s]
      exact le_trans (by simp [φ]) (Finset.le_sup' (fun k ↦ φ k y) hmem)
    · have hmem : false ∈ s := by simp [s]
      exact le_trans (by simp [φ]) (Finset.le_sup' (fun k ↦ φ k y) hmem)
  have hsub : (⋃ k ∈ s, K_m k - ∑ i ∈ s.erase k, K_p i) = (K_m₁ - K_p₂) ∪ (K_m₂ - K_p₁) := by
    have herase_true : s.erase true = {false} := by decide
    have herase_false : s.erase false = {true} := by decide
    ext v
    simp only [Set.mem_iUnion, Set.mem_union, exists_prop, Bool.exists_bool, Finset.mem_insert,
      Finset.mem_singleton, s, herase_true, herase_false, Finset.sum_singleton, K_m, K_p,
      Bool.cond_false, Bool.cond_true]
    tauto
  have hsuper : (∑ i ∈ s, K_p i) = K_p₁ + K_p₂ := by
    simp only [s, Finset.sum_pair (by decide : (false : Bool) ≠ true), K_p, Bool.cond_false,
      Bool.cond_true, add_comm]
  dsimp only at hqd
  rw [hP, hfun, hsub, hsuper] at hqd
  exact hqd

/-- Binary minimum rule when `φ₁ x < φ₂ x`: `D(min φ₁ φ₂)(x) = [K_m₁, K_p₁]`. -/
theorem HasQuasidiffAt.inf_lt {φ₁ φ₂ : E → ℝ} {x : E}
    {K_m₁ K_p₁ K_m₂ K_p₂ : Set (StrongDual ℝ E)}
    (h₁ : HasQuasidiffAt φ₁ x K_m₁ K_p₁) (h₂ : HasQuasidiffAt φ₂ x K_m₂ K_p₂)
    (hlt : φ₁ x < φ₂ x) :
    HasQuasidiffAt (fun y ↦ min (φ₁ y) (φ₂ y)) x K_m₁ K_p₁ := by
  have h := (h₁.neg.sup_gt h₂.neg (by linarith)).neg
  simpa [max_neg_neg] using h

/-- Binary minimum rule when `φ₂ x < φ₁ x`: `D(min φ₁ φ₂)(x) = [K_m₂, K_p₂]`. -/
theorem HasQuasidiffAt.inf_gt {φ₁ φ₂ : E → ℝ} {x : E}
    {K_m₁ K_p₁ K_m₂ K_p₂ : Set (StrongDual ℝ E)}
    (h₁ : HasQuasidiffAt φ₁ x K_m₁ K_p₁) (h₂ : HasQuasidiffAt φ₂ x K_m₂ K_p₂)
    (hgt : φ₂ x < φ₁ x) :
    HasQuasidiffAt (fun y ↦ min (φ₁ y) (φ₂ y)) x K_m₂ K_p₂ := by
  simpa [min_comm] using h₂.inf_lt h₁ hgt

/-- Binary minimum rule when `φ₁ x = φ₂ x`:
`D(min φ₁ φ₂)(x) = [K_m₁ + K_m₂, convexHull ℝ ((K_p₁ - K_m₂) ∪ (K_p₂ - K_m₁))]`. -/
theorem HasQuasidiffAt.inf_eq {φ₁ φ₂ : E → ℝ} {x : E}
    {K_m₁ K_p₁ K_m₂ K_p₂ : Set (StrongDual ℝ E)}
    (h₁ : HasQuasidiffAt φ₁ x K_m₁ K_p₁) (h₂ : HasQuasidiffAt φ₂ x K_m₂ K_p₂)
    (heq : φ₁ x = φ₂ x) :
    HasQuasidiffAt (fun y ↦ min (φ₁ y) (φ₂ y)) x
      (K_m₁ + K_m₂) (convexHull ℝ ((K_p₁ - K_m₂) ∪ (K_p₂ - K_m₁))) := by
  have h := (h₁.neg.sup_eq h₂.neg (by linarith)).neg
  have hsub : -(-K_m₁ + -K_m₂) = K_m₁ + K_m₂ := by rw [set_neg_add, neg_neg, neg_neg]
  have hsuper : -convexHull ℝ ((-K_p₁ - (-K_m₂)) ∪ (-K_p₂ - (-K_m₁))) =
      convexHull ℝ ((K_p₁ - K_m₂) ∪ (K_p₂ - K_m₁)) := by
    rw [← set_neg_sub, ← set_neg_sub, ← set_neg_union, ← set_neg_convexHull, neg_neg]
  rw [hsub, hsuper] at h
  simpa [max_neg_neg] using h

/-- Absolute value rule when `0 < φ x`: `D|φ|(x) = [K_m, K_p]`. -/
theorem HasQuasidiffAt.abs_pos {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (hφ : HasQuasidiffAt φ x K_m K_p) (hpos : 0 < φ x) :
    HasQuasidiffAt (fun y ↦ |φ y|) x K_m K_p := by
  simpa [abs_eq_max_neg] using hφ.sup_gt hφ.neg (by linarith)

/-- Absolute value rule when `φ x < 0`: `D|φ|(x) = [-K_p, -K_m]`. -/
theorem HasQuasidiffAt.abs_neg {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (hφ : HasQuasidiffAt φ x K_m K_p) (hneg : φ x < 0) :
    HasQuasidiffAt (fun y ↦ |φ y|) x (-K_p) (-K_m) := by
  simpa [abs_eq_max_neg] using hφ.sup_lt hφ.neg (by linarith)

/-- Absolute value rule when `φ x = 0`:
`D|φ|(x) = [convexHull ℝ (((2 : ℝ) • K_m) ∪ ((-2 : ℝ) • K_p)), K_p - K_m]`. -/
theorem HasQuasidiffAt.abs_zero {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (hφ : HasQuasidiffAt φ x K_m K_p) (hzero : φ x = 0) :
    HasQuasidiffAt (fun y ↦ |φ y|) x
      (convexHull ℝ (((2 : ℝ) • K_m) ∪ ((-2 : ℝ) • K_p))) (K_p - K_m) := by
  have h := hφ.sup_eq hφ.neg (by linarith)
  rw [convex_sub_neg_self_eq_two_smul hφ.subdiff_convex,
    convex_neg_sub_self_eq_neg_two_smul hφ.superdiff_convex, ← sub_eq_add_neg] at h
  simpa [abs_eq_max_neg] using h

/-- Absolute value of the difference of a Fréchet-differentiable function `f₁` and a
quasidifferentiable function `f₂` at an equality point `f₁ x = f₂ x`. -/
theorem HasQuasidiffAt.abs_fderiv_sub_zero {f₁ f₂ : E → ℝ} {f₁' : StrongDual ℝ E} {x : E}
    {K_m K_p : Set (StrongDual ℝ E)} (hf₂ : HasQuasidiffAt f₂ x K_m K_p)
    (hf₁ : HasFDerivAt f₁ f₁' x) (heq : f₁ x = f₂ x) :
    HasQuasidiffAt (fun y ↦ |f₁ y - f₂ y|) x
      (convexHull ℝ (({f₁'} - (2 : ℝ) • K_p) ∪ ({-f₁'} + (2 : ℝ) • K_m))) (-K_m + K_p) := by
  have h₁ : HasQuasidiffAt (fun y ↦ f₁ y - f₂ y) x ({f₁'} - K_p) (-K_m) := by
    have h0 := hf₁.hasQuasidiffAt_left.sub hf₂
    have hz : ({0} : Set (StrongDual ℝ E)) - K_m = -K_m := by simp
    rwa [hz] at h0
  have h₂ : HasQuasidiffAt (fun y ↦ f₂ y - f₁ y) x (K_m - {f₁'}) K_p := by
    have h0 := hf₂.sub hf₁.hasQuasidiffAt_right
    have hz : K_p - ({0} : Set (StrongDual ℝ E)) = K_p := by simp
    rwa [hz] at h0
  have hsup := h₁.sup_eq h₂ (by linarith)
  have hL : ({f₁'} - K_p) - K_p = {f₁'} - (2 : ℝ) • K_p :=
    set_sub_sub_self_eq_sub_two_smul hf₂.superdiff_convex
  have hR : (K_m - {f₁'}) - (-K_m) = {-f₁'} + (2 : ℝ) • K_m := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg, Set.neg_singleton,
      add_comm K_m {-f₁'}, add_assoc, convex_add_self_eq_two_smul hf₂.subdiff_convex]
  have hfun : (fun y ↦ max (f₁ y - f₂ y) (f₂ y - f₁ y)) = fun y ↦ |f₁ y - f₂ y| := by
    ext y
    rw [show f₂ y - f₁ y = -(f₁ y - f₂ y) by ring, abs_eq_max_neg]
  rw [hL, hR, hfun] at hsup
  exact hsup

/-- Positive-part rule when `0 < φ x`: `D(max φ 0)(x) = [K_m, K_p]`. -/
theorem HasQuasidiffAt.posPart_pos {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (hφ : HasQuasidiffAt φ x K_m K_p) (hpos : 0 < φ x) :
    HasQuasidiffAt (fun y ↦ max (φ y) 0) x K_m K_p :=
  hφ.sup_gt (hasQuasidiffAt_const 0 x) hpos

/-- Positive-part rule when `φ x < 0`: `D(max φ 0)(x) = [{0}, {0}]`. -/
theorem HasQuasidiffAt.posPart_neg {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (hφ : HasQuasidiffAt φ x K_m K_p) (hneg : φ x < 0) :
    HasQuasidiffAt (fun y ↦ max (φ y) 0) x {0} {0} :=
  hφ.sup_lt (hasQuasidiffAt_const 0 x) hneg

/-- Positive-part rule when `φ x = 0`: `D(max φ 0)(x) = [convexHull ℝ (K_m ∪ (-K_p)), K_p]`. -/
theorem HasQuasidiffAt.posPart_zero {φ : E → ℝ} {x : E} {K_m K_p : Set (StrongDual ℝ E)}
    (hφ : HasQuasidiffAt φ x K_m K_p) (hzero : φ x = 0) :
    HasQuasidiffAt (fun y ↦ max (φ y) 0) x (convexHull ℝ (K_m ∪ (-K_p))) K_p := by
  have h := hφ.sup_eq (hasQuasidiffAt_const 0 x) hzero
  have hsub1 : K_m - ({0} : Set (StrongDual ℝ E)) = K_m := by simp
  have hsub2 : ({0} : Set (StrongDual ℝ E)) - K_p = -K_p := by simp
  have hadd : K_p + ({0} : Set (StrongDual ℝ E)) = K_p := by simp
  rwa [hsub1, hsub2, hadd] at h

end NormedCalculus

/-! ### Hilbert-Space Inner Quasidifferential Calculus -/

section InnerCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toDual_image_smul (c : ℝ) (S : Set H) :
    InnerProductSpace.toDual ℝ H '' (c • S) = c • (InnerProductSpace.toDual ℝ H '' S) := by
  ext ξ
  simp only [Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨InnerProductSpace.toDual ℝ H v, ⟨v, hv, rfl⟩, (map_smul _ c v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨c • v, ⟨v, hv, rfl⟩, map_smul _ c v⟩

private lemma toDual_image_neg (S : Set H) :
    InnerProductSpace.toDual ℝ H '' (-S) = -(InnerProductSpace.toDual ℝ H '' S) := by
  ext ξ
  simp only [Set.mem_image, Set.mem_neg]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨-v, by simpa using hv, by simp⟩
  · rintro ⟨v, hv, hv_eq⟩
    refine ⟨-v, by simpa using hv, ?_⟩
    rw [map_neg, hv_eq, neg_neg]

private lemma toDual_image_add (S₁ S₂ : Set H) :
    InnerProductSpace.toDual ℝ H '' (S₁ + S₂) =
      (InnerProductSpace.toDual ℝ H '' S₁) + (InnerProductSpace.toDual ℝ H '' S₂) :=
  Set.image_add (InnerProductSpace.toDual ℝ H)

private lemma toDual_image_sub (S₁ S₂ : Set H) :
    InnerProductSpace.toDual ℝ H '' (S₁ - S₂) =
      (InnerProductSpace.toDual ℝ H '' S₁) - (InnerProductSpace.toDual ℝ H '' S₂) := by
  rw [sub_eq_add_neg, toDual_image_add, toDual_image_neg, ← sub_eq_add_neg]

private lemma toDual_image_finset_sum {ι : Type*} (s : Finset ι) (S : ι → Set H) :
    InnerProductSpace.toDual ℝ H '' (∑ i ∈ s, S i) =
      ∑ i ∈ s, InnerProductSpace.toDual ℝ H '' S i := by
  classical
  induction s using Finset.induction with
  | empty => simp [set_zero_eq_singleton]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, toDual_image_add, ih]

private lemma toDual_image_convexHull (S : Set H) :
    InnerProductSpace.toDual ℝ H '' convexHull ℝ S =
      convexHull ℝ (InnerProductSpace.toDual ℝ H '' S) :=
  (InnerProductSpace.toDual ℝ H).toLinearIsometry.toLinearMap.image_convexHull S

/-- Left inner quasidifferential of a Fréchet-differentiable function on a Hilbert space. -/
theorem _root_.HasFDerivAt.hasInnerQuasidiffAt_left {φ : H → ℝ} {f' : StrongDual ℝ H} {x : H}
    (hf : HasFDerivAt φ f' x) :
    HasInnerQuasidiffAt φ x {(InnerProductSpace.toDual ℝ H).symm f'} {0} := by
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt, Set.image_singleton, Set.image_singleton,
    (InnerProductSpace.toDual ℝ H).apply_symm_apply f', map_zero]
  exact hf.hasQuasidiffAt_left

/-- Left inner quasidifferential of a gradient-differentiable function on a Hilbert space. -/
theorem _root_.HasGradientAt.hasInnerQuasidiffAt_left {φ : H → ℝ} {g' : H} {x : H}
    (hf : HasGradientAt φ g' x) : HasInnerQuasidiffAt φ x {g'} {0} := by
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt, Set.image_singleton, Set.image_singleton,
    map_zero]
  exact hf.hasFDerivAt.hasQuasidiffAt_left

omit [CompleteSpace H] in
/-- Every constant function has inner quasidifferential `[{0}, {0}]` at any point. -/
theorem hasInnerQuasidiffAt_const (c : ℝ) (x : H) :
    HasInnerQuasidiffAt (fun _ : H ↦ c) x {0} {0} := by
  simp

/-- Nonnegative scalar multiplication rule for inner quasidifferentials. -/
theorem HasInnerQuasidiffAt.const_mul_nonneg {φ : H → ℝ} {x : H} {V W : Set H}
    (hφ : HasInnerQuasidiffAt φ x V W) {c : ℝ} (hc : 0 ≤ c) :
    HasInnerQuasidiffAt (fun y ↦ c * φ y) x (c • V) (c • W) := by
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt, toDual_image_smul, toDual_image_smul]
  exact (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 hφ).const_mul_nonneg hc

/-- Nonpositive scalar multiplication rule for inner quasidifferentials. -/
theorem HasInnerQuasidiffAt.const_mul_nonpos {φ : H → ℝ} {x : H} {V W : Set H}
    (hφ : HasInnerQuasidiffAt φ x V W) {c : ℝ} (hc : c ≤ 0) :
    HasInnerQuasidiffAt (fun y ↦ c * φ y) x (c • W) (c • V) := by
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt, toDual_image_smul, toDual_image_smul]
  exact (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 hφ).const_mul_nonpos hc

/-- Negation rule for inner quasidifferentials. -/
theorem HasInnerQuasidiffAt.neg {φ : H → ℝ} {x : H} {V W : Set H}
    (hφ : HasInnerQuasidiffAt φ x V W) :
    HasInnerQuasidiffAt (fun y ↦ -φ y) x (-W) (-V) := by
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt, toDual_image_neg, toDual_image_neg]
  exact (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 hφ).neg

/-- Addition rule for inner quasidifferentials. -/
theorem HasInnerQuasidiffAt.add {φ₁ φ₂ : H → ℝ} {x : H} {V₁ W₁ V₂ W₂ : Set H}
    (h₁ : HasInnerQuasidiffAt φ₁ x V₁ W₁) (h₂ : HasInnerQuasidiffAt φ₂ x V₂ W₂) :
    HasInnerQuasidiffAt (fun y ↦ φ₁ y + φ₂ y) x (V₁ + V₂) (W₁ + W₂) := by
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt, toDual_image_add, toDual_image_add]
  exact (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 h₁).add
    (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 h₂)

/-- Subtraction rule for inner quasidifferentials. -/
theorem HasInnerQuasidiffAt.sub {φ₁ φ₂ : H → ℝ} {x : H} {V₁ W₁ V₂ W₂ : Set H}
    (h₁ : HasInnerQuasidiffAt φ₁ x V₁ W₁) (h₂ : HasInnerQuasidiffAt φ₂ x V₂ W₂) :
    HasInnerQuasidiffAt (fun y ↦ φ₁ y - φ₂ y) x (V₁ - W₂) (W₁ - V₂) := by
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt, toDual_image_sub, toDual_image_sub]
  exact (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 h₁).sub
    (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 h₂)

/-- Finite-sum rule for inner quasidifferentials. -/
theorem HasInnerQuasidiffAt.finset_sum {ι : Type*} (s : Finset ι) {φ : ι → H → ℝ} {x : H}
    {V W : ι → Set H} (hφ : ∀ i ∈ s, HasInnerQuasidiffAt (φ i) x (V i) (W i)) :
    HasInnerQuasidiffAt (fun y ↦ ∑ i ∈ s, φ i y) x (∑ i ∈ s, V i) (∑ i ∈ s, W i) := by
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt, toDual_image_finset_sum,
    toDual_image_finset_sum]
  exact HasQuasidiffAt.finset_sum s fun i hi ↦
    hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 (hφ i hi)

/-- Finite-maximum rule for inner quasidifferentials. -/
theorem HasInnerQuasidiffAt.finset_sup' {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    {φ : ι → H → ℝ} {x : H} {V W : ι → Set H}
    (hφ : ∀ i ∈ s, HasInnerQuasidiffAt (φ i) x (V i) (W i)) :
    let P : Finset ι :=
      @Finset.filter ι (fun k ↦ φ k x = s.sup' hs (fun j ↦ φ j x)) (Classical.decPred _) s
    HasInnerQuasidiffAt (fun y ↦ s.sup' hs (fun k ↦ φ k y)) x
      (convexHull ℝ (⋃ k ∈ P, V k - ∑ i ∈ P.erase k, W i)) (∑ i ∈ P, W i) := by
  intro P
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt, toDual_image_convexHull,
    Set.image_iUnion₂, toDual_image_finset_sum]
  have heq : (⋃ k ∈ P, InnerProductSpace.toDual ℝ H '' (V k - ∑ i ∈ P.erase k, W i)) =
      ⋃ k ∈ P, (InnerProductSpace.toDual ℝ H '' V k) -
        ∑ i ∈ P.erase k, InnerProductSpace.toDual ℝ H '' W i := by
    refine Set.iUnion₂_congr fun k _ ↦ ?_
    rw [toDual_image_sub, toDual_image_finset_sum]
  rw [heq]
  exact HasQuasidiffAt.finset_sup' hs fun i hi ↦
    hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 (hφ i hi)

/-- Finite-minimum rule for inner quasidifferentials. -/
theorem HasInnerQuasidiffAt.finset_inf' {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    {φ : ι → H → ℝ} {x : H} {V W : ι → Set H}
    (hφ : ∀ i ∈ s, HasInnerQuasidiffAt (φ i) x (V i) (W i)) :
    let Q : Finset ι :=
      @Finset.filter ι (fun k ↦ φ k x = s.inf' hs (fun j ↦ φ j x)) (Classical.decPred _) s
    HasInnerQuasidiffAt (fun y ↦ s.inf' hs (fun k ↦ φ k y)) x
      (∑ j ∈ Q, V j) (convexHull ℝ (⋃ k ∈ Q, W k - ∑ j ∈ Q.erase k, V j)) := by
  intro Q
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt, toDual_image_finset_sum,
    toDual_image_convexHull, Set.image_iUnion₂]
  have heq : (⋃ k ∈ Q, InnerProductSpace.toDual ℝ H '' (W k - ∑ j ∈ Q.erase k, V j)) =
      ⋃ k ∈ Q, (InnerProductSpace.toDual ℝ H '' W k) -
        ∑ j ∈ Q.erase k, InnerProductSpace.toDual ℝ H '' V j := by
    refine Set.iUnion₂_congr fun k _ ↦ ?_
    rw [toDual_image_sub, toDual_image_finset_sum]
  rw [heq]
  exact HasQuasidiffAt.finset_inf' hs fun i hi ↦
    hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 (hφ i hi)

/-- Absolute value rule for inner quasidifferentials when `0 < φ x`. -/
theorem HasInnerQuasidiffAt.abs_pos {φ : H → ℝ} {x : H} {V W : Set H}
    (hφ : HasInnerQuasidiffAt φ x V W) (hpos : 0 < φ x) :
    HasInnerQuasidiffAt (fun y ↦ |φ y|) x V W := by
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt]
  exact (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 hφ).abs_pos hpos

/-- Absolute value rule for inner quasidifferentials when `φ x < 0`. -/
theorem HasInnerQuasidiffAt.abs_neg {φ : H → ℝ} {x : H} {V W : Set H}
    (hφ : HasInnerQuasidiffAt φ x V W) (hneg : φ x < 0) :
    HasInnerQuasidiffAt (fun y ↦ |φ y|) x (-W) (-V) := by
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt, toDual_image_neg, toDual_image_neg]
  exact (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 hφ).abs_neg hneg

/-- Absolute value rule for inner quasidifferentials when `φ x = 0`. -/
theorem HasInnerQuasidiffAt.abs_zero {φ : H → ℝ} {x : H} {V W : Set H}
    (hφ : HasInnerQuasidiffAt φ x V W) (hzero : φ x = 0) :
    HasInnerQuasidiffAt (fun y ↦ |φ y|) x
      (convexHull ℝ (((2 : ℝ) • V) ∪ ((-2 : ℝ) • W))) (W - V) := by
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt, toDual_image_convexHull,
    Set.image_union, toDual_image_smul, toDual_image_smul, toDual_image_sub]
  exact (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 hφ).abs_zero hzero

/-- Absolute value of the difference of a gradient-differentiable function `f₁` and an inner
quasidifferentiable function `f₂` at an equality point `f₁ x = f₂ x`. -/
theorem HasInnerQuasidiffAt.abs_gradient_sub_zero {f₁ f₂ : H → ℝ} {g₁ : H} {x : H}
    {V W : Set H} (hf₂ : HasInnerQuasidiffAt f₂ x V W)
    (hf₁ : HasGradientAt f₁ g₁ x) (heq : f₁ x = f₂ x) :
    HasInnerQuasidiffAt (fun y ↦ |f₁ y - f₂ y|) x
      (convexHull ℝ (({g₁} - (2 : ℝ) • W) ∪ ({-g₁} + (2 : ℝ) • V))) (-V + W) := by
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt, toDual_image_convexHull,
    Set.image_union, toDual_image_sub, toDual_image_add, Set.image_singleton,
    Set.image_singleton, toDual_image_smul, toDual_image_smul,
    toDual_image_add, toDual_image_neg, map_neg]
  exact (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 hf₂).abs_fderiv_sub_zero
    hf₁.hasFDerivAt heq

/-- Positive-part rule for inner quasidifferentials when `0 < φ x`. -/
theorem HasInnerQuasidiffAt.posPart_pos {φ : H → ℝ} {x : H} {V W : Set H}
    (hφ : HasInnerQuasidiffAt φ x V W) (hpos : 0 < φ x) :
    HasInnerQuasidiffAt (fun y ↦ max (φ y) 0) x V W := by
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt]
  exact (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 hφ).posPart_pos hpos

/-- Positive-part rule for inner quasidifferentials when `φ x < 0`. -/
theorem HasInnerQuasidiffAt.posPart_neg {φ : H → ℝ} {x : H} {V W : Set H}
    (hφ : HasInnerQuasidiffAt φ x V W) (hneg : φ x < 0) :
    HasInnerQuasidiffAt (fun y ↦ max (φ y) 0) x {0} {0} := by
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt, Set.image_singleton, map_zero]
  exact (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 hφ).posPart_neg hneg

/-- Positive-part rule for inner quasidifferentials when `φ x = 0`. -/
theorem HasInnerQuasidiffAt.posPart_zero {φ : H → ℝ} {x : H} {V W : Set H}
    (hφ : HasInnerQuasidiffAt φ x V W) (hzero : φ x = 0) :
    HasInnerQuasidiffAt (fun y ↦ max (φ y) 0) x (convexHull ℝ (V ∪ (-W))) W := by
  rw [← hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt, toDual_image_convexHull,
    Set.image_union, toDual_image_neg]
  exact (hasQuasidiffAt_toDual_iff_hasInnerQuasidiffAt.2 hφ).posPart_zero hzero

end InnerCalculus

/-! ### Non-Vacuity Calculus Witness -/

section CalculusWitness

/-- Non-vacuity calculus witness on `EuclideanSpace ℝ (Fin 2)`: using the inner quasidifferential
calculus rules, `φ x = max (|x 0| - x 1) 0` at `0` has inner quasidifferential
`[convexHull ℝ {e₀, -e₀, e₁}, {-e₁}]`, and its right-hand directional derivative in direction
`g` equals `max (|g 0| - g 1) 0`. -/
theorem euclidean_fin_two_posPart_abs_sub_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ max (|x 0| - x 1) 0
    HasInnerQuasidiffAt φ 0 (convexHull ℝ {e₀, -e₀, e₁}) {-e₁} ∧
      ∀ g : EuclideanSpace ℝ (Fin 2), rightDirDeriv φ 0 g = max (|g 0| - g 1) 0 := by
  intro e₀ e₁ φ
  have he0 : ∀ x : EuclideanSpace ℝ (Fin 2), x 0 = ⟪e₀, x⟫_ℝ := fun x ↦ by
    simp [e₀, PiLp.inner_apply, Fin.sum_univ_two]
  have he1 : ∀ x : EuclideanSpace ℝ (Fin 2), x 1 = ⟪e₁, x⟫_ℝ := fun x ↦ by
    simp [e₁, PiLp.inner_apply, Fin.sum_univ_two]
  have hg0 : HasGradientAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) e₀ 0 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) =
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀) := by
      ext x; simpa [InnerProductSpace.toDual_apply_apply] using he0 x
    rw [hfun]
    simpa using (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀).hasFDerivAt.hasGradientAt
  have hg1 : HasGradientAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) e₁ 0 := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) =
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁) := by
      ext x; simpa [InnerProductSpace.toDual_apply_apply] using he1 x
    rw [hfun]
    simpa using (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₁).hasFDerivAt.hasGradientAt
  have habs0 : HasInnerQuasidiffAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) 0
      (convexHull ℝ ({e₀} ∪ {-e₀})) {0} := by
    have hc := hasInnerQuasidiffAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))
    have h0 := hc.abs_gradient_sub_zero hg0 (by simp)
    have hsub1 : ({e₀} : Set (EuclideanSpace ℝ (Fin 2))) - (2 : ℝ) • {0} = {e₀} := by simp
    have hsub2 : ({-e₀} : Set (EuclideanSpace ℝ (Fin 2))) + (2 : ℝ) • {0} = {-e₀} := by simp
    have hadd : -({0} : Set (EuclideanSpace ℝ (Fin 2))) + {0} = {0} := by simp
    simpa [hsub1, hsub2, hadd] using h0
  have hsub_qd : HasInnerQuasidiffAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| - x 1) 0
      (convexHull ℝ ({e₀} ∪ {-e₀})) {-e₁} := by
    have h1 := habs0.sub hg1.hasInnerQuasidiffAt_left
    have hs1 : convexHull ℝ ({e₀} ∪ {-e₀}) - ({0} : Set (EuclideanSpace ℝ (Fin 2))) =
        convexHull ℝ ({e₀} ∪ {-e₀}) := by simp
    have hs2 : ({0} : Set (EuclideanSpace ℝ (Fin 2))) - {e₁} = {-e₁} := by simp
    rwa [hs1, hs2] at h1
  have hpos_qd : HasInnerQuasidiffAt φ 0 (convexHull ℝ {e₀, -e₀, e₁}) {-e₁} := by
    have h2 := hsub_qd.posPart_zero (by simp)
    have hset : convexHull ℝ (convexHull ℝ ({e₀} ∪ {-e₀}) ∪ -({-e₁} : Set _)) =
        convexHull ℝ {e₀, -e₀, e₁} := by
      rw [convexHull_convexHull_union_left, Set.neg_singleton, neg_neg]
      congr 1
      ext z
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
      tauto
    rwa [hset] at h2
  refine ⟨hpos_qd, fun g ↦ ?_⟩
  have hdir_exact : HasRightDirDeriv φ 0 g (max (|g 0| - g 1) 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    simp only [φ, zero_add, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, abs_zero, sub_zero,
      max_self, abs_mul, abs_of_pos hα]
    rw [← mul_sub, ← mul_zero α, ← mul_max_of_nonneg _ _ hα.le, mul_div_cancel_left₀ _ hα.ne',
      mul_zero]
  exact (hpos_qd.hasRightDirDeriv g).unique hdir_exact ▸ (hpos_qd.rightDirDeriv_eq g).symm ▸
    rfl

end CalculusWitness

end VariationalAnalysis
