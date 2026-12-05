module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Spitzer–Baxter–Sparre Andersen Identity for Discrete-Jump Random Walks

This module develops the algebraic and analytic Spitzer–Baxter–Sparre Andersen fluctuation
identities for discrete-time random walks on `ℤ` with finitely supported step weights
`w : AddMonoidAlgebra ℝ ℤ`.

## Main declarations

- `PaperLib.ProbabilityTheory.posProj`, `PaperLib.ProbabilityTheory.negProj`: complementary
  half-line projections on `AddMonoidAlgebra ℝ ℤ` retaining nonnegative and strictly negative
  coordinates, with Wiener–Hopf subalgebra closure laws
  `PaperLib.ProbabilityTheory.posProj_mul_of_mem` and
  `PaperLib.ProbabilityTheory.negProj_mul_of_mem`.
- `PaperLib.ProbabilityTheory.aug`: the total-mass augmentation algebra homomorphism
  `AddMonoidAlgebra ℝ ℤ →ₐ[ℝ] ℝ`.
- `PaperLib.ProbabilityTheory.survDist`, `PaperLib.ProbabilityTheory.survProb`,
  `PaperLib.ProbabilityTheory.nonnegProb`, `PaperLib.ProbabilityTheory.returnProb`: half-line
  survival distributions, survival weights, nonnegative marginal weights, and return-to-zero
  weights, together with path-sum representations
  `PaperLib.ProbabilityTheory.survProb_eq_sum_paths`,
  `PaperLib.ProbabilityTheory.nonnegProb_eq_sum_paths`, and
  `PaperLib.ProbabilityTheory.returnProb_eq_sum_paths`.
- `PaperLib.ProbabilityTheory.mul_survProb_eq_sum`: the unconditional Spitzer–Baxter–Sparre
  Andersen algebraic recurrence `(n : ℝ) * survProb w n` in terms of
  `nonnegProb w m * survProb w (n - m)`.
- `PaperLib.ProbabilityTheory.IsProbStepLaw`: predicate for probability step laws on `ℤ`
  (`0 ≤ w.coeff k` and `aug w = 1`).
- `PaperLib.ProbabilityTheory.tsum_survProb_mul_pow`: exponential generating function identity for
  survival probabilities on `(-1, 1)`.
- `PaperLib.ProbabilityTheory.nonnegProb_eq_half_one_add_returnProb`,
  `PaperLib.ProbabilityTheory.tsum_survProb_mul_pow_of_symm`: Sparre Andersen's square-root
  generating function factorization for symmetric probability step laws.
-/

public section

namespace PaperLib.ProbabilityTheory

open scoped PowerSeries

/-! ### Half-line projections and total mass augmentation -/

section ProjectionsAndAugmentation

/-- The positivity-truncation linear projection on `AddMonoidAlgebra ℝ ℤ`, retaining
coefficients at nonnegative indices `k ≥ 0`. -/
noncomputable def posProj : AddMonoidAlgebra ℝ ℤ →ₗ[ℝ] AddMonoidAlgebra ℝ ℤ where
  toFun f := AddMonoidAlgebra.ofCoeff (f.coeff.filter (0 ≤ ·))
  map_add' f g := by
    ext k; simp only [AddMonoidAlgebra.coeff_add, Finsupp.filter_apply, Finsupp.add_apply]
    split_ifs <;> simp
  map_smul' r f := by
    ext k
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.filter_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- The strict-negativity linear projection on `AddMonoidAlgebra ℝ ℤ`, retaining
coefficients at strictly negative indices `k < 0`. -/
noncomputable def negProj : AddMonoidAlgebra ℝ ℤ →ₗ[ℝ] AddMonoidAlgebra ℝ ℤ :=
  LinearMap.id - posProj

lemma posProj_def (f : AddMonoidAlgebra ℝ ℤ) :
    posProj f = AddMonoidAlgebra.ofCoeff (f.coeff.filter (0 ≤ ·)) := by rfl

lemma negProj_def (f : AddMonoidAlgebra ℝ ℤ) :
    negProj f = f - posProj f := by rfl

@[simp, grind =]
lemma posProj_apply (f : AddMonoidAlgebra ℝ ℤ) (k : ℤ) :
    (posProj f).coeff k = if 0 ≤ k then f.coeff k else 0 := by
  simp [posProj_def, Finsupp.filter_apply]

@[simp, grind =]
lemma negProj_apply (f : AddMonoidAlgebra ℝ ℤ) (k : ℤ) :
    (negProj f).coeff k = if k < 0 then f.coeff k else 0 := by
  rw [negProj_def, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, posProj_apply]
  split_ifs <;> first | omega | simp

@[simp] lemma posProj_one : posProj (1 : AddMonoidAlgebra ℝ ℤ) = 1 := by
  ext k; rw [posProj_apply]; by_cases hk : k = 0 <;> simp [AddMonoidAlgebra.one_def, hk]

@[simp] lemma posProj_posProj (f : AddMonoidAlgebra ℝ ℤ) : posProj (posProj f) = posProj f := by
  ext k; simp only [posProj_apply]; split_ifs <;> rfl

@[simp] lemma negProj_negProj (f : AddMonoidAlgebra ℝ ℤ) : negProj (negProj f) = negProj f := by
  ext k; simp only [negProj_apply]; split_ifs <;> rfl

@[simp] lemma posProj_negProj (f : AddMonoidAlgebra ℝ ℤ) : posProj (negProj f) = 0 := by
  ext k; rw [posProj_apply, negProj_apply]; split_ifs <;> first | omega | rfl

@[simp] lemma negProj_posProj (f : AddMonoidAlgebra ℝ ℤ) : negProj (posProj f) = 0 := by
  ext k; rw [negProj_apply, posProj_apply]; split_ifs <;> first | omega | rfl

@[simp] lemma posProj_add_negProj (f : AddMonoidAlgebra ℝ ℤ) : posProj f + negProj f = f := by
  rw [negProj_def, add_sub_cancel]

/-- Membership characterization for the nonnegative half-line subalgebra: `posProj f = f` iff all
strictly negative coefficients vanish. -/
lemma posProj_eq_self_iff {f : AddMonoidAlgebra ℝ ℤ} :
    posProj f = f ↔ ∀ k : ℤ, k < 0 → f.coeff k = 0 := by
  rw [← AddMonoidAlgebra.coeff_inj, Finsupp.ext_iff]
  refine ⟨fun h k hk ↦ ?_, fun h k ↦ ?_⟩
  · simpa [posProj_apply, not_le.mpr hk] using (h k).symm
  · rw [posProj_apply]; split_ifs with hk; exacts [rfl, (h k (not_le.mp hk)).symm]

/-- Membership characterization for the strictly negative subalgebra: `negProj f = f` iff all
nonnegative coefficients vanish. -/
lemma negProj_eq_self_iff {f : AddMonoidAlgebra ℝ ℤ} :
    negProj f = f ↔ ∀ k : ℤ, 0 ≤ k → f.coeff k = 0 := by
  rw [← AddMonoidAlgebra.coeff_inj, Finsupp.ext_iff]
  refine ⟨fun h k hk ↦ ?_, fun h k ↦ ?_⟩
  · simpa [negProj_apply, not_lt.mpr hk] using (h k).symm
  · rw [negProj_apply]; split_ifs with hk; exacts [rfl, (h k (not_lt.mp hk)).symm]

/-- Wiener–Hopf closure of the nonnegative half-line subalgebra under convolution. -/
theorem posProj_mul_of_mem {f g : AddMonoidAlgebra ℝ ℤ}
    (hf : posProj f = f) (hg : posProj g = g) : posProj (f * g) = f * g := by
  rw [posProj_eq_self_iff] at hf hg ⊢; intro k hk; rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  dsimp only; split_ifs with hab
  · by_cases ha : a < 0; · simp [hf a ha]
    · simp [hg b (by omega)]
  · rfl

/-- Wiener–Hopf closure of the strictly negative half-line subalgebra under convolution. -/
theorem negProj_mul_of_mem {f g : AddMonoidAlgebra ℝ ℤ}
    (hf : negProj f = f) (hg : negProj g = g) : negProj (f * g) = f * g := by
  rw [negProj_eq_self_iff] at hf hg ⊢; intro k hk; rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  dsimp only; split_ifs with hab
  · by_cases ha : 0 ≤ a; · simp [hf a ha]
    · simp [hg b (by omega)]
  · rfl

/-- Annihilation of `posProj` on elements supported on strictly negative indices. -/
lemma posProj_eq_zero_of_negProj {f : AddMonoidAlgebra ℝ ℤ} (hf : negProj f = f) :
    posProj f = 0 := by
  rw [← hf, posProj_negProj]

/-- The total-mass augmentation `ℝ`-algebra homomorphism `AddMonoidAlgebra ℝ ℤ →ₐ[ℝ] ℝ`,
sending `f` to `∑ k, f.coeff k`. -/
noncomputable def aug : AddMonoidAlgebra ℝ ℤ →ₐ[ℝ] ℝ :=
  AddMonoidAlgebra.lift ℝ ℝ ℤ (1 : Multiplicative ℤ →* ℝ)

lemma aug_def (f : AddMonoidAlgebra ℝ ℤ) : aug f = f.coeff.sum (fun _ c ↦ c) := by
  simp [aug, AddMonoidAlgebra.lift_apply]

@[simp] lemma aug_one : aug (1 : AddMonoidAlgebra ℝ ℤ) = 1 := map_one aug

@[simp] lemma aug_mul (f g : AddMonoidAlgebra ℝ ℤ) : aug (f * g) = aug f * aug g := map_mul aug f g

@[simp] lemma aug_add (f g : AddMonoidAlgebra ℝ ℤ) : aug (f + g) = aug f + aug g := map_add aug f g

/-- Scalar homogeneity of total-mass augmentation `aug`. -/
lemma aug_smul (r : ℝ) (f : AddMonoidAlgebra ℝ ℤ) : aug (r • f) = r * aug f :=
  map_smul aug r f

/-- Total-mass augmentation of a point mass `AddMonoidAlgebra.single k r` equals `r`. -/
lemma aug_single (k : ℤ) (r : ℝ) :
    aug (AddMonoidAlgebra.single k r) = r := by
  simp [aug_def]

/-- Multiplicativity of total-mass augmentation `aug` on powers. -/
lemma aug_pow (f : AddMonoidAlgebra ℝ ℤ) (m : ℕ) : aug (f ^ m) = (aug f) ^ m := map_pow aug f m

/-- Total-mass augmentation expressed as a finite sum over any superset `S` of `f.coeff.support`. -/
lemma aug_sum_eq_sum {S : Finset ℤ} {f : AddMonoidAlgebra ℝ ℤ}
    (hS : f.coeff.support ⊆ S) : aug f = ∑ k ∈ S, f.coeff k := by
  rw [aug_def, Finsupp.sum]
  exact Finset.sum_subset hS fun _ _ hk ↦ Finsupp.notMem_support_iff.mp hk

end ProjectionsAndAugmentation

/-! ### Survival distributions, step weights, and path-sum formulas -/

section SurvivalAndPaths

/-- The `n`-step half-line survival distribution of a finitely supported step weight `w`:
`survDist w 0 = 1` and `survDist w (n + 1) = posProj (w * survDist w n)`. -/
noncomputable def survDist (w : AddMonoidAlgebra ℝ ℤ) : ℕ → AddMonoidAlgebra ℝ ℤ
  | 0 => 1
  | n + 1 => posProj (w * survDist w n)

@[simp] lemma survDist_zero (w : AddMonoidAlgebra ℝ ℤ) : survDist w 0 = 1 := by rfl

@[simp] lemma survDist_succ (w : AddMonoidAlgebra ℝ ℤ) (n : ℕ) :
    survDist w (n + 1) = posProj (w * survDist w n) := by rfl

@[simp] lemma posProj_survDist (w : AddMonoidAlgebra ℝ ℤ) (n : ℕ) :
    posProj (survDist w n) = survDist w n := by
  cases n <;> simp

/-- The `n`-step half-line survival weight `u_n(w) = aug (survDist w n)`. -/
noncomputable def survProb (w : AddMonoidAlgebra ℝ ℤ) (n : ℕ) : ℝ := aug (survDist w n)

/-- The `m`-step nonnegative marginal weight `aug (posProj (w ^ m))`. -/
noncomputable def nonnegProb (w : AddMonoidAlgebra ℝ ℤ) (m : ℕ) : ℝ := aug (posProj (w ^ m))

/-- The `m`-step return-to-zero weight `(w ^ m).coeff 0`. -/
noncomputable def returnProb (w : AddMonoidAlgebra ℝ ℤ) (m : ℕ) : ℝ := (w ^ m).coeff 0

lemma survProb_def (w : AddMonoidAlgebra ℝ ℤ) (n : ℕ) :
    survProb w n = aug (survDist w n) := by rfl

lemma nonnegProb_def (w : AddMonoidAlgebra ℝ ℤ) (m : ℕ) :
    nonnegProb w m = aug (posProj (w ^ m)) := by rfl

lemma returnProb_def (w : AddMonoidAlgebra ℝ ℤ) (m : ℕ) :
    returnProb w m = (w ^ m).coeff 0 := by rfl

@[simp] lemma survProb_zero (w : AddMonoidAlgebra ℝ ℤ) : survProb w 0 = 1 := by simp [survProb_def]

@[simp] lemma nonnegProb_zero (w : AddMonoidAlgebra ℝ ℤ) : nonnegProb w 0 = 1 := by
  simp [nonnegProb_def]

@[simp] lemma returnProb_zero (w : AddMonoidAlgebra ℝ ℤ) : returnProb w 0 = 1 := by
  simp [returnProb_def]

private lemma piFinset_zero (S : Finset ℤ) :
    Fintype.piFinset (fun _ : Fin 0 ↦ S) = {Fin.elim0} := by
  ext x; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
  exact ⟨fun _ ↦ Subsingleton.elim x Fin.elim0, fun _ i ↦ Fin.elim0 i⟩

private lemma piFinset_succ_sum {S : Finset ℤ} (n : ℕ) (f : (Fin (n + 1) → ℤ) → ℝ) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ S), f x =
      ∑ a ∈ S, ∑ y ∈ Fintype.piFinset (fun _ : Fin n ↦ S), f (Fin.snoc y a) := by
  let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
    { toFun := fun p ↦ Fin.snoc p.2 p.1, invFun := fun x ↦ (x (Fin.last n), Fin.init x)
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp [Fin.snoc_last, Fin.init_snoc]
      right_inv := Fin.snoc_init_self }
  symm; rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ e p) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_ (fun _ _ ↦ rfl)
  · intro ⟨a, y⟩ hp; rw [Finset.mem_product, Fintype.mem_piFinset] at hp; rw [Fintype.mem_piFinset]
    exact Fin.lastCases (by simpa [e] using hp.1) (fun j ↦ by simpa [e] using hp.2 j)
  · intro x hx; rw [Fintype.mem_piFinset] at hx
    exact ⟨e.symm x, Finset.mem_product.mpr
      ⟨hx (Fin.last n), Fintype.mem_piFinset.mpr fun j ↦ hx j.castSucc⟩, e.apply_symm_apply x⟩

private lemma coeff_mul_step {w f : AddMonoidAlgebra ℝ ℤ} {S : Finset ℤ}
    (hS : w.coeff.support ⊆ S) (k : ℤ) :
    (w * f).coeff k = ∑ a ∈ S, w.coeff a * f.coeff (k - a) := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_subset hS]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finsupp.sum]
    by_cases hmem : k - a ∈ f.coeff.support
    · rw [Finset.sum_eq_single (k - a) (fun b _ hb ↦ ite_eq_right (by omega))
        (fun h ↦ False.elim (h hmem)), ite_eq_left (by omega)]
    · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hmem, mul_zero]
      intro b hb; split_ifs with hab; exacts [False.elim (hmem (by convert hb; omega)), rfl]
  · intro a _ ha; simp [Finsupp.notMem_support_iff.mp ha]

private lemma sum_filter_le_castSucc {n : ℕ} (y : Fin n → ℤ) (a : ℤ) (j : Fin n) :
    (∑ i : Fin (n + 1) with i ≤ j.castSucc, Fin.snoc y a i) = ∑ i : Fin n with i ≤ j, y i := by
  have himg : Finset.univ.filter (· ≤ j.castSucc) =
      (Finset.univ.filter (· ≤ j)).map Fin.castSuccEmb := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.coe_castSuccEmb]
    exact Fin.lastCases (by simp [(Fin.castSucc_lt_last j).not_ge])
      (fun _ ↦ by simp [Fin.castSucc_le_castSucc_iff]) i
  rw [himg, Finset.sum_map]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.snoc_castSucc]

private lemma sum_filter_le_last {n : ℕ} (x : Fin (n + 1) → ℤ) :
    (∑ i : Fin (n + 1) with i ≤ Fin.last n, x i) = ∑ i : Fin (n + 1), x i :=
  Finset.sum_congr (by ext i; simp [Fin.le_last]) fun _ _ ↦ rfl

private noncomputable def iterDist (w : AddMonoidAlgebra ℝ ℤ) (trunc : Bool) :
    ℕ → AddMonoidAlgebra ℝ ℤ
  | 0 => 1
  | n + 1 => if trunc then posProj (w * iterDist w trunc n) else w * iterDist w trunc n

private lemma iterDist_true (w : AddMonoidAlgebra ℝ ℤ) :
    ∀ n : ℕ, iterDist w true n = survDist w n
  | 0 => rfl
  | n + 1 => by simp [iterDist, survDist_succ, iterDist_true w n]

private lemma iterDist_false (w : AddMonoidAlgebra ℝ ℤ) :
    ∀ m : ℕ, iterDist w false m = w ^ m
  | 0 => rfl
  | m + 1 => by simp [iterDist, pow_succ', iterDist_false w m]

private lemma coeff_iter_eq_sum_paths (w : AddMonoidAlgebra ℝ ℤ) {S : Finset ℤ}
    (hS : w.coeff.support ⊆ S) (trunc : Bool) :
    ∀ (n : ℕ) (k : ℤ), (iterDist w trunc n).coeff k =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
        if ((trunc → ∀ j : Fin n, 0 ≤ ∑ i : Fin n with i ≤ j, x i) ∧ ∑ i : Fin n, x i = k)
        then ∏ i : Fin n, w.coeff (x i) else 0
  | 0, k => by
    rw [iterDist, piFinset_zero, Finset.sum_singleton]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [AddMonoidAlgebra.one_def, hk, Ne.symm]
  | n + 1, k => by
    have ih := coeff_iter_eq_sum_paths w hS trunc n
    rw [iterDist, piFinset_succ_sum]
    have hstep (k0 : ℤ) : (w * iterDist w trunc n).coeff k0 =
        ∑ a ∈ S, ∑ y ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
          if (trunc → ∀ j : Fin n, 0 ≤ ∑ i with i ≤ j, y i) ∧ ∑ i, y i = k0 - a
          then ∏ i : Fin (n + 1), w.coeff (Fin.snoc (α := fun _ ↦ ℤ) y a i) else 0 := by
      rw [coeff_mul_step hS]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ih (k0 - a), Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs
      · rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]
      · simp
    have hsum_snoc (a : ℤ) (y : Fin n → ℤ) :
        ∑ i : Fin (n + 1), Fin.snoc (α := fun _ ↦ ℤ) y a i = (∑ i : Fin n, y i) + a := by
      rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
    cases trunc
    · simp only [Bool.false_eq_true, false_implies, true_and, ↓reduceIte]
      rw [hstep k]
      simp only [Bool.false_eq_true, false_implies, true_and]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hcond : ∑ i : Fin (n + 1), Fin.snoc y a i = k ↔ ∑ i : Fin n, y i = k - a := by
        rw [hsum_snoc]; omega
      by_cases hR : ∑ i : Fin n, y i = k - a
      · rw [ite_eq_left hR, ite_eq_left (hcond.mpr hR)]
      · rw [ite_eq_right hR, ite_eq_right (fun h ↦ hR (hcond.mp h))]
    · simp only [↓reduceIte, forall_true_left, posProj_apply]
      by_cases hk : 0 ≤ k
      · rw [ite_eq_left hk, hstep k]
        simp only [forall_true_left]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        have hcond : ((∀ j : Fin (n + 1), 0 ≤ ∑ i with i ≤ j, Fin.snoc y a i) ∧
            ∑ i, Fin.snoc y a i = k) ↔
            ((∀ j : Fin n, 0 ≤ ∑ i with i ≤ j, y i) ∧ ∑ i, y i = k - a) := by
          refine ⟨fun ⟨hp, ht⟩ ↦ ⟨fun j ↦ ?_, by linarith [hsum_snoc a y]⟩,
            fun ⟨hp, ht⟩ ↦ ⟨?_, by linarith [hsum_snoc a y]⟩⟩
          · simpa [sum_filter_le_castSucc] using hp j.castSucc
          · exact Fin.lastCases (by rw [sum_filter_le_last, hsum_snoc]; linarith)
              (fun j0 ↦ by rw [sum_filter_le_castSucc]; exact hp j0)
        by_cases hR : (∀ j : Fin n, 0 ≤ ∑ i with i ≤ j, y i) ∧ ∑ i, y i = k - a
        · rw [ite_eq_left hR, ite_eq_left (hcond.mpr hR)]
        · rw [ite_eq_right hR, ite_eq_right (fun h ↦ hR (hcond.mp h))]
      · rw [ite_eq_right hk]
        refine (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun y _ ↦ ite_eq_right ?_).symm
        rintro ⟨hpref, hsum⟩; have hlast := hpref (Fin.last n); rw [sum_filter_le_last] at hlast
        omega

private lemma sum_paths_fiber_collapse {n : ℕ} {S : Finset ℤ} (f w : AddMonoidAlgebra ℝ ℤ)
    (P : (Fin n → ℤ) → Prop) [DecidablePred P]
    (hP : ∀ k : ℤ, f.coeff k = ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
      if P x ∧ ∑ i : Fin n, x i = k then ∏ i : Fin n, w.coeff (x i) else 0)
    (hP_supp : f.coeff.support ⊆
      (Fintype.piFinset (fun _ : Fin n ↦ S)).image (fun x ↦ ∑ i : Fin n, x i)) :
    aug f = ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
      if P x then ∏ i : Fin n, w.coeff (x i) else 0 := by
  rw [aug_sum_eq_sum hP_supp]; simp_rw [hP]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  by_cases hPx : P x
  · have hmem : (∑ i : Fin n, x i) ∈
        (Fintype.piFinset (fun _ : Fin n ↦ S)).image (fun y ↦ ∑ i : Fin n, y i) :=
      Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [ite_eq_left hPx, Finset.sum_eq_single (∑ i : Fin n, x i)]
    · simp [hPx]
    · exact fun k _ hk ↦ ite_eq_right fun h ↦ hk h.2.symm
    · exact fun h ↦ False.elim (h hmem)
  · rw [ite_eq_right hPx]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ hPx h.1

/-- Explicit path-sum representation of the `n`-step survival weight `survProb w n`. -/
theorem survProb_eq_sum_paths (w : AddMonoidAlgebra ℝ ℤ) {S : Finset ℤ}
    (hS : w.coeff.support ⊆ S) (n : ℕ) :
    survProb w n = ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
      if (∀ j : Fin n, 0 ≤ ∑ i : Fin n with i ≤ j, x i)
      then ∏ i : Fin n, w.coeff (x i) else 0 := by
  have hcoeff (k : ℤ) := by
    simpa [iterDist_true] using coeff_iter_eq_sum_paths w hS true n k
  refine sum_paths_fiber_collapse (survDist w n) w
    (fun x ↦ ∀ j : Fin n, 0 ≤ ∑ i : Fin n with i ≤ j, x i) hcoeff fun k hk ↦ ?_
  rw [Finsupp.mem_support_iff, hcoeff k] at hk; by_contra hnot
  exact hk (Finset.sum_eq_zero fun x hx ↦ ite_eq_right fun ⟨_, hs⟩ ↦
    hnot (Finset.mem_image.mpr ⟨x, hx, hs⟩))

/-- Explicit path-sum representation of the `m`-step nonnegative marginal weight
`nonnegProb w m`. -/
theorem nonnegProb_eq_sum_paths (w : AddMonoidAlgebra ℝ ℤ) {S : Finset ℤ}
    (hS : w.coeff.support ⊆ S) (m : ℕ) :
    nonnegProb w m = ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ S),
      if 0 ≤ ∑ i : Fin m, x i then ∏ i : Fin m, w.coeff (x i) else 0 := by
  have hpow (k : ℤ) := by
    simpa [iterDist_false] using coeff_iter_eq_sum_paths w hS false m k
  refine sum_paths_fiber_collapse (posProj (w ^ m)) w (fun x ↦ 0 ≤ ∑ i : Fin m, x i)
    (fun k ↦ ?_) fun k hk ↦ ?_
  · rw [posProj_apply, hpow k]
    by_cases hk0 : 0 ≤ k
    · rw [ite_eq_left hk0]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : ∑ i : Fin m, x i = k <;> simp [hx, hk0]
    · rw [ite_eq_right hk0]
      exact (Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun (h : 0 ≤ ∑ i, x i ∧ ∑ i, x i = k) ↦
        hk0 (h.2 ▸ h.1)).symm
  · rw [Finsupp.mem_support_iff, posProj_apply] at hk
    split_ifs at hk with hk0
    · rw [hpow k] at hk; by_contra hnot
      exact hk (Finset.sum_eq_zero fun x hx ↦ ite_eq_right fun hs ↦
        hnot (Finset.mem_image.mpr ⟨x, hx, hs⟩))
    · exact False.elim (hk rfl)

/-- Explicit path-sum representation of the `m`-step return-to-zero weight `returnProb w m`. -/
theorem returnProb_eq_sum_paths (w : AddMonoidAlgebra ℝ ℤ) {S : Finset ℤ}
    (hS : w.coeff.support ⊆ S) (m : ℕ) :
    returnProb w m = ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ S),
      if ∑ i : Fin m, x i = 0 then ∏ i : Fin m, w.coeff (x i) else 0 := by
  simpa [returnProb_def, iterDist_false] using coeff_iter_eq_sum_paths w hS false m 0

end SurvivalAndPaths

/-! ### Spitzer–Baxter–Sparre Andersen algebraic recurrence -/

section AlgebraicRecurrence

private lemma coeff_invOfUnit_posProj {F : PowerSeries (AddMonoidAlgebra ℝ ℤ)}
    (hFpos : ∀ n : ℕ, posProj (PowerSeries.coeff n F) = PowerSeries.coeff n F) :
    ∀ n : ℕ, posProj (PowerSeries.coeff n (PowerSeries.invOfUnit F 1)) =
      PowerSeries.coeff n (PowerSeries.invOfUnit F 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [PowerSeries.coeff_invOfUnit]; split_ifs with hn
    · simp [posProj_one]
    · simp only [Units.val_one, inv_one, neg_mul, one_mul, map_neg]; congr 1; rw [map_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
      split_ifs with hlt; exacts [posProj_mul_of_mem (hFpos p.1) (ih p.2 hlt), map_zero posProj]

private lemma coeff_invOfUnit_negProj_succ {H : PowerSeries (AddMonoidAlgebra ℝ ℤ)}
    (hHneg : ∀ n : ℕ, 1 ≤ n → negProj (PowerSeries.coeff n H) = PowerSeries.coeff n H) :
    ∀ n : ℕ, 1 ≤ n → negProj (PowerSeries.coeff n (PowerSeries.invOfUnit H 1)) =
      PowerSeries.coeff n (PowerSeries.invOfUnit H 1) := by
  intro n hn; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [PowerSeries.coeff_invOfUnit, ite_eq_right (by omega : n ≠ 0)]
    simp only [Units.val_one, inv_one, neg_mul, one_mul, map_neg]; congr 1; rw [map_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
    split_ifs with hlt
    · have hp1 : 1 ≤ p.1 := by omega
      rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
      · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit]
        simp [hHneg p.1 hp1]
      · exact negProj_mul_of_mem (hHneg p.1 hp1) (ih p.2 hlt hp2)
    · exact map_zero negProj

private lemma coeff_mul_negProj_of_inv {A B : PowerSeries (AddMonoidAlgebra ℝ ℤ)}
    (hA : ∀ n : ℕ, negProj (PowerSeries.coeff n A) = PowerSeries.coeff n A)
    (hB0 : PowerSeries.coeff 0 B = 1)
    (hBneg : ∀ n : ℕ, 1 ≤ n → negProj (PowerSeries.coeff n B) = PowerSeries.coeff n B) (n : ℕ) :
    negProj (PowerSeries.coeff n (A * B)) = PowerSeries.coeff n (A * B) := by
  rw [PowerSeries.coeff_mul, map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
  · rw [hp2, hB0, mul_one, hA p.1]
  · exact negProj_mul_of_mem (hA p.1) (hBneg p.2 hp2)

private lemma proj_mul_natCast (T : AddMonoidAlgebra ℝ ℤ →ₗ[ℝ] AddMonoidAlgebra ℝ ℤ)
    (f : AddMonoidAlgebra ℝ ℤ) (k : ℕ) : T (f * (k : AddMonoidAlgebra ℝ ℤ)) = T f * k := by
  have hk : ∀ g : AddMonoidAlgebra ℝ ℤ, g * (k : AddMonoidAlgebra ℝ ℤ) = (k : ℝ) • g := fun g ↦ by
    rw [Algebra.smul_def, map_natCast, mul_comm]
  rw [hk f, hk (T f), map_smul]

/-- The unconditional Spitzer–Baxter–Sparre Andersen algebraic recurrence:
for every `w : AddMonoidAlgebra ℝ ℤ` and every `n ≥ 1`,
`(n : ℝ) * survProb w n = ∑ m ∈ Finset.Icc 1 n, nonnegProb w m * survProb w (n - m)`. -/
theorem mul_survProb_eq_sum (w : AddMonoidAlgebra ℝ ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * survProb w n =
      ∑ m ∈ Finset.Icc 1 n, nonnegProb w m * survProb w (n - m) := by
  let F : PowerSeries (AddMonoidAlgebra ℝ ℤ) := PowerSeries.mk (survDist w)
  let H : PowerSeries (AddMonoidAlgebra ℝ ℤ) :=
    1 - PowerSeries.X * PowerSeries.mk (fun k ↦ negProj (w * survDist w k))
  let P : PowerSeries (AddMonoidAlgebra ℝ ℤ) := PowerSeries.mk (fun m ↦ w ^ m)
  have hF0 : PowerSeries.constantCoeff F = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [F]
  have hH0 : PowerSeries.constantCoeff H = 1 := by simp [H]
  have hPF : (1 - PowerSeries.C w * PowerSeries.X) * F = H := by
    ext1 k; cases k with
    | zero => simp [F, H, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ k =>
      have hL : PowerSeries.coeff (k + 1) ((1 - PowerSeries.C w * PowerSeries.X) * F) =
          survDist w (k + 1) - w * survDist w k := by
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
          PowerSeries.X_mul, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk]
      have hR : PowerSeries.coeff (k + 1) H = -negProj (w * survDist w k) := by
        dsimp only [H]
        rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k), zero_sub,
          PowerSeries.X_mul, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk]
      rw [hL, hR, survDist_succ, eq_neg_iff_add_eq_zero]
      have := posProj_add_negProj (w * survDist w k)
      calc posProj (w * survDist w k) - w * survDist w k + negProj (w * survDist w k)
          = posProj (w * survDist w k) + negProj (w * survDist w k) - w * survDist w k := by ring
        _ = 0 := by rw [this, sub_self]
  have hP_inv : (1 - PowerSeries.C w * PowerSeries.X) * P = 1 := by
    ext1 k; cases k with
    | zero => simp [P, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ k =>
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k),
        PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.X_mul,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, ← pow_succ', sub_self]
  let Finv : PowerSeries (AddMonoidAlgebra ℝ ℤ) := PowerSeries.invOfUnit F 1
  let Hinv : PowerSeries (AddMonoidAlgebra ℝ ℤ) := PowerSeries.invOfUnit H 1
  have hmul_Finv : Finv * F = 1 := PowerSeries.invOfUnit_mul F 1 hF0
  have hHinv_mul : H * Hinv = 1 := PowerSeries.mul_invOfUnit H 1 hH0
  have hderiv : (1 - PowerSeries.C w * PowerSeries.X) * PowerSeries.derivative F -
      PowerSeries.C w * F = PowerSeries.derivative H := by
    have hd := congrArg PowerSeries.derivative hPF
    rw [Derivation.leibniz, map_sub, PowerSeries.derivative_one, zero_sub,
      Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X] at hd
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at hd
    calc (1 - PowerSeries.C w * PowerSeries.X) * PowerSeries.derivative F - PowerSeries.C w * F
        = (1 - PowerSeries.C w * PowerSeries.X) * PowerSeries.derivative F +
            F * -(PowerSeries.C w) := by ring
      _ = PowerSeries.derivative H := hd
  have hHinv_eq : P * Finv = Hinv := by
    have h1 : P * Finv * H = 1 := by
      calc P * Finv * H = P * Finv * ((1 - PowerSeries.C w * PowerSeries.X) * F) := by rw [hPF]
        _ = ((1 - PowerSeries.C w * PowerSeries.X) * P) * (Finv * F) := by ring
        _ = 1 := by rw [hP_inv, hmul_Finv, mul_one]
    calc P * Finv = P * Finv * H * Hinv := by rw [mul_assoc, hHinv_mul, mul_one]
      _ = Hinv := by rw [h1, one_mul]
  have hkey : PowerSeries.derivative F * Finv - PowerSeries.derivative H * Hinv =
      PowerSeries.mk (fun m ↦ w ^ (m + 1)) := by
    have hmul := congrArg (fun s ↦ P * Finv * s) hderiv
    have hPw : P * PowerSeries.C w = PowerSeries.mk (fun m ↦ w ^ (m + 1)) := by
      ext1 m; rw [mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        ← pow_succ']
    have hPFinv : P * Finv * (1 - PowerSeries.C w * PowerSeries.X) = Finv := by
      calc P * Finv * (1 - PowerSeries.C w * PowerSeries.X)
          = (1 - PowerSeries.C w * PowerSeries.X) * P * Finv := by ring
        _ = Finv := by rw [hP_inv, one_mul]
    have hL : P * Finv * ((1 - PowerSeries.C w * PowerSeries.X) * PowerSeries.derivative F -
        PowerSeries.C w * F) =
        PowerSeries.derivative F * Finv - PowerSeries.mk (fun m ↦ w ^ (m + 1)) := by
      rw [mul_sub]; congr 1
      · calc P * Finv * ((1 - PowerSeries.C w * PowerSeries.X) * PowerSeries.derivative F)
            = (P * Finv * (1 - PowerSeries.C w * PowerSeries.X)) *
                PowerSeries.derivative F := by ring
          _ = PowerSeries.derivative F * Finv := by rw [hPFinv, mul_comm]
      · calc P * Finv * (PowerSeries.C w * F) = (P * PowerSeries.C w) * (Finv * F) := by ring
          _ = PowerSeries.mk (fun m ↦ w ^ (m + 1)) := by rw [hPw, hmul_Finv, mul_one]
    rw [hL, show P * Finv * PowerSeries.derivative H = PowerSeries.derivative H * Hinv by
      rw [hHinv_eq, mul_comm]] at hmul
    exact sub_eq_iff_eq_add.mpr (by rw [← hmul]; ring)
  have hFinv_pos := coeff_invOfUnit_posProj (F := F) (fun k ↦ by simp [F])
  have hFderiv_pos : ∀ k : ℕ, posProj (PowerSeries.coeff k (PowerSeries.derivative F)) =
      PowerSeries.coeff k (PowerSeries.derivative F) := fun k ↦ by
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
      show (k : AddMonoidAlgebra ℝ ℤ) + 1 = ((k + 1 : ℕ) : AddMonoidAlgebra ℝ ℤ) by
        push_cast; rfl,
      proj_mul_natCast posProj, posProj_survDist]
  have hHneg : ∀ k : ℕ, 1 ≤ k → negProj (PowerSeries.coeff k H) = PowerSeries.coeff k H := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    dsimp only [H]; rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
      zero_sub, PowerSeries.X_mul, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, map_neg]
    simp
  have hHderiv_neg : ∀ k : ℕ, negProj (PowerSeries.coeff k (PowerSeries.derivative H)) =
      PowerSeries.coeff k (PowerSeries.derivative H) := fun k ↦ by
    rw [PowerSeries.coeff_derivative,
      show (k : AddMonoidAlgebra ℝ ℤ) + 1 = ((k + 1 : ℕ) : AddMonoidAlgebra ℝ ℤ) by
        push_cast; rfl,
      proj_mul_natCast negProj, hHneg (k + 1) (by omega)]
  have hHHinv_neg := coeff_mul_negProj_of_inv hHderiv_neg (by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit]; simp)
    (coeff_invOfUnit_negProj_succ hHneg)
  have hFFinv_eq : PowerSeries.derivative F * Finv =
      PowerSeries.mk (fun m ↦ posProj (w ^ (m + 1))) := by
    ext1 k; have hk := congrArg (fun x ↦ posProj (PowerSeries.coeff k x)) hkey
    have hFFpos : posProj (PowerSeries.coeff k (PowerSeries.derivative F * Finv)) =
        PowerSeries.coeff k (PowerSeries.derivative F * Finv) := by
      rw [PowerSeries.coeff_mul, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ posProj_mul_of_mem (hFderiv_pos p.1) (hFinv_pos p.2)
    rw [map_sub, map_sub, hFFpos, posProj_eq_zero_of_negProj (hHHinv_neg k), sub_zero,
      PowerSeries.coeff_mk] at hk
    rw [PowerSeries.coeff_mk]; exact hk
  have hFderiv_eq : PowerSeries.derivative F =
      PowerSeries.mk (fun m ↦ posProj (w ^ (m + 1))) * F := by
    calc PowerSeries.derivative F = PowerSeries.derivative F * (Finv * F) := by
          rw [hmul_Finv, mul_one]
      _ = (PowerSeries.derivative F * Finv) * F := by ring
      _ = PowerSeries.mk (fun m ↦ posProj (w ^ (m + 1))) * F := by rw [hFFinv_eq]
  have hcoeff := congrArg (fun s ↦ aug (PowerSeries.coeff (n - 1) s)) hFderiv_eq
  have hL : aug (PowerSeries.coeff (n - 1) (PowerSeries.derivative F)) =
      (n : ℝ) * survProb w n := by
    rw [PowerSeries.coeff_derivative, Nat.sub_add_cancel hn,
      show ((n - 1 : ℕ) : AddMonoidAlgebra ℝ ℤ) + 1 = (n : AddMonoidAlgebra ℝ ℤ) by
        calc ((n - 1 : ℕ) : AddMonoidAlgebra ℝ ℤ) + 1
            = ((n - 1 + 1 : ℕ) : AddMonoidAlgebra ℝ ℤ) := by push_cast; rfl
          _ = (n : AddMonoidAlgebra ℝ ℤ) := by rw [Nat.sub_add_cancel hn],
      show PowerSeries.coeff n F * (n : AddMonoidAlgebra ℝ ℤ) = (n : ℝ) • survDist w n by
        rw [PowerSeries.coeff_mk, Algebra.smul_def, map_natCast, mul_comm],
      aug_smul, survProb_def]
  have hR : aug (PowerSeries.coeff (n - 1) (PowerSeries.mk (fun m ↦ posProj (w ^ (m + 1))) * F)) =
      ∑ m ∈ Finset.Icc 1 n, nonnegProb w m * survProb w (n - m) := by
    rw [PowerSeries.coeff_mul, map_sum]; dsimp only [F]
    simp_rw [PowerSeries.coeff_mk, aug_mul, ← nonnegProb_def, ← survProb_def]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ nonnegProb w (k + 1) * survProb w l), Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩) (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
        Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1⟩)
      (fun k _ ↦ by rw [show n - 1 - k = n - (k + 1) by omega])
  rwa [hL, hR] at hcoeff

end AlgebraicRecurrence

/-! ### Analytic generating function identities and symmetric walks -/

section AnalyticGeneratingFunctions

/-- A finitely supported weight `w : AddMonoidAlgebra ℝ ℤ` is a probability step law if every
coordinate weight is nonnegative and the total mass `aug w` equals `1`. -/
def IsProbStepLaw (w : AddMonoidAlgebra ℝ ℤ) : Prop :=
  (∀ k : ℤ, 0 ≤ w.coeff k) ∧ aug w = 1

@[grind =] lemma isProbStepLaw_iff {w : AddMonoidAlgebra ℝ ℤ} :
    IsProbStepLaw w ↔ (∀ k : ℤ, 0 ≤ w.coeff k) ∧ aug w = 1 := Iff.rfl

/-- Coefficient nonnegativity of a probability step law. -/
lemma IsProbStepLaw.coeff_nonneg {w : AddMonoidAlgebra ℝ ℤ} (hw : IsProbStepLaw w) (k : ℤ) :
    0 ≤ w.coeff k := hw.1 k

/-- Unit total mass (`aug w = 1`) of a probability step law. -/
lemma IsProbStepLaw.aug_eq_one {w : AddMonoidAlgebra ℝ ℤ} (hw : IsProbStepLaw w) :
    aug w = 1 := hw.2

/-- A point-mass step `single k 1` is a probability step law. -/
lemma isProbStepLaw_single (k : ℤ) : IsProbStepLaw (AddMonoidAlgebra.single k (1 : ℝ)) := by
  refine ⟨fun j ↦ ?_, by simp [aug_single]⟩; by_cases hj : k = j <;> simp [hj]

private lemma coeff_mul_nonneg {f g : AddMonoidAlgebra ℝ ℤ}
    (hf : ∀ k : ℤ, 0 ≤ f.coeff k) (hg : ∀ k : ℤ, 0 ≤ g.coeff k) (k : ℤ) :
    0 ≤ (f * g).coeff k := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
  dsimp only; split_ifs; exacts [mul_nonneg (hf a) (hg b), le_rfl]

/-- Closure of `IsProbStepLaw` under convolution multiplication. -/
lemma IsProbStepLaw.mul {w₁ w₂ : AddMonoidAlgebra ℝ ℤ}
    (hw₁ : IsProbStepLaw w₁) (hw₂ : IsProbStepLaw w₂) : IsProbStepLaw (w₁ * w₂) :=
  ⟨coeff_mul_nonneg hw₁.1 hw₂.1, by simp [hw₁.2, hw₂.2]⟩

private lemma coeff_pow_nonneg {w : AddMonoidAlgebra ℝ ℤ}
    (hw : ∀ k : ℤ, 0 ≤ w.coeff k) (m : ℕ) (k : ℤ) : 0 ≤ (w ^ m).coeff k := by
  induction m generalizing k with
  | zero => rw [pow_zero]; by_cases hk : k = 0 <;> simp [AddMonoidAlgebra.one_def, hk]
  | succ m ih => rw [pow_succ']; exact coeff_mul_nonneg hw ih k

/-- Closure of `IsProbStepLaw` under convolution powers `w ^ m`. -/
lemma IsProbStepLaw.pow {w : AddMonoidAlgebra ℝ ℤ} (hw : IsProbStepLaw w) (m : ℕ) :
    IsProbStepLaw (w ^ m) :=
  ⟨coeff_pow_nonneg hw.1 m, by rw [aug_pow, hw.2, one_pow]⟩

private lemma coeff_survDist_nonneg {w : AddMonoidAlgebra ℝ ℤ}
    (hw : ∀ k : ℤ, 0 ≤ w.coeff k) (n : ℕ) (k : ℤ) : 0 ≤ (survDist w n).coeff k := by
  induction n generalizing k with
  | zero => rw [survDist_zero]; by_cases hk : k = 0 <;> simp [AddMonoidAlgebra.one_def, hk]
  | succ n ih =>
    rw [survDist_succ, posProj_apply]; split_ifs; exacts [coeff_mul_nonneg hw ih k, le_rfl]

private lemma coeff_survDist_le_coeff_pow {w : AddMonoidAlgebra ℝ ℤ}
    (hw : ∀ k : ℤ, 0 ≤ w.coeff k) (n : ℕ) (k : ℤ) :
    (survDist w n).coeff k ≤ (w ^ n).coeff k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [survDist_succ, posProj_apply, pow_succ']; split_ifs
    · rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul]
      let T := (survDist w n).coeff.support ∪ (w ^ n).coeff.support
      have hsum : ∀ (f : AddMonoidAlgebra ℝ ℤ) (hsub : f.coeff.support ⊆ T),
          (w.coeff.sum fun a r₁ ↦ f.coeff.sum fun b r₂ ↦ if a + b = k then r₁ * r₂ else 0) =
          ∑ a ∈ w.coeff.support, ∑ b ∈ T, if a + b = k then w.coeff a * f.coeff b else 0 :=
        fun f hsub ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_subset hsub fun _ _ hb ↦ by simp [Finsupp.notMem_support_iff.mp hb]
      rw [hsum _ Finset.subset_union_left, hsum _ Finset.subset_union_right]
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
      split_ifs; exacts [mul_le_mul_of_nonneg_left (ih b) (hw a), le_rfl]
    · rw [← pow_succ']; exact coeff_pow_nonneg hw (n + 1) k

private lemma aug_le_aug_of_coeff_le {f g : AddMonoidAlgebra ℝ ℤ}
    (hfg : ∀ k : ℤ, f.coeff k ≤ g.coeff k) : aug f ≤ aug g := by
  rw [aug_sum_eq_sum (f := f) Finset.subset_union_left,
    aug_sum_eq_sum (f := g) Finset.subset_union_right]
  exact Finset.sum_le_sum fun k _ ↦ hfg k

private lemma aug_nonneg_of_coeff_nonneg {f : AddMonoidAlgebra ℝ ℤ}
    (hf : ∀ k : ℤ, 0 ≤ f.coeff k) : 0 ≤ aug f := by
  rw [aug_def, Finsupp.sum]; exact Finset.sum_nonneg fun k _ ↦ hf k

/-- For a probability step law `w`, the `n`-step survival probability is nonnegative. -/
lemma survProb_nonneg {w : AddMonoidAlgebra ℝ ℤ} (hw : IsProbStepLaw w) (n : ℕ) :
    0 ≤ survProb w n := aug_nonneg_of_coeff_nonneg (coeff_survDist_nonneg hw.1 n)

/-- For a probability step law `w`, the `n`-step survival probability is at most `1`. -/
lemma survProb_le_one {w : AddMonoidAlgebra ℝ ℤ} (hw : IsProbStepLaw w) (n : ℕ) :
    survProb w n ≤ 1 :=
  (aug_le_aug_of_coeff_le (coeff_survDist_le_coeff_pow hw.1 n)).trans_eq
    (by rw [aug_pow, hw.2, one_pow])

/-- For a probability step law `w`, the `m`-step nonnegative marginal probability is nonnegative. -/
lemma nonnegProb_nonneg {w : AddMonoidAlgebra ℝ ℤ} (hw : IsProbStepLaw w) (m : ℕ) :
    0 ≤ nonnegProb w m := aug_nonneg_of_coeff_nonneg fun k ↦ by
  rw [posProj_apply]; split_ifs; exacts [coeff_pow_nonneg hw.1 m k, le_rfl]

/-- For a probability step law `w`, the `m`-step nonnegative marginal probability is at most `1`. -/
lemma nonnegProb_le_one {w : AddMonoidAlgebra ℝ ℤ} (hw : IsProbStepLaw w) (m : ℕ) :
    nonnegProb w m ≤ 1 := by
  calc nonnegProb w m ≤ aug (w ^ m) := aug_le_aug_of_coeff_le fun k ↦ by
        rw [posProj_apply]; split_ifs; exacts [le_rfl, coeff_pow_nonneg hw.1 m k]
    _ = 1 := by rw [aug_pow, hw.2, one_pow]

/-- For a probability step law `w`, the `m`-step return-to-zero probability is nonnegative. -/
lemma returnProb_nonneg {w : AddMonoidAlgebra ℝ ℤ} (hw : IsProbStepLaw w) (m : ℕ) :
    0 ≤ returnProb w m := coeff_pow_nonneg hw.1 m 0

/-- For a probability step law `w`, the `m`-step return-to-zero probability is at most `1`. -/
lemma returnProb_le_one {w : AddMonoidAlgebra ℝ ℤ} (hw : IsProbStepLaw w) (m : ℕ) :
    returnProb w m ≤ 1 := by
  calc returnProb w m = aug (AddMonoidAlgebra.single (0 : ℤ) ((w ^ m).coeff 0)) := by
        rw [aug_single, returnProb_def]
    _ ≤ aug (w ^ m) := aug_le_aug_of_coeff_le fun k ↦ by
        by_cases hk : k = 0 <;> simp [hk, coeff_pow_nonneg hw.1 m k]
    _ = 1 := by rw [aug_pow, hw.2, one_pow]

/-- Absolute summability of the survival generating series `∑ survProb w n * z ^ n` on `|z| < 1`. -/
lemma summable_survProb_mul_pow {w : AddMonoidAlgebra ℝ ℤ} (hw : IsProbStepLaw w)
    {z : ℝ} (hz : |z| < 1) : Summable (fun n : ℕ ↦ survProb w n * z ^ n) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg z) hz) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (survProb_nonneg hw n)]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg z) n) (survProb_le_one hw n)

private lemma summable_coeff_mul_pow_div {a : ℕ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (ha1 : ∀ m, a m ≤ 1)
    {z : ℝ} (hz : |z| < 1) :
    Summable (fun m : ℕ ↦ a (m + 1) * z ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg z) hz) fun m ↦ ?_
  have hm0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg (m + 1)
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg (ha0 (m + 1)), abs_of_nonneg hm0]
  calc a (m + 1) * |z| ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ 1 * |z| ^ (m + 1) / 1 := by
        gcongr; exact ha1 (m + 1)
    _ = |z| ^ (m + 1) := by ring
    _ ≤ |z| ^ m := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg z) m) hz.le

/-- Summability of the Spitzer–Baxter logarithmic series
`∑ nonnegProb w (m + 1) * z ^ (m + 1) / (m + 1)` on `|z| < 1`. -/
lemma summable_nonnegProb_mul_pow_div {w : AddMonoidAlgebra ℝ ℤ} (hw : IsProbStepLaw w)
    {z : ℝ} (hz : |z| < 1) :
    Summable (fun m : ℕ ↦ nonnegProb w (m + 1) * z ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) :=
  summable_coeff_mul_pow_div (nonnegProb_nonneg hw) (nonnegProb_le_one hw) hz

private lemma hasDerivAt_survProb_gf {w : AddMonoidAlgebra ℝ ℤ} (hw : IsProbStepLaw w)
    {z : ℝ} (hz : |z| < 1) :
    HasDerivAt (fun x : ℝ ↦ ∑' n : ℕ, survProb w n * x ^ n)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * survProb w (n + 1) * z ^ n) z := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz
  have hr0 : 0 < r := (abs_nonneg z).trans_lt hzr
  have hu : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ (n - 1)) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := r)
      (by simpa [Real.norm_eq_abs, abs_of_pos hr0] using hr1)
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (h1.add (summable_geometric_of_lt_one hr0.le hr1))
    simp only [pow_one, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]; linarith
  have hd : HasDerivAt (fun x : ℝ ↦ ∑' n : ℕ, survProb w n * x ^ n)
      (∑' n : ℕ, (n : ℝ) * survProb w n * z ^ (n - 1)) z := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) r) (y₀ := (0 : ℝ))
      (g := fun n x ↦ survProb w n * x ^ n) (g' := fun n x ↦ (n : ℝ) * survProb w n * x ^ (n - 1))
      hu Metric.isOpen_ball (convex_ball 0 r).isPreconnected
      (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) (Metric.mem_ball_self hr0)
      (summable_survProb_mul_pow hw (z := 0) (by simp)) (by simpa [Real.dist_eq] using hzr)
    · convert (hasDerivAt_pow n y).const_mul (survProb w n) using 1; ring
    · have hy_le : |y| ≤ r := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hy).le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg n),
        abs_of_nonneg (survProb_nonneg hw n)]
      calc (n : ℝ) * survProb w n * |y| ^ (n - 1) ≤ (n : ℝ) * 1 * r ^ (n - 1) := by
            gcongr; exact survProb_le_one hw n
        _ = (n : ℝ) * r ^ (n - 1) := by ring
  have hg_sum : Summable (fun n : ℕ ↦ (n : ℝ) * survProb w n * z ^ (n - 1)) := by
    refine Summable.of_norm_bounded hu fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_nonneg (survProb_nonneg hw n)]
    calc (n : ℝ) * survProb w n * |z| ^ (n - 1) ≤ (n : ℝ) * 1 * r ^ (n - 1) := by
          gcongr; exact survProb_le_one hw n
      _ = (n : ℝ) * r ^ (n - 1) := by ring
  rw [hg_sum.tsum_eq_zero_add] at hd; simpa using hd

private lemma hasDerivAt_log_gf {w : AddMonoidAlgebra ℝ ℤ} (hw : IsProbStepLaw w)
    {z : ℝ} (hz : |z| < 1) :
    HasDerivAt (fun x : ℝ ↦ ∑' m : ℕ, nonnegProb w (m + 1) * x ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
      (∑' m : ℕ, nonnegProb w (m + 1) * z ^ m) z := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz
  have hr0 : 0 < r := (abs_nonneg z).trans_lt hzr
  refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) r) (y₀ := (0 : ℝ))
    (g := fun m x ↦ nonnegProb w (m + 1) * x ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
    (g' := fun m x ↦ nonnegProb w (m + 1) * x ^ m)
    (summable_geometric_of_lt_one hr0.le hr1) Metric.isOpen_ball (convex_ball 0 r).isPreconnected
    (fun m y _ ↦ ?_) (fun m y hy ↦ ?_) (Metric.mem_ball_self hr0)
    (summable_nonnegProb_mul_pow_div hw (z := 0) (by simp)) (by simpa [Real.dist_eq] using hzr)
  · have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    convert ((hasDerivAt_pow (m + 1) y).const_mul (nonnegProb w (m + 1))).div_const
      ((m + 1 : ℕ) : ℝ) using 1
    field_simp [hm0]; push_cast; ring
  · have hy_le : |y| ≤ r := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hy).le
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (nonnegProb_nonneg hw (m + 1))]
    exact (mul_le_mul_of_nonneg_right (nonnegProb_le_one hw (m + 1)) (by positivity)).trans
      (by simpa using pow_le_pow_left₀ (abs_nonneg y) hy_le m)

/-- Exponential generating function identity for discrete-jump random walk survival probabilities:
for any probability step law `w` and any `z : ℝ` with `|z| < 1`,
`∑' n : ℕ, survProb w n * z ^ n =
  Real.exp (∑' m : ℕ, nonnegProb w (m + 1) * z ^ (m + 1) / ((m + 1 : ℕ) : ℝ))`. -/
theorem tsum_survProb_mul_pow {w : AddMonoidAlgebra ℝ ℤ} (hw : IsProbStepLaw w)
    {z : ℝ} (hz : |z| < 1) :
    ∑' n : ℕ, survProb w n * z ^ n =
      Real.exp (∑' m : ℕ, nonnegProb w (m + 1) * z ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
  let F : ℝ → ℝ := fun x ↦ ∑' n : ℕ, survProb w n * x ^ n
  let G : ℝ → ℝ := fun x ↦ ∑' m : ℕ, nonnegProb w (m + 1) * x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)
  let Φ : ℝ → ℝ := fun x ↦ F x * Real.exp (-G x)
  have hdiff : DifferentiableOn ℝ Φ (Metric.ball (0 : ℝ) 1) := fun x hx ↦ by
    have hx' : |x| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
    exact ((hasDerivAt_survProb_gf hw hx').differentiableAt.mul
      ((hasDerivAt_log_gf hw hx').neg.exp.differentiableAt)).differentiableWithinAt
  have hderiv_zero : Set.EqOn (deriv Φ) 0 (Metric.ball (0 : ℝ) 1) := by
    intro x hx; have hx' : |x| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
    have hΦ : HasDerivAt Φ ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * survProb w (n + 1) * x ^ n) *
        Real.exp (-G x) + F x * (Real.exp (-G x) *
          -(∑' m : ℕ, nonnegProb w (m + 1) * x ^ m))) x :=
      (hasDerivAt_survProb_gf hw hx').mul (hasDerivAt_log_gf hw hx').neg.exp
    rw [hΦ.deriv, Pi.zero_apply]
    have hsum_A : Summable (fun m : ℕ ↦ ‖nonnegProb w (m + 1) * x ^ m‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (nonnegProb_nonneg hw (m + 1))]
        exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) m) (nonnegProb_le_one hw (m + 1)))
        (summable_geometric_of_lt_one (abs_nonneg x) hx')
    have hsum_B : Summable (fun n : ℕ ↦ ‖survProb w n * x ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (survProb_nonneg hw n)]
        exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) n) (survProb_le_one hw n))
        (summable_geometric_of_lt_one (abs_nonneg x) hx')
    have hode : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * survProb w (n + 1) * x ^ n) =
        (∑' m : ℕ, nonnegProb w (m + 1) * x ^ m) * F x := by
      rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_A hsum_B]
      refine tsum_congr fun n ↦ ?_
      rw [mul_survProb_eq_sum w (n := n + 1) (Nat.succ_pos n), Finset.sum_mul]
      refine Finset.sum_bij (fun m _ ↦ m - 1)
        (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega))
        (fun a ha b hb h ↦ by rw [Finset.mem_Icc] at ha hb; omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩, by omega⟩)
        (fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          rw [show m - 1 + 1 = m by omega, show n + 1 - m = n - (m - 1) by omega,
            show x ^ n = x ^ (m - 1) * x ^ (n - (m - 1)) by rw [← pow_add]; congr 1; omega]
          ring)
    rw [hode]; ring
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) 1).isPreconnected
    hdiff hderiv_zero (by simpa [Real.dist_eq] using hz) (Metric.mem_ball_self zero_lt_one)
  have hΦ0 : Φ 0 = 1 := by
    have hF0 : F 0 = 1 := by
      rw [show F 0 = ∑' n : ℕ, survProb w n * (0 : ℝ) ^ n from rfl,
        (summable_survProb_mul_pow hw (z := 0) (by simp)).tsum_eq_zero_add]; simp
    simp [Φ, hF0, show G 0 = 0 by simp [G, zero_pow (Nat.succ_ne_zero _)]]
  have hΦz : F z * Real.exp (-G z) = 1 := hconst.trans hΦ0
  calc F z = F z * Real.exp (-G z) * Real.exp (G z) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.exp (G z) := by rw [hΦz, one_mul]

private noncomputable def negDomainEquiv : ℤ ≃+ ℤ :=
  { toFun := Neg.neg, invFun := Neg.neg, left_inv := neg_neg, right_inv := neg_neg,
    map_add' := neg_add }

private lemma coeff_pow_neg_eq_of_symm {w : AddMonoidAlgebra ℝ ℤ}
    (hsymm : ∀ k : ℤ, w.coeff (-k) = w.coeff k) (m : ℕ) (k : ℤ) :
    (w ^ m).coeff (-k) = (w ^ m).coeff k := by
  let φ : AddMonoidAlgebra ℝ ℤ ≃ₐ[ℝ] AddMonoidAlgebra ℝ ℤ :=
    AddMonoidAlgebra.domCongr ℝ ℝ negDomainEquiv
  have hφw : φ w = w := by ext j; rw [AddMonoidAlgebra.coeff_domCongr]; exact hsymm j
  have hφpow : φ (w ^ m) = w ^ m := by rw [map_pow, hφw]
  have hk := congrArg (fun f : AddMonoidAlgebra ℝ ℤ ↦ f.coeff k) hφpow
  rw [AddMonoidAlgebra.coeff_domCongr] at hk; exact hk

/-- For a symmetric probability step law (`w.coeff (-k) = w.coeff k`),
`nonnegProb w m = (1 + returnProb w m) / 2` for every `m : ℕ`. -/
theorem nonnegProb_eq_half_one_add_returnProb {w : AddMonoidAlgebra ℝ ℤ}
    (hw : IsProbStepLaw w) (hsymm : ∀ k : ℤ, w.coeff (-k) = w.coeff k) (m : ℕ) :
    nonnegProb w m = (1 + returnProb w m) / 2 := by
  let S : Finset ℤ := (w ^ m).coeff.support ∪ (w ^ m).coeff.support.image Neg.neg
  have hS : (w ^ m).coeff.support ⊆ S := Finset.subset_union_left
  have hSneg : ∀ k ∈ S, -k ∈ S := fun k hk ↦ by
    rcases Finset.mem_union.mp hk with hk1 | hk2
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hk1, rfl⟩)
    · rcases Finset.mem_image.mp hk2 with ⟨j, hj, rfl⟩
      rw [neg_neg]; exact Finset.mem_union_left _ hj
  have hpos_sum : nonnegProb w m = ∑ k ∈ S with 0 ≤ k, (w ^ m).coeff k := by
    rw [nonnegProb_def, aug_sum_eq_sum (S := S.filter (0 ≤ ·)) fun k hk ↦ by
      rw [Finsupp.mem_support_iff, posProj_apply] at hk
      split_ifs at hk with h
      · exact Finset.mem_filter.mpr ⟨hS (Finsupp.mem_support_iff.mpr hk), h⟩
      · exact False.elim (hk rfl)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [posProj_apply, ite_eq_left (Finset.mem_filter.mp hk).2]
  have hneg_sum : (∑ k ∈ S with k < 0, (w ^ m).coeff k) = ∑ k ∈ S with 0 < k, (w ^ m).coeff k :=
    Finset.sum_bij (fun k _ ↦ -k)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨hSneg k (Finset.mem_filter.mp hk).1,
        by have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨-k, Finset.mem_filter.mpr ⟨hSneg k (Finset.mem_filter.mp hk).1,
        by have := (Finset.mem_filter.mp hk).2; omega⟩, neg_neg k⟩)
      (fun k _ ↦ (coeff_pow_neg_eq_of_symm hsymm m k).symm)
  have hsplit_pos : (∑ k ∈ S with 0 ≤ k, (w ^ m).coeff k) =
      (w ^ m).coeff 0 + ∑ k ∈ S with 0 < k, (w ^ m).coeff k := by
    by_cases h0 : (0 : ℤ) ∈ S
    · have hpart : S.filter (0 ≤ ·) = insert 0 (S.filter (0 < ·)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h2).elim (fun e ↦ Or.inl e.symm)
          fun hlt ↦ Or.inr ⟨h1, hlt⟩, fun h ↦ h.elim (fun e ↦ ⟨e ▸ h0, e ▸ le_rfl⟩)
          fun ⟨h1, hlt⟩ ↦ ⟨h1, hlt.le⟩⟩
      rw [hpart, Finset.sum_insert (by simp)]
    · have h0eq : (w ^ m).coeff 0 = 0 := Finsupp.notMem_support_iff.mp fun h ↦ h0 (hS h)
      have hfilt : S.filter (0 ≤ ·) = S.filter (0 < ·) := by
        ext k; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 fun e ↦ h0 (e ▸ h1)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩⟩
      rw [hfilt, h0eq, zero_add]
  have hsplit_all : (∑ k ∈ S, (w ^ m).coeff k) =
      (∑ k ∈ S with 0 ≤ k, (w ^ m).coeff k) + ∑ k ∈ S with k < 0, (w ^ m).coeff k := by
    rw [← Finset.sum_filter_add_sum_filter_not S (0 ≤ ·)]; congr 2; ext k; simp [not_le]
  have haug : (∑ k ∈ S, (w ^ m).coeff k) = 1 := by rw [← aug_sum_eq_sum hS, aug_pow, hw.2, one_pow]
  rw [haug, ← hpos_sum, hneg_sum] at hsplit_all
  have h2 : 2 * nonnegProb w m = 1 + returnProb w m := by
    rw [hpos_sum, hsplit_pos, returnProb_def]; linarith
  linarith

/-- Sparre Andersen's square-root generating function factorization for symmetric probability step
laws: for any probability step law `w` satisfying `w.coeff (-k) = w.coeff k` and any `z : ℝ` with
`|z| < 1`,
`∑' n : ℕ, survProb w n * z ^ n =
  (Real.sqrt (1 - z))⁻¹ *
    Real.exp ((1 / 2 : ℝ) * ∑' m : ℕ, returnProb w (m + 1) * z ^ (m + 1) / ((m + 1 : ℕ) : ℝ))`. -/
theorem tsum_survProb_mul_pow_of_symm {w : AddMonoidAlgebra ℝ ℤ} (hw : IsProbStepLaw w)
    (hsymm : ∀ k : ℤ, w.coeff (-k) = w.coeff k) {z : ℝ} (hz : |z| < 1) :
    ∑' n : ℕ, survProb w n * z ^ n =
      (Real.sqrt (1 - z))⁻¹ *
        Real.exp ((1 / 2 : ℝ) *
          ∑' m : ℕ, returnProb w (m + 1) * z ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
  have hz_pos : 0 < 1 - z := sub_pos.mpr (abs_lt.mp hz).2
  have hlog : Summable (fun m : ℕ ↦ z ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using (Real.hasSum_pow_div_log_of_abs_lt_one hz).summable
  have hret_sum : Summable (fun m : ℕ ↦ returnProb w (m + 1) * z ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) :=
    summable_coeff_mul_pow_div (returnProb_nonneg hw) (returnProb_le_one hw) hz
  have hsplit : (∑' m : ℕ, nonnegProb w (m + 1) * z ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) =
      (1 / 2 : ℝ) * (-Real.log (1 - z)) +
        (1 / 2 : ℝ) * ∑' m : ℕ, returnProb w (m + 1) * z ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
    have hpt : (fun m : ℕ ↦ nonnegProb w (m + 1) * z ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) =
        fun m : ℕ ↦ (1 / 2 : ℝ) * (z ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) +
          (1 / 2 : ℝ) * (returnProb w (m + 1) * z ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
      ext m; rw [nonnegProb_eq_half_one_add_returnProb hw hsymm (m + 1)]; ring
    have hlog_eq : (∑' m : ℕ, z ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) = -Real.log (1 - z) := by
      simpa [Nat.cast_add, Nat.cast_one] using (Real.hasSum_pow_div_log_of_abs_lt_one hz).tsum_eq
    rw [hpt, Summable.tsum_add (hlog.mul_left _) (hret_sum.mul_left _),
      tsum_mul_left, tsum_mul_left, hlog_eq]
  rw [tsum_survProb_mul_pow hw hz, hsplit, Real.exp_add]
  congr 1
  rw [show (1 / 2 : ℝ) * -Real.log (1 - z) = Real.log (1 - z) * -(1 / 2 : ℝ) by ring,
    ← Real.rpow_def_of_pos hz_pos, Real.rpow_neg hz_pos.le, ← Real.sqrt_eq_rpow]

end AnalyticGeneratingFunctions

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Positive witness: the symmetric Rademacher step law on `ℤ`, assigning mass `1 / 2` to `1`
and `1 / 2` to `-1`. -/
noncomputable def rademacherStep : AddMonoidAlgebra ℝ ℤ :=
  (1 / 2 : ℝ) • AddMonoidAlgebra.single 1 1 + (1 / 2 : ℝ) • AddMonoidAlgebra.single (-1) 1

/-- Verification that `rademacherStep` is a probability step law on `ℤ`. -/
lemma isProbStepLaw_rademacherStep : IsProbStepLaw rademacherStep := by
  refine ⟨fun k ↦ ?_, by simp [rademacherStep, aug_single]; norm_num⟩
  simp only [rademacherStep, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- Symmetry of the Rademacher step law under step negation `k ↦ -k`. -/
lemma rademacherStep_symm (k : ℤ) : rademacherStep.coeff (-k) = rademacherStep.coeff k := by
  simp only [rademacherStep, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finsupp.single_apply]
  by_cases hk1 : (1 : ℤ) = k <;> by_cases hk2 : (-1 : ℤ) = k
  · omega
  · have : k = 1 := hk1.symm; subst this; norm_num
  · have : k = -1 := hk2.symm; subst this; norm_num
  · have hn1 : (1 : ℤ) ≠ -k := by omega
    have hn2 : (-1 : ℤ) ≠ -k := by omega
    simp [hk1, hk2, hn1, hn2]

/-- One-step survival probability of the symmetric Rademacher walk:
`survProb rademacherStep 1 = 1 / 2`. -/
lemma survProb_rademacherStep_one : survProb rademacherStep 1 = 1 / 2 := by
  have hrec := mul_survProb_eq_sum rademacherStep (n := 1) le_rfl
  have hnp : nonnegProb rademacherStep 1 = 1 / 2 := by
    rw [nonnegProb_eq_half_one_add_returnProb isProbStepLaw_rademacherStep rademacherStep_symm 1]
    have hr : returnProb rademacherStep 1 = 0 := by simp [returnProb_def, rademacherStep]
    rw [hr]; norm_num
  simp only [Finset.Icc_self, Finset.sum_singleton, tsub_self, survProb_zero, mul_one,
    Nat.cast_one, one_mul] at hrec
  rw [hrec, hnp]

/-- Two-step nonnegative marginal probability of the symmetric Rademacher walk: `3 / 4`. -/
lemma nonnegProb_rademacherStep_two : nonnegProb rademacherStep 2 = 3 / 4 := by
  rw [nonnegProb_eq_half_one_add_returnProb isProbStepLaw_rademacherStep rademacherStep_symm 2]
  have hr : returnProb rademacherStep 2 = 1 / 2 := by
    rw [returnProb_def, pow_two]
    simp [rademacherStep, add_mul, mul_add, AddMonoidAlgebra.single_mul_single]; norm_num
  rw [hr]; norm_num

/-- Two-step survival probability of the symmetric Rademacher walk:
`survProb rademacherStep 2 = 1 / 2`. -/
lemma survProb_rademacherStep_two : survProb rademacherStep 2 = 1 / 2 := by
  have hrec := mul_survProb_eq_sum rademacherStep (n := 2) (by decide)
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at hrec
  have hnp1 : nonnegProb rademacherStep 1 = 1 / 2 := by
    rw [nonnegProb_eq_half_one_add_returnProb isProbStepLaw_rademacherStep rademacherStep_symm 1]
    have hr : returnProb rademacherStep 1 = 0 := by simp [returnProb_def, rademacherStep]
    rw [hr]; norm_num
  rw [hnp1, survProb_rademacherStep_one, nonnegProb_rademacherStep_two] at hrec
  simp only [Nat.reduceSub, survProb_zero, mul_one, Nat.cast_ofNat] at hrec; linarith

/-- Negative witness for `IsProbStepLaw`: `0 : AddMonoidAlgebra ℝ ℤ` fails total-mass
normalization (`aug 0 = 0 ≠ 1`). -/
lemma not_isProbStepLaw_zero : ¬ IsProbStepLaw (0 : AddMonoidAlgebra ℝ ℤ) := by
  rintro ⟨_, h⟩; simp [aug] at h

/-- Negative witness for `IsProbStepLaw`: a signed weight with unit total mass (`aug = 1`)
that fails coordinatewise nonnegativity. -/
lemma not_isProbStepLaw_signed :
    ¬ IsProbStepLaw (AddMonoidAlgebra.single 1 (-1 : ℝ) + AddMonoidAlgebra.single 0 (2 : ℝ)) := by
  intro h; have h1 := h.1 1; simp at h1; norm_num at h1

/-- Negative symmetry witness: the deterministic right-shift step law `single 1 1` is a
probability step law that is asymmetric and violates `nonnegProb = (1 + returnProb) / 2`. -/
private lemma deterministicRightStep_not_symm_witness :
    let w : AddMonoidAlgebra ℝ ℤ := AddMonoidAlgebra.single 1 1
    IsProbStepLaw w ∧ w.coeff (-1) ≠ w.coeff 1 ∧
      nonnegProb w 1 ≠ (1 + returnProb w 1) / 2 := by
  intro w
  refine ⟨isProbStepLaw_single 1, by simp [w], ?_⟩
  have hnp : nonnegProb w 1 = 1 := by
    rw [nonnegProb_def, pow_one, posProj_eq_self_iff.mpr fun k hk ↦ by
      simp [w, Finsupp.single_apply]; omega]; simp [w, aug_single]
  have hr : returnProb w 1 = 0 := by simp [returnProb_def, w]
  rw [hnp, hr]; norm_num

end Witnesses

end PaperLib.ProbabilityTheory
