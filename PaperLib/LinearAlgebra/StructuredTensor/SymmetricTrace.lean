module

public import PaperLib.LinearAlgebra.StructuredTensor.Basic
public import Mathlib.Algebra.Field.Defs

import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Traceless Cubic Tensors and Irreducible Rank-2 and Rank-3 Trace Decompositions

Theory of completely traceless cubic tensors `CubicTensor.IsTraceless`, the entrywise Frobenius
inner product `CubicTensor.frobInner`, and the orthogonal $O(d)$-equivariant irreducible trace
decompositions of symmetric tensors of orders `2` and `3` over a field `K`, built on
`PaperLib.LinearAlgebra.StructuredTensor.Basic`.

## Main declarations

* `CubicTensor.IsTraceless`, `CubicTensor.isTraceless_def`, `CubicTensor.isTraceless_iff`,
  `CubicTensor.isTraceless_zero`, `CubicTensor.IsTraceless.add`, `CubicTensor.IsTraceless.smul`,
  `CubicTensor.IsTraceless.neg`, `CubicTensor.IsTraceless.sub`,
  `CubicTensor.IsSymmetric.isTraceless_iff_contract_zero_one`,
  `CubicTensor.IsTraceless.allModeMatrixProd`: completely traceless cubic tensors, linear
  closure, reduction to the `(0, 1)` contraction for symmetric tensors, and $O(d)$-invariance.
* `CubicTensor.frobInner`, `CubicTensor.frobInner_def`, `CubicTensor.frobInner_comm`,
  `CubicTensor.frobInner_add_left`, `CubicTensor.frobInner_add_right`,
  `CubicTensor.frobInner_smul_left`, `CubicTensor.frobInner_smul_right`,
  `CubicTensor.frobInner_zero_left`, `CubicTensor.frobInner_zero_right`: entrywise Frobenius
  inner product and bilinearity laws.
* `CubicTensor.traceVal2`, `CubicTensor.tracePart2`, `CubicTensor.tracelessPart2`,
  `CubicTensor.decomp2_eq`, `CubicTensor.isSymmetric_tracePart2`,
  `CubicTensor.IsSymmetric.tracelessPart2`, `CubicTensor.isTraceless_tracelessPart2`,
  `CubicTensor.frobInner_tracelessPart2_tracePart2`, `CubicTensor.traceVal2_allModeMatrixProd`,
  `CubicTensor.tracePart2_allModeMatrixProd`, `CubicTensor.tracelessPart2_allModeMatrixProd`:
  rank-2 irreducible trace decomposition.
* `CubicTensor.traceVec3`, `CubicTensor.tracePart3`, `CubicTensor.tracelessPart3`,
  `CubicTensor.decomp3_eq`, `CubicTensor.isSymmetric_tracePart3`,
  `CubicTensor.IsSymmetric.tracelessPart3`, `CubicTensor.IsSymmetric.isTraceless_tracelessPart3`,
  `CubicTensor.IsSymmetric.frobInner_tracelessPart3_tracePart3`,
  `CubicTensor.traceVec3_allModeMatrixProd`, `CubicTensor.tracePart3_allModeMatrixProd`,
  `CubicTensor.tracelessPart3_allModeMatrixProd`: rank-3 irreducible trace decomposition.
* `CubicTensor.symmTraceWitness2`, `CubicTensor.symmTraceWitness2_def`,
  `CubicTensor.symmTraceWitness2_decomp`, `CubicTensor.symmTraceWitness3`,
  `CubicTensor.symmTraceWitness3_def`, `CubicTensor.symmTraceWitness3_decomp`: dimension-2
  non-degenerate rank-2 and rank-3 symmetric trace decomposition witnesses.
-/

@[expose] public section

open scoped Matrix

namespace CubicTensor

/-! ### Private combinatorial, indexing, and Kronecker helpers -/

private def kron {d : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin d) : R :=
  if i = j then 1 else 0

private lemma kron_self {d : ℕ} {R : Type*} [Zero R] [One R] (i : Fin d) :
    kron (R := R) i i = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma kron_comm {d : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin d) :
    kron (R := R) i j = kron j i := by
  simp only [kron, eq_comm]

private lemma kron_eq_ite {d : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin d) :
    (if i = j then (1 : R) else 0) = kron i j := rfl

private lemma sum_kron_mul {d : ℕ} {R : Type*} [NonAssocSemiring R] (i : Fin d) (f : Fin d → R) :
    ∑ j : Fin d, kron i j * f j = f i := by
  have h1 : ∑ j : Fin d, kron i j * f j = kron i i * f i :=
    Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [kron, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i) h)
  rw [h1, kron_self, one_mul]

private lemma sum_mul_kron {d : ℕ} {R : Type*} [NonAssocSemiring R] (i : Fin d) (f : Fin d → R) :
    ∑ j : Fin d, f j * kron j i = f i := by
  have h1 : ∑ j : Fin d, f j * kron j i = f i * kron i i :=
    Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [kron, ite_eq_right_iff.mpr fun h ↦ absurd h hji, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h)
  rw [h1, kron_self, mul_one]

private lemma vec2_zero {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 0 = a := rfl

private lemma vec2_one {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 1 = b := rfl

private lemma vec3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl

private lemma vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl

private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma vec4_zero {α : Type*} (a b c e : α) : (![a, b, c, e] : Fin 4 → α) 0 = a := rfl

private lemma vec4_one {α : Type*} (a b c e : α) : (![a, b, c, e] : Fin 4 → α) 1 = b := rfl

private lemma vec4_two {α : Type*} (a b c e : α) : (![a, b, c, e] : Fin 4 → α) 2 = c := rfl

private lemma vec4_three {α : Type*} (a b c e : α) : (![a, b, c, e] : Fin 4 → α) 3 = e := rfl

private lemma sum_mul_transpose_of_eq_one {d : ℕ} {K : Type*} [CommRing K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (i j : Fin d) :
    ∑ p : Fin d, Q i p * Q j p = kron i j := by
  have h := congrFun (congrFun hQ i) j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, kron] using h

private lemma sum_transpose_mul_of_eq_one {d : ℕ} {K : Type*} [CommRing K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (i j : Fin d) :
    ∑ p : Fin d, Q p i * Q p j = kron i j := by
  have hQt : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  have h := congrFun (congrFun hQt i) j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, kron] using h

private lemma sub_allModeMatrixProd {m d : ℕ} {R : Type*} [CommRing R]
    (A B : CubicTensor m d R) (Q : Matrix (Fin d) (Fin d) R) :
    (A - B).allModeMatrixProd Q = A.allModeMatrixProd Q - B.allModeMatrixProd Q := by
  funext idx
  simp only [allModeMatrixProd_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private def fin2ProdEquiv (d : ℕ) : (Fin d × Fin d) ≃ (Fin 2 → Fin d) where
  toFun p := ![p.1, p.2]
  invFun idx := (idx 0, idx 1)
  left_inv _ := rfl
  right_inv idx := funext fun k ↦ by fin_cases k <;> rfl

private lemma sum_fin2_eq {d : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Fin d) → M) :
    ∑ idx : Fin 2 → Fin d, f idx = ∑ i : Fin d, ∑ j : Fin d, f ![i, j] := by
  rw [← (fin2ProdEquiv d).sum_comp, Fintype.sum_prod_type]
  rfl

private def fin3ProdEquiv (d : ℕ) : (Fin d × Fin d × Fin d) ≃ (Fin 3 → Fin d) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun idx := (idx 0, idx 1, idx 2)
  left_inv _ := rfl
  right_inv idx := funext fun k ↦ by fin_cases k <;> rfl

private lemma sum_fin3_eq {d : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Fin d) → M) :
    ∑ idx : Fin 3 → Fin d, f idx = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, f ![i, j, k] := by
  rw [← (fin3ProdEquiv d).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

private def fin4ProdEquiv (d : ℕ) : (Fin d × Fin d × Fin d × Fin d) ≃ (Fin 4 → Fin d) where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun idx := (idx 0, idx 1, idx 2, idx 3)
  left_inv _ := rfl
  right_inv idx := funext fun k ↦ by fin_cases k <;> rfl

private lemma sum_fin4_eq {d : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin 4 → Fin d) → M) :
    ∑ idx : Fin 4 → Fin d, f idx =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, f ![i, j, k, l] := by
  rw [← (fin4ProdEquiv d).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

private def pairSplitEquiv {m : ℕ} (d : ℕ) (a b : Fin m) (hab : a ≠ b) :
    ((Fin d × Fin d) × ({k : Fin m // k ≠ a ∧ k ≠ b} → Fin d)) ≃ (Fin m → Fin d) where
  toFun p k := if hk1 : k = a then p.1.1 else if hk2 : k = b then p.1.2 else p.2 ⟨k, hk1, hk2⟩
  invFun idx := ((idx a, idx b), fun k ↦ idx k.1)
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, g⟩
    ext1
    · ext1
      · simp
      · simp [hab.symm]
    · funext ⟨k, hk1, hk2⟩; simp [hk1, hk2]
  right_inv idx := funext fun k ↦ by
    by_cases hk1 : k = a
    · subst hk1; simp
    · by_cases hk2 : k = b
      · subst hk2; simp [hab.symm]
      · simp [hk1, hk2]

private lemma sum_kron_mul_pair2 {d : ℕ} {K : Type*} [CommRing K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (B : CubicTensor 2 d K)
    (u₀ u₁ v₀ v₁ : Fin d) :
    ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d,
      (kron p q * B ![r, s]) * (Q u₀ p * Q u₁ q * Q v₀ r * Q v₁ s) =
    kron u₀ u₁ * (B.allModeMatrixProd Q) ![v₀, v₁] := by
  have h1 : ∀ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d,
      (kron p q * B ![r, s]) * (Q u₀ p * Q u₁ q * Q v₀ r * Q v₁ s) =
      (Q u₀ p * Q u₁ p) * ∑ r : Fin d, ∑ s : Fin d, B ![r, s] * (Q v₀ r * Q v₁ s) := by
    intro p
    have hq : ∀ q : Fin d, ∑ r : Fin d, ∑ s : Fin d,
        (kron p q * B ![r, s]) * (Q u₀ p * Q u₁ q * Q v₀ r * Q v₁ s) =
        kron p q * ((Q u₀ p * Q u₁ q) *
          ∑ r : Fin d, ∑ s : Fin d, B ![r, s] * (Q v₀ r * Q v₁ s)) := by
      intro q
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    simp_rw [hq]
    exact sum_kron_mul p _
  simp_rw [h1, ← Finset.sum_mul, sum_mul_transpose_of_eq_one hQ u₀ u₁, allModeMatrixProd_apply,
    sum_fin2_eq]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Fin.prod_univ_two, vec2_zero, vec2_one]

private lemma sum_kron_mul_kron {d : ℕ} {K : Type*} [CommRing K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1)
    (u₀ u₁ v₀ v₁ : Fin d) :
    ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, ∑ s : Fin d,
      (kron p q * kron r s) * (Q u₀ p * Q u₁ q * Q v₀ r * Q v₁ s) =
    kron u₀ u₁ * kron v₀ v₁ := by
  have hB := sum_kron_mul_pair2 hQ (fun idx : Fin 2 → Fin d ↦ kron (idx 0) (idx 1)) u₀ u₁ v₀ v₁
  refine hB.trans ?_
  congr 1
  rw [allModeMatrixProd_apply, sum_fin2_eq]
  have hr : ∀ r : Fin d, ∑ s : Fin d,
      kron ((![r, s] : Fin 2 → Fin d) 0) ((![r, s] : Fin 2 → Fin d) 1) *
        ∏ k : Fin 2, Q ((![v₀, v₁] : Fin 2 → Fin d) k) ((![r, s] : Fin 2 → Fin d) k) =
      Q v₀ r * Q v₁ r := by
    intro r
    have hs : ∀ s : Fin d,
        kron ((![r, s] : Fin 2 → Fin d) 0) ((![r, s] : Fin 2 → Fin d) 1) *
          ∏ k : Fin 2, Q ((![v₀, v₁] : Fin 2 → Fin d) k) ((![r, s] : Fin 2 → Fin d) k) =
        kron r s * (Q v₀ r * Q v₁ s) := by
      intro s; simp only [vec2_zero, vec2_one, Fin.prod_univ_two]
    simp_rw [hs]
    exact sum_kron_mul r _
  simp_rw [hr]
  exact sum_mul_transpose_of_eq_one hQ v₀ v₁

/-! ### Section 1: Traceless cubic tensors -/

section Traceless

/-- A cubic tensor is completely traceless if contracting any pair of distinct modes vanishes
identically. -/
def IsTraceless {m d : ℕ} {R : Type*} [AddCommMonoid R] (A : CubicTensor m d R) : Prop :=
  ∀ (a b : Fin m), a ≠ b → ∀ (idx : Fin m → Fin d),
    ∑ p : Fin d, A (Function.update (Function.update idx a p) b p) = 0

/-- Definitional unfolding of `CubicTensor.IsTraceless`. -/
theorem isTraceless_def {m d : ℕ} {R : Type*} [AddCommMonoid R] (A : CubicTensor m d R) :
    A.IsTraceless = (∀ (a b : Fin m), a ≠ b → ∀ (idx : Fin m → Fin d),
      ∑ p : Fin d, A (Function.update (Function.update idx a p) b p) = 0) := rfl

/-- Characterization of `CubicTensor.IsTraceless` by pairwise index contractions. -/
@[simp, grind =] theorem isTraceless_iff {m d : ℕ} {R : Type*} [AddCommMonoid R]
    (A : CubicTensor m d R) :
    A.IsTraceless ↔ ∀ (a b : Fin m), a ≠ b → ∀ (idx : Fin m → Fin d),
      ∑ p : Fin d, A (Function.update (Function.update idx a p) b p) = 0 := Iff.rfl

/-- The zero cubic tensor is traceless. -/
theorem isTraceless_zero {m d : ℕ} {R : Type*} [AddCommMonoid R] :
    (0 : CubicTensor m d R).IsTraceless := fun _ _ _ _ ↦ by simp

/-- The sum of two traceless cubic tensors is traceless. -/
theorem IsTraceless.add {m d : ℕ} {R : Type*} [AddCommMonoid R]
    {A B : CubicTensor m d R} (hA : A.IsTraceless) (hB : B.IsTraceless) :
    (A + B).IsTraceless := fun a b hab idx ↦ by
  simp only [Pi.add_apply, Finset.sum_add_distrib, hA a b hab idx, hB a b hab idx, add_zero]

/-- A scalar multiple of a traceless cubic tensor is traceless. -/
theorem IsTraceless.smul {m d : ℕ} {S R : Type*} [Monoid S] [AddCommMonoid R]
    [DistribMulAction S R] (c : S) {A : CubicTensor m d R} (hA : A.IsTraceless) :
    (c • A).IsTraceless := fun a b hab idx ↦ by
  simp only [Pi.smul_apply, ← Finset.smul_sum, hA a b hab idx, smul_zero]

/-- The negation of a traceless cubic tensor is traceless. -/
theorem IsTraceless.neg {m d : ℕ} {R : Type*} [AddCommGroup R]
    {A : CubicTensor m d R} (hA : A.IsTraceless) : (-A).IsTraceless := fun a b hab idx ↦ by
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, hA a b hab idx, neg_zero]

/-- The difference of two traceless cubic tensors is traceless. -/
theorem IsTraceless.sub {m d : ℕ} {R : Type*} [AddCommGroup R]
    {A B : CubicTensor m d R} (hA : A.IsTraceless) (hB : B.IsTraceless) :
    (A - B).IsTraceless := fun a b hab idx ↦ by
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, hA a b hab idx, hB a b hab idx, sub_zero]

/-- For a symmetric cubic tensor of order `m ≥ 2`, vanishing of the `(0, 1)` mode contraction is
necessary and sufficient for complete tracelessness. -/
theorem IsSymmetric.isTraceless_iff_contract_zero_one {m d : ℕ} {R : Type*} [AddCommMonoid R]
    (hm : 2 ≤ m) {A : CubicTensor m d R} (hA : A.IsSymmetric) :
    A.IsTraceless ↔ ∀ idx : Fin m → Fin d,
      ∑ p : Fin d, A (Function.update (Function.update idx ⟨0, Nat.zero_lt_two.trans_le hm⟩ p)
        ⟨1, hm⟩ p) = 0 := by
  let i₀ : Fin m := ⟨0, Nat.zero_lt_two.trans_le hm⟩
  let i₁ : Fin m := ⟨1, hm⟩
  have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  refine ⟨fun h idx ↦ h i₀ i₁ hi01 idx, fun h01 a b hab idx ↦ ?_⟩
  let π₁ : Equiv.Perm (Fin m) := Equiv.swap i₀ a
  let b' : Fin m := π₁.symm b
  have hb' : b' ≠ i₀ := fun e ↦ hab (by
    have h1 := congrArg π₁ e
    simpa [b', π₁] using h1.symm)
  let π₂ : Equiv.Perm (Fin m) := Equiv.swap i₁ b'
  let π : Equiv.Perm (Fin m) := π₁ * π₂
  have hπ0 : π i₀ = a := by
    simp [π, π₂, Equiv.swap_apply_of_ne_of_ne hi01 hb'.symm, π₁]
  have hπ1 : π i₁ = b := by
    simp [π, π₂, π₁, b']
  have hsym0 : π.symm a = i₀ := π.symm_apply_eq.mpr hπ0.symm
  have hsym1 : π.symm b = i₁ := π.symm_apply_eq.mpr hπ1.symm
  have hrew : ∀ p : Fin d,
      A (Function.update (Function.update idx a p) b p) =
        A (Function.update (Function.update (idx ∘ π) i₀ p) i₁ p) := by
    intro p
    rw [← hA π.symm (Function.update (Function.update (idx ∘ π) i₀ p) i₁ p)]
    congr 1; funext k
    simp only [Function.comp_apply]
    by_cases hkb : k = b
    · rw [hkb, Function.update_self, hsym1, Function.update_self]
    · by_cases hka : k = a
      · rw [hka, Function.update_of_ne hab, Function.update_self, hsym0,
          Function.update_of_ne hi01, Function.update_self]
      · have hne1 : π.symm k ≠ i₁ := fun e ↦
          hkb ((Equiv.apply_symm_apply π k).symm.trans ((congrArg π e).trans hπ1))
        have hne0 : π.symm k ≠ i₀ := fun e ↦
          hka ((Equiv.apply_symm_apply π k).symm.trans ((congrArg π e).trans hπ0))
        rw [Function.update_of_ne hkb, Function.update_of_ne hka,
          Function.update_of_ne hne1, Function.update_of_ne hne0]
        exact (congrArg idx (Equiv.apply_symm_apply π k)).symm
  simp_rw [hrew]
  exact h01 (idx ∘ π)

/-- Orthogonal all-mode congruence `allModeMatrixProd Q` (`Q * Qᵀ = 1`) preserves complete
tracelessness. -/
theorem IsTraceless.allModeMatrixProd {m d : ℕ} {K : Type*} [CommRing K]
    {A : CubicTensor m d K} (hA : A.IsTraceless) {Q : Matrix (Fin d) (Fin d) K}
    (hQ : Q * Qᵀ = 1) : (A.allModeMatrixProd Q).IsTraceless := by
  intro a b hab idx
  simp only [allModeMatrixProd_apply]
  rw [Finset.sum_comm]
  have hrhs : ∑ jdx : Fin m → Fin d, ∑ p : Fin d,
        A jdx * ∏ k : Fin m, Q (Function.update (Function.update idx a p) b p k) (jdx k) =
      ∑ g : {k : Fin m // k ≠ a ∧ k ≠ b} → Fin d, ∑ p₀ : Fin d, ∑ q₀ : Fin d, ∑ p : Fin d,
        A (pairSplitEquiv d a b hab ((p₀, q₀), g)) *
          ∏ k : Fin m, Q (Function.update (Function.update idx a p) b p k)
            (pairSplitEquiv d a b hab ((p₀, q₀), g) k) := by
    rw [← (pairSplitEquiv d a b hab).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    exact Fintype.sum_prod_type _
  rw [hrhs]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  have hinner : ∀ p₀ q₀ : Fin d, ∑ p : Fin d,
      A (pairSplitEquiv d a b hab ((p₀, q₀), g)) *
        ∏ k : Fin m, Q (Function.update (Function.update idx a p) b p k)
          (pairSplitEquiv d a b hab ((p₀, q₀), g) k) =
      (A (pairSplitEquiv d a b hab ((p₀, q₀), g)) *
        ∏ k ∈ (Finset.univ.erase a).erase b, Q (idx k)
          (pairSplitEquiv d a b hab ((p₀, q₀), g) k)) * kron p₀ q₀ := by
    intro p₀ q₀
    have hterm : ∀ p : Fin d,
        A (pairSplitEquiv d a b hab ((p₀, q₀), g)) *
          ∏ k : Fin m, Q (Function.update (Function.update idx a p) b p k)
            (pairSplitEquiv d a b hab ((p₀, q₀), g) k) =
        (A (pairSplitEquiv d a b hab ((p₀, q₀), g)) *
          ∏ k ∈ (Finset.univ.erase a).erase b, Q (idx k)
            (pairSplitEquiv d a b hab ((p₀, q₀), g) k)) * (Q p p₀ * Q p q₀) := by
      intro p
      have hprod : ∏ k : Fin m, Q (Function.update (Function.update idx a p) b p k)
            (pairSplitEquiv d a b hab ((p₀, q₀), g) k) =
          (Q p p₀ * Q p q₀) * ∏ k ∈ (Finset.univ.erase a).erase b, Q (idx k)
            (pairSplitEquiv d a b hab ((p₀, q₀), g) k) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
          ← Finset.mul_prod_erase (Finset.univ.erase b) _
            (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)]
        have h1 : Function.update (Function.update idx a p) b p b = p := Function.update_self _ _ _
        have h2 : Function.update (Function.update idx a p) b p a = p := by
          rw [Function.update_of_ne hab, Function.update_self]
        have h3 : pairSplitEquiv d a b hab ((p₀, q₀), g) b = q₀ := by
          simp [pairSplitEquiv, hab.symm]
        have h4 : pairSplitEquiv d a b hab ((p₀, q₀), g) a = p₀ := by
          simp [pairSplitEquiv]
        rw [h1, h2, h3, h4, Finset.erase_right_comm]
        have hrest : ∏ k ∈ (Finset.univ.erase a).erase b,
              Q (Function.update (Function.update idx a p) b p k)
                (pairSplitEquiv d a b hab ((p₀, q₀), g) k) =
            ∏ k ∈ (Finset.univ.erase a).erase b, Q (idx k)
              (pairSplitEquiv d a b hab ((p₀, q₀), g) k) := by
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
          have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [Function.update_of_ne hkb, Function.update_of_ne hka]
        rw [hrest]; ring
      rw [hprod]; ring
    simp_rw [hterm, ← Finset.mul_sum, sum_transpose_mul_of_eq_one hQ p₀ q₀]
  simp_rw [hinner]
  have hdiag : ∀ p₀ : Fin d, ∑ q₀ : Fin d,
      (A (pairSplitEquiv d a b hab ((p₀, q₀), g)) *
        ∏ k ∈ (Finset.univ.erase a).erase b, Q (idx k)
          (pairSplitEquiv d a b hab ((p₀, q₀), g) k)) * kron p₀ q₀ =
      A (pairSplitEquiv d a b hab ((p₀, p₀), g)) *
        ∏ k ∈ (Finset.univ.erase a).erase b, Q (idx k)
          (pairSplitEquiv d a b hab ((p₀, p₀), g) k) := by
    intro p₀
    have hk : ∑ q₀ : Fin d,
        (A (pairSplitEquiv d a b hab ((p₀, q₀), g)) *
          ∏ k ∈ (Finset.univ.erase a).erase b, Q (idx k)
            (pairSplitEquiv d a b hab ((p₀, q₀), g) k)) * kron p₀ q₀ =
        ∑ q₀ : Fin d,
          (A (pairSplitEquiv d a b hab ((p₀, q₀), g)) *
            ∏ k ∈ (Finset.univ.erase a).erase b, Q (idx k)
              (pairSplitEquiv d a b hab ((p₀, q₀), g) k)) * kron q₀ p₀ :=
      Finset.sum_congr rfl fun q₀ _ ↦ by rw [kron_comm p₀ q₀]
    rw [hk]
    exact sum_mul_kron p₀ _
  simp_rw [hdiag]
  have hindep : ∀ p₀ : Fin d,
      ∏ k ∈ (Finset.univ.erase a).erase b, Q (idx k)
        (pairSplitEquiv d a b hab ((p₀, p₀), g) k) =
      ∏ k ∈ (Finset.univ.erase a).erase b, Q (idx k)
        (pairSplitEquiv d a b hab ((p₀, p₀), g) k) := fun _ ↦ rfl
  let c₀ : {k : Fin m // k ≠ a ∧ k ≠ b} → Fin d := g
  have hconst : ∀ p₀ q₀ : Fin d,
      ∏ k ∈ (Finset.univ.erase a).erase b, Q (idx k)
        (pairSplitEquiv d a b hab ((p₀, p₀), g) k) =
      ∏ k ∈ (Finset.univ.erase a).erase b, Q (idx k)
        (pairSplitEquiv d a b hab ((q₀, q₀), g) k) := by
    intro p₀ q₀
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
    have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [pairSplitEquiv, hka, hkb]
  by_cases hd0 : d = 0
  · subst hd0; simp
  · let r₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
    have hrew : ∀ p₀ : Fin d,
        A (pairSplitEquiv d a b hab ((p₀, p₀), g)) *
          ∏ k ∈ (Finset.univ.erase a).erase b, Q (idx k)
            (pairSplitEquiv d a b hab ((p₀, p₀), g) k) =
        A (pairSplitEquiv d a b hab ((p₀, p₀), g)) *
          ∏ k ∈ (Finset.univ.erase a).erase b, Q (idx k)
            (pairSplitEquiv d a b hab ((r₀, r₀), g) k) := fun p₀ ↦ by
      rw [hconst p₀ r₀]
    simp_rw [hrew, ← Finset.sum_mul]
    let jdx₀ : Fin m → Fin d := pairSplitEquiv d a b hab ((r₀, r₀), g)
    have hupd : ∀ r : Fin d,
        pairSplitEquiv d a b hab ((r, r), g) =
          Function.update (Function.update jdx₀ a r) b r := by
      intro r; funext k
      by_cases hka : k = a
      · subst hka; simp [jdx₀, pairSplitEquiv, hab]
      · by_cases hkb : k = b <;> simp [jdx₀, pairSplitEquiv, hka, hkb]
    have hzero := hA a b hab jdx₀
    simp_rw [← hupd] at hzero
    rw [hzero, zero_mul]

end Traceless

/-! ### Section 2: Entrywise Frobenius inner product -/

section FrobInner

/-- Entrywise Frobenius inner product `∑ idx, A idx * B idx` of two cubic tensors of identical
order and dimension. -/
def frobInner {m d : ℕ} {R : Type*} [AddCommMonoid R] [Mul R] (A B : CubicTensor m d R) : R :=
  ∑ idx : Fin m → Fin d, A idx * B idx

/-- Definitional unfolding of `CubicTensor.frobInner`. -/
theorem frobInner_def {m d : ℕ} {R : Type*} [AddCommMonoid R] [Mul R] (A B : CubicTensor m d R) :
    frobInner A B = ∑ idx : Fin m → Fin d, A idx * B idx := rfl

/-- Symmetry of `frobInner` over a commutative semiring. -/
theorem frobInner_comm {m d : ℕ} {R : Type*} [CommSemiring R] (A B : CubicTensor m d R) :
    frobInner A B = frobInner B A :=
  Finset.sum_congr rfl fun idx _ ↦ mul_comm (A idx) (B idx)

/-- Left zero law for `frobInner`. -/
@[simp] theorem frobInner_zero_left {m d : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (B : CubicTensor m d R) : frobInner (0 : CubicTensor m d R) B = 0 := by simp [frobInner]

/-- Right zero law for `frobInner`. -/
@[simp] theorem frobInner_zero_right {m d : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : CubicTensor m d R) : frobInner A (0 : CubicTensor m d R) = 0 := by simp [frobInner]

/-- Left additivity of `frobInner`. -/
theorem frobInner_add_left {m d : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A₁ A₂ B : CubicTensor m d R) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp only [frobInner, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `frobInner`. -/
theorem frobInner_add_right {m d : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A B₁ B₂ : CubicTensor m d R) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp only [frobInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `frobInner`. -/
theorem frobInner_smul_left {m d : ℕ} {R : Type*} [Semiring R]
    (c : R) (A B : CubicTensor m d R) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Right scalar homogeneity of `frobInner`. -/
theorem frobInner_smul_right {m d : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (A B : CubicTensor m d R) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

end FrobInner

/-! ### Section 3: Rank-2 irreducible trace decomposition -/

section Rank2

/-- Total scalar trace `∑ p, A ![p, p]` of a rank-2 cubic tensor. -/
def traceVal2 {d : ℕ} {R : Type*} [AddCommMonoid R] (A : CubicTensor 2 d R) : R :=
  ∑ p : Fin d, A ![p, p]

/-- Definitional unfolding of `CubicTensor.traceVal2`. -/
theorem traceVal2_def {d : ℕ} {R : Type*} [AddCommMonoid R] (A : CubicTensor 2 d R) :
    traceVal2 A = ∑ p : Fin d, A ![p, p] := rfl

/-- Pure trace component `((d : K)⁻¹ * traceVal2 A) • identity 2 d` of a rank-2 tensor. -/
def tracePart2 {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 2 d K) : CubicTensor 2 d K :=
  ((d : K)⁻¹ * traceVal2 A) • (identity 2 d : CubicTensor 2 d K)

/-- Definitional unfolding of `CubicTensor.tracePart2`. -/
theorem tracePart2_def {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 2 d K) :
    tracePart2 A = ((d : K)⁻¹ * traceVal2 A) • (identity 2 d : CubicTensor 2 d K) := rfl

/-- Entry formula for `CubicTensor.tracePart2`. -/
@[simp, grind =] theorem tracePart2_apply {d : ℕ} {K : Type*} [Field K]
    (A : CubicTensor 2 d K) (idx : Fin 2 → Fin d) :
    tracePart2 A idx =
      if idx 0 = idx 1 then (d : K)⁻¹ * traceVal2 A else 0 := by
  simp only [tracePart2, Pi.smul_apply, smul_eq_mul, identity_apply, Nat.zero_lt_two, ↓reduceDIte]
  have hall : (∀ k : Fin 2, idx k = idx ⟨0, Nat.zero_lt_two⟩) ↔ idx 0 = idx 1 :=
    ⟨fun h ↦ (h 1).symm, fun h k ↦ by fin_cases k <;> simp [h]⟩
  by_cases h01 : idx 0 = idx 1
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hall.mpr h01) hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h01 hn), mul_one]
  · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd (hall.mp hy) h01),
      ite_eq_right_iff.mpr (fun hy ↦ absurd hy h01), mul_zero]

/-- Traceless component `A - tracePart2 A` of a rank-2 cubic tensor. -/
def tracelessPart2 {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 2 d K) : CubicTensor 2 d K :=
  A - tracePart2 A

/-- Definitional unfolding of `CubicTensor.tracelessPart2`. -/
theorem tracelessPart2_def {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 2 d K) :
    tracelessPart2 A = A - tracePart2 A := rfl

/-- Entry formula for `CubicTensor.tracelessPart2`. -/
@[simp, grind =] theorem tracelessPart2_apply {d : ℕ} {K : Type*} [Field K]
    (A : CubicTensor 2 d K) (idx : Fin 2 → Fin d) :
    tracelessPart2 A idx = A idx - tracePart2 A idx := rfl

/-- Exact additive decomposition `A = tracelessPart2 A + tracePart2 A`. -/
theorem decomp2_eq {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 2 d K) :
    A = tracelessPart2 A + tracePart2 A := (sub_add_cancel A (tracePart2 A)).symm

/-- `tracePart2 A` is always symmetric. -/
theorem isSymmetric_tracePart2 {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 2 d K) :
    (tracePart2 A).IsSymmetric :=
  isSymmetric_smul _ (isDiagonal_identity 2 d).isSymmetric

/-- If `A` is symmetric, then `tracelessPart2 A` is symmetric. -/
theorem IsSymmetric.tracelessPart2 {d : ℕ} {K : Type*} [Field K]
    {A : CubicTensor 2 d K} (hA : A.IsSymmetric) : (tracelessPart2 A).IsSymmetric :=
  isSymmetric_sub hA (isSymmetric_tracePart2 A)

/-- For `(d : K) ≠ 0`, `tracelessPart2 A` is completely traceless. -/
theorem isTraceless_tracelessPart2 {d : ℕ} {K : Type*} [Field K]
    (hd : (d : K) ≠ 0) (A : CubicTensor 2 d K) : (tracelessPart2 A).IsTraceless := by
  intro a b hab idx
  have hupd : ∀ p : Fin d, Function.update (Function.update idx a p) b p = ![p, p] := by
    intro p; funext k
    fin_cases a <;> fin_cases b <;> fin_cases k <;> simp_all
  simp_rw [hupd, tracelessPart2_apply, tracePart2_apply, vec2_zero, vec2_one]
  simp only [↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← traceVal2_def, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, sub_self]

/-- Mutual Frobenius orthogonality of `tracelessPart2 A` and `tracePart2 A` when `(d : K) ≠ 0`. -/
theorem frobInner_tracelessPart2_tracePart2 {d : ℕ} {K : Type*} [Field K]
    (hd : (d : K) ≠ 0) (A : CubicTensor 2 d K) :
    frobInner (tracelessPart2 A) (tracePart2 A) = 0 := by
  rw [frobInner_def, sum_fin2_eq]
  have hterm : ∀ i j : Fin d,
      tracelessPart2 A ![i, j] * tracePart2 A ![i, j] =
        (tracelessPart2 A ![i, j] * ((d : K)⁻¹ * traceVal2 A)) * kron j i := by
    intro i j
    rw [tracePart2_apply, vec2_zero, vec2_one]
    by_cases hij : i = j <;> simp [kron, hij, eq_comm]
  simp_rw [hterm]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ sum_mul_kron i _) ?_
  rw [← Finset.sum_mul]
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  let z : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
  have htr : ∑ p : Fin d, tracelessPart2 A ![p, p] = 0 := by
    have h0 := isTraceless_tracelessPart2 hd A 0 1 (by decide) (fun _ ↦ z)
    have hupd : ∀ p : Fin d,
        Function.update (Function.update (fun _ : Fin 2 ↦ z) 0 p) 1 p = ![p, p] := by
      intro p; funext k; fin_cases k <;> rfl
    simp_rw [hupd] at h0
    exact h0
  rw [htr, zero_mul]

/-- Orthogonal invariance of `traceVal2` under `Q * Qᵀ = 1`. -/
theorem traceVal2_allModeMatrixProd {d : ℕ} {K : Type*} [CommRing K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (A : CubicTensor 2 d K) :
    traceVal2 (A.allModeMatrixProd Q) = traceVal2 A := by
  simp only [traceVal2_def, allModeMatrixProd_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ jdx : Fin 2 → Fin d,
      ∑ p : Fin d, A jdx * ∏ k : Fin 2, Q ((![p, p] : Fin 2 → Fin d) k) (jdx k) =
        A jdx * kron (jdx 0) (jdx 1) := by
    intro jdx
    have hprod : ∀ p : Fin d,
        A jdx * ∏ k : Fin 2, Q ((![p, p] : Fin 2 → Fin d) k) (jdx k) =
          A jdx * (Q p (jdx 0) * Q p (jdx 1)) := by
      intro p; simp [Fin.prod_univ_two]
    simp_rw [hprod, ← Finset.mul_sum, sum_transpose_mul_of_eq_one hQ (jdx 0) (jdx 1)]
  simp_rw [hinner, sum_fin2_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [vec2_zero, vec2_one]
  have hk : ∑ j : Fin d, A ![i, j] * kron i j = ∑ j : Fin d, A ![i, j] * kron j i :=
    Finset.sum_congr rfl fun j _ ↦ by rw [kron_comm i j]
  rw [hk]
  exact sum_mul_kron i (fun j ↦ A ![i, j])

/-- Orthogonal equivariance of `tracePart2` under `Q * Qᵀ = 1`. -/
theorem tracePart2_allModeMatrixProd {d : ℕ} {K : Type*} [Field K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (A : CubicTensor 2 d K) :
    (A.allModeMatrixProd Q).tracePart2 = (A.tracePart2).allModeMatrixProd Q := by
  funext idx
  rw [tracePart2_apply, traceVal2_allModeMatrixProd hQ, allModeMatrixProd_apply, sum_fin2_eq]
  have hterm : ∀ i j : Fin d,
      tracePart2 A ![i, j] * ∏ k : Fin 2, Q (idx k) ((![i, j] : Fin 2 → Fin d) k) =
        kron i j * (((d : K)⁻¹ * traceVal2 A) * (Q (idx 0) i * Q (idx 1) j)) := by
    intro i j
    rw [tracePart2_apply, vec2_zero, vec2_one, Fin.prod_univ_two, vec2_zero, vec2_one]
    by_cases hij : i = j <;> simp [kron, hij]
  simp_rw [hterm]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ ↦ (sum_kron_mul i _).symm)
  simp_rw [← Finset.mul_sum, sum_mul_transpose_of_eq_one hQ (idx 0) (idx 1)]
  by_cases h01 : idx 0 = idx 1 <;> simp [kron, h01]

/-- Orthogonal equivariance of `tracelessPart2` under `Q * Qᵀ = 1`. -/
theorem tracelessPart2_allModeMatrixProd {d : ℕ} {K : Type*} [Field K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (A : CubicTensor 2 d K) :
    (A.allModeMatrixProd Q).tracelessPart2 = (A.tracelessPart2).allModeMatrixProd Q := by
  rw [tracelessPart2_def, tracelessPart2_def, sub_allModeMatrixProd,
    tracePart2_allModeMatrixProd hQ]

end Rank2

/-! ### Section 4: Rank-3 irreducible trace decomposition -/

section Rank3

/-- Vector trace `i ↦ ∑ p, A ![p, p, i]` of a rank-3 cubic tensor. -/
def traceVec3 {d : ℕ} {R : Type*} [AddCommMonoid R] (A : CubicTensor 3 d R) (i : Fin d) : R :=
  ∑ p : Fin d, A ![p, p, i]

/-- Definitional unfolding of `CubicTensor.traceVec3`. -/
theorem traceVec3_def {d : ℕ} {R : Type*} [AddCommMonoid R] (A : CubicTensor 3 d R) :
    traceVec3 A = fun i ↦ ∑ p : Fin d, A ![p, p, i] := rfl

/-- Entry formula for `CubicTensor.traceVec3`. -/
@[simp, grind =] theorem traceVec3_apply {d : ℕ} {R : Type*} [AddCommMonoid R]
    (A : CubicTensor 3 d R) (i : Fin d) :
    traceVec3 A i = ∑ p : Fin d, A ![p, p, i] := rfl

/-- Symmetrized trace component of a rank-3 cubic tensor. -/
def tracePart3 {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 3 d K) : CubicTensor 3 d K :=
  fun idx ↦ ((d + 2 : ℕ) : K)⁻¹ *
    (traceVec3 A (idx 0) * (if idx 1 = idx 2 then 1 else 0) +
     traceVec3 A (idx 1) * (if idx 0 = idx 2 then 1 else 0) +
     traceVec3 A (idx 2) * (if idx 0 = idx 1 then 1 else 0))

/-- Definitional unfolding of `CubicTensor.tracePart3`. -/
theorem tracePart3_def {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 3 d K) :
    tracePart3 A = fun idx ↦ ((d + 2 : ℕ) : K)⁻¹ *
      (traceVec3 A (idx 0) * (if idx 1 = idx 2 then 1 else 0) +
       traceVec3 A (idx 1) * (if idx 0 = idx 2 then 1 else 0) +
       traceVec3 A (idx 2) * (if idx 0 = idx 1 then 1 else 0)) := rfl

/-- Entry formula for `CubicTensor.tracePart3`. -/
@[simp, grind =] theorem tracePart3_apply {d : ℕ} {K : Type*} [Field K]
    (A : CubicTensor 3 d K) (idx : Fin 3 → Fin d) :
    tracePart3 A idx = ((d + 2 : ℕ) : K)⁻¹ *
      (traceVec3 A (idx 0) * (if idx 1 = idx 2 then 1 else 0) +
       traceVec3 A (idx 1) * (if idx 0 = idx 2 then 1 else 0) +
       traceVec3 A (idx 2) * (if idx 0 = idx 1 then 1 else 0)) := rfl

/-- Traceless component `A - tracePart3 A` of a rank-3 cubic tensor. -/
def tracelessPart3 {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 3 d K) : CubicTensor 3 d K :=
  A - tracePart3 A

/-- Definitional unfolding of `CubicTensor.tracelessPart3`. -/
theorem tracelessPart3_def {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 3 d K) :
    tracelessPart3 A = A - tracePart3 A := rfl

/-- Entry formula for `CubicTensor.tracelessPart3`. -/
@[simp, grind =] theorem tracelessPart3_apply {d : ℕ} {K : Type*} [Field K]
    (A : CubicTensor 3 d K) (idx : Fin 3 → Fin d) :
    tracelessPart3 A idx = A idx - tracePart3 A idx := rfl

/-- Exact additive decomposition `A = tracelessPart3 A + tracePart3 A`. -/
theorem decomp3_eq {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 3 d K) :
    A = tracelessPart3 A + tracePart3 A := (sub_add_cancel A (tracePart3 A)).symm

/-- `tracePart3 A` is always symmetric. -/
theorem isSymmetric_tracePart3 {d : ℕ} {K : Type*} [Field K] (A : CubicTensor 3 d K) :
    (tracePart3 A).IsSymmetric := by
  intro π idx
  simp only [tracePart3_apply, Function.comp_apply, kron_eq_ite]
  congr 1
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  generalize ha0 : π 0 = a0, ha1 : π 1 = a1, ha2 : π 2 = a2 at h01 h02 h12 ⊢
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h01 h02 h12 ⊢
     try (exact absurd rfl h01)
     try (exact absurd rfl h02)
     try (exact absurd rfl h12))
  all_goals
    try rw [kron_comm (R := K) (idx 1) (idx 0)]
    try rw [kron_comm (R := K) (idx 2) (idx 0)]
    try rw [kron_comm (R := K) (idx 2) (idx 1)]
    ring

/-- If `A` is symmetric, then `tracelessPart3 A` is symmetric. -/
theorem IsSymmetric.tracelessPart3 {d : ℕ} {K : Type*} [Field K]
    {A : CubicTensor 3 d K} (hA : A.IsSymmetric) : (tracelessPart3 A).IsSymmetric :=
  isSymmetric_sub hA (isSymmetric_tracePart3 A)

private lemma sum_tracePart3_zero_one {d : ℕ} {K : Type*} [Field K]
    (hd2 : ((d + 2 : ℕ) : K) ≠ 0) (A : CubicTensor 3 d K) (i : Fin d) :
    ∑ p : Fin d, tracePart3 A ![p, p, i] = traceVec3 A i := by
  have hterm : ∀ p : Fin d,
      tracePart3 A ![p, p, i] =
        ((d + 2 : ℕ) : K)⁻¹ * (traceVec3 A p * kron p i + traceVec3 A p * kron p i +
          traceVec3 A i) := by
    intro p
    rw [tracePart3_apply, vec3_zero, vec3_one, vec3_two, kron_eq_ite]
    simp only [↓reduceIte, mul_one]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, sum_mul_kron i (traceVec3 A),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcomb : traceVec3 A i + traceVec3 A i + (d : K) * traceVec3 A i =
      ((d + 2 : ℕ) : K) * traceVec3 A i := by push_cast; ring
  rw [hcomb, ← mul_assoc, inv_mul_cancel₀ hd2, one_mul]

/-- If `A` is symmetric and `((d + 2 : ℕ) : K) ≠ 0`, then `tracelessPart3 A` is completely
traceless. -/
theorem IsSymmetric.isTraceless_tracelessPart3 {d : ℕ} {K : Type*} [Field K]
    (hd2 : ((d + 2 : ℕ) : K) ≠ 0) {A : CubicTensor 3 d K} (hA : A.IsSymmetric) :
    (CubicTensor.tracelessPart3 A).IsTraceless := by
  rw [(hA.tracelessPart3).isTraceless_iff_contract_zero_one (by decide : 2 ≤ 3)]
  intro idx
  have hupd : ∀ p : Fin d,
      Function.update (Function.update idx ⟨0, by decide⟩ p) ⟨1, by decide⟩ p =
        ![p, p, idx 2] := by
    intro p; funext k; fin_cases k <;> rfl
  simp_rw [hupd, tracelessPart3_apply]
  rw [Finset.sum_sub_distrib, sum_tracePart3_zero_one hd2 A (idx 2), traceVec3_apply, sub_self]

/-- Mutual Frobenius orthogonality of `tracelessPart3 A` and `tracePart3 A` for symmetric `A`. -/
theorem IsSymmetric.frobInner_tracelessPart3_tracePart3 {d : ℕ} {K : Type*} [Field K]
    (hd2 : ((d + 2 : ℕ) : K) ≠ 0) {A : CubicTensor 3 d K} (hA : A.IsSymmetric) :
    frobInner (CubicTensor.tracelessPart3 A) (tracePart3 A) = 0 := by
  have htr : (CubicTensor.tracelessPart3 A).IsTraceless := hA.isTraceless_tracelessPart3 hd2
  have hc01 : ∀ i : Fin d, ∑ p : Fin d, CubicTensor.tracelessPart3 A ![p, p, i] = 0 := by
    intro i
    have h := htr 0 1 (by decide) ![i, i, i]
    have hupd : ∀ p : Fin d,
        Function.update (Function.update (![i, i, i] : Fin 3 → Fin d) 0 p) 1 p = ![p, p, i] := by
      intro p; funext k; fin_cases k <;> rfl
    simp_rw [hupd] at h; exact h
  have hc02 : ∀ i : Fin d, ∑ p : Fin d, CubicTensor.tracelessPart3 A ![p, i, p] = 0 := by
    intro i
    have h := htr 0 2 (by decide) ![i, i, i]
    have hupd : ∀ p : Fin d,
        Function.update (Function.update (![i, i, i] : Fin 3 → Fin d) 0 p) 2 p = ![p, i, p] := by
      intro p; funext k; fin_cases k <;> rfl
    simp_rw [hupd] at h; exact h
  have hc12 : ∀ i : Fin d, ∑ p : Fin d, CubicTensor.tracelessPart3 A ![i, p, p] = 0 := by
    intro i
    have h := htr 1 2 (by decide) ![i, i, i]
    have hupd : ∀ p : Fin d,
        Function.update (Function.update (![i, i, i] : Fin 3 → Fin d) 1 p) 2 p = ![i, p, p] := by
      intro p; funext k; fin_cases k <;> rfl
    simp_rw [hupd] at h; exact h
  rw [frobInner_def, sum_fin3_eq]
  have hsplit : ∀ i j k : Fin d,
      CubicTensor.tracelessPart3 A ![i, j, k] * tracePart3 A ![i, j, k] =
        ((d + 2 : ℕ) : K)⁻¹ *
          ((CubicTensor.tracelessPart3 A ![i, j, k] * traceVec3 A i) * kron j k +
           (CubicTensor.tracelessPart3 A ![i, j, k] * traceVec3 A j) * kron i k +
           (CubicTensor.tracelessPart3 A ![i, j, k] * traceVec3 A k) * kron i j) := by
    intro i j k
    rw [tracePart3_apply, vec3_zero, vec3_one, vec3_two, kron_eq_ite, kron_eq_ite, kron_eq_ite]
    ring
  simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hs1 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      (CubicTensor.tracelessPart3 A ![i, j, k] * traceVec3 A i) * kron j k = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hj : ∀ j : Fin d, ∑ k : Fin d,
        (CubicTensor.tracelessPart3 A ![i, j, k] * traceVec3 A i) * kron j k =
          CubicTensor.tracelessPart3 A ![i, j, j] * traceVec3 A i := fun j ↦ by
      simp_rw [kron_comm j]
      exact sum_mul_kron j (fun k ↦ CubicTensor.tracelessPart3 A ![i, j, k] * traceVec3 A i)
    simp_rw [hj, ← Finset.sum_mul, hc12 i, zero_mul]
  have hs2 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      (CubicTensor.tracelessPart3 A ![i, j, k] * traceVec3 A j) * kron i k = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hi : ∀ i : Fin d, ∑ k : Fin d,
        (CubicTensor.tracelessPart3 A ![i, j, k] * traceVec3 A j) * kron i k =
          CubicTensor.tracelessPart3 A ![i, j, i] * traceVec3 A j := fun i ↦ by
      simp_rw [kron_comm i]
      exact sum_mul_kron i (fun k ↦ CubicTensor.tracelessPart3 A ![i, j, k] * traceVec3 A j)
    simp_rw [hi, ← Finset.sum_mul, hc02 j, zero_mul]
  have hs3 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      (CubicTensor.tracelessPart3 A ![i, j, k] * traceVec3 A k) * kron i j = 0 := by
    have hi : ∀ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        (CubicTensor.tracelessPart3 A ![i, j, k] * traceVec3 A k) * kron i j =
        ∑ k : Fin d, CubicTensor.tracelessPart3 A ![i, i, k] * traceVec3 A k := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hj : ∑ j : Fin d,
          (CubicTensor.tracelessPart3 A ![i, j, k] * traceVec3 A k) * kron i j =
          ∑ j : Fin d,
            kron i j * (CubicTensor.tracelessPart3 A ![i, j, k] * traceVec3 A k) :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hj, sum_kron_mul i (fun j ↦ CubicTensor.tracelessPart3 A ![i, j, k] * traceVec3 A k)]
    simp_rw [hi]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.sum_mul, hc01 k, zero_mul]
  rw [hs1, hs2, hs3, add_zero, add_zero, mul_zero]

/-- Orthogonal equivariance of `traceVec3` under `Q * Qᵀ = 1`. -/
theorem traceVec3_allModeMatrixProd {d : ℕ} {K : Type*} [CommRing K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (A : CubicTensor 3 d K) (i : Fin d) :
    traceVec3 (A.allModeMatrixProd Q) i = ∑ r : Fin d, traceVec3 A r * Q i r := by
  simp only [traceVec3_apply, allModeMatrixProd_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ jdx : Fin 3 → Fin d,
      ∑ p : Fin d, A jdx * ∏ k : Fin 3, Q ((![p, p, i] : Fin 3 → Fin d) k) (jdx k) =
        kron (jdx 0) (jdx 1) * (A jdx * Q i (jdx 2)) := by
    intro jdx
    have hprod : ∀ p : Fin d,
        A jdx * ∏ k : Fin 3, Q ((![p, p, i] : Fin 3 → Fin d) k) (jdx k) =
          (A jdx * Q i (jdx 2)) * (Q p (jdx 0) * Q p (jdx 1)) := by
      intro p
      simp only [Fin.prod_univ_three, vec3_zero, vec3_one, vec3_two]
      ring
    simp_rw [hprod, ← Finset.mul_sum, sum_transpose_mul_of_eq_one hQ (jdx 0) (jdx 1)]
    ring
  simp_rw [hinner, sum_fin3_eq, vec3_zero, vec3_one, vec3_two]
  have ha : ∀ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, kron a b * (A ![a, b, c] * Q i c) =
      ∑ c : Fin d, A ![a, a, c] * Q i c := by
    intro a
    have hrew : ∀ b : Fin d,
        (∑ c : Fin d, kron a b * (A ![a, b, c] * Q i c)) =
          kron a b * ∑ c : Fin d, A ![a, b, c] * Q i c := fun b ↦
      (Finset.mul_sum _ _ _).symm
    simp_rw [hrew]
    exact sum_kron_mul a (fun b ↦ ∑ c : Fin d, A ![a, b, c] * Q i c)
  simp_rw [ha]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_mul]

private lemma sum_vec_kron_triple {d : ℕ} {K : Type*} [CommRing K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (v : Fin d → K)
    (u₀ u₁ u₂ : Fin d) :
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      (v a * kron b c) * (Q u₀ a * Q u₁ b * Q u₂ c) =
    (∑ a : Fin d, v a * Q u₀ a) * kron u₁ u₂ := by
  have hb : ∀ a b : Fin d, ∑ c : Fin d,
      (v a * kron b c) * (Q u₀ a * Q u₁ b * Q u₂ c) =
      (v a * Q u₀ a) * (Q u₁ b * Q u₂ b) := by
    intro a b
    have hc : ∀ c : Fin d,
        (v a * kron b c) * (Q u₀ a * Q u₁ b * Q u₂ c) =
          kron b c * ((v a * Q u₀ a) * (Q u₁ b * Q u₂ c)) := fun _ ↦ by ring
    simp_rw [hc, sum_kron_mul]
  simp_rw [hb, ← Finset.mul_sum, sum_mul_transpose_of_eq_one hQ u₁ u₂, ← Finset.sum_mul]

/-- Orthogonal equivariance of `tracePart3` under `Q * Qᵀ = 1`. -/
theorem tracePart3_allModeMatrixProd {d : ℕ} {K : Type*} [Field K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (A : CubicTensor 3 d K) :
    (A.allModeMatrixProd Q).tracePart3 = (A.tracePart3).allModeMatrixProd Q := by
  funext idx
  rw [tracePart3_apply, traceVec3_allModeMatrixProd hQ, traceVec3_allModeMatrixProd hQ,
    traceVec3_allModeMatrixProd hQ, allModeMatrixProd_apply, sum_fin3_eq]
  have hterm : ∀ a b c : Fin d,
      tracePart3 A ![a, b, c] * ∏ k : Fin 3, Q (idx k) ((![a, b, c] : Fin 3 → Fin d) k) =
        ((d + 2 : ℕ) : K)⁻¹ *
          ((traceVec3 A a * kron b c) * (Q (idx 0) a * Q (idx 1) b * Q (idx 2) c) +
           (traceVec3 A b * kron a c) * (Q (idx 1) b * Q (idx 0) a * Q (idx 2) c) +
           (traceVec3 A c * kron a b) * (Q (idx 2) c * Q (idx 0) a * Q (idx 1) b)) := by
    intro a b c
    rw [tracePart3_apply, vec3_zero, vec3_one, vec3_two, Fin.prod_univ_three,
      vec3_zero, vec3_one, vec3_two, kron_eq_ite, kron_eq_ite, kron_eq_ite]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [sum_vec_kron_triple hQ (traceVec3 A) (idx 0) (idx 1) (idx 2)]
  have h2 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      (traceVec3 A b * kron a c) * (Q (idx 1) b * Q (idx 0) a * Q (idx 2) c) =
      (∑ b : Fin d, traceVec3 A b * Q (idx 1) b) * kron (idx 0) (idx 2) := by
    rw [Finset.sum_comm]
    exact sum_vec_kron_triple hQ (traceVec3 A) (idx 1) (idx 0) (idx 2)
  have h3 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      (traceVec3 A c * kron a b) * (Q (idx 2) c * Q (idx 0) a * Q (idx 1) b) =
      (∑ c : Fin d, traceVec3 A c * Q (idx 2) c) * kron (idx 0) (idx 1) := by
    have hswap : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (traceVec3 A c * kron a b) * (Q (idx 2) c * Q (idx 0) a * Q (idx 1) b) =
        ∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d,
          (traceVec3 A c * kron a b) * (Q (idx 2) c * Q (idx 0) a * Q (idx 1) b) := by
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun b c : Fin d ↦
          (traceVec3 A c * kron _ b) * (Q (idx 2) c * Q (idx 0) _ * Q (idx 1) b))]
      exact Finset.sum_comm
    rw [hswap]
    exact sum_vec_kron_triple hQ (traceVec3 A) (idx 2) (idx 0) (idx 1)
  rw [h2, h3, kron_eq_ite, kron_eq_ite, kron_eq_ite]

/-- Orthogonal equivariance of `tracelessPart3` under `Q * Qᵀ = 1`. -/
theorem tracelessPart3_allModeMatrixProd {d : ℕ} {K : Type*} [Field K]
    {Q : Matrix (Fin d) (Fin d) K} (hQ : Q * Qᵀ = 1) (A : CubicTensor 3 d K) :
    (A.allModeMatrixProd Q).tracelessPart3 = (A.tracelessPart3).allModeMatrixProd Q := by
  rw [tracelessPart3_def, tracelessPart3_def, sub_allModeMatrixProd,
    tracePart3_allModeMatrixProd hQ]

end Rank3


/-! ### Section 5: Dimension-2 non-degenerate symmetric trace decomposition witnesses -/

section Witnesses

private lemma isSymmetric_single_val {m d : ℕ} {R : Type*} [Zero R] (z : Fin d) (c : R) :
    IsSymmetric (fun idx : Fin m → Fin d ↦ if ∀ k : Fin m, idx k = z then c else 0) := by
  intro π idx
  have hall : (∀ k : Fin m, idx (π k) = z) ↔ (∀ k : Fin m, idx k = z) :=
    ⟨fun h k ↦ by simpa using h (π.symm k), fun h k ↦ h (π k)⟩
  by_cases h : ∀ k : Fin m, idx k = z
  · simp [Function.comp_apply, h]
  · have h' : ¬ ∀ k : Fin m, idx (π k) = z := fun x ↦ h (hall.mp x)
    simp [Function.comp_apply, h, h']

/-- Dimension-2, order-2 real symmetric tensor `[[3, 1], [1, 1]]` with nonzero traceless and
scalar trace components. -/
def symmTraceWitness2 : CubicTensor 2 2 ℝ := ofMatrix (Matrix.of ![![3, 1], ![1, 1]])

/-- Definitional unfolding of `CubicTensor.symmTraceWitness2`. -/
theorem symmTraceWitness2_def :
    symmTraceWitness2 = ofMatrix (Matrix.of ![![3, 1], ![1, 1]]) := rfl

/-- Entry formula for `CubicTensor.symmTraceWitness2`. -/
@[simp, grind =] theorem symmTraceWitness2_apply (idx : Fin 2 → Fin 2) :
    symmTraceWitness2 idx = (![![(3 : ℝ), 1], ![1, 1]]) (idx 0) (idx 1) := rfl

/-- Non-degenerate rank-2 decomposition witness on `symmTraceWitness2`. -/
theorem symmTraceWitness2_decomp :
    symmTraceWitness2.IsSymmetric ∧
      tracelessPart2 symmTraceWitness2 ≠ 0 ∧
      tracePart2 symmTraceWitness2 ≠ 0 ∧
      (tracelessPart2 symmTraceWitness2).IsTraceless ∧
      symmTraceWitness2 = tracelessPart2 symmTraceWitness2 + tracePart2 symmTraceWitness2 ∧
      frobInner (tracelessPart2 symmTraceWitness2) (tracePart2 symmTraceWitness2) = 0 := by
  have hd : ((2 : ℕ) : ℝ) ≠ 0 := by norm_num
  have hsym : symmTraceWitness2.IsSymmetric := by
    rw [symmTraceWitness2_def, isSymmetric_ofMatrix_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have htr : tracePart2 symmTraceWitness2 ≠ 0 := by
    intro h
    have h00 := congrFun h ![0, 0]
    norm_num [tracePart2_apply, traceVal2_def, Fin.sum_univ_two] at h00
  have htl : tracelessPart2 symmTraceWitness2 ≠ 0 := by
    intro h
    have h00 := congrFun h ![0, 0]
    norm_num [tracelessPart2_apply, tracePart2_apply, traceVal2_def, Fin.sum_univ_two] at h00
  exact ⟨hsym, htl, htr, isTraceless_tracelessPart2 hd _, decomp2_eq _,
    frobInner_tracelessPart2_tracePart2 hd _⟩

/-- Dimension-2, order-3 real symmetric tensor supported on `(0, 0, 0)` with entry `4`. -/
def symmTraceWitness3 : CubicTensor 3 2 ℝ :=
  fun idx ↦ if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 then 4 else 0

/-- Definitional unfolding of `CubicTensor.symmTraceWitness3`. -/
theorem symmTraceWitness3_def :
    symmTraceWitness3 = fun idx ↦ if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 then 4 else 0 := rfl

/-- Entry formula for `CubicTensor.symmTraceWitness3`. -/
@[simp, grind =] theorem symmTraceWitness3_apply (idx : Fin 3 → Fin 2) :
    symmTraceWitness3 idx = if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 then 4 else 0 := rfl

/-- Non-degenerate rank-3 decomposition witness on `symmTraceWitness3`. -/
theorem symmTraceWitness3_decomp :
    symmTraceWitness3.IsSymmetric ∧
      CubicTensor.tracelessPart3 symmTraceWitness3 ≠ 0 ∧
      tracePart3 symmTraceWitness3 ≠ 0 ∧
      (CubicTensor.tracelessPart3 symmTraceWitness3).IsTraceless ∧
      symmTraceWitness3 =
        CubicTensor.tracelessPart3 symmTraceWitness3 + tracePart3 symmTraceWitness3 ∧
      frobInner (CubicTensor.tracelessPart3 symmTraceWitness3)
        (tracePart3 symmTraceWitness3) = 0 := by
  have hd2 : (((2 + 2 : ℕ) : ℝ)) ≠ 0 := by norm_num
  have heq : symmTraceWitness3 =
      fun idx : Fin 3 → Fin 2 ↦ if ∀ k : Fin 3, idx k = 0 then (4 : ℝ) else 0 := by
    funext idx
    have h3 : (idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0) ↔ ∀ k : Fin 3, idx k = 0 :=
      ⟨fun ⟨h0, h1, h2⟩ k ↦ by fin_cases k <;> assumption,
       fun h ↦ ⟨h 0, h 1, h 2⟩⟩
    simp only [symmTraceWitness3_apply, h3]
  have hsym : symmTraceWitness3.IsSymmetric := heq ▸ isSymmetric_single_val (0 : Fin 2) (4 : ℝ)
  have htr : tracePart3 symmTraceWitness3 ≠ 0 := by
    intro h
    have h000 := congrFun h ![0, 0, 0]
    norm_num [tracePart3_apply, traceVec3_apply, Fin.sum_univ_two] at h000
  have htl : CubicTensor.tracelessPart3 symmTraceWitness3 ≠ 0 := by
    intro h
    have h000 := congrFun h ![0, 0, 0]
    norm_num [tracelessPart3_apply, tracePart3_apply, traceVec3_apply, Fin.sum_univ_two] at h000
  exact ⟨hsym, htl, htr, hsym.isTraceless_tracelessPart3 hd2, decomp3_eq _,
    hsym.frobInner_tracelessPart3_tracePart3 hd2⟩


end Witnesses

end CubicTensor
