module

public import PaperLib.Algebra.Bialgebra.Infinitesimal
public import PaperLib.RingTheory.Derivation.HigherDerivation
public import Mathlib.Combinatorics.Enumerative.Composition
public import TauCeti.Algebra.Lie.UniversalEnveloping.Bialgebra

import Mathlib.Algebra.Module.LinearMap.End

/-!
# Mirzavaziri's Characterization of Higher Derivations and Universal Enveloping Algebra Lifts

Mirzavaziri's characterization of normalized Hasse–Schmidt higher derivations over commutative
`ℚ`-algebras, its closed ordered-composition expansion, and the canonical lift to
`UniversalEnvelopingAlgebra R (Derivation R A A)` with binary and iterated Hopf coproduct formulas:

- **Mirzavaziri's bijection**: every normalized `D : HigherDerivation R A` determines a sequence
  `mirzavaziriDeriv D hD : ℕ → Derivation R A A` (index `m` corresponds to $d_{m+1}$) with
  `((m + 1 : ℕ) : R) • D (m + 1) = ∑ r ∈ Finset.range (m + 1), (d r).toLinearMap ∘ₗ D (m - r)`,
  and conversely `ofDerivSeq d` yields `mirzavaziriEquiv`.
- **Ordered-composition expansion**: `mirzavaziriCompositionSum` expands `D k` over
  `Composition k` with suffix-sum reciprocal weights `mirzavaziriWeight`.
- **UEA lift & Hopf coproducts**: `ueaLift D hD` lifts `D` into
  `UniversalEnvelopingAlgebra R (Derivation R A A)` via `Derivation.toEndLieHom`, satisfies the same
  ordered-composition expansion (`ueaMirzavaziriCompositionSum_eq_ueaLift`), and obeys the binary
  (`comul_ueaLift`) and iterated (`iteratedComul_ueaLift`) Hopf coproduct formulas
  under `TauCeti.UniversalEnvelopingAlgebra.instBialgebra`.
- **Worked examples**: explicit evaluation on `exp Polynomial.derivative'` over `R[X]`.

## Main declarations

- `Algebra.HigherDerivation.mirzavaziriLinearMap`, `Algebra.HigherDerivation.mirzavaziriDeriv`
- `Algebra.HigherDerivation.nsmul_apply_succ_eq_sum_mirzavaziriDeriv`,
  `Algebra.HigherDerivation.apply_succ_eq_inv_smul_sum_mirzavaziriDeriv`
- `Algebra.HigherDerivation.ofDerivSeq`, `Algebra.HigherDerivation.isNormalized_ofDerivSeq`,
  `Algebra.HigherDerivation.mirzavaziriEquiv`
- `Algebra.HigherDerivation.mirzavaziriWeight`,
  `Algebra.HigherDerivation.mirzavaziriCompositionSum`,
  `Algebra.HigherDerivation.mirzavaziriCompositionSum_eq`
- `Algebra.HigherDerivation.ueaLift`, `Algebra.HigherDerivation.lift_ueaLift_eq`,
  `Algebra.HigherDerivation.ueaMirzavaziriCompositionSum`,
  `Algebra.HigherDerivation.ueaMirzavaziriCompositionSum_eq_ueaLift`
- `Algebra.HigherDerivation.comul_ueaLift`, `Algebra.HigherDerivation.iteratedTensorPure`,
  `Algebra.HigherDerivation.iteratedComul_ueaLift`
-/

public section

open scoped Polynomial TensorProduct

namespace Algebra
namespace HigherDerivation

/-! ### 1. Combinatorial double-sum and scalar helpers -/

section Helpers

private lemma inv_natCast_smul_natCast_smul {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] (n : ℕ) (x : M) :
    algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • (((n + 1 : ℕ) : R) • x) = x := by
  rw [smul_smul, ← map_natCast (algebraMap ℚ R) (n + 1), ← map_mul, Nat.cast_add, Nat.cast_one,
    inv_mul_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0), map_one, one_smul]

private lemma eq_inv_natCast_smul_iff {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] {n : ℕ} {x y : M} :
    x = algebraMap ℚ R ((n + 1 : ℚ)⁻¹) • y ↔ ((n + 1 : ℕ) : R) • x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h, inv_natCast_smul_natCast_smul]⟩
  rw [h, smul_smul, ← map_natCast (algebraMap ℚ R) (n + 1), ← map_mul, Nat.cast_add, Nat.cast_one,
    mul_inv_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0), map_one, one_smul]

private lemma sum_range_sum_range_sub_diag {M : Type*} [AddCommMonoid M]
    (m : ℕ) (F : ℕ → ℕ → ℕ → M) :
    ∑ r ∈ Finset.range m, ∑ i ∈ Finset.range (m - r), F r i (m - r - i) =
      ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range (k + 1), F r (k - r) (m - k) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun s _ ↦ ⟨s.1 + s.2, s.1⟩) (fun t _ ↦ ⟨t.2, t.1 - t.2⟩)
    (fun ⟨_, _⟩ hs ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hs ⊢; omega)
    (fun ⟨_, _⟩ ht ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at ht ⊢; omega)
    (fun ⟨_, _⟩ hs ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega)))
    (fun ⟨_, _⟩ ht ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at ht
      exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl))
    (fun ⟨r, i⟩ hs ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      dsimp only; rw [show r + i - r = i by omega, show m - (r + i) = m - r - i by omega])

private lemma sum_range_sum_range_sub_swap {M : Type*} [AddCommMonoid M]
    (m : ℕ) (F : ℕ → ℕ → ℕ → M) :
    ∑ r ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m - r + 1), F r i (m - r - i) =
      ∑ i ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m - i + 1), F r i (m - i - r) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun s _ ↦ ⟨s.2, s.1⟩) (fun t _ ↦ ⟨t.2, t.1⟩)
    (fun ⟨_, _⟩ hs ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hs ⊢; omega)
    (fun ⟨_, _⟩ ht ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at ht ⊢; omega)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun ⟨_, _⟩ _ ↦ by dsimp only; rw [Nat.sub_right_comm])

private lemma sum_range_sum_range_sub_succ_swap {M : Type*} [AddCommMonoid M]
    (m : ℕ) (F : ℕ → ℕ → ℕ → M) :
    ∑ r ∈ Finset.range m, ∑ i ∈ Finset.range (m - r), F r (i + 1) (m - r - (i + 1)) =
      ∑ i ∈ Finset.range m, ∑ r ∈ Finset.range (m - i), F r (i + 1) (m - i - (r + 1)) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun s _ ↦ ⟨s.2, s.1⟩) (fun t _ ↦ ⟨t.2, t.1⟩)
    (fun ⟨_, _⟩ hs ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hs ⊢; omega)
    (fun ⟨_, _⟩ ht ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at ht ⊢; omega)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun ⟨_, _⟩ hs ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hs; dsimp only; congr 1; omega)

private lemma sum_range_sum_antidiagonal_left {M : Type*} [AddCommMonoid M]
    (m : ℕ) (F : ℕ → ℕ → ℕ → M) :
    ∑ r ∈ Finset.range (m + 1), ∑ ij ∈ Finset.antidiagonal (m - r), F r ij.1 ij.2 =
      ∑ pq ∈ Finset.antidiagonal (m + 1), ∑ r ∈ Finset.range pq.1, F r (pq.1 - 1 - r) pq.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun s _ ↦ ⟨(s.2.1 + s.1 + 1, s.2.2), s.1⟩) (fun t _ ↦ ⟨t.2, (t.1.1 - 1 - t.2, t.1.2)⟩)
    (fun ⟨_, ⟨_, _⟩⟩ hs ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs ⊢
      exact ⟨by omega, by omega⟩)
    (fun ⟨⟨_, _⟩, _⟩ ht ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at ht ⊢
      exact ⟨by omega, by omega⟩)
    (fun ⟨_, ⟨_, _⟩⟩ hs ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (by dsimp only; omega) rfl)))
    (fun ⟨⟨_, _⟩, _⟩ ht ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at ht
      exact Sigma.ext (Prod.ext (by dsimp only; omega) rfl) (heq_of_eq rfl))
    (fun ⟨_, ⟨_, _⟩⟩ _ ↦ by dsimp only; congr 1; omega)

private lemma sum_range_sum_antidiagonal_right {M : Type*} [AddCommMonoid M]
    (m : ℕ) (F : ℕ → ℕ → ℕ → M) :
    ∑ r ∈ Finset.range (m + 1), ∑ ij ∈ Finset.antidiagonal (m - r), F r ij.1 ij.2 =
      ∑ pq ∈ Finset.antidiagonal (m + 1), ∑ r ∈ Finset.range pq.2, F r pq.1 (pq.2 - 1 - r) := by
  rw [Finset.sum_congr rfl fun r _ ↦
      (Finset.Nat.sum_antidiagonal_swap (f := fun ij : ℕ × ℕ ↦ F r ij.1 ij.2)).symm]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [sum_range_sum_antidiagonal_left m (fun r j i ↦ F r i j)]
  exact Finset.Nat.sum_antidiagonal_swap
    (f := fun pq : ℕ × ℕ ↦ ∑ r ∈ Finset.range pq.2, F r pq.1 (pq.2 - 1 - r))

end Helpers

/-! ### 2. Mirzavaziri's characterization of normalized higher derivations -/

section MirzavaziriCharacterization

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Given any `f : ℕ → (A →ₗ[R] A)`, the Mirzavaziri linear endomorphism sequence
`mirzavaziriLinearMap f` (index `m` corresponds to $d_{m+1}$) is defined recursively by
`d_{m+1} = (m + 1) • f (m + 1) - ∑ r ∈ Finset.range m, d_{r+1} ∘ₗ f (m - r)`. -/
@[expose] def mirzavaziriLinearMap (f : ℕ → (A →ₗ[R] A)) : ℕ → (A →ₗ[R] A)
  | m =>
    ((m + 1 : ℕ) : R) • f (m + 1) -
      ∑ r ∈ (Finset.range m).attach, mirzavaziriLinearMap f r.1 ∘ₗ f (m - r.1)
termination_by m => m
decreasing_by exact Finset.mem_range.mp r.2

/-- Recursive equation for `mirzavaziriLinearMap` without `.attach`. -/
theorem mirzavaziriLinearMap_eq (f : ℕ → (A →ₗ[R] A)) (m : ℕ) :
    mirzavaziriLinearMap f m =
      ((m + 1 : ℕ) : R) • f (m + 1) -
        ∑ r ∈ Finset.range m, mirzavaziriLinearMap f r ∘ₗ f (m - r) := by
  rw [mirzavaziriLinearMap]; congr 1
  simpa using Finset.sum_attach (Finset.range m) (fun r ↦ mirzavaziriLinearMap f r ∘ₗ f (m - r))

@[simp, grind =] theorem mirzavaziriLinearMap_zero (f : ℕ → (A →ₗ[R] A)) :
    mirzavaziriLinearMap f 0 = f 1 := by rw [mirzavaziriLinearMap_eq]; simp

/-- Unnormalized Mirzavaziri identity for any `f` with `f 0 = LinearMap.id`. -/
theorem sum_mirzavaziriLinearMap_comp_eq {f : ℕ → (A →ₗ[R] A)} (h0 : f 0 = LinearMap.id) (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), mirzavaziriLinearMap f r ∘ₗ f (m - r) =
      ((m + 1 : ℕ) : R) • f (m + 1) := by
  rw [Finset.sum_range_succ, Nat.sub_self, h0, LinearMap.comp_id, mirzavaziriLinearMap_eq]; abel

/-- Pointwise form of `sum_mirzavaziriLinearMap_comp_eq`. -/
theorem sum_mirzavaziriLinearMap_apply_eq {f : ℕ → (A →ₗ[R] A)} (h0 : f 0 = LinearMap.id)
    (m : ℕ) (a : A) :
    ∑ r ∈ Finset.range (m + 1), mirzavaziriLinearMap f r (f (m - r) a) =
      ((m + 1 : ℕ) : R) • f (m + 1) a := by
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply] using
    LinearMap.congr_fun (sum_mirzavaziriLinearMap_comp_eq h0 m) a

/-- For a normalized higher derivation `D`, every `mirzavaziriLinearMap D m` satisfies the ordinary
Leibniz rule `d (a * b) = a * d b + b * d a`. -/
theorem mirzavaziriLinearMap_apply_mul (D : HigherDerivation R A) (hD : D.IsNormalized) :
    ∀ (m : ℕ) (a b : A),
      mirzavaziriLinearMap (fun n ↦ D n) m (a * b) =
        a * mirzavaziriLinearMap (fun n ↦ D n) m b +
          b * mirzavaziriLinearMap (fun n ↦ D n) m a := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b
    have h0 : (fun n ↦ D n) 0 = LinearMap.id := hD
    let d := mirzavaziriLinearMap (fun n ↦ D n)
    have hrec : ∀ x : A, d m x =
        ((m + 1 : ℕ) : R) • D (m + 1) x - ∑ r ∈ Finset.range m, d r (D (m - r) x) := fun x ↦ by
      simpa only [d, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        LinearMap.comp_apply] using LinearMap.congr_fun (mirzavaziriLinearMap_eq (fun n ↦ D n) m) x
    have hDab : D (m + 1) (a * b) =
        a * D (m + 1) b + b * D (m + 1) a + ∑ i ∈ Finset.range m, D (i + 1) a * D (m - i) b := by
      rw [D.apply_mul_eq_sum_range (m + 1) a b, Finset.sum_range_succ', Finset.sum_range_succ,
        Nat.sub_zero, Nat.sub_self, hD.apply_zero, hD.apply_zero, mul_comm (D (m + 1) a) b,
        Finset.sum_congr rfl fun i _ ↦ by rw [Nat.succ_sub_succ]]
      abel
    have hleft :
        ∑ r ∈ Finset.range m, ∑ i ∈ Finset.range (m - r + 1), d r (D i a) * D (m - r - i) b =
        b * ∑ r ∈ Finset.range m, d r (D (m - r) a) +
          ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : R) • (D (i + 1) a * D (m - i) b) := by
      rw [Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.sum_range_succ, Nat.sub_self, hD.apply_zero,
          mul_comm (d r (D (m - r) a)) b, add_comm], Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [sum_range_sum_range_sub_diag m (fun r i j ↦ d r (D i a) * D j b)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← Finset.sum_mul, sum_mirzavaziriLinearMap_apply_eq h0 k a, smul_mul_assoc]
    have hright :
        ∑ r ∈ Finset.range m, ∑ i ∈ Finset.range (m - r + 1), D i a * d r (D (m - r - i) b) =
        a * ∑ r ∈ Finset.range m, d r (D (m - r) b) +
          ∑ i ∈ Finset.range m, ((m - i : ℕ) : R) • (D (i + 1) a * D (m - i) b) := by
      rw [Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.sum_range_succ', Nat.sub_zero, hD.apply_zero, add_comm],
        Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [sum_range_sum_range_sub_succ_swap m (fun r x y ↦ D x a * d r (D y b))]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; rw [← Finset.mul_sum]
      obtain ⟨k, hk⟩ : ∃ k, m - i = k + 1 := ⟨m - i - 1, by omega⟩
      rw [hk, Finset.sum_congr rfl fun r _ ↦ by rw [Nat.succ_sub_succ],
        sum_mirzavaziriLinearMap_apply_eq h0 k b, mul_smul_comm]
    have hsum_dr : ∑ r ∈ Finset.range m, d r (D (m - r) (a * b)) =
        a * ∑ r ∈ Finset.range m, d r (D (m - r) b) + b * ∑ r ∈ Finset.range m, d r (D (m - r) a) +
        ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : R) • (D (i + 1) a * D (m - i) b) +
        ∑ i ∈ Finset.range m, ((m - i : ℕ) : R) • (D (i + 1) a * D (m - i) b) := by
      have hterm : ∑ r ∈ Finset.range m, d r (D (m - r) (a * b)) =
          (∑ r ∈ Finset.range m, ∑ i ∈ Finset.range (m - r + 1), d r (D i a) * D (m - r - i) b) +
          (∑ r ∈ Finset.range m,
            ∑ i ∈ Finset.range (m - r + 1), D i a * d r (D (m - r - i) b)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [D.apply_mul_eq_sum_range (m - r) a b, map_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [ih r (Finset.mem_range.mp hr) (D i a) (D (m - r - i) b),
            mul_comm (D (m - r - i) b), add_comm]
      rw [hterm, hleft, hright]; abel
    have hmid :
        ((m + 1 : ℕ) : R) • ∑ i ∈ Finset.range m, D (i + 1) a * D (m - i) b =
          (∑ i ∈ Finset.range m, ((i + 1 : ℕ) : R) • (D (i + 1) a * D (m - i) b)) +
          (∑ i ∈ Finset.range m, ((m - i : ℕ) : R) • (D (i + 1) a * D (m - i) b)) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; rw [← add_smul, ← Nat.cast_add]; congr 2; omega
    rw [hrec (a * b), hrec a, hrec b, hDab, smul_add, smul_add, hmid, hsum_dr,
      mul_sub, mul_sub, mul_smul_comm, mul_smul_comm]
    abel

/-- For any normalized higher derivation `D : HigherDerivation R A` (`hD : D.IsNormalized`),
`mirzavaziriDeriv D hD m` is the `(m + 1)`-st Mirzavaziri ordinary `R`-derivation $d_{m+1}$. -/
@[expose] def mirzavaziriDeriv (D : HigherDerivation R A) (hD : D.IsNormalized) (m : ℕ) :
    Derivation R A A where
  toLinearMap := mirzavaziriLinearMap (fun n ↦ D n) m
  map_one_eq_zero' := by
    have h := mirzavaziriLinearMap_apply_mul D hD m 1 1
    simp only [mul_one, one_mul] at h; exact add_eq_left.mp h.symm
  leibniz' a b := by simpa only [smul_eq_mul] using mirzavaziriLinearMap_apply_mul D hD m a b

/-- Underlying linear map of `mirzavaziriDeriv D hD m`. -/
theorem mirzavaziriDeriv_toLinearMap (D : HigherDerivation R A) (hD : D.IsNormalized) (m : ℕ) :
    (mirzavaziriDeriv D hD m : A →ₗ[R] A) = mirzavaziriLinearMap (fun n ↦ D n) m := rfl

@[simp, grind =] theorem mirzavaziriDeriv_apply (D : HigherDerivation R A) (hD : D.IsNormalized)
    (m : ℕ) (a : A) :
    mirzavaziriDeriv D hD m a = mirzavaziriLinearMap (fun n ↦ D n) m a := rfl

@[simp] theorem mirzavaziriDeriv_zero (D : HigherDerivation R A) (hD : D.IsNormalized) :
    mirzavaziriDeriv D hD 0 = hD.toDerivation := by
  ext a; simp [mirzavaziriLinearMap_zero]

/-- Recursive formula for `(mirzavaziriDeriv D hD m).toLinearMap`. -/
theorem mirzavaziriDeriv_toLinearMap_eq (D : HigherDerivation R A) (hD : D.IsNormalized) (m : ℕ) :
    (mirzavaziriDeriv D hD m).toLinearMap =
      ((m + 1 : ℕ) : R) • D (m + 1) -
        ∑ r ∈ Finset.range m, (mirzavaziriDeriv D hD r).toLinearMap ∘ₗ D (m - r) :=
  mirzavaziriLinearMap_eq (fun n ↦ D n) m

/-- Integer-cleared Mirzavaziri recurrence for a normalized higher derivation `D`. -/
theorem nsmul_apply_succ_eq_sum_mirzavaziriDeriv (D : HigherDerivation R A) (hD : D.IsNormalized)
    (m : ℕ) :
    ((m + 1 : ℕ) : R) • D (m + 1) =
      ∑ r ∈ Finset.range (m + 1), (mirzavaziriDeriv D hD r).toLinearMap ∘ₗ D (m - r) :=
  (sum_mirzavaziriLinearMap_comp_eq hD m).symm

/-- Mirzavaziri recurrence identity over a commutative `ℚ`-algebra `R`. -/
theorem apply_succ_eq_inv_smul_sum_mirzavaziriDeriv [Algebra ℚ R]
    (D : HigherDerivation R A) (hD : D.IsNormalized) (m : ℕ) :
    D (m + 1) =
      algebraMap ℚ R ((m + 1 : ℚ)⁻¹) •
        ∑ r ∈ Finset.range (m + 1), (mirzavaziriDeriv D hD r).toLinearMap ∘ₗ D (m - r) :=
  eq_inv_natCast_smul_iff.mpr (nsmul_apply_succ_eq_sum_mirzavaziriDeriv D hD m)

/-- Uniqueness of a normalized higher derivation satisfying the Mirzavaziri recurrence over a
`ℚ`-algebra `R`. -/
theorem eq_of_mirzavaziri_recurrence [Algebra ℚ R] {D₁ D₂ : HigherDerivation R A}
    (hD₁ : D₁.IsNormalized) (hD₂ : D₂.IsNormalized) (d : ℕ → Derivation R A A)
    (h₁ : ∀ m, ((m + 1 : ℕ) : R) • D₁ (m + 1) =
      ∑ r ∈ Finset.range (m + 1), (d r).toLinearMap ∘ₗ D₁ (m - r))
    (h₂ : ∀ m, ((m + 1 : ℕ) : R) • D₂ (m + 1) =
      ∑ r ∈ Finset.range (m + 1), (d r).toLinearMap ∘ₗ D₂ (m - r)) :
    D₁ = D₂ := by
  ext n a
  suffices ∀ k, D₁ k = D₂ k by rw [this n]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact hD₁.trans hD₂.symm
    | succ m =>
      have heq : ((m + 1 : ℕ) : R) • D₁ (m + 1) = ((m + 1 : ℕ) : R) • D₂ (m + 1) := by
        rw [h₁ m, h₂ m]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [ih (m - r) (by omega)]
      simpa only [inv_natCast_smul_natCast_smul] using
        congr_arg (fun f : A →ₗ[R] A ↦ algebraMap ℚ R ((m + 1 : ℚ)⁻¹) • f) heq

end MirzavaziriCharacterization

/-! ### 3. Constructing a normalized higher derivation from a sequence of derivations -/

section OfDerivSeq

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra R A]

/-- Auxiliary linear-map recursion defining the components of `ofDerivSeq d`. -/
def ofDerivSeqLinearMap (d : ℕ → Derivation R A A) : ℕ → (A →ₗ[R] A)
  | 0 => LinearMap.id
  | m + 1 =>
    algebraMap ℚ R ((m + 1 : ℚ)⁻¹) •
      ∑ r ∈ (Finset.range (m + 1)).attach, (d r.1).toLinearMap ∘ₗ ofDerivSeqLinearMap d (m - r.1)
termination_by n => n
decreasing_by omega

/-- Base case `ofDerivSeqLinearMap d 0 = LinearMap.id`. -/
theorem ofDerivSeqLinearMap_zero (d : ℕ → Derivation R A A) :
    ofDerivSeqLinearMap d 0 = LinearMap.id := by rw [ofDerivSeqLinearMap]

/-- Recursive equation for `ofDerivSeqLinearMap d (m + 1)`. -/
theorem ofDerivSeqLinearMap_succ (d : ℕ → Derivation R A A) (m : ℕ) :
    ofDerivSeqLinearMap d (m + 1) =
      algebraMap ℚ R ((m + 1 : ℚ)⁻¹) •
        ∑ r ∈ Finset.range (m + 1), (d r).toLinearMap ∘ₗ ofDerivSeqLinearMap d (m - r) := by
  rw [ofDerivSeqLinearMap]; congr 1
  simpa using Finset.sum_attach (Finset.range (m + 1))
    (fun r ↦ (d r).toLinearMap ∘ₗ ofDerivSeqLinearMap d (m - r))

/-- Hasse–Schmidt Leibniz rule for `ofDerivSeqLinearMap d`. -/
theorem ofDerivSeqLinearMap_leibniz (d : ℕ → Derivation R A A) :
    ∀ (n : ℕ) (a b : A),
      ofDerivSeqLinearMap d n (a * b) =
        ∑ i ∈ Finset.range (n + 1),
          ofDerivSeqLinearMap d i a * ofDerivSeqLinearMap d (n - i) b := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b
    cases n with
    | zero => simp [ofDerivSeqLinearMap_zero]
    | succ m =>
      let f := ofDerivSeqLinearMap d
      have hrec : ∀ k x, ((k + 1 : ℕ) : R) • f (k + 1) x =
          ∑ r ∈ Finset.range (k + 1), d r (f (k - r) x) := fun k x ↦ by
        simpa only [f, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
          Derivation.coeFn_coe] using
          LinearMap.congr_fun (eq_inv_natCast_smul_iff.mp (ofDerivSeqLinearMap_succ d k)) x
      suffices hclear : ((m + 1 : ℕ) : R) • f (m + 1) (a * b) =
          ((m + 1 : ℕ) : R) • ∑ i ∈ Finset.range (m + 2), f i a * f (m + 1 - i) b by
        simpa only [inv_natCast_smul_natCast_smul] using
          congr_arg (fun x : A ↦ algebraMap ℚ R ((m + 1 : ℚ)⁻¹) • x) hclear
      rw [hrec m (a * b)]
      have hexp : ∑ r ∈ Finset.range (m + 1), d r (f (m - r) (a * b)) =
          (∑ r ∈ Finset.range (m + 1),
            ∑ i ∈ Finset.range (m - r + 1), d r (f i a) * f (m - r - i) b) +
          (∑ r ∈ Finset.range (m + 1),
            ∑ i ∈ Finset.range (m - r + 1), f i a * d r (f (m - r - i) b)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [ih (m - r) (by omega) a b, map_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [(d r).leibniz, smul_eq_mul, smul_eq_mul, mul_comm (f (m - r - i) b), add_comm]
      have hleft :
          ∑ r ∈ Finset.range (m + 1),
            ∑ i ∈ Finset.range (m - r + 1), d r (f i a) * f (m - r - i) b =
          ∑ i ∈ Finset.range (m + 2), ((i : ℕ) : R) • (f i a * f (m + 1 - i) b) := by
        have hL :
            ∑ r ∈ Finset.range (m + 1),
              ∑ i ∈ Finset.range (m - r + 1), d r (f i a) * f (m - r - i) b =
            ∑ r ∈ Finset.range (m + 1),
              ∑ i ∈ Finset.range (m + 1 - r), d r (f i a) * f (m + 1 - r - i - 1) b := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr; rw [show m + 1 - r = m - r + 1 by omega]
          exact Finset.sum_congr rfl fun i hi ↦ by rw [Finset.mem_range] at hi; congr 3; omega
        rw [hL, sum_range_sum_range_sub_diag (m + 1) (fun r i j ↦ d r (f i a) * f (j - 1) b)]
        symm; rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_range] at hp
        simp only [show m + 1 - p - 1 = m - p by omega, Nat.succ_sub_succ, ← Finset.sum_mul,
          ← hrec p a, smul_mul_assoc]
      have hright :
          ∑ r ∈ Finset.range (m + 1),
            ∑ i ∈ Finset.range (m - r + 1), f i a * d r (f (m - r - i) b) =
          ∑ i ∈ Finset.range (m + 2), ((m + 1 - i : ℕ) : R) • (f i a * f (m + 1 - i) b) := by
        rw [sum_range_sum_range_sub_swap m (fun r i j ↦ f i a * d r (f j b))]
        symm; rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, Nat.cast_zero, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [show m + 1 - i = m - i + 1 by omega, ← Finset.mul_sum, ← hrec (m - i) b, mul_smul_comm]
      rw [hexp, hleft, hright, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; rw [← add_smul, ← Nat.cast_add]; congr 2; omega

/-- Given any sequence of ordinary `R`-derivations `d : ℕ → Derivation R A A` over a commutative
`ℚ`-algebra `R`, `ofDerivSeq d` is the unique normalized higher derivation satisfying
`D (m + 1) = (m + 1)⁻¹ • ∑ r ∈ Finset.range (m + 1), (d r).toLinearMap ∘ₗ D (m - r)`. -/
@[expose] def ofDerivSeq (d : ℕ → Derivation R A A) : HigherDerivation R A :=
  ofNormalizedLeibniz (ofDerivSeqLinearMap d) (ofDerivSeqLinearMap_zero d)
    (ofDerivSeqLinearMap_leibniz d)

@[simp] theorem ofDerivSeq_zero (d : ℕ → Derivation R A A) :
    ofDerivSeq d 0 = LinearMap.id := ofDerivSeqLinearMap_zero d

/-- Recurrence equation for `ofDerivSeq d (m + 1)`. -/
theorem ofDerivSeq_succ (d : ℕ → Derivation R A A) (m : ℕ) :
    ofDerivSeq d (m + 1) =
      algebraMap ℚ R ((m + 1 : ℚ)⁻¹) •
        ∑ r ∈ Finset.range (m + 1), (d r).toLinearMap ∘ₗ ofDerivSeq d (m - r) :=
  ofDerivSeqLinearMap_succ d m

/-- Integer-cleared recurrence equation for `ofDerivSeq d (m + 1)`. -/
theorem nsmul_ofDerivSeq_succ (d : ℕ → Derivation R A A) (m : ℕ) :
    ((m + 1 : ℕ) : R) • ofDerivSeq d (m + 1) =
      ∑ r ∈ Finset.range (m + 1), (d r).toLinearMap ∘ₗ ofDerivSeq d (m - r) :=
  eq_inv_natCast_smul_iff.mp (ofDerivSeq_succ d m)

@[simp] theorem ofDerivSeq_one (d : ℕ → Derivation R A A) :
    ofDerivSeq d 1 = (d 0).toLinearMap := by rw [ofDerivSeq_succ d 0]; simp

/-- `ofDerivSeq d` is always normalized. -/
theorem isNormalized_ofDerivSeq (d : ℕ → Derivation R A A) :
    (ofDerivSeq d).IsNormalized := isNormalized_ofNormalizedLeibniz _ _ _

@[simp] theorem mirzavaziriDeriv_ofDerivSeq (d : ℕ → Derivation R A A) :
    mirzavaziriDeriv (ofDerivSeq d) (isNormalized_ofDerivSeq d) = d := by
  funext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    ext a
    have hEq := (LinearMap.congr_fun
      (nsmul_apply_succ_eq_sum_mirzavaziriDeriv (ofDerivSeq d) (isNormalized_ofDerivSeq d) m) a
      ).symm.trans (LinearMap.congr_fun (nsmul_ofDerivSeq_succ d m) a)
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe] at hEq
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self,
      (isNormalized_ofDerivSeq d).apply_zero,
      Finset.sum_congr rfl fun x hx ↦ by rw [ih x (Finset.mem_range.mp hx)]] at hEq
    exact add_left_cancel hEq

@[simp] theorem ofDerivSeq_mirzavaziriDeriv (D : HigherDerivation R A) (hD : D.IsNormalized) :
    ofDerivSeq (mirzavaziriDeriv D hD) = D :=
  eq_of_mirzavaziri_recurrence (isNormalized_ofDerivSeq _) hD (mirzavaziriDeriv D hD)
    (nsmul_ofDerivSeq_succ _) (nsmul_apply_succ_eq_sum_mirzavaziriDeriv D hD)

variable (R A) in
/-- **Mirzavaziri's bijection** (Mirzavaziri 2010): over any commutative `ℚ`-algebra `R` and
commutative `R`-algebra `A`, normalized higher derivations correspond bijectively to arbitrary
sequences `ℕ → Derivation R A A` of ordinary `R`-derivations. -/
@[expose]
def mirzavaziriEquiv : {D : HigherDerivation R A // D.IsNormalized} ≃ (ℕ → Derivation R A A) where
  toFun D := mirzavaziriDeriv D.1 D.2
  invFun d := ⟨ofDerivSeq d, isNormalized_ofDerivSeq d⟩
  left_inv D := Subtype.ext (ofDerivSeq_mirzavaziriDeriv D.1 D.2)
  right_inv d := mirzavaziriDeriv_ofDerivSeq d

@[simp, grind =] theorem mirzavaziriEquiv_apply (D : {D : HigherDerivation R A // D.IsNormalized}) :
    mirzavaziriEquiv R A D = mirzavaziriDeriv D.1 D.2 := rfl

@[simp, grind =] theorem mirzavaziriEquiv_symm_apply (d : ℕ → Derivation R A A) :
    (mirzavaziriEquiv R A).symm d = ⟨ofDerivSeq d, isNormalized_ofDerivSeq d⟩ := rfl

end OfDerivSeq

/-! ### 4. Closed ordered-composition expansion -/

section CompositionExpansion

/-- Suffix-sum reciprocal weight `∏_{j=1}^i (r_j + … + r_i)⁻¹` of a list `[r₁, …, rᵢ]`. -/
@[expose] def mirzavaziriListWeight : List ℕ → ℚ
  | [] => 1
  | r :: l => ((r + l.sum : ℕ) : ℚ)⁻¹ * mirzavaziriListWeight l

@[simp, grind =] theorem mirzavaziriListWeight_nil : mirzavaziriListWeight .nil = 1 := rfl

@[simp, grind =] theorem mirzavaziriListWeight_cons (r : ℕ) (l : List ℕ) :
    mirzavaziriListWeight (r :: l) = ((r + l.sum : ℕ) : ℚ)⁻¹ * mirzavaziriListWeight l := rfl

/-- Mirzavaziri suffix-sum reciprocal weight attached to an ordered composition `c : Composition n`.
-/
@[expose] def mirzavaziriWeight {n : ℕ} (c : Composition n) : ℚ := mirzavaziriListWeight c.blocks

/-- Definitional unfolding of `mirzavaziriWeight`. -/
theorem mirzavaziriWeight_def {n : ℕ} (c : Composition n) :
    mirzavaziriWeight c = mirzavaziriListWeight c.blocks := rfl

/-- Left-to-right product `g (r₁ - 1) * … * g (rᵢ - 1)` in a monoid `M` indexed by `[r₁, …, rᵢ]`.
-/
@[expose] def listBlockProd {M : Type*} [Monoid M] (g : ℕ → M) : List ℕ → M
  | [] => 1
  | r :: l => g (r - 1) * listBlockProd g l

@[simp, grind =] theorem listBlockProd_nil {M : Type*} [Monoid M] (g : ℕ → M) :
    listBlockProd g .nil = 1 := rfl

@[simp, grind =] theorem listBlockProd_cons {M : Type*} [Monoid M] (g : ℕ → M)
    (r : ℕ) (l : List ℕ) :
    listBlockProd g (r :: l) = g (r - 1) * listBlockProd g l := rfl

/-- Any monoid homomorphism preserves `listBlockProd`. -/
theorem map_listBlockProd {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (φ : F) (g : ℕ → M) (l : List ℕ) :
    φ (listBlockProd g l) = listBlockProd (fun m ↦ φ (g m)) l := by
  induction l with
  | nil => rw [listBlockProd_nil, listBlockProd_nil, map_one]
  | cons r l ih => rw [listBlockProd_cons, listBlockProd_cons, map_mul, ih]

private def compositionSuccEquiv (m : ℕ) :
    Composition (m + 1) ≃ Σ r : Fin (m + 1), Composition (m - r.1) where
  toFun c :=
    match h : c.blocks with
    | [] => absurd (c.blocks_eq_nil.mp h) (Nat.succ_ne_zero m)
    | b :: l =>
      have hbpos : 0 < b := c.blocks_pos (by simp [h])
      have hsum : b + l.sum = m + 1 := by
        have := c.blocks_sum; rw [h, List.sum_cons] at this; exact this
      ⟨⟨b - 1, by omega⟩, ⟨l, fun {x} hx ↦ c.blocks_pos (by simp [h, hx]), by dsimp only; omega⟩⟩
  invFun p :=
    ⟨(p.1.1 + 1) :: p.2.blocks,
      fun {x} hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ Nat.succ_pos _) p.2.blocks_pos,
      by rw [List.sum_cons, p.2.blocks_sum]; omega⟩
  left_inv c := by
    ext1; rcases c with ⟨blocks, hpos, hsum⟩
    cases blocks with
    | nil => simp at hsum
    | cons b l => dsimp only; rw [Nat.sub_add_cancel (hpos (by simp))]
  right_inv p := by
    rcases p with ⟨⟨r, hr⟩, c⟩
    exact Sigma.ext (Fin.ext (by simp)) (heq_of_eq (by ext1; simp))

/-- Generic closed-form Mirzavaziri expansion in any `R`-algebra `E`: if `u 0 = 1` and
`u (m + 1) = (m + 1)⁻¹ • ∑ r ∈ range (m + 1), g r * u (m - r)`, then
`u n = ∑ c : Composition n, algebraMap ℚ R (mirzavaziriWeight c) • listBlockProd g c.blocks`. -/
theorem compositionSum_eq_of_recurrence {R E : Type*} [CommRing R] [Algebra ℚ R]
    [Ring E] [Algebra R E] (g : ℕ → E) (u : ℕ → E) (h0 : u 0 = 1)
    (hsucc : ∀ m, u (m + 1) =
      algebraMap ℚ R ((m + 1 : ℚ)⁻¹) • ∑ r ∈ Finset.range (m + 1), g r * u (m - r)) :
    ∀ n : ℕ,
      ∑ c : Composition n,
        algebraMap ℚ R (mirzavaziriWeight c) • listBlockProd g c.blocks = u n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      let c0 : Composition 0 := ⟨.nil, fun {_} h ↦ absurd h List.not_mem_nil, rfl⟩
      have huniq : Finset.univ = ({c0} : Finset (Composition 0)) := by
        ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext1; exact c.blocks_eq_nil.mpr rfl
      rw [huniq, Finset.sum_singleton]; simp [c0, mirzavaziriWeight_def, h0]
    | succ m =>
      rw [hsucc m, ← Equiv.sum_comp (compositionSuccEquiv m).symm, Fintype.sum_sigma,
        ← Fin.sum_univ_eq_sum_range (fun r ↦ g r * u (m - r)) (m + 1), Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← ih (m - r.1) (by omega), Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change algebraMap ℚ R (mirzavaziriListWeight ((r.1 + 1) :: c.blocks)) •
          listBlockProd g ((r.1 + 1) :: c.blocks) = _
      rw [mirzavaziriListWeight_cons, c.blocks_sum, listBlockProd_cons, Nat.add_sub_cancel,
        show r.1 + 1 + (m - r.1) = m + 1 by omega, map_mul, mul_smul, mul_smul_comm]
      push_cast; rfl

section EndExpansion

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra R A]

/-- Explicit Mirzavaziri ordered-composition sum in `Module.End R A`. -/
@[expose] def mirzavaziriCompositionSum (D : HigherDerivation R A) (hD : D.IsNormalized) (k : ℕ) :
    Module.End R A :=
  ∑ c : Composition k, algebraMap ℚ R (mirzavaziriWeight c) •
    listBlockProd (fun m ↦ (mirzavaziriDeriv D hD m).toLinearMap) c.blocks

/-- Definitional unfolding of `mirzavaziriCompositionSum`. -/
theorem mirzavaziriCompositionSum_def (D : HigherDerivation R A) (hD : D.IsNormalized) (k : ℕ) :
    mirzavaziriCompositionSum D hD k =
      ∑ c : Composition k, algebraMap ℚ R (mirzavaziriWeight c) •
        listBlockProd (fun m ↦ (mirzavaziriDeriv D hD m).toLinearMap) c.blocks := rfl

/-- Mirzavaziri's closed ordered-composition formula:
`mirzavaziriCompositionSum D hD k = D k`. -/
theorem mirzavaziriCompositionSum_eq (D : HigherDerivation R A) (hD : D.IsNormalized) (k : ℕ) :
    mirzavaziriCompositionSum D hD k = D k :=
  compositionSum_eq_of_recurrence (fun m ↦ (mirzavaziriDeriv D hD m).toLinearMap) (fun n ↦ D n) hD
    (fun m ↦ apply_succ_eq_inv_smul_sum_mirzavaziriDeriv D hD m) k

end EndExpansion

end CompositionExpansion

/-! ### 5. Universal enveloping algebra lift and Hopf coproduct formulas -/

section IteratedTensorPure

variable {R : Type*} [CommRing R]

/-- Left-associated pure tensor `f 0 ⊗ₜ … ⊗ₜ f n` in `InfinitesimalBialgebra.IteratedTensor R M n`.
-/
@[expose] def iteratedTensorPure {M : Type*} [AddCommGroup M] [Module R M] :
    ∀ (n : ℕ), (Fin (n + 1) → M) → InfinitesimalBialgebra.IteratedTensor R M n
  | 0, f => f 0
  | n + 1, f => iteratedTensorPure n (fun i ↦ f i.castSucc) ⊗ₜ[R] f (Fin.last (n + 1))

@[simp, grind =] theorem iteratedTensorPure_zero {M : Type*} [AddCommGroup M] [Module R M]
    (f : Fin 1 → M) : iteratedTensorPure (R := R) 0 f = f 0 := rfl

@[simp, grind =] theorem iteratedTensorPure_succ {M : Type*} [AddCommGroup M] [Module R M]
    (n : ℕ) (f : Fin (n + 2) → M) :
    iteratedTensorPure (R := R) (n + 1) f =
      iteratedTensorPure (R := R) n (fun i ↦ f i.castSucc) ⊗ₜ[R] f (Fin.last (n + 1)) := rfl

end IteratedTensorPure

section UEALift

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra R A]

/-- Canonical lift `ueaLift D hD : ℕ → UniversalEnvelopingAlgebra R (Derivation R A A)` of a
normalized higher derivation `D`, satisfying `ueaLift D hD 0 = 1` and
`ueaLift D hD (m + 1) = (m + 1)⁻¹ • ∑ r ∈ Finset.range (m + 1), ι (d r) * ueaLift D hD (m - r)`.
-/
@[expose] noncomputable def ueaLift (D : HigherDerivation R A) (hD : D.IsNormalized) :
    ℕ → UniversalEnvelopingAlgebra R (Derivation R A A)
  | 0 => 1
  | m + 1 =>
    algebraMap ℚ R ((m + 1 : ℚ)⁻¹) •
      ∑ r ∈ (Finset.range (m + 1)).attach,
        UniversalEnvelopingAlgebra.ι R (mirzavaziriDeriv D hD r.1) * ueaLift D hD (m - r.1)
termination_by n => n
decreasing_by omega

@[simp, grind =] theorem ueaLift_zero (D : HigherDerivation R A) (hD : D.IsNormalized) :
    ueaLift D hD 0 = 1 := by rw [ueaLift]

/-- Recursive formula for `ueaLift D hD (m + 1)` without `.attach`. -/
theorem ueaLift_succ (D : HigherDerivation R A) (hD : D.IsNormalized) (m : ℕ) :
    ueaLift D hD (m + 1) =
      algebraMap ℚ R ((m + 1 : ℚ)⁻¹) •
        ∑ r ∈ Finset.range (m + 1),
          UniversalEnvelopingAlgebra.ι R (mirzavaziriDeriv D hD r) * ueaLift D hD (m - r) := by
  rw [ueaLift]; congr 1
  simpa using Finset.sum_attach (Finset.range (m + 1))
    (fun r ↦ UniversalEnvelopingAlgebra.ι R (mirzavaziriDeriv D hD r) * ueaLift D hD (m - r))

/-- Integer-cleared recurrence for `ueaLift D hD (m + 1)`. -/
theorem nsmul_ueaLift_succ (D : HigherDerivation R A) (hD : D.IsNormalized) (m : ℕ) :
    ((m + 1 : ℕ) : R) • ueaLift D hD (m + 1) =
      ∑ r ∈ Finset.range (m + 1),
        UniversalEnvelopingAlgebra.ι R (mirzavaziriDeriv D hD r) * ueaLift D hD (m - r) :=
  eq_inv_natCast_smul_iff.mp (ueaLift_succ D hD m)

@[simp] theorem ueaLift_one (D : HigherDerivation R A) (hD : D.IsNormalized) :
    ueaLift D hD 1 = UniversalEnvelopingAlgebra.ι R hD.toDerivation := by
  rw [ueaLift_succ D hD 0]; simp

/-- The canonical representation `UniversalEnvelopingAlgebra.lift R Derivation.toEndLieHom` maps
`ueaLift D hD k` back to `D k : Module.End R A`. -/
theorem lift_ueaLift_eq (D : HigherDerivation R A) (hD : D.IsNormalized) (k : ℕ) :
    UniversalEnvelopingAlgebra.lift R (Derivation.toEndLieHom (R := R) (A := A))
      (ueaLift D hD k) = D k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [ueaLift_zero, map_one]; exact hD.symm
    | succ m =>
      rw [ueaLift_succ, map_smul, map_sum, apply_succ_eq_inv_smul_sum_mirzavaziriDeriv D hD m]
      congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [map_mul, UniversalEnvelopingAlgebra.lift_ι_apply, Derivation.toEndLieHom_apply,
        ih (m - r) (by omega)]
      rfl

/-- Explicit Mirzavaziri ordered-composition expansion inside
`UniversalEnvelopingAlgebra R (Derivation R A A)`. -/
@[expose]
noncomputable def ueaMirzavaziriCompositionSum (D : HigherDerivation R A) (hD : D.IsNormalized)
    (k : ℕ) : UniversalEnvelopingAlgebra R (Derivation R A A) :=
  ∑ c : Composition k, algebraMap ℚ R (mirzavaziriWeight c) •
    listBlockProd (fun m ↦ UniversalEnvelopingAlgebra.ι R (mirzavaziriDeriv D hD m)) c.blocks

/-- Definitional unfolding of `ueaMirzavaziriCompositionSum`. -/
theorem ueaMirzavaziriCompositionSum_def (D : HigherDerivation R A) (hD : D.IsNormalized) (k : ℕ) :
    ueaMirzavaziriCompositionSum D hD k =
      ∑ c : Composition k, algebraMap ℚ R (mirzavaziriWeight c) •
        listBlockProd (fun m ↦ UniversalEnvelopingAlgebra.ι R (mirzavaziriDeriv D hD m)) c.blocks :=
  rfl

/-- `ueaMirzavaziriCompositionSum D hD k` equals `ueaLift D hD k`. -/
theorem ueaMirzavaziriCompositionSum_eq_ueaLift (D : HigherDerivation R A) (hD : D.IsNormalized)
    (k : ℕ) : ueaMirzavaziriCompositionSum D hD k = ueaLift D hD k :=
  compositionSum_eq_of_recurrence
    (fun m ↦ UniversalEnvelopingAlgebra.ι R (mirzavaziriDeriv D hD m))
    (ueaLift D hD) (ueaLift_zero D hD) (ueaLift_succ D hD) k

/-- **Binary Hopf coproduct formula** for `ueaLift D hD` under
`TauCeti.UniversalEnvelopingAlgebra.instBialgebra`. -/
theorem comul_ueaLift (D : HigherDerivation R A) (hD : D.IsNormalized) (k : ℕ) :
    Coalgebra.comul (R := R) (ueaLift D hD k) =
      ∑ ij ∈ Finset.antidiagonal k, ueaLift D hD ij.1 ⊗ₜ[R] ueaLift D hD ij.2 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [ueaLift_zero, Bialgebra.comul_one]; simp [Algebra.TensorProduct.one_def]
    | succ m =>
      let U := UniversalEnvelopingAlgebra R (Derivation R A A)
      let x : ℕ → U := fun r ↦ UniversalEnvelopingAlgebra.ι R (mirzavaziriDeriv D hD r)
      let E : ℕ → U := ueaLift D hD
      rw [ueaLift_succ, map_smul, map_sum]
      have hstep1 :
          ∑ r ∈ Finset.range (m + 1), Coalgebra.comul (R := R) (x r * E (m - r)) =
            (∑ r ∈ Finset.range (m + 1),
              ∑ ij ∈ Finset.antidiagonal (m - r), (x r * E ij.1) ⊗ₜ[R] E ij.2) +
            (∑ r ∈ Finset.range (m + 1),
              ∑ ij ∈ Finset.antidiagonal (m - r), E ij.1 ⊗ₜ[R] (x r * E ij.2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [Bialgebra.comul_mul, TauCeti.UniversalEnvelopingAlgebra.comul_ι,
          ih (m - r) (by omega), add_mul, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun ij _ ↦ by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have hleft :
          ∑ r ∈ Finset.range (m + 1),
            ∑ ij ∈ Finset.antidiagonal (m - r), (x r * E ij.1) ⊗ₜ[R] E ij.2 =
          ∑ pq ∈ Finset.antidiagonal (m + 1), ((pq.1 : ℕ) : R) • (E pq.1 ⊗ₜ[R] E pq.2) := by
        rw [sum_range_sum_antidiagonal_left m (fun r i j ↦ (x r * E i) ⊗ₜ[R] E j)]
        refine Finset.sum_congr rfl fun pq _ ↦ ?_
        cases hp : pq.1 with
        | zero => simp
        | succ a =>
          rw [← TensorProduct.sum_tmul, Nat.add_sub_cancel, ← nsmul_ueaLift_succ D hD a,
            TensorProduct.smul_tmul']
      have hright :
          ∑ r ∈ Finset.range (m + 1),
            ∑ ij ∈ Finset.antidiagonal (m - r), E ij.1 ⊗ₜ[R] (x r * E ij.2) =
          ∑ pq ∈ Finset.antidiagonal (m + 1), ((pq.2 : ℕ) : R) • (E pq.1 ⊗ₜ[R] E pq.2) := by
        rw [sum_range_sum_antidiagonal_right m (fun r i j ↦ E i ⊗ₜ[R] (x r * E j))]
        refine Finset.sum_congr rfl fun pq _ ↦ ?_
        cases hq : pq.2 with
        | zero => simp
        | succ b =>
          rw [← TensorProduct.tmul_sum, Nat.add_sub_cancel, ← nsmul_ueaLift_succ D hD b,
            TensorProduct.tmul_smul]
      rw [hstep1, hleft, hright, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      rw [Finset.mem_antidiagonal] at hpq
      rw [← add_smul, ← Nat.cast_add, hpq, inv_natCast_smul_natCast_smul]

private lemma sum_finAntidiagonal_succ {M : Type*} [AddCommMonoid M] (n k : ℕ)
    (F : (Fin (n + 2) → ℕ) → M) :
    ∑ p ∈ Finset.finAntidiagonal (n + 2) k, F p =
      ∑ ij ∈ Finset.antidiagonal k,
        ∑ q ∈ Finset.finAntidiagonal (n + 1) ij.1, F (Fin.snoc q ij.2) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun p _ ↦ ⟨(∑ i : Fin (n + 1), p i.castSucc, p (Fin.last (n + 1))),
      fun i : Fin (n + 1) ↦ p i.castSucc⟩)
    (fun s _ ↦ Fin.snoc s.2 s.1.2)
    (fun p hp ↦ by
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_castSucc] at hp
      simp [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_finAntidiagonal, hp])
    (fun ⟨⟨a, b⟩, q⟩ hs ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_finAntidiagonal] at hs ⊢
      rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, hs.2, hs.1])
    (fun p _ ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp)
    (fun ⟨⟨a, b⟩, q⟩ hs ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_finAntidiagonal] at hs
      exact Sigma.ext (Prod.ext (by simp [Fin.snoc_castSucc, hs.2]) (by simp [Fin.snoc_last]))
        (heq_of_eq (by ext i; simp [Fin.snoc_castSucc])))
    (fun p _ ↦ by congr 1; ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp)

/-- Iterated Hopf coproduct formula: for every `n, k : ℕ`,
`InfinitesimalBialgebra.iteratedComul (Coalgebra.comul (R := R)) n (ueaLift D hD k)` equals the
antidiagonal sum of `(n + 1)`-fold pure tensors of `ueaLift D hD`. -/
theorem iteratedComul_ueaLift (D : HigherDerivation R A) (hD : D.IsNormalized) :
    ∀ (n k : ℕ),
      InfinitesimalBialgebra.iteratedComul
          (Coalgebra.comul (R := R) (A := UniversalEnvelopingAlgebra R (Derivation R A A)))
          n (ueaLift D hD k) =
        ∑ p ∈ Finset.finAntidiagonal (n + 1) k,
          iteratedTensorPure (R := R) n (fun i ↦ ueaLift D hD (p i)) := by
  intro n
  induction n with
  | zero =>
    intro k
    rw [InfinitesimalBialgebra.iteratedComul_zero, LinearMap.id_apply]
    have hfin : Finset.finAntidiagonal 1 k = {fun _ : Fin 1 ↦ k} := by
      ext p; simp only [Finset.mem_finAntidiagonal, Finset.mem_singleton, Fin.sum_univ_one]
      exact ⟨fun hp ↦ funext fun i ↦ by rw [Fin.eq_zero i, hp], fun hp ↦ by rw [hp]⟩
    rw [hfin, Finset.sum_singleton, iteratedTensorPure_zero]
  | succ n ih =>
    intro k
    rw [InfinitesimalBialgebra.iteratedComul_succ, LinearMap.comp_apply, comul_ueaLift D hD k,
      map_sum, sum_finAntidiagonal_succ n k]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [LinearMap.rTensor_tmul, ih ij.1, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [iteratedTensorPure_succ]; simp only [Fin.snoc_castSucc, Fin.snoc_last]

end UEALift

/-! ### 6. Worked examples on `exp Polynomial.derivative'` -/

section ExpExamples

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra R A]

/-- For an exponential higher derivation `exp d`, the degree-`0` Mirzavaziri derivation equals `d`.
-/
theorem mirzavaziriDeriv_exp_zero (d : Derivation R A A) :
    mirzavaziriDeriv (exp d) (isNormalized_exp d) 0 = d := by
  rw [mirzavaziriDeriv_zero, exp_toDerivation_eq]

/-- For an exponential higher derivation `exp d`, all higher Mirzavaziri derivations vanish. -/
@[simp] theorem mirzavaziriDeriv_exp_succ (d : Derivation R A A) (m : ℕ) :
    mirzavaziriDeriv (exp d) (isNormalized_exp d) (m + 1) = 0 := by
  let dSeq : ℕ → Derivation R A A := fun | 0 => d | _ + 1 => 0
  have hrec : ∀ k, ((k + 1 : ℕ) : R) • exp d (k + 1) =
      ∑ r ∈ Finset.range (k + 1), (dSeq r).toLinearMap ∘ₗ exp d (k - r) := fun k ↦ by
    rw [Finset.sum_range_succ',
      Finset.sum_eq_zero (fun r _ ↦ by simp [dSeq] :
        ∀ r ∈ Finset.range k, (dSeq (r + 1)).toLinearMap ∘ₗ exp d (k - (r + 1)) = 0),
      zero_add, Nat.sub_zero]
    ext a
    simp only [dSeq, LinearMap.smul_apply, LinearMap.comp_apply, exp_apply, Derivation.coeFn_coe,
      Function.iterate_succ_apply']
    rw [smul_smul, ← map_natCast (algebraMap ℚ R) (k + 1), ← map_mul, Derivation.map_smul]
    congr 2
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : ((k + 1 : ℕ) : ℚ) ≠ 0), one_mul]
  have hSub :
      (⟨exp d, isNormalized_exp d⟩ : {D : HigherDerivation R A // D.IsNormalized}) =
      ⟨ofDerivSeq dSeq, isNormalized_ofDerivSeq dSeq⟩ :=
    Subtype.ext (eq_of_mirzavaziri_recurrence (isNormalized_exp d) (isNormalized_ofDerivSeq dSeq)
      dSeq hrec (nsmul_ofDerivSeq_succ dSeq))
  exact congr_fun ((congrArg (fun p : {D : HigherDerivation R A // D.IsNormalized} ↦
    mirzavaziriDeriv p.1 p.2) hSub).trans (mirzavaziriDeriv_ofDerivSeq dSeq)) (m + 1)

end ExpExamples

/-- On `R[X]` over any nontrivial commutative `ℚ`-algebra `R`, for
`D = exp Polynomial.derivative'`, `ueaLift D _ 1` equals
`UniversalEnvelopingAlgebra.ι R Polynomial.derivative'` and is nonzero. -/
theorem ueaLift_exp_derivative'_one (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    ueaLift (exp (Polynomial.derivative' : Derivation R R[X] R[X])) (isNormalized_exp _) 1 =
      UniversalEnvelopingAlgebra.ι R (Polynomial.derivative' : Derivation R R[X] R[X]) ∧
    ueaLift (exp (Polynomial.derivative' : Derivation R R[X] R[X])) (isNormalized_exp _) 1 ≠ 0 := by
  refine ⟨by rw [ueaLift_one, exp_toDerivation_eq], fun hzero ↦ ?_⟩
  have hev := congr_arg
    (fun u ↦ UniversalEnvelopingAlgebra.lift R
      (Derivation.toEndLieHom (R := R) (A := R[X])) u Polynomial.X) hzero
  rw [lift_ueaLift_eq, map_zero, LinearMap.zero_apply, exp_one, Derivation.coeFn_coe] at hev
  simp at hev

end HigherDerivation
end Algebra
