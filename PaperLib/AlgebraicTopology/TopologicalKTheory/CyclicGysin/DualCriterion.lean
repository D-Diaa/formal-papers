module

public import PaperLib.AlgebraicTopology.TopologicalKTheory.CyclicGysin.Basic
public import Mathlib.LinearAlgebra.Quotient.Card

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Rat.Lemmas

/-!
# Connective $K$-Theory Gysin Resolutions: Dual Annihilation Criterion and Homogeneous Degree Pieces

Companion module to `PaperLib.AlgebraicTopology.TopologicalKTheory.CyclicGysin.Basic`,
establishing:

1. Dual polynomial annihilation criterion (`IsPIntegral`, `pIntSubring`, `atPrimeToRat`,
   `dualPolyMap`, `dualEval`, `dualQuotHom`, `not_mem_range_tensorDiff_of_dualPoly`,
   `not_mem_range_tensorDiff_of_dualPoly_shifted`).
2. Homogeneous degree-$N$ submodules (`kuCyclicDeg`, `gysinDegMap`, `kuTensorDeg`,
   `tensorDiffDeg`), finiteness, exact cardinalities $(p^n)^N$ and $(p^n)^{\binom{N}{2}}$,
   and general nontriviality results for arbitrary prime $p$ and $1 \le n$.

## Main declarations

`PaperLib.AlgebraicTopology.CyclicGysin.IsPIntegral`,
`PaperLib.AlgebraicTopology.CyclicGysin.pIntSubring`,
`PaperLib.AlgebraicTopology.CyclicGysin.atPrimeToRat`,
`PaperLib.AlgebraicTopology.CyclicGysin.isPIntegral_iff_mem_range_atPrimeToRat`,
`PaperLib.AlgebraicTopology.CyclicGysin.dualPolyMap`,
`PaperLib.AlgebraicTopology.CyclicGysin.dualEval`,
`PaperLib.AlgebraicTopology.CyclicGysin.dualQuotHom`,
`PaperLib.AlgebraicTopology.CyclicGysin.isPIntegral_dualEval_of_mem_range_tensorDiff`,
`PaperLib.AlgebraicTopology.CyclicGysin.not_mem_range_tensorDiff_of_dualPoly_shifted`,
`PaperLib.AlgebraicTopology.CyclicGysin.not_mem_range_tensorDiff_of_dualPoly`,
`PaperLib.AlgebraicTopology.CyclicGysin.embedDegFree`,
`PaperLib.AlgebraicTopology.CyclicGysin.projDegFree`,
`PaperLib.AlgebraicTopology.CyclicGysin.gysinDegMap`,
`PaperLib.AlgebraicTopology.CyclicGysin.kuCyclicDeg`,
`PaperLib.AlgebraicTopology.CyclicGysin.kuCyclicDegEquiv`,
`PaperLib.AlgebraicTopology.CyclicGysin.finite_and_natCard_kuCyclicDeg`,
`PaperLib.AlgebraicTopology.CyclicGysin.finite_kuCyclicDeg`,
`PaperLib.AlgebraicTopology.CyclicGysin.natCard_kuCyclicDeg`,
`PaperLib.AlgebraicTopology.CyclicGysin.kuTensorDeg`,
`PaperLib.AlgebraicTopology.CyclicGysin.tensorDiff_mem_kuTensorDeg`,
`PaperLib.AlgebraicTopology.CyclicGysin.tensorDiffDeg`,
`PaperLib.AlgebraicTopology.CyclicGysin.kuTensorDegEquiv`,
`PaperLib.AlgebraicTopology.CyclicGysin.finite_kuTensorDeg`,
`PaperLib.AlgebraicTopology.CyclicGysin.natCard_kuTensorDeg`,
`PaperLib.AlgebraicTopology.CyclicGysin.nontrivial_kuCyclicDeg`,
`PaperLib.AlgebraicTopology.CyclicGysin.nontrivial_kuCyclic`,
`PaperLib.AlgebraicTopology.CyclicGysin.nontrivial_kuTensorDeg`,
`PaperLib.AlgebraicTopology.CyclicGysin.nontrivial_kuTensor`.

## References

* M. F. Atiyah, *Characters and cohomology of finite groups*, Publ. Math. IHÉS **9** (1961),
  23--64, doi:10.1007/bf02698718.
* J. F. Adams, *Stable Homotopy and Generalised Homology*, University of Chicago Press, 1974.
* R. R. Bruner and J. P. C. Greenlees, *Connective Real K-Theory of Finite Groups*,
  Mathematical Surveys and Monographs **169**, American Mathematical Society, 2010,
  doi:10.1090/surv/169.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace PaperLib.AlgebraicTopology.CyclicGysin

private lemma sum_range_eq_of_zero {M : Type*} [AddCommMonoid M] {f : ℕ → M} {a b : ℕ}
    (ha : ∀ t, a ≤ t → f t = 0) (hb : ∀ t, b ≤ t → f t = 0) :
    ∑ t ∈ Finset.range a, f t = ∑ t ∈ Finset.range b, f t := by
  rcases le_total a b with h | h
  · exact Finset.sum_subset (Finset.range_mono h) fun t _ ht ↦
      ha t (not_lt.mp (by simpa [Finset.mem_range] using ht))
  · exact (Finset.sum_subset (Finset.range_mono h) fun t _ ht ↦
      hb t (not_lt.mp (by simpa [Finset.mem_range] using ht))).symm


/-! ### Section 1: Dual polynomial-functional annihilation criterion -/
section DualCriterion

/-- A rational number $q \in \mathbb{Q}$ is $p$-integral if $p \nmid q.\mathrm{den}$. -/
@[expose] def IsPIntegral (p : ℕ) (q : ℚ) : Prop := ¬ (p ∣ q.den)

theorem isPIntegral_def (p : ℕ) (q : ℚ) : IsPIntegral p q ↔ ¬ (p ∣ q.den) := Iff.rfl

theorem isPIntegral_zero {p : ℕ} (hp : p.Prime) : IsPIntegral p 0 := by
  rw [isPIntegral_def, Rat.den_ofNat]; exact hp.not_dvd_one

theorem isPIntegral_one {p : ℕ} (hp : p.Prime) : IsPIntegral p 1 := by
  rw [isPIntegral_def, Rat.den_ofNat]; exact hp.not_dvd_one

theorem isPIntegral_neg {p : ℕ} {q : ℚ} (hq : IsPIntegral p q) : IsPIntegral p (-q) := by
  simpa [isPIntegral_def] using hq

theorem isPIntegral_add {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h1 : IsPIntegral p q₁) (h2 : IsPIntegral p q₂) : IsPIntegral p (q₁ + q₂) := fun hd ↦
  (hp.dvd_mul.mp (dvd_trans hd (Rat.add_den_dvd q₁ q₂))).elim h1 h2

theorem isPIntegral_mul {p : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h1 : IsPIntegral p q₁) (h2 : IsPIntegral p q₂) : IsPIntegral p (q₁ * q₂) := fun hd ↦
  (hp.dvd_mul.mp (dvd_trans hd (Rat.mul_den_dvd q₁ q₂))).elim h1 h2

/-- The subring $\mathbb{Z}_{(p)} \subset \mathbb{Q}$ of $p$-integral rationals. -/
def pIntSubring (p : ℕ) (hp : p.Prime) : Subring ℚ where
  carrier := {q : ℚ | IsPIntegral p q}
  zero_mem' := isPIntegral_zero hp; one_mem' := isPIntegral_one hp
  add_mem' := isPIntegral_add hp; mul_mem' := isPIntegral_mul hp; neg_mem' := isPIntegral_neg

@[simp] theorem mem_pIntSubring {p : ℕ} (hp : p.Prime) {q : ℚ} :
    q ∈ pIntSubring p hp ↔ IsPIntegral p q := Iff.rfl

private lemma dualTensor_ind {R₀ : Type u} [CommRing R₀]
    {Q : kuFree R₀ ⊗[kuCoeff R₀] kuFree R₀ → Prop} (h0 : Q 0)
    (hadd : ∀ {x y}, Q x → Q y → Q (x + y))
    (hs : ∀ i j c d, Q (Finsupp.single i c ⊗ₜ[kuCoeff R₀] Finsupp.single j d))
    (z : kuFree R₀ ⊗[kuCoeff R₀] kuFree R₀) : Q z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => exact hadd hx hy
  | tmul x y =>
    induction x using Finsupp.induction_linear with
    | zero => simpa using h0
    | add _ _ h1 h2 => rw [TensorProduct.add_tmul]; exact hadd h1 h2
    | single i c =>
      induction y using Finsupp.induction_linear with
      | zero => simpa using h0
      | add _ _ h1 h2 => rw [TensorProduct.tmul_add]; exact hadd h1 h2
      | single j d => exact hs i j c d

section AtPrimeDual

variable (R₀ : Type u) [CommRing R₀] [Algebra ℤ R₀] (p : ℕ) [hp : Fact p.Prime]
  [IsLocalization.AtPrime R₀ (Ideal.span {(p : ℤ)})]

/-- Canonical ring homomorphism $R_0 \to \mathbb{Q}$ for $R_0$ localized at $(p)$. -/
noncomputable def atPrimeToRat : R₀ →+* ℚ :=
  IsLocalization.lift (M := (Ideal.span {(p : ℤ)}).primeCompl) (g := Int.castRingHom ℚ) fun y ↦
    isUnit_iff_ne_zero.mpr <| by
      simpa using (fun h0 : (y : ℤ) = 0 ↦ y.2 (by rw [h0]; exact Ideal.zero_mem _))

theorem atPrimeToRat_algebraMap (z : ℤ) :
    atPrimeToRat R₀ p (algebraMap ℤ R₀ z) = (z : ℚ) := by simp [atPrimeToRat]

theorem atPrimeToRat_intCast (z : ℤ) : atPrimeToRat R₀ p (z : R₀) = (z : ℚ) := by simp

theorem atPrimeToRat_natCast (k : ℕ) : atPrimeToRat R₀ p (k : R₀) = (k : ℚ) := by simp

theorem atPrimeToRat_injective : Function.Injective (atPrimeToRat R₀ p) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨⟨z, s⟩, hzs⟩ := IsLocalization.surj (Ideal.span {(p : ℤ)}).primeCompl x
  have h1 := congrArg (atPrimeToRat R₀ p) hzs
  simp only [map_mul, hx, zero_mul, atPrimeToRat_algebraMap] at h1
  rw [show z = 0 by exact_mod_cast h1.symm, map_zero] at hzs
  exact (IsLocalization.map_units R₀ s).mul_left_eq_zero.mp hzs

theorem isPIntegral_atPrimeToRat (x : R₀) : IsPIntegral p (atPrimeToRat R₀ p x) := by
  obtain ⟨⟨z, s⟩, hzs⟩ := IsLocalization.surj (Ideal.span {(p : ℤ)}).primeCompl x
  have hns : ¬ (p : ℤ) ∣ (s : ℤ) := fun hd ↦ s.2 (Ideal.mem_span_singleton.mpr hd)
  have hmul : atPrimeToRat R₀ p x * (s : ℚ) = (z : ℚ) := by
    simpa [map_mul] using congrArg (atPrimeToRat R₀ p) hzs
  intro hd
  have heq : (atPrimeToRat R₀ p x).num * (s : ℤ) = (z : ℤ) * (atPrimeToRat R₀ p x).den := by
    rw [← Rat.num_div_den (atPrimeToRat R₀ p x), div_mul_eq_mul_div,
      div_eq_iff (Nat.cast_ne_zero.mpr (atPrimeToRat R₀ p x).den_ne_zero)] at hmul
    exact_mod_cast hmul
  have hcop : IsCoprime (atPrimeToRat R₀ p x).num ((atPrimeToRat R₀ p x).den : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using (atPrimeToRat R₀ p x).reduced)
  exact hns (Int.natCast_dvd.mpr
    (dvd_trans hd (Int.ofNat_dvd_left.mp (hcop.symm.dvd_of_dvd_mul_left ⟨z, by linarith⟩))))

theorem isPIntegral_iff_mem_range_atPrimeToRat (q : ℚ) :
    IsPIntegral p q ↔ q ∈ Set.range (atPrimeToRat R₀ p) := by
  refine ⟨fun hq ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ isPIntegral_atPrimeToRat R₀ p x⟩
  have hmem : (q.den : ℤ) ∈ (Ideal.span {(p : ℤ)}).primeCompl := fun hd ↦
    hq (Int.ofNat_dvd.mp (Ideal.mem_span_singleton.mp hd))
  refine ⟨IsLocalization.mk' R₀ q.num ⟨q.den, hmem⟩, ?_⟩
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr q.den_ne_zero : (q.den : ℚ) ≠ 0)
  have hspec := congrArg (atPrimeToRat R₀ p) (IsLocalization.mk'_spec R₀ q.num ⟨q.den, hmem⟩)
  simp only [map_mul, atPrimeToRat_algebraMap, Int.cast_natCast] at hspec
  rw [hspec, Rat.mul_den_eq_num]

/-- Additive polynomial evaluation map $F \otimes_{ku_*} F \to \mathbb{Q}[X]$. -/
noncomputable def dualPolyMap (P : ℕ → ℕ → ℚ) :
    (kuFree R₀ ⊗[kuCoeff R₀] kuFree R₀) →+ Polynomial ℚ :=
  let _ : Algebra (kuCoeff R₀) (Polynomial ℚ) :=
    (Polynomial.mapRingHom (atPrimeToRat R₀ p)).toAlgebra
  (TensorProduct.lift <| Finsupp.lsum (kuCoeff R₀) fun i ↦
    LinearMap.toSpanSingleton (kuCoeff R₀) (kuFree R₀ →ₗ[kuCoeff R₀] Polynomial ℚ) <|
      Finsupp.lsum (kuCoeff R₀) fun j ↦ LinearMap.toSpanSingleton (kuCoeff R₀) (Polynomial ℚ)
        (Polynomial.C (P i j) * Polynomial.X ^ (i + j))).toAddMonoidHom

private lemma dualPolyMap_smul (P : ℕ → ℕ → ℚ) (c : kuCoeff R₀)
    (z : kuFree R₀ ⊗[kuCoeff R₀] kuFree R₀) :
    dualPolyMap R₀ p P (c • z) = c.map (atPrimeToRat R₀ p) * dualPolyMap R₀ p P z := by
  let _ : Algebra (kuCoeff R₀) (Polynomial ℚ) :=
    (Polynomial.mapRingHom (atPrimeToRat R₀ p)).toAlgebra
  change (TensorProduct.lift _ (c • z)) = _; rw [map_smul]; rfl

private lemma dualPolyMap_single_tmul_single (P : ℕ → ℕ → ℚ) (i j : ℕ) (c d : kuCoeff R₀) :
    dualPolyMap R₀ p P (Finsupp.single i c ⊗ₜ[kuCoeff R₀] Finsupp.single j d) =
      (c * d).map (atPrimeToRat R₀ p) * (Polynomial.C (P i j) * Polynomial.X ^ (i + j)) := by
  let _ : Algebra (kuCoeff R₀) (Polynomial ℚ) :=
    (Polynomial.mapRingHom (atPrimeToRat R₀ p)).toAlgebra
  rw [dualPolyMap, LinearMap.toAddMonoidHom_coe, TensorProduct.lift.tmul, Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply]
  change c.map (atPrimeToRat R₀ p) * (d.map (atPrimeToRat R₀ p) *
    (Polynomial.C (P i j) * Polynomial.X ^ (i + j))) = _
  rw [Polynomial.map_mul, mul_assoc]

private lemma dualPolyMap_kuGen_tmul (P : ℕ → ℕ → ℚ) (i j : ℕ) :
    dualPolyMap R₀ p P (kuGen R₀ (i + 1) ⊗ₜ[kuCoeff R₀] kuGen R₀ (j + 1)) =
      Polynomial.C (P i j) * Polynomial.X ^ (i + j) := by
  rw [kuGen_succ, kuGen_succ, dualPolyMap_single_tmul_single, one_mul, Polynomial.map_one, one_mul]

private lemma dualPolyMap_comm (P : ℕ → ℕ → ℚ) (z : kuFree R₀ ⊗[kuCoeff R₀] kuFree R₀) :
    dualPolyMap R₀ p (fun i j ↦ P j i) (TensorProduct.comm (kuCoeff R₀) _ _ z) =
      dualPolyMap R₀ p P z :=
  dualTensor_ind (R₀ := R₀) (Q := fun w ↦
    dualPolyMap R₀ p (fun i j ↦ P j i) (TensorProduct.comm (kuCoeff R₀) _ _ w) =
      dualPolyMap R₀ p P w) (by simp) (fun hx hy ↦ by simp only [map_add, hx, hy])
    (fun i j c d ↦ by
      rw [TensorProduct.comm_tmul, dualPolyMap_single_tmul_single, dualPolyMap_single_tmul_single,
        mul_comm d c, add_comm j i]) z

/-- Degree-$b$ rational functional `z ↦ (dualPolyMap R₀ p P z).coeff b`. -/
@[expose] noncomputable def dualEval (P : ℕ → ℕ → ℚ) (b : ℕ) :
    (kuFree R₀ ⊗[kuCoeff R₀] kuFree R₀) →+ ℚ :=
  (Polynomial.lcoeff ℚ b).toAddMonoidHom.comp (dualPolyMap R₀ p P)

theorem dualEval_apply (P : ℕ → ℕ → ℚ) (b : ℕ) (z : kuFree R₀ ⊗[kuCoeff R₀] kuFree R₀) :
    dualEval R₀ p P b z = (dualPolyMap R₀ p P z).coeff b := rfl

private lemma dualPolyMap_gysin_left_single (m : ℕ) (P : ℕ → ℕ → ℚ) (i j : ℕ) :
    dualPolyMap R₀ p P (gysinDiff R₀ p m (kuGen R₀ (i + 1)) ⊗ₜ[kuCoeff R₀] kuGen R₀ (j + 1)) =
      Polynomial.C (∑ t ∈ Finset.range (min (i + 1) (p ^ m)),
        ((p ^ m).choose (t + 1) : ℚ) * P (i - t) j) * Polynomial.X ^ (i + j) := by
  rw [gysinDiff_kuGen, TensorProduct.sum_tmul, map_sum]
  have hsub : ∀ t ∈ Finset.range (p ^ m),
      dualPolyMap R₀ p P (((((p ^ m).choose (t + 1) : ℕ) : kuCoeff R₀) •
        (((Polynomial.X : kuCoeff R₀) ^ t) • kuGen R₀ (i + 1 - t))) ⊗ₜ kuGen R₀ (j + 1)) =
      if t < i + 1 then
        Polynomial.C (((p ^ m).choose (t + 1) : ℚ) * P (i - t) j) * Polynomial.X ^ (i + j)
      else 0 := fun t _ ↦ by
    split_ifs with ht
    · rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', dualPolyMap_smul,
        dualPolyMap_smul, show i + 1 - t = (i - t) + 1 by omega, dualPolyMap_kuGen_tmul,
        Polynomial.map_natCast, Polynomial.map_pow, Polynomial.map_X, map_mul,
        ← Polynomial.C_eq_natCast]
      rw [show Polynomial.C ((p ^ m).choose (t + 1) : ℚ) * (Polynomial.X ^ t *
          (Polynomial.C (P (i - t) j) * Polynomial.X ^ (i - t + j))) =
        Polynomial.C ((p ^ m).choose (t + 1) : ℚ) * Polynomial.C (P (i - t) j) *
          (Polynomial.X ^ t * Polynomial.X ^ (i - t + j)) by ring,
        ← pow_add, show t + (i - t + j) = i + j by omega]
    · rw [Nat.sub_eq_zero_of_le (by omega), kuGen_zero, smul_zero, smul_zero,
        TensorProduct.zero_tmul, map_zero]
  rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter,
    show (Finset.range (p ^ m)).filter (· < i + 1) = Finset.range (min (i + 1) (p ^ m)) by
      ext; simp; tauto, map_sum, Finset.sum_mul]

private lemma isPIntegral_dualEval_left {m b : ℕ} (P : ℕ → ℕ → ℚ)
    (hL : ∀ i j, i + j ≤ b →
      IsPIntegral p (∑ t ∈ Finset.range (min (i + 1) (p ^ m)),
        ((p ^ m).choose (t + 1) : ℚ) * P (i - t) j))
    (z : kuFree R₀ ⊗[kuCoeff R₀] kuFree R₀) :
    IsPIntegral p (dualEval R₀ p P b ((gysinDiff R₀ p m).rTensor (kuFree R₀) z)) :=
  dualTensor_ind (R₀ := R₀) (Q := fun w ↦
    IsPIntegral p (dualEval R₀ p P b ((gysinDiff R₀ p m).rTensor (kuFree R₀) w)))
    (by rw [map_zero, map_zero]; exact isPIntegral_zero hp.out)
    (fun hx hy ↦ by rw [map_add, map_add]; exact isPIntegral_add hp.out hx hy)
    (fun i j c d ↦ by
      rw [dualEval_apply, LinearMap.rTensor_tmul,
        show Finsupp.single i c = c • kuGen R₀ (i + 1) by simp [kuGen_succ],
        show Finsupp.single j d = d • kuGen R₀ (j + 1) by simp [kuGen_succ],
        map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        dualPolyMap_smul, dualPolyMap_smul, dualPolyMap_gysin_left_single]
      set S := ∑ t ∈ Finset.range (min (i + 1) (p ^ m)),
        ((p ^ m).choose (t + 1) : ℚ) * P (i - t) j
      rw [show c.map (atPrimeToRat R₀ p) * (d.map (atPrimeToRat R₀ p) *
            (Polynomial.C S * Polynomial.X ^ (i + j))) =
          Polynomial.X ^ (i + j) * (Polynomial.C S * (c * d).map (atPrimeToRat R₀ p)) by
        rw [Polynomial.map_mul]; ring, Polynomial.coeff_X_pow_mul']
      split_ifs with hij
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
        exact isPIntegral_mul hp.out (hL i j hij) (isPIntegral_atPrimeToRat R₀ p _)
      · exact isPIntegral_zero hp.out) z

private lemma isPIntegral_dualEval_right {n b : ℕ} (P : ℕ → ℕ → ℚ)
    (hR : ∀ i j, i + j ≤ b →
      IsPIntegral p (∑ t ∈ Finset.range (min (j + 1) (p ^ n)),
        ((p ^ n).choose (t + 1) : ℚ) * P i (j - t)))
    (z : kuFree R₀ ⊗[kuCoeff R₀] kuFree R₀) :
    IsPIntegral p (dualEval R₀ p P b ((gysinDiff R₀ p n).lTensor (kuFree R₀) z)) := by
  have hcomm : TensorProduct.comm (kuCoeff R₀) _ _ ((gysinDiff R₀ p n).lTensor (kuFree R₀) z) =
      (gysinDiff R₀ p n).rTensor (kuFree R₀) (TensorProduct.comm (kuCoeff R₀) _ _ z) := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp | add _ _ hu hv => simp only [map_add, hu, hv]
  rw [dualEval_apply, ← dualPolyMap_comm R₀ p P, hcomm]
  exact isPIntegral_dualEval_left R₀ p (fun i j ↦ P j i)
    (fun i j hij ↦ hR j i (add_comm i j ▸ hij)) _

/-- Descended additive functional $F \otimes_{ku_*} ku_*(B\mathbb{Z}_{p^n}) \to
\mathbb{Q} / \mathbb{Z}_{(p)}$ under right $p$-integrality hypothesis `hR`. -/
noncomputable def dualQuotHom {n b : ℕ} (P : ℕ → ℕ → ℚ)
    (hR : ∀ i j, i + j ≤ b →
      IsPIntegral p (∑ t ∈ Finset.range (min (j + 1) (p ^ n)),
        ((p ^ n).choose (t + 1) : ℚ) * P i (j - t))) :
    kuTensor R₀ p n →+ ℚ ⧸ (pIntSubring p hp.out).toAddSubgroup :=
  AddMonoidHom.mk'
    (fun q ↦ Quotient.liftOn' (((gysinDiff R₀ p n).lTensorCokerEquiv (kuFree R₀)).symm q)
      (fun z ↦ (QuotientAddGroup.mk (dualEval R₀ p P b z) :
        ℚ ⧸ (pIntSubring p hp.out).toAddSubgroup))
      (fun a b' hab ↦ by
        rw [QuotientAddGroup.eq]
        rcases QuotientAddGroup.leftRel_apply.mp hab with ⟨z, hz⟩
        change IsPIntegral p (-dualEval R₀ p P b a + dualEval R₀ p P b b')
        rw [← map_neg, ← map_add, hz.symm]; exact isPIntegral_dualEval_right R₀ p P hR z))
    (fun x y ↦ by
      set eqv := (gysinDiff R₀ p n).lTensorCokerEquiv (kuFree R₀)
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (eqv.symm x)
      obtain ⟨b', hb'⟩ := Submodule.Quotient.mk_surjective _ (eqv.symm y)
      rw [map_add, ← ha, ← hb', ← Submodule.Quotient.mk_add]
      change QuotientAddGroup.mk (dualEval R₀ p P b (a + b')) =
        QuotientAddGroup.mk (dualEval R₀ p P b a) + QuotientAddGroup.mk (dualEval R₀ p P b b')
      rw [map_add, QuotientAddGroup.mk_add])

@[simp] theorem dualQuotHom_tmul_mk {n b : ℕ} (P : ℕ → ℕ → ℚ)
    (hR : ∀ i j, i + j ≤ b →
      IsPIntegral p (∑ t ∈ Finset.range (min (j + 1) (p ^ n)),
        ((p ^ n).choose (t + 1) : ℚ) * P i (j - t))) (x y : kuFree R₀) :
    dualQuotHom R₀ p P hR (x ⊗ₜ[kuCoeff R₀] Submodule.Quotient.mk y) =
      QuotientAddGroup.mk (dualEval R₀ p P b (x ⊗ₜ[kuCoeff R₀] y)) := by
  change Quotient.liftOn' (((gysinDiff R₀ p n).lTensorCokerEquiv (kuFree R₀)).symm
    (x ⊗ₜ[kuCoeff R₀] Submodule.Quotient.mk y)) _ _ = _
  rw [LinearMap.lTensorCokerEquiv_symm_tmul]; rfl

theorem isPIntegral_dualEval_of_mem_range_tensorDiff {m n b : ℕ} (P : ℕ → ℕ → ℚ)
    (hL : ∀ i j, i + j ≤ b →
      IsPIntegral p (∑ t ∈ Finset.range (min (i + 1) (p ^ m)),
        ((p ^ m).choose (t + 1) : ℚ) * P (i - t) j))
    (hR : ∀ i j, i + j ≤ b →
      IsPIntegral p (∑ t ∈ Finset.range (min (j + 1) (p ^ n)),
        ((p ^ n).choose (t + 1) : ℚ) * P i (j - t)))
    {x : kuFree R₀ ⊗[kuCoeff R₀] kuFree R₀}
    (hx : (LinearMap.range (gysinDiff R₀ p n)).mkQ.lTensor (kuFree R₀) x ∈
      LinearMap.range (tensorDiff R₀ p m n)) :
    IsPIntegral p (dualEval R₀ p P b x) := by
  rcases hx with ⟨y, hy⟩
  obtain ⟨y', rfl⟩ := LinearMap.lTensor_surjective (kuFree R₀) (Submodule.mkQ_surjective _) y
  have hcomm : ∀ w : kuFree R₀ ⊗[kuCoeff R₀] kuFree R₀,
      tensorDiff R₀ p m n ((LinearMap.range (gysinDiff R₀ p n)).mkQ.lTensor (kuFree R₀) w) =
      (LinearMap.range (gysinDiff R₀ p n)).mkQ.lTensor (kuFree R₀)
        ((gysinDiff R₀ p m).rTensor (kuFree R₀) w) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul _ _ => simp [tensorDiff_def] | add _ _ hu hv => simp only [map_add, hu, hv]
  have hker : x - (gysinDiff R₀ p m).rTensor (kuFree R₀) y' ∈
      LinearMap.ker ((LinearMap.range (gysinDiff R₀ p n)).mkQ.lTensor (kuFree R₀)) := by
    rw [LinearMap.mem_ker, map_sub, ← hcomm y', hy, sub_self]
  rw [LinearMap.ker_lTensor_range_mkQ] at hker; rcases hker with ⟨z', hz'⟩
  rw [show x = (gysinDiff R₀ p m).rTensor (kuFree R₀) y' +
      (gysinDiff R₀ p n).lTensor (kuFree R₀) z' by rw [hz']; abel, map_add]
  exact isPIntegral_add hp.out (isPIntegral_dualEval_left R₀ p P hL y')
    (isPIntegral_dualEval_right R₀ p P hR z')

theorem not_mem_range_tensorDiff_of_dualPoly_shifted {m n b a i₀ j₀ : ℕ} (P : ℕ → ℕ → ℚ)
    (hij : i₀ + j₀ ≤ b)
    (hL : ∀ i j, i + j ≤ b →
      IsPIntegral p (∑ t ∈ Finset.range (min (i + 1) (p ^ m)),
        ((p ^ m).choose (t + 1) : ℚ) * P (i - t) j))
    (hR : ∀ i j, i + j ≤ b →
      IsPIntegral p (∑ t ∈ Finset.range (min (j + 1) (p ^ n)),
        ((p ^ n).choose (t + 1) : ℚ) * P i (j - t)))
    (hneg : ¬ IsPIntegral p ((p : ℚ) ^ a * P i₀ j₀)) :
    (((p ^ a : ℕ) : kuCoeff R₀) * Polynomial.X ^ (b - i₀ - j₀)) •
        bracket R₀ p n (i₀ + 1) (j₀ + 1) ∉
      LinearMap.range (tensorDiff R₀ p m n) := by
  intro hmem
  set c : kuCoeff R₀ := ((p ^ a : ℕ) : kuCoeff R₀) * Polynomial.X ^ (b - i₀ - j₀)
  set x : kuFree R₀ ⊗[kuCoeff R₀] kuFree R₀ := c • (kuGen R₀ (i₀ + 1) ⊗ₜ kuGen R₀ (j₀ + 1))
  have hx_map : (LinearMap.range (gysinDiff R₀ p n)).mkQ.lTensor (kuFree R₀) x =
      c • bracket R₀ p n (i₀ + 1) (j₀ + 1) := by simp [x, bracket_def, kuCyclicGen_def]
  have hint := isPIntegral_dualEval_of_mem_range_tensorDiff R₀ p P hL hR (hx_map.symm ▸ hmem)
  have heval : dualEval R₀ p P b x = (p : ℚ) ^ a * P i₀ j₀ := by
    rw [dualEval_apply, dualPolyMap_smul, dualPolyMap_kuGen_tmul]
    have hcmap : c.map (atPrimeToRat R₀ p) =
        Polynomial.C ((p : ℚ) ^ a) * Polynomial.X ^ (b - i₀ - j₀) := by
      simp [c, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast, Nat.cast_pow]
    have hexp : b - i₀ - j₀ + (i₀ + j₀) = b := by omega
    have hpoly : Polynomial.C ((p : ℚ) ^ a) * Polynomial.X ^ (b - i₀ - j₀) *
        (Polynomial.C (P i₀ j₀) * Polynomial.X ^ (i₀ + j₀)) =
        Polynomial.C ((p : ℚ) ^ a * P i₀ j₀) * Polynomial.X ^ b := by
      calc _ = (Polynomial.C ((p : ℚ) ^ a) * Polynomial.C (P i₀ j₀)) *
            (Polynomial.X ^ (b - i₀ - j₀) * Polynomial.X ^ (i₀ + j₀)) := by ring
        _ = _ := by rw [← map_mul, ← pow_add, hexp]
    rw [hcmap, hpoly, Polynomial.coeff_C_mul_X_pow]; simp
  exact hneg (heval ▸ hint)

theorem not_mem_range_tensorDiff_of_dualPoly {m n b a : ℕ} (P : ℕ → ℕ → ℚ)
    (hL : ∀ i j, i + j ≤ b →
      IsPIntegral p (∑ t ∈ Finset.range (min (i + 1) (p ^ m)),
        ((p ^ m).choose (t + 1) : ℚ) * P (i - t) j))
    (hR : ∀ i j, i + j ≤ b →
      IsPIntegral p (∑ t ∈ Finset.range (min (j + 1) (p ^ n)),
        ((p ^ n).choose (t + 1) : ℚ) * P i (j - t)))
    (hneg : ¬ IsPIntegral p ((p : ℚ) ^ a * P 0 0)) :
    (((p ^ a : ℕ) : kuCoeff R₀) * Polynomial.X ^ b) • bracket R₀ p n 1 1 ∉
      LinearMap.range (tensorDiff R₀ p m n) := by
  simpa using not_mem_range_tensorDiff_of_dualPoly_shifted R₀ p (i₀ := 0) (j₀ := 0) P
    (Nat.zero_le b) hL hR hneg

end AtPrimeDual
end DualCriterion

/-! ### Section 2: Homogeneous degree-$N$ pieces, finiteness, and exact cardinalities -/
section HomogeneousDegree

private lemma r_smul_eq_C_smul (R₀ : Type u) [CommRing R₀] {M : Type*} [AddCommGroup M]
    [Module (kuCoeff R₀) M] [Module R₀ M] [IsScalarTower R₀ (kuCoeff R₀) M] (r : R₀) (x : M) :
    r • x = (Polynomial.C r : kuCoeff R₀) • x := by
  rw [← algebraMap_smul (kuCoeff R₀) r x]; rfl

variable (R₀ : Type u) [CommRing R₀]

private lemma coeff_map_shiftedBinom_eq_zero (p n t : ℕ)
    (ht : ((Polynomial.shiftedBinomPoly p n).map (Int.castRingHom R₀)).natDegree + 1 ≤ t) :
    (((p ^ n).choose (t + 1) : ℕ) : R₀) = 0 := by
  have h0 : ((Polynomial.shiftedBinomPoly p n).map (Int.castRingHom R₀)).coeff t = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simpa [Polynomial.coeff_map, Polynomial.coeff_shiftedBinomPoly] using h0

/-- Embedding `(Fin N → R₀) →ₗ[R₀] kuFree R₀`, sending $v_i \mapsto v_i X^{N-1-i}\alpha_{i+1}$. -/
noncomputable def embedDegFree (N : ℕ) : (Fin N → R₀) →ₗ[R₀] kuFree R₀ where
  toFun v := ∑ i : Fin N,
    (Polynomial.C (v i) * Polynomial.X ^ (N - 1 - i.1)) • kuGen R₀ (i.1 + 1)
  map_add' _ _ := by simp only [Pi.add_apply, map_add, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' r _ := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [r_smul_eq_C_smul R₀ r, mul_assoc, mul_smul]

private lemma embedDegFree_apply (N : ℕ) (v : Fin N → R₀) (k : ℕ) :
    embedDegFree R₀ N v k =
      if hk : k < N then Polynomial.C (v ⟨k, hk⟩) * Polynomial.X ^ (N - 1 - k) else 0 := by
  change (∑ i : Fin N,
    (Polynomial.C (v i) * Polynomial.X ^ (N - 1 - i.1)) • Finsupp.single i.1 1) k = _
  rw [Finset.sum_apply']; split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj; simp [show j.1 ≠ k from fun h ↦ hj (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ k by omega]

/-- Homogeneous degree-$N$ projection `kuFree R₀ →ₗ[R₀] (Fin N → R₀)`. -/
noncomputable def projDegFree (N : ℕ) : kuFree R₀ →ₗ[R₀] (Fin N → R₀) where
  toFun x i := (x i.1).coeff (N - 1 - i.1)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma projDegFree_comp_embedDegFree (N : ℕ) (v : Fin N → R₀) :
    projDegFree R₀ N (embedDegFree R₀ N v) = v := by
  ext i; simp [projDegFree, embedDegFree_apply, i.2]

/-- Upper-triangular degree-$N$ Gysin matrix `(Fin N → R₀) →ₗ[R₀] (Fin N → R₀)`. -/
noncomputable def gysinDegMap (p n N : ℕ) : (Fin N → R₀) →ₗ[R₀] (Fin N → R₀) where
  toFun v i := ∑ t ∈ Finset.range (N - i.1),
    if h : i.1 + t < N then (((p ^ n).choose (t + 1) : ℕ) : R₀) * v ⟨i.1 + t, h⟩ else 0
  map_add' _ _ := by
    ext; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma projDegFree_gysinDiff (p n N : ℕ) (x : kuFree R₀) :
    projDegFree R₀ N (gysinDiff R₀ p n x) = gysinDegMap R₀ p n N (projDegFree R₀ N x) := by
  ext i
  simp only [projDegFree, gysinDegMap, gysinDiff_def, polyOp_eq_polyOpR, LinearMap.coe_mk,
    AddHom.coe_mk, polyOpR_apply, Polynomial.finsetSum_coeff]
  have hterm : ∀ t : ℕ,
      (Polynomial.C (((Polynomial.shiftedBinomPoly p n).map (Int.castRingHom R₀)).coeff t) *
        Polynomial.X ^ t * x (i.1 + t)).coeff (N - 1 - i.1) =
      if _ : i.1 + t < N then
        (((p ^ n).choose (t + 1) : ℕ) : R₀) * (x (i.1 + t)).coeff (N - 1 - (i.1 + t)) else 0 :=
    fun t ↦ by
      rw [Polynomial.coeff_map, Polynomial.coeff_shiftedBinomPoly, map_natCast, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs <;> first | omega | (congr 2; omega) | rw [mul_zero]
  simp_rw [hterm]
  exact sum_range_eq_of_zero
    (fun t ht ↦ by split_ifs <;> simp [coeff_map_shiftedBinom_eq_zero R₀ p n t ht])
    (fun t ht ↦ by simp [show ¬ i.1 + t < N by omega])

private lemma gysinDiff_embedDegFree (p n N : ℕ) (v : Fin N → R₀) :
    gysinDiff R₀ p n (embedDegFree R₀ N v) = embedDegFree R₀ N (gysinDegMap R₀ p n N v) := by
  refine Finsupp.ext fun k ↦ ?_
  rw [gysinDiff_def, polyOp_eq_polyOpR, polyOpR_apply, embedDegFree_apply]
  have hterm : ∀ t : ℕ,
      Polynomial.C (((Polynomial.shiftedBinomPoly p n).map (Int.castRingHom R₀)).coeff t) *
        Polynomial.X ^ t * embedDegFree R₀ N v (k + t) =
      if hkt : k + t < N then
        Polynomial.C ((((p ^ n).choose (t + 1) : ℕ) : R₀) * v ⟨k + t, hkt⟩) *
          Polynomial.X ^ (N - 1 - k) else 0 := fun t ↦ by
    rw [embedDegFree_apply, Polynomial.coeff_map, Polynomial.coeff_shiftedBinomPoly, map_natCast]
    split_ifs with hkt
    · rw [map_mul, show N - 1 - k = t + (N - 1 - (k + t)) by omega, pow_add]; ring
    · simp
  simp_rw [hterm]
  rw [sum_range_eq_of_zero (b := N - k)
    (fun t ht ↦ by split_ifs <;> simp [coeff_map_shiftedBinom_eq_zero R₀ p n t ht])
    (fun t ht ↦ by simp [show ¬ k + t < N by omega])]
  split_ifs with hk
  · simp only [gysinDegMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  · simp [Nat.sub_eq_zero_of_le (show N ≤ k by omega)]

/-- The homogeneous degree-$N$ $R_0$-submodule of $ku_*(B\mathbb{Z}_{p^n})$. -/
noncomputable def kuCyclicDeg (p n N : ℕ) : Submodule R₀ (kuCyclic R₀ p n) :=
  Submodule.span R₀ (Set.range fun i : Fin N ↦
    ((Polynomial.X : kuCoeff R₀) ^ (N - (i.1 + 1))) • kuCyclicGen R₀ p n (i.1 + 1))

private lemma kuCyclicDeg_eq_range (p n N : ℕ) :
    kuCyclicDeg R₀ p n N =
      LinearMap.range (((LinearMap.range (gysinDiff R₀ p n)).mkQ.restrictScalars R₀).comp
        (embedDegFree R₀ N)) := by
  apply le_antisymm
  · rw [kuCyclicDeg, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    change Submodule.Quotient.mk (embedDegFree R₀ N (Pi.single i 1)) = _
    have hs : embedDegFree R₀ N (Pi.single i 1) =
        ((Polynomial.X : kuCoeff R₀) ^ (N - (i.1 + 1))) • kuGen R₀ (i.1 + 1) :=
      Finsupp.ext fun k ↦ by
        rw [embedDegFree_apply, kuGen_succ]; by_cases hki : k = i.1
        · subst hki; simp [i.2, Pi.single_eq_same, show N - 1 - i.1 = N - (i.1 + 1) by omega]
        · split_ifs with hk
          · have hne : (⟨k, hk⟩ : Fin N) ≠ i := fun h ↦ hki (congrArg Fin.val h)
            simp [Pi.single_eq_of_ne hne, Ne.symm hki]
          · simp [Ne.symm hki]
    rw [hs]; rfl
  · rintro _ ⟨v, rfl⟩
    change Submodule.Quotient.mk (embedDegFree R₀ N v) ∈ kuCyclicDeg R₀ p n N
    have hsum : Submodule.Quotient.mk (embedDegFree R₀ N v) =
        ∑ i : Fin N, v i • (((Polynomial.X : kuCoeff R₀) ^ (N - (i.1 + 1))) •
          kuCyclicGen R₀ p n (i.1 + 1)) := by
      rw [← Submodule.mkQ_apply]; simp only [embedDegFree, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [r_smul_eq_C_smul R₀ (v i), show N - (i.1 + 1) = N - 1 - i.1 by omega, mul_smul]; rfl
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Canonical $R_0$-linear equivalence between `kuCyclicDeg` and the upper-triangular cokernel. -/
noncomputable def kuCyclicDegEquiv (p n N : ℕ) :
    kuCyclicDeg R₀ p n N ≃ₗ[R₀] (Fin N → R₀) ⧸ LinearMap.range (gysinDegMap R₀ p n N) := by
  let f := ((LinearMap.range (gysinDiff R₀ p n)).mkQ.restrictScalars R₀).comp (embedDegFree R₀ N)
  have hker : LinearMap.ker f = LinearMap.range (gysinDegMap R₀ p n N) := by
    ext v; simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨projDegFree R₀ N x, by
        rw [← projDegFree_gysinDiff, hx, projDegFree_comp_embedDegFree]⟩,
      fun ⟨w, hw⟩ ↦ ⟨embedDegFree R₀ N w, by rw [gysinDiff_embedDegFree, hw]⟩⟩
  exact ((LinearEquiv.ofEq _ _ (kuCyclicDeg_eq_range R₀ p n N)).trans
    f.quotKerEquivRange.symm).trans (Submodule.quotEquivOfEq _ _ hker)

private lemma gysinDegMap_last (p n N : ℕ) (v : Fin (N + 1) → R₀) :
    gysinDegMap R₀ p n (N + 1) v (Fin.last N) = ((p ^ n : ℕ) : R₀) * v (Fin.last N) := by
  simp [gysinDegMap, Fin.last]

private lemma gysinDegMap_snoc (p n N : ℕ) (w : Fin N → R₀) :
    gysinDegMap R₀ p n (N + 1) (Fin.snoc (α := fun _ ↦ R₀) w 0) =
      Fin.snoc (α := fun _ ↦ R₀) (gysinDegMap R₀ p n N w) 0 := by
  ext i
  refine Fin.lastCases (by rw [gysinDegMap_last, Fin.snoc_last, Fin.snoc_last, mul_zero])
    (fun j ↦ ?_) i
  simp only [gysinDegMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Fin.val_castSucc]
  rw [show N + 1 - j.1 = (N - j.1) + 1 by omega, Finset.sum_range_succ]
  have hlt : j.1 + (N - j.1) < N + 1 := by omega
  have hlast : (⟨j.1 + (N - j.1), hlt⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simp)
  simp only [hlt, ↓reduceDIte]; rw [hlast, Fin.snoc_last, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' : j.1 + t < N := by have := Finset.mem_range.mp ht; omega
  have h1 : j.1 + t < N + 1 := by omega
  simp only [h1, ht', ↓reduceDIte]
  rw [show (⟨j.1 + t, h1⟩ : Fin (N + 1)) = Fin.castSucc ⟨j.1 + t, ht'⟩ from rfl, Fin.snoc_castSucc]

private lemma snoc_eq_of_last_zero {k : ℕ} {v : Fin (k + 1) → R₀} (hv : v (Fin.last k) = 0) :
    Fin.snoc (α := fun _ ↦ R₀) (fun j ↦ v (Fin.castSucc j)) 0 = v := by
  ext i; exact Fin.lastCases (by simpa [Fin.snoc_last] using hv.symm) (fun _ ↦ by simp) i

/-- Finiteness and exact cardinality $\lvert ku_*(B\mathbb{Z}_{p^n})_N \rvert = (p^n)^N$. -/
theorem finite_and_natCard_kuCyclicDeg {p : ℕ} [hp : Fact p.Prime] [Algebra ℤ R₀]
    [IsLocalization.AtPrime R₀ (Ideal.span {(p : ℤ)})] (n N : ℕ) :
    Finite (kuCyclicDeg R₀ p n N) ∧ Nat.card (kuCyclicDeg R₀ p n N) = (p ^ n) ^ N := by
  have _ : IsDomain R₀ := IsLocalization.AtPrime.isDomain_of_int_span_prime (p := p) R₀
  have hpn_ne : ((p ^ n : ℕ) : R₀) ≠ 0 := fun h0 ↦
    pow_ne_zero n hp.out.ne_zero (Int.ofNat.inj <|
      IsLocalization.AtPrime.intCast_injective (p := p) R₀ (by simpa using h0))
  have _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  suffices hQ : ∀ k : ℕ,
      Finite ((Fin k → R₀) ⧸ LinearMap.range (gysinDegMap R₀ p n k)) ∧
        Nat.card ((Fin k → R₀) ⧸ LinearMap.range (gysinDegMap R₀ p n k)) = (p ^ n) ^ k by
    obtain ⟨hf, hc⟩ := hQ N
    exact ⟨(Equiv.finite_iff (kuCyclicDegEquiv R₀ p n N).toEquiv).mpr hf,
      (Nat.card_congr (kuCyclicDegEquiv R₀ p n N).toEquiv).trans hc⟩
  intro k; induction k with
  | zero => exact ⟨inferInstance, by
      rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩, pow_zero]⟩
  | succ k ih =>
    set Qk := (Fin k → R₀) ⧸ LinearMap.range (gysinDegMap R₀ p n k)
    set Qk1 := (Fin (k + 1) → R₀) ⧸ LinearMap.range (gysinDegMap R₀ p n (k + 1))
    set I := Ideal.span {((p ^ n : ℕ) : R₀)}
    let snocLin : (Fin k → R₀) →ₗ[R₀] (Fin (k + 1) → R₀) :=
      { toFun := fun u ↦ Fin.snoc (α := fun _ ↦ R₀) u 0
        map_add' := fun _ _ ↦ by ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
        map_smul' := fun _ _ ↦ by ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i }
    let ι : Qk →ₗ[R₀] Qk1 := Submodule.mapQ _ _ snocLin (by
      rintro _ ⟨w, rfl⟩; exact ⟨Fin.snoc (α := fun _ ↦ R₀) w 0, gysinDegMap_snoc R₀ p n k w⟩)
    have hι_inj : Function.Injective ι := by
      rw [injective_iff_map_eq_zero]; intro q hq
      induction q using Submodule.Quotient.induction_on with
      | _ u =>
        rw [Submodule.Quotient.mk_eq_zero]
        change Submodule.Quotient.mk (Fin.snoc (α := fun _ ↦ R₀) u 0) = 0 at hq
        rw [Submodule.Quotient.mk_eq_zero] at hq; rcases hq with ⟨w, hw⟩
        have hw0 : w (Fin.last k) = 0 := (mul_eq_zero.mp (by
          have := congrFun hw (Fin.last k); rwa [gysinDegMap_last, Fin.snoc_last] at this))
          |>.resolve_left hpn_ne
        rw [← snoc_eq_of_last_zero R₀ hw0, gysinDegMap_snoc] at hw
        exact ⟨fun j ↦ w (Fin.castSucc j), by ext j; simpa using congrFun hw (Fin.castSucc j)⟩
    let π : Qk1 →ₗ[R₀] (R₀ ⧸ I) :=
      Submodule.liftQ _ (I.mkQ.comp (LinearMap.proj (Fin.last k))) (by
        rintro _ ⟨w, rfl⟩
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply, gysinDegMap_last,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Ideal.mem_span_singleton.mpr ⟨w (Fin.last k), rfl⟩)
    have hπ_surj : Function.Surjective π := fun y ↦ by
      induction y using Submodule.Quotient.induction_on with
      | _ r =>
        refine ⟨Submodule.Quotient.mk (Fin.snoc (α := fun _ ↦ R₀) 0 r), ?_⟩
        change Submodule.Quotient.mk (Fin.snoc (α := fun _ ↦ R₀) 0 r (Fin.last k)) = _
        rw [Fin.snoc_last]
    have hker_π : LinearMap.ker π = LinearMap.range ι := by
      apply le_antisymm
      · intro q hq; induction q using Submodule.Quotient.induction_on with
        | _ v =>
          change Ideal.Quotient.mk I (v (Fin.last k)) = 0 at hq
          rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq) with ⟨c, hc⟩
          set w : Fin (k + 1) → R₀ := Fin.snoc (α := fun _ ↦ R₀) 0 c
          set diff := v - gysinDegMap R₀ p n (k + 1) w
          have hd0 : diff (Fin.last k) = 0 := by
            simp [diff, w, gysinDegMap_last, Fin.snoc_last, hc]
          refine ⟨Submodule.Quotient.mk (fun j ↦ diff (Fin.castSucc j)), ?_⟩
          change Submodule.Quotient.mk
            (Fin.snoc (α := fun _ ↦ R₀) (fun j ↦ diff (Fin.castSucc j)) 0) = _
          rw [snoc_eq_of_last_zero R₀ hd0, Submodule.Quotient.eq]; exact ⟨-w, by simp [diff]⟩
      · rintro _ ⟨q, rfl⟩; induction q using Submodule.Quotient.induction_on with
        | _ u =>
          change Ideal.Quotient.mk I (Fin.snoc (α := fun _ ↦ R₀) u 0 (Fin.last k)) = 0
          rw [Fin.snoc_last, map_zero]
    have eQuot : (Qk1 ⧸ LinearMap.range ι) ≃ₗ[R₀] (R₀ ⧸ I) :=
      (Submodule.quotEquivOfEq _ _ hker_π.symm).trans (π.quotKerEquivOfSurjective hπ_surj)
    have eZMod := IsLocalization.AtPrime.quotientSpanPrimePowEquivZMod R₀ p n
    have eSub : LinearMap.range ι ≃ₗ[R₀] Qk := (LinearEquiv.ofInjective ι hι_inj).symm
    have _ : Finite (Qk1 ⧸ (LinearMap.range ι).toAddSubgroup) :=
      (Equiv.finite_iff (eQuot.toEquiv.trans eZMod.toEquiv)).mpr inferInstance
    have _ : Finite ↥(LinearMap.range ι).toAddSubgroup := (Equiv.finite_iff eSub.toEquiv).mpr ih.1
    exact ⟨(Equiv.finite_iff (AddSubgroup.addGroupEquivQuotientProdAddSubgroup
        (s := (LinearMap.range ι).toAddSubgroup) : Qk1 ≃ _)).mpr inferInstance, by
      rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.range ι),
        (Nat.card_congr eSub.toEquiv).trans ih.2,
        (Nat.card_congr (eQuot.toEquiv.trans eZMod.toEquiv)).trans (Nat.card_zmod (p ^ n)),
        pow_succ]⟩

theorem finite_kuCyclicDeg {p : ℕ} [Fact p.Prime] [Algebra ℤ R₀]
    [IsLocalization.AtPrime R₀ (Ideal.span {(p : ℤ)})] (n N : ℕ) :
    Finite (kuCyclicDeg R₀ p n N) := (finite_and_natCard_kuCyclicDeg R₀ n N).1

theorem natCard_kuCyclicDeg {p : ℕ} [Fact p.Prime] [Algebra ℤ R₀]
    [IsLocalization.AtPrime R₀ (Ideal.span {(p : ℤ)})] (n N : ℕ) :
    Nat.card (kuCyclicDeg R₀ p n N) = (p ^ n) ^ N := (finite_and_natCard_kuCyclicDeg R₀ n N).2

/-- Homogeneous degree-$N$ $R_0$-submodule of $F \otimes_{ku_*} ku_*(B\mathbb{Z}_{p^n})$. -/
noncomputable def kuTensorDeg (p n N : ℕ) : Submodule R₀ (kuTensor R₀ p n) :=
  Submodule.span R₀ {z : kuTensor R₀ p n | ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ N ∧
    z = ((Polynomial.X : kuCoeff R₀) ^ (N - a - b)) • bracket R₀ p n a b}

theorem tensorDiff_mem_kuTensorDeg (p m n N : ℕ) {z : kuTensor R₀ p n}
    (hz : z ∈ kuTensorDeg R₀ p n N) : tensorDiff R₀ p m n z ∈ kuTensorDeg R₀ p n N := by
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [r_smul_eq_C_smul R₀ r, map_smul, ← r_smul_eq_C_smul R₀ r]; exact Submodule.smul_mem _ r hx
  | mem _ hx =>
    rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
    rw [map_smul, tensorDiff_bracket, Finset.smul_sum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    by_cases hta : a ≤ t
    · rw [Nat.sub_eq_zero_of_le hta, bracket_zero_left, smul_zero, smul_zero, smul_zero]
      exact Submodule.zero_mem _
    · rw [smul_comm ((Polynomial.X : kuCoeff R₀) ^ (N - a - b)),
        smul_smul ((Polynomial.X : kuCoeff R₀) ^ (N - a - b)), ← pow_add,
        show N - a - b + t = N - (a - t) - b by omega,
        ← Polynomial.C_eq_natCast, ← r_smul_eq_C_smul R₀]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a - t, b, by omega, hb, by omega, rfl⟩)

/-- Restriction of $\partial_m \otimes \mathrm{id}$ to `kuTensorDeg R₀ p n N`. -/
noncomputable def tensorDiffDeg (p m n N : ℕ) :
    kuTensorDeg R₀ p n N →ₗ[R₀] kuTensorDeg R₀ p n N :=
  ((tensorDiff R₀ p m n).restrictScalars R₀).restrict
    fun _ hz ↦ tensorDiff_mem_kuTensorDeg R₀ p m n N hz

/-- Canonical $R_0$-linear equivalence
`kuTensorDeg R₀ p n N ≃ₗ[R₀] (a : Fin (N - 1)) → kuCyclicDeg R₀ p n (N - 1 - a.1)`. -/
noncomputable def kuTensorDegEquiv (p n N : ℕ) :
    kuTensorDeg R₀ p n N ≃ₗ[R₀] (a : Fin (N - 1)) → kuCyclicDeg R₀ p n (N - 1 - a.1) := by
  let e := TensorProduct.finsuppScalarLeft (kuCoeff R₀) (kuCyclic R₀ p n) ℕ
  let eR : kuTensor R₀ p n ≃ₗ[R₀] (ℕ →₀ kuCyclic R₀ p n) := e.restrictScalars R₀
  have he_brk : ∀ (c : kuCoeff R₀) (a₀ b k : ℕ), 1 ≤ a₀ →
      e (c • bracket R₀ p n a₀ b) k =
        if a₀ - 1 = k then c • kuCyclicGen R₀ p n b else 0 := fun c a₀ b k ha₀ ↦ by
    rw [map_smul, Finsupp.smul_apply, bracket_def, kuGen_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    simp only [e, TensorProduct.finsuppScalarLeft_apply_tmul_apply, Finsupp.single_apply]
    split_ifs <;> simp
  have hmem_to : ∀ z ∈ kuTensorDeg R₀ p n N, ∀ a : Fin (N - 1),
      eR z a.1 ∈ kuCyclicDeg R₀ p n (N - 1 - a.1) := fun z hz a ↦ by
    induction hz using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hx hy => simp only [map_add, Finsupp.add_apply]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul, Finsupp.smul_apply]; exact Submodule.smul_mem _ r hx
    | mem _ hx =>
      rcases hx with ⟨a₀, b, ha₀, hb, hab, rfl⟩
      change e _ a.1 ∈ _; rw [he_brk _ a₀ b a.1 ha₀]; split_ifs with haeq
      · have hsp : ((Polynomial.X : kuCoeff R₀) ^ (N - 1 - a.1 - (b - 1 + 1))) •
            kuCyclicGen R₀ p n (b - 1 + 1) ∈ kuCyclicDeg R₀ p n (N - 1 - a.1) :=
          Submodule.subset_span ⟨⟨b - 1, by omega⟩, rfl⟩
        rwa [show b - 1 + 1 = b by omega, show N - 1 - a.1 - b = N - a₀ - b by omega] at hsp
      · exact Submodule.zero_mem _
  have hmem_inv : ∀ (a : Fin (N - 1)) (y : kuCyclic R₀ p n),
      y ∈ kuCyclicDeg R₀ p n (N - 1 - a.1) →
      kuGen R₀ (a.1 + 1) ⊗ₜ[kuCoeff R₀] y ∈ kuTensorDeg R₀ p n N := fun a y hy ↦ by
    induction hy using Submodule.span_induction with
    | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy
    | smul r _ _ hx =>
      rw [r_smul_eq_C_smul R₀ r, TensorProduct.tmul_smul, ← r_smul_eq_C_smul R₀ r]
      exact Submodule.smul_mem _ r hx
    | mem _ hx =>
      rcases hx with ⟨i, rfl⟩; rw [TensorProduct.tmul_smul]
      exact Submodule.subset_span ⟨a.1 + 1, i.1 + 1, by omega, by omega, by omega, by
        simp only [bracket_def, show N - (a.1 + 1) - (i.1 + 1) =
          N - 1 - a.1 - (i.1 + 1) by omega]⟩
  let toFun : kuTensorDeg R₀ p n N →ₗ[R₀]
      ((a : Fin (N - 1)) → kuCyclicDeg R₀ p n (N - 1 - a.1)) :=
    { toFun := fun z a ↦ ⟨eR z.1 a.1, hmem_to z.1 z.2 a⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let invFun : ((a : Fin (N - 1)) → kuCyclicDeg R₀ p n (N - 1 - a.1)) →ₗ[R₀]
      kuTensorDeg R₀ p n N :=
    { toFun := fun f ↦ ⟨∑ a : Fin (N - 1), kuGen R₀ (a.1 + 1) ⊗ₜ (f a).1,
        Submodule.sum_mem _ fun a _ ↦ hmem_inv a (f a).1 (f a).2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [TensorProduct.tmul_add, Finset.sum_add_distrib])
      map_smul' := fun r f ↦ Subtype.ext (by
        simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [r_smul_eq_C_smul R₀ r, TensorProduct.tmul_smul, ← r_smul_eq_C_smul R₀ r]) }
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · refine LinearMap.ext fun f ↦ funext fun a ↦ Subtype.ext ?_
    change e (∑ a' : Fin (N - 1), kuGen R₀ (a'.1 + 1) ⊗ₜ (f a').1) a.1 = (f a).1
    rw [map_sum, Finset.sum_apply', Finset.sum_eq_single a]
    · simp [e, kuGen_succ]
    · intro a' _ hne; simp [e, kuGen_succ, show a'.1 ≠ a.1 from fun h ↦ hne (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ a) h
  · refine LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext ?_
    change ∑ a : Fin (N - 1), kuGen R₀ (a.1 + 1) ⊗ₜ (eR z a.1) = z
    induction hz using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hx hy =>
      simp only [map_add, Finsupp.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
    | smul r x _ hx =>
      simp_rw [map_smul, Finsupp.smul_apply, r_smul_eq_C_smul R₀ r, TensorProduct.tmul_smul,
        ← Finset.smul_sum, hx]
    | mem _ hx =>
      rcases hx with ⟨a₀, b, ha₀, hb, hab, rfl⟩
      rw [Finset.sum_eq_single ⟨a₀ - 1, by omega⟩]
      · change kuGen R₀ (a₀ - 1 + 1) ⊗ₜ (e _ (a₀ - 1)) = _
        rw [he_brk _ a₀ b (a₀ - 1) ha₀, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          show a₀ - 1 + 1 = a₀ by omega, TensorProduct.tmul_smul, bracket_def]
      · intro a' _ hne
        change kuGen R₀ (a'.1 + 1) ⊗ₜ (e _ a'.1) = 0
        rw [he_brk _ a₀ b a'.1 ha₀, ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hne,
          TensorProduct.tmul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma sum_fin_sub_eq_choose_two (N : ℕ) :
    ∑ a : Fin (N - 1), (N - 1 - a.1) = N.choose 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero => simp
    | succ N =>
      rw [show N + 1 + 1 - 1 = N + 1 by omega, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ,
        show ∀ x : Fin N, N + 1 - (x.1 + 1) = N - x.1 by intro x; omega]
      rw [show ∑ a : Fin N, (N - a.1) = (N + 1).choose 2 by simpa [Nat.add_sub_cancel] using ih,
        Nat.choose_succ_succ (N + 1) 1, Nat.choose_one_right, add_comm]

theorem finite_kuTensorDeg {p : ℕ} [Fact p.Prime] [Algebra ℤ R₀]
    [IsLocalization.AtPrime R₀ (Ideal.span {(p : ℤ)})] (n N : ℕ) :
    Finite (kuTensorDeg R₀ p n N) := by
  have _ : ∀ a : Fin (N - 1), Finite (kuCyclicDeg R₀ p n (N - 1 - a.1)) :=
    fun a ↦ finite_kuCyclicDeg R₀ n (N - 1 - a.1)
  exact (Equiv.finite_iff (kuTensorDegEquiv R₀ p n N).toEquiv).mpr inferInstance

theorem natCard_kuTensorDeg {p : ℕ} [Fact p.Prime] [Algebra ℤ R₀]
    [IsLocalization.AtPrime R₀ (Ideal.span {(p : ℤ)})] (n N : ℕ) :
    Nat.card (kuTensorDeg R₀ p n N) = (p ^ n) ^ (N.choose 2) := by
  have _ : ∀ a : Fin (N - 1), Finite (kuCyclicDeg R₀ p n (N - 1 - a.1)) :=
    fun a ↦ finite_kuCyclicDeg R₀ n (N - 1 - a.1)
  rw [Nat.card_congr (kuTensorDegEquiv R₀ p n N).toEquiv, Nat.card_pi]
  simp_rw [natCard_kuCyclicDeg R₀ n]
  rw [Finset.prod_pow_eq_pow_sum, sum_fin_sub_eq_choose_two]

end HomogeneousDegree

/-! ### Section 3: Nontriviality of homogeneous degree pieces -/
section Nontriviality

variable (R₀ : Type u) [CommRing R₀]

private lemma one_lt_pow_of_one_lt {a k : ℕ} (ha : 1 < a) (hk : 1 ≤ k) : 1 < a ^ k := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [pow_succ]
    have hpos : 1 ≤ a ^ k' := Nat.pos_of_ne_zero (pow_ne_zero k' (by omega))
    exact Nat.lt_of_lt_of_le (by rw [one_mul]; exact ha) (Nat.mul_le_mul_right a hpos)

/-- For any prime $p$, $1 \le n$, and $1 \le N$, the degree-$N$ piece
$ku_*(B\mathbb{Z}_{p^n})_N$ is nontrivial. -/
theorem nontrivial_kuCyclicDeg {p : ℕ} [hp : Fact p.Prime] [Algebra ℤ R₀]
    [IsLocalization.AtPrime R₀ (Ideal.span {(p : ℤ)})] {n N : ℕ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) :
    Nontrivial (kuCyclicDeg R₀ p n N) := by
  have _ : Finite (kuCyclicDeg R₀ p n N) := finite_kuCyclicDeg R₀ n N
  refine Finite.one_lt_card_iff_nontrivial.mp ?_
  rw [natCard_kuCyclicDeg R₀ n N]
  exact one_lt_pow_of_one_lt (one_lt_pow_of_one_lt hp.out.one_lt hn) hN

/-- For any prime $p$ and $1 \le n$, $ku_*(B\mathbb{Z}_{p^n})$ is nontrivial. -/
theorem nontrivial_kuCyclic {p : ℕ} [Fact p.Prime] [Algebra ℤ R₀]
    [IsLocalization.AtPrime R₀ (Ideal.span {(p : ℤ)})] {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (kuCyclic R₀ p n) := by
  obtain ⟨x, y, hxy⟩ := nontrivial_kuCyclicDeg R₀ (p := p) hn (N := 1) le_rfl
  exact ⟨x.1, y.1, fun h ↦ hxy (Subtype.ext h)⟩

/-- For any prime $p$, $1 \le n$, and $2 \le N$, the degree-$N$ tensor piece
$(F \otimes_{ku_*} ku_*(B\mathbb{Z}_{p^n}))_N$ is nontrivial. -/
theorem nontrivial_kuTensorDeg {p : ℕ} [hp : Fact p.Prime] [Algebra ℤ R₀]
    [IsLocalization.AtPrime R₀ (Ideal.span {(p : ℤ)})] {n N : ℕ}
    (hn : 1 ≤ n) (hN : 2 ≤ N) :
    Nontrivial (kuTensorDeg R₀ p n N) := by
  have _ : Finite (kuTensorDeg R₀ p n N) := finite_kuTensorDeg R₀ n N
  refine Finite.one_lt_card_iff_nontrivial.mp ?_
  rw [natCard_kuTensorDeg R₀ n N]
  have hch : 1 ≤ N.choose 2 := by
    cases N with
    | zero => omega
    | succ N' =>
      cases N' with
      | zero => omega
      | succ N'' =>
        rw [Nat.choose_succ_succ (N'' + 1) 1, Nat.choose_one_right]
        omega
  exact one_lt_pow_of_one_lt (one_lt_pow_of_one_lt hp.out.one_lt hn) hch

/-- For any prime $p$ and $1 \le n$, $F \otimes_{ku_*} ku_*(B\mathbb{Z}_{p^n})$
is nontrivial. -/
theorem nontrivial_kuTensor {p : ℕ} [Fact p.Prime] [Algebra ℤ R₀]
    [IsLocalization.AtPrime R₀ (Ideal.span {(p : ℤ)})] {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (kuTensor R₀ p n) := by
  obtain ⟨x, y, hxy⟩ := nontrivial_kuTensorDeg R₀ (p := p) hn (N := 2) le_rfl
  exact ⟨x.1, y.1, fun h ↦ hxy (Subtype.ext h)⟩

end Nontriviality

end PaperLib.AlgebraicTopology.CyclicGysin
