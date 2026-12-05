module

public import PaperLib.Analysis.VonNeumannAlgebra.TypeClasses
public import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection

import PaperLib.Analysis.VonNeumannAlgebra.UnitaryReducingHalving
import PaperLib.Analysis.OperatorAlgebraClassification.AbelianCorner
import PaperLib.Analysis.OperatorAlgebraClassification.NormalTrace

/-!
# Fillmore's Four-Symmetries Factorization Theorem

Proves (under standard Lean axioms) Fillmore's theorem (P. A. Fillmore, *On products of symmetries*,
Canad. J. Math. 18 (1966), 897–900): every unitary operator in a properly infinite concrete von
Neumann algebra is a product of four symmetries (self-adjoint unitaries).

## Main results

* `PaperLib.VonNeumannAlgebra.exists_four_symmetries_of_isProperlyInfinite`: every unitary in a
  properly infinite concrete von Neumann algebra is a product of four self-adjoint unitaries.

## References

* P. A. Fillmore, *On products of symmetries*, Canad. J. Math. 18 (1966), 897–900.
-/

open scoped ComplexOrder InnerProductSpace
open TauCeti StarProjection

namespace PaperLib.VonNeumannAlgebra

open _root_.VonNeumannAlgebra

public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local infix:50 " ≤ₚ " => ProjLe

private abbrev IsP {M : VonNeumannAlgebra H} (p : M) := IsStarProjection p

section LocalHelpers

variable {M : VonNeumannAlgebra H}
private lemma pIdem {p : M} (hp : IsP p) : p * p = p := hp.isIdempotentElem.eq

private lemma pStar {p : M} (hp : IsP p) : star p = p := hp.isSelfAdjoint.star_eq

private lemma supP {ι : Type*} (p : ι → M) : IsP (projSupFamily p) :=
  isStarProjection_projSupFamily p

private lemma leSup {ι : Type*} (p : ι → M) (hp : ∀ i, IsP (p i)) (i : ι) :
    p i ≤ₚ projSupFamily p := projLe_projSupFamily p hp i

private lemma supLe {ι : Type*} {p : ι → M} {q : M} (hp : ∀ i, IsP (p i))
    (hq : IsP q) (h : ∀ i, p i ≤ₚ q) : projSupFamily p ≤ₚ q :=
  projSupFamily_projLe hp hq h

private lemma orthSymm {p q : M} (hp : IsP p) (hq : IsP q)
    (h : p * q = 0) : q * p = 0 := mul_eq_zero_symm_of_isStarProjection hp hq h

private lemma pAddL {p q : M} (hp : IsP p) (h : p * q = 0) : p ≤ₚ p + q :=
  projLe_iff.mpr <| by rw [mul_add, pIdem hp, h, add_zero]

private lemma pAddR {p q : M} (hp : IsP p) (hq : IsP q) (h : p * q = 0) : q ≤ₚ p + q :=
  projLe_iff.mpr <| by rw [mul_add, orthSymm hp hq h, pIdem hq, zero_add]

private lemma pAddLe {p q r : M} (hp : p ≤ₚ r) (hq : q ≤ₚ r) : p + q ≤ₚ r :=
  projLe_iff.mpr <| by rw [add_mul, hp.mul_eq, hq.mul_eq]

private lemma commStar {U x : M} (hU : U ∈ unitary M) (h : Commute U x) : Commute (star U) x := by
  rw [Unitary.mem_iff] at hU; change star U * x = x * star U
  calc star U * x = (star U * x) * (U * star U) := by rw [hU.2, mul_one]
    _ = star U * (x * U) * star U := by simp only [mul_assoc]
    _ = star U * (U * x) * star U := by rw [h.eq]
    _ = x * star U := by rw [← mul_assoc (star U), hU.1, one_mul]

end LocalHelpers

/-! ### Section 5: Alternating Four-Symmetries Factorization -/

section FourSymmetries

variable {M : VonNeumannAlgebra H}
private lemma eqOfMulOrthProj {p : ℕ → M} (hp : ∀ k, IsP (p k))
    (hpo : ∀ i j, i ≠ j → p i * p j = 0) (hps : projSupFamily p = 1) {A B : M}
    (h : ∀ k, A * p k = B * p k) : A = B := by
  apply Subtype.ext; ext x
  have hs := projSupFamily_hasSum_of_pairwise_mul_eq_zero p hp hpo x; rw [hps] at hs
  have h1 := hs.map A.1.toAddMonoidHom A.1.continuous
  have h2 : HasSum (fun k ↦ B.1 ((p k).1 x)) (B.1 ((1 : M).1 x)) :=
    hs.map B.1.toAddMonoidHom B.1.continuous
  have h1' : HasSum (fun k ↦ B.1 ((p k).1 x)) (A.1 ((1 : M).1 x)) := by
    convert h1 using 1
    · ext k; exact (DFunLike.congr_fun (congrArg Subtype.val (h k)) x).symm
    · rfl
  simpa only [OneMemClass.coe_one, one_apply_eq_self] using h1'.unique h2

private lemma existsSymmSotSum {p v : ℕ → M} (hp : ∀ k, IsP (p k))
    (hpo : ∀ i j, i ≠ j → p i * p j = 0) (hps : projSupFamily p = 1)
    (hvsa : ∀ k, IsSelfAdjoint (v k)) (hvsq : ∀ k, v k * v k = p k) :
    ∃ S : M, S ∈ unitary M ∧ IsSelfAdjoint S ∧ ∀ k, S * p k = v k := by
  have hvs (k : ℕ) : star (v k) * v k = p k := by rw [(hvsa k).star_eq, hvsq k]
  have hvr (k : ℕ) : v k * star (v k) = p k := by rw [(hvsa k).star_eq, hvsq k]
  obtain ⟨S, -, hSsum, hSsrc, hSrng⟩ := exists_sotSum_indexed_partialIsometry v
    (fun k ↦ isPartialIsometry_of_isStarProjection_star_mul_self (hvs k ▸ hp k))
    fun i j h ↦ by rw [hvs i, hvs j, hvr i, hvr j]; exact ⟨hpo i j h, hpo i j h⟩
  rw [show (fun k ↦ star (v k) * v k) = p from funext hvs, hps] at hSsrc
  rw [show (fun k ↦ v k * star (v k)) = p from funext hvr, hps] at hSrng
  have hvp (j k : ℕ) : v j * p k = if j = k then v j else 0 := by
    split_ifs with hjk
    · subst hjk; refine (sub_eq_zero.mp (star_mul_self_eq_zero.mp ?_)).symm
      rw [star_sub, star_mul, pStar (hp j), mul_sub, sub_mul, sub_mul, mul_assoc (p j),
        ← mul_assoc (star (v j)), mul_assoc (p j), ← mul_assoc (star (v j)), hvs j]
      simp only [pIdem (hp j), sub_self]
    · exact star_mul_self_eq_zero.mp <| by
        rw [star_mul, pStar (hp k), mul_assoc (p k), ← mul_assoc (star (v j)), hvs j, ← mul_assoc,
          hpo k j (Ne.symm hjk), zero_mul]
  have hSp (k : ℕ) : S * p k = v k := by
    apply Subtype.ext; ext x; refine (hSsum ((p k).1 x)).unique ?_
    convert hasSum_ite_eq k ((v k).1 x) using 1
    ext j; change (v j * p k).1 x = _
    rw [hvp j k]; split_ifs with hjk <;> [subst hjk; skip] <;> rfl
  have hSS : S * S = 1 := eqOfMulOrthProj hp hpo hps fun k ↦ by
    have hpvk : p k * v k = v k := by
      have := congrArg star (by simpa only [ite_true] using hvp k k)
      simpa only [star_mul, pStar (hp k), (hvsa k).star_eq] using this
    rw [mul_assoc, hSp k, ← hpvk, ← mul_assoc, hSp k, hvsq k, one_mul]
  exact ⟨S, Unitary.mem_iff.mpr ⟨hSsrc, hSrng⟩,
    by change star S = S; rw [← mul_one (star S), ← hSS, ← mul_assoc, hSsrc, one_mul], hSp⟩

private def IsCornerUnit (f0 u : M) : Prop :=
  star u * u = f0 ∧ u * star u = f0 ∧ f0 * u = u ∧ u * f0 = u

private lemma cUnitStar {f0 u : M} (hf0 : IsP f0) (hu : IsCornerUnit f0 u) :
    IsCornerUnit f0 (star u) :=
  ⟨by rw [star_star]; exact hu.2.1, by rw [star_star]; exact hu.1,
   by have := congrArg star hu.2.2.2; rwa [star_mul, pStar hf0] at this,
   by have := congrArg star hu.2.2.1; rwa [star_mul, pStar hf0] at this⟩

private lemma cUnitMul {f0 x y : M} (hx : IsCornerUnit f0 x) (hy : IsCornerUnit f0 y) :
    IsCornerUnit f0 (x * y) :=
  ⟨by rw [star_mul, mul_assoc, ← mul_assoc (star x), hx.1, hy.2.2.1, hy.1],
   by rw [star_mul, mul_assoc, ← mul_assoc y, hy.2.1, ← mul_assoc, hx.2.2.2, hx.2.1],
   by rw [← mul_assoc, hx.2.2.1], by rw [mul_assoc, hy.2.2.2]⟩

private lemma swapOpSpec {f0 p₁ p₂ w₁ w₂ a : M} (hf0 : IsP f0)
    (hp₁ : IsP p₁) (hp₂ : IsP p₂) (h12 : p₁ * p₂ = 0)
    (hw₁ : star w₁ * w₁ = f0 ∧ w₁ * star w₁ = p₁ ∧ p₁ * w₁ = w₁ ∧ w₁ * f0 = w₁)
    (hw₂ : star w₂ * w₂ = f0 ∧ w₂ * star w₂ = p₂ ∧ p₂ * w₂ = w₂ ∧ w₂ * f0 = w₂)
    (ha : IsCornerUnit f0 a) : let v := w₁ * star a * star w₂ + w₂ * a * star w₁
    IsSelfAdjoint v ∧ v * v = p₁ + p₂ ∧ v * p₁ = w₂ * a * star w₁ ∧
      v * p₂ = w₁ * star a * star w₂ := by
  intro v; have h21 := orthSymm hp₁ hp₂ h12; have has := cUnitStar hf0 ha
  have hws1 : star w₁ * p₁ = star w₁ := by simpa [pStar hp₁] using congrArg star hw₁.2.2.1
  have hws2 : star w₂ * p₂ = star w₂ := by simpa [pStar hp₂] using congrArg star hw₂.2.2.1
  have h12w : star w₁ * w₂ = 0 := by
    rw [← hws1, ← hw₂.2.2.1, mul_assoc, ← mul_assoc p₁, h12, zero_mul, mul_zero]
  have h21w : star w₂ * w₁ = 0 := by
    rw [← hws2, ← hw₁.2.2.1, mul_assoc, ← mul_assoc p₂, h21, zero_mul, mul_zero]
  refine ⟨by rw [IsSelfAdjoint]; dsimp only [v]
             simp only [star_add, star_mul, star_star, mul_assoc]; rw [add_comm],
    by dsimp only [v]; rw [add_mul, mul_add, mul_add,
         show (w₁ * star a * star w₂) * (w₁ * star a * star w₂) = 0 by
           rw [mul_assoc, mul_assoc, ← mul_assoc (star w₂), ← mul_assoc (star w₂), h21w]; simp,
         show (w₂ * a * star w₁) * (w₂ * a * star w₁) = 0 by
           rw [mul_assoc, mul_assoc, ← mul_assoc (star w₁), ← mul_assoc (star w₁), h12w]; simp,
         show (w₁ * star a * star w₂) * (w₂ * a * star w₁) = p₁ by
           calc _ = w₁ * star a * ((star w₂ * w₂) * a) * star w₁ := by simp only [mul_assoc]
             _ = p₁ := by rw [hw₂.1, ha.2.2.1, mul_assoc w₁, ha.1, hw₁.2.2.2, hw₁.2.1],
         show (w₂ * a * star w₁) * (w₁ * star a * star w₂) = p₂ by
           calc _ = w₂ * a * ((star w₁ * w₁) * star a) * star w₂ := by simp only [mul_assoc]
             _ = p₂ := by rw [hw₁.1, has.2.2.1, mul_assoc w₂, ha.2.1, hw₂.2.2.2, hw₂.2.1],
         zero_add, add_zero],
    by dsimp only [v]; rw [add_mul, show w₁ * star a * star w₂ * p₁ = 0 by
         rw [← hws2, mul_assoc (w₁ * star a), mul_assoc (star w₂), h21, mul_zero, mul_zero],
         zero_add, mul_assoc (w₂ * a), hws1],
    by dsimp only [v]; rw [add_mul, show w₂ * a * star w₁ * p₂ = 0 by
         rw [← hws1, mul_assoc (w₂ * a), mul_assoc (star w₁), h12, mul_zero, mul_zero],
         add_zero, mul_assoc (w₁ * star a), hws2]⟩

private lemma swapProdApply {f0 p₁ p₂ w₁ w₂ a Sp St : M} (hf0 : IsP f0)
    (hp₁ : IsP p₁) (hp₂ : IsP p₂) (h12 : p₁ * p₂ = 0)
    (hw₁ : star w₁ * w₁ = f0 ∧ w₁ * star w₁ = p₁ ∧ p₁ * w₁ = w₁ ∧ w₁ * f0 = w₁)
    (hw₂ : star w₂ * w₂ = f0 ∧ w₂ * star w₂ = p₂ ∧ p₂ * w₂ = w₂ ∧ w₂ * f0 = w₂)
    (ha : IsCornerUnit f0 a) (hSp : Sp * (p₁ + p₂) = w₁ * star f0 * star w₂ + w₂ * f0 * star w₁)
    (hSt : St * (p₁ + p₂) = w₁ * star a * star w₂ + w₂ * a * star w₁) :
    (Sp * St) * p₁ = w₁ * a * star w₁ ∧ (Sp * St) * p₂ = w₂ * star a * star w₂ := by
  have h21 := orthSymm hp₁ hp₂ h12
  have hf0u : IsCornerUnit f0 f0 :=
    ⟨by rw [pStar hf0, pIdem hf0], by rw [pStar hf0, pIdem hf0], pIdem hf0, pIdem hf0⟩
  have hspec := swapOpSpec hf0 hp₁ hp₂ h12 hw₁ hw₂ ha
  have hspec0 := swapOpSpec hf0 hp₁ hp₂ h12 hw₁ hw₂ hf0u
  have hp1 : (p₁ + p₂) * p₁ = p₁ := by rw [add_mul, pIdem hp₁, h21, add_zero]
  have hp2 : (p₁ + p₂) * p₂ = p₂ := by rw [add_mul, h12, pIdem hp₂, zero_add]
  have hSp1 : Sp * p₁ = w₂ * star w₁ := by rw [← hp1, ← mul_assoc, hSp, hspec0.2.2.1, hw₂.2.2.2]
  have hSp2 : Sp * p₂ = w₁ * star w₂ := by
    rw [← hp2, ← mul_assoc, hSp, hspec0.2.2.2, pStar hf0, hw₁.2.2.2]
  refine ⟨?_, ?_⟩
  · calc (Sp * St) * p₁ = Sp * (p₂ * (w₂ * a * star w₁)) := by
          rw [mul_assoc, ← hp1, ← mul_assoc St, hSt, hspec.2.2.1,
            ← mul_assoc p₂, ← mul_assoc p₂, hw₂.2.2.1]
      _ = w₁ * ((star w₂ * w₂) * a) * star w₁ := by rw [← mul_assoc, hSp2]; simp only [mul_assoc]
      _ = w₁ * a * star w₁ := by rw [hw₂.1, ha.2.2.1]
  · calc (Sp * St) * p₂ = Sp * (p₁ * (w₁ * star a * star w₂)) := by
          rw [mul_assoc, ← hp2, ← mul_assoc St, hSt, hspec.2.2.2,
            ← mul_assoc p₁, ← mul_assoc p₁, hw₁.2.2.1]
      _ = w₂ * ((star w₁ * w₁) * star a) * star w₂ := by
          rw [← mul_assoc, hSp1]; simp only [mul_assoc]
      _ = w₂ * star a * star w₂ := by rw [hw₁.1, (cUnitStar hf0 ha).2.2.1]

/-- **Fillmore's four-symmetries theorem** (P. A. Fillmore, *On products of symmetries*,
Canad. J. Math. 18 (1966), 897–900): every unitary in a properly infinite concrete von Neumann
algebra is a product of four symmetries (self-adjoint unitaries). -/
theorem exists_four_symmetries_of_isProperlyInfinite
    {M : VonNeumannAlgebra H} (hM : M.IsProperlyInfinite) {U : M} (hU : U ∈ unitary M) :
    ∃ S : Fin 4 → M,
      (∀ i, S i ∈ unitary M ∧ IsSelfAdjoint (S i)) ∧
      U = S 0 * S 1 * S 2 * S 3 := by
  obtain ⟨f, hf, hfo, hfs, hUf, hfe⟩ :=
    exists_countable_reducing_partition_of_isProperlyInfinite hM hU
  have hf0n (n : ℕ) := (hfe 0).trans (hf 0) (.one M) (hf n) (hfe n).symm
  let w (n : ℕ) := (hf0n n).normalizedWitness
  have hw (n : ℕ) : star (w n) * w n = f 0 ∧ w n * star (w n) = f n ∧
      f n * w n = w n ∧ w n * f 0 = w n :=
    ⟨(hf0n n).star_normalizedWitness_mul_self (hf 0) (hf n),
     (hf0n n).normalizedWitness_mul_star_self (hf 0) (hf n),
     (hf0n n).left_mul_normalizedWitness (hf n), (hf0n n).normalizedWitness_mul_right (hf 0)⟩
  let u (n : ℕ) := star (w n) * U * w n
  have hu (n : ℕ) : IsCornerUnit (f 0) (u n) := by
    have hUm := Unitary.mem_iff.mp hU
    have hwsl : f 0 * star (w n) = star (w n) := by
      simpa [pStar (hf 0)] using congrArg star (hw n).2.2.2
    refine ⟨?_, ?_, by dsimp only [u]; rw [← mul_assoc, ← mul_assoc, hwsl],
      by dsimp only [u]; rw [mul_assoc, (hw n).2.2.2]⟩
    · calc star (u n) * u n = star (w n) * star U * (w n * star (w n)) * U * w n := by
            simp only [u, star_mul, star_star, mul_assoc]
        _ = f 0 := by
            rw [(hw n).2.1, mul_assoc (star (w n) * star U), ← (hUf n).eq]; simp only [mul_assoc]
            rw [← mul_assoc (star U), hUm.1, one_mul, (hw n).2.2.1, (hw n).1]
    · calc u n * star (u n) = star (w n) * U * (w n * star (w n)) * star U * w n := by
            simp only [u, star_mul, star_star, mul_assoc]
        _ = f 0 := by
            rw [(hw n).2.1, mul_assoc (star (w n) * U), ← (commStar hU (hUf n)).eq]
            simp only [mul_assoc]; rw [← mul_assoc U, hUm.2, one_mul, (hw n).2.2.1, (hw n).1]
  have hf0u : IsCornerUnit (f 0) (f 0) :=
    ⟨by rw [pStar (hf 0), pIdem (hf 0)], by rw [pStar (hf 0), pIdem (hf 0)],
     pIdem (hf 0), pIdem (hf 0)⟩
  let aE : ℕ → M := Nat.rec (u 0) fun k acc ↦ u (2 * k + 2) * (acc * u (2 * k + 1))
  have haE (k : ℕ) : IsCornerUnit (f 0) (aE k) := by
    induction k with
    | zero => exact hu 0
    | succ m ih => exact cUnitMul (hu (2 * m + 2)) (cUnitMul ih (hu (2 * m + 1)))
  let bO (k : ℕ) := aE k * u (2 * k + 1)
  have hbO (k : ℕ) : IsCornerUnit (f 0) (bO k) := cUnitMul (haE k) (hu (2 * k + 1))
  let pE (k : ℕ) := f (2 * k) + f (2 * k + 1)
  have hpE (k : ℕ) := (hf (2 * k)).add (hf (2 * k + 1)) (hfo _ _ (by omega))
  have hpEo (i j) (h : i ≠ j) : pE i * pE j = 0 := by
    dsimp only [pE]; rw [add_mul, mul_add, mul_add, hfo _ _ (by omega), hfo _ _ (by omega),
      hfo _ _ (by omega), hfo _ _ (by omega), add_zero, add_zero]
  have hpEs : projSupFamily pE = 1 := hfs ▸
    (supLe hpE (supP f) fun _ ↦ pAddLe (leSup f hf _) (leSup f hf _)).antisymm (supP pE) (supP f)
      (supLe hf (supP pE) fun n ↦ by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [show k + k = 2 * k by omega]
          exact (pAddL (hf (2 * k)) (hfo _ _ (by omega))).trans (leSup pE hpE k)
        · exact (pAddR (hf (2 * k)) (hf (2 * k + 1)) (hfo _ _ (by omega))).trans (leSup pE hpE k))
  let mkV (i j : ℕ) (a : M) := w i * star a * star (w j) + w j * a * star (w i)
  have hS01 (k : ℕ) {a : M} (ha : IsCornerUnit (f 0) a) :=
    swapOpSpec (hf 0) (hf (2 * k)) (hf (2 * k + 1)) (hfo _ _ (by omega))
      (hw (2 * k)) (hw (2 * k + 1)) ha
  obtain ⟨S0, hS0u, hS0sa, hS0p⟩ := existsSymmSotSum (v := fun k ↦ mkV (2 * k) (2 * k + 1) (f 0))
    hpE hpEo hpEs (fun k ↦ (hS01 k hf0u).1) (fun k ↦ (hS01 k hf0u).2.1)
  obtain ⟨S1, hS1u, hS1sa, hS1p⟩ := existsSymmSotSum (v := fun k ↦ mkV (2 * k) (2 * k + 1) (aE k))
    hpE hpEo hpEs (fun k ↦ (hS01 k (haE k)).1) (fun k ↦ (hS01 k (haE k)).2.1)
  let pO : ℕ → M := fun j ↦ match j with | 0 => f 0 | k + 1 => f (2 * k + 1) + f (2 * k + 2)
  have hpO (j : ℕ) : IsP (pO j) := by
    cases j with | zero => exact hf 0 | succ k => exact (hf _).add (hf _) (hfo _ _ (by omega))
  have hpOo (i j) (h : i ≠ j) : pO i * pO j = 0 := by
    have hlt (a b) (hab : a < b) : pO a * pO b = 0 := by
      rcases b with _ | l; · omega
      cases a with
      | zero =>
        change f 0 * (_ + _) = 0; rw [mul_add, hfo _ _ (by omega), hfo _ _ (by omega), add_zero]
      | succ k =>
        change (_ + _) * (_ + _) = 0; rw [add_mul, mul_add, mul_add, hfo _ _ (by omega),
          hfo _ _ (by omega), hfo _ _ (by omega), hfo _ _ (by omega), add_zero, add_zero]
    exact (lt_or_gt_of_ne h).elim (hlt i j) fun h' ↦ orthSymm (hpO j) (hpO i) (hlt j i h')
  have hpOs : projSupFamily pO = 1 := hfs ▸ (supLe hpO (supP f) fun j ↦ by
      cases j with
      | zero => exact leSup f hf 0
      | succ _ => exact pAddLe (leSup f hf _) (leSup f hf _)).antisymm (supP pO) (supP f)
      (supLe hf (supP pO) fun n ↦ by
        cases n with
        | zero => exact leSup pO hpO 0
        | succ m =>
          rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [show k + k + 1 = 2 * k + 1 by omega]
            exact (pAddL (hf (2 * k + 1)) (hfo _ _ (by omega))).trans (leSup pO hpO (k + 1))
          · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
            exact (pAddR (hf (2 * k + 1)) (hf (2 * k + 2)) (hfo _ _ (by omega))).trans
              (leSup pO hpO (k + 1)))
  have hS23 (k : ℕ) {a : M} (ha : IsCornerUnit (f 0) a) :=
    swapOpSpec (hf 0) (hf (2 * k + 1)) (hf (2 * k + 2)) (hfo _ _ (by omega))
      (hw (2 * k + 1)) (hw (2 * k + 2)) ha
  let v2 : ℕ → M := fun j ↦ match j with | 0 => f 0 | k + 1 => mkV (2 * k + 1) (2 * k + 2) (f 0)
  let v3 : ℕ → M := fun j ↦ match j with | 0 => f 0 | k + 1 => mkV (2 * k + 1) (2 * k + 2) (bO k)
  obtain ⟨S2, hS2u, hS2sa, hS2p⟩ := existsSymmSotSum (v := v2) hpO hpOo hpOs
    (fun j ↦ by cases j with | zero => exact (hf 0).isSelfAdjoint | succ k => exact (hS23 k hf0u).1)
    (fun j ↦ by cases j with | zero => exact pIdem (hf 0) | succ k => exact (hS23 k hf0u).2.1)
  obtain ⟨S3, hS3u, hS3sa, hS3p⟩ := existsSymmSotSum (v := v3) hpO hpOo hpOs
    (fun j ↦ by
      cases j with | zero => exact (hf 0).isSelfAdjoint | succ k => exact (hS23 k (hbO k)).1)
    (fun j ↦ by cases j with | zero => exact pIdem (hf 0) | succ k => exact (hS23 k (hbO k)).2.1)
  have hE (k : ℕ) := swapProdApply (hf 0) (hf (2 * k)) (hf (2 * k + 1)) (hfo _ _ (by omega))
    (hw (2 * k)) (hw (2 * k + 1)) (haE k) (hS0p k) (hS1p k)
  have hO (k : ℕ) := swapProdApply (hf 0) (hf (2 * k + 1)) (hf (2 * k + 2)) (hfo _ _ (by omega))
    (hw (2 * k + 1)) (hw (2 * k + 2)) (hbO k) (hS2p (k + 1)) (hS3p (k + 1))
  have hcomb (n : ℕ) {a b : M} (hb : f 0 * b = b) (hab : a * b = u n)
      (h01 : (S0 * S1) * f n = w n * a * star (w n))
      (h23 : (S2 * S3) * f n = w n * b * star (w n)) :
      (S0 * S1 * S2 * S3) * f n = U * f n := by
    have hf23 : f n * ((S2 * S3) * f n) = (S2 * S3) * f n := by
      rw [h23, ← mul_assoc, ← mul_assoc, (hw n).2.2.1]
    calc (S0 * S1 * S2 * S3) * f n = ((S0 * S1) * f n) * ((S2 * S3) * f n) := by
          rw [mul_assoc (S0 * S1) (f n), hf23]; simp only [mul_assoc]
      _ = w n * a * ((star (w n) * w n) * b) * star (w n) := by
          rw [h01, h23]; simp only [mul_assoc]
      _ = w n * u n * star (w n) := by rw [(hw n).1, hb, mul_assoc (w n), hab]
      _ = U * f n := by
          calc w n * (star (w n) * U * w n) * star (w n)
              = (w n * star (w n)) * U * (w n * star (w n)) := by simp only [mul_assoc]
            _ = U * f n := by rw [(hw n).2.1, ← (hUf n).eq, mul_assoc, pIdem (hf n)]
  refine ⟨![S0, S1, S2, S3], fun i ↦ by fin_cases i <;> exact ⟨‹_›, ‹_›⟩,
    (eqOfMulOrthProj hf hfo hfs fun n ↦ ?_).symm⟩
  cases n with
  | zero =>
    exact hcomb 0 (pIdem (hf 0)) (hu 0).2.2.2 (hE 0).1 <| by
      rw [mul_assoc, show S3 * f 0 = f 0 from hS3p 0, show S2 * f 0 = f 0 from hS2p 0,
        (hw 0).2.2.2, (hw 0).2.1]
  | succ m =>
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 = 2 * k + 1 by omega]
      exact hcomb (2 * k + 1) (hbO k).2.2.1
        (by rw [← mul_assoc, (haE k).1, (hu (2 * k + 1)).2.2.1]) (hE k).2 (hO k).1
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      exact hcomb (2 * (k + 1)) (cUnitStar (hf 0) (hbO k)).2.2.1
        (by change (u (2 * k + 2) * bO k) * star (bO k) = u (2 * (k + 1))
            rw [mul_assoc, (hbO k).2.1, (hu (2 * k + 2)).2.2.2])
        (hE (k + 1)).1 (by simpa only [show 2 * k + 2 = 2 * (k + 1) by omega] using (hO k).2)

end FourSymmetries

end

end PaperLib.VonNeumannAlgebra
