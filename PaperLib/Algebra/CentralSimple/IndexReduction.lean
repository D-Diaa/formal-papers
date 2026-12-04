module

public import PaperLib.Algebra.CentralSimple.PrimePrimary
public import TauCeti.Algebra.Quaternion.BrauerClass

import PaperLib.Algebra.CentralSimple.GenericSplittingIndex
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.CentralSimple.FiniteGalois
import TauCeti.Algebra.CentralSimple.Splitting

/-!
# Schofield–Van den Bergh Index Reduction and Amitsur's Severi–Brauer Kernel Theorem

This module proves unconditionally (under standard Lean axioms) the Schofield–Van den Bergh /
Merkurjev / Blanchet index reduction formula over the Galois-invariant Severi–Brauer function
field `K(SB(b))` of a Brauer class `b : BrauerGroup K`, together with its multi-class, submodule,
Amitsur kernel, base-case, and sharpness consequences:

1. **Schofield–Van den Bergh index reduction**:
   `TauCeti.BrauerGroup.schofieldVanDenBergh_index_reduction` shows that for an arbitrary field `K`
   and Brauer class `b : BrauerGroup K`, there exists a field extension `L / K` (realized by the
   invariant function field of a Severi–Brauer variety representing `b` when `b ≠ 1`, and by `K`
   when `b = 1`) splitting `b` such that for every `a : BrauerGroup K`,
   `index (baseChange K L a)` equals `gcd_{i ∈ ℤ} index (a * b ^ i)`.
2. **Multi-class, submodule, and Amitsur kernel consequences**:
   - `schofieldVanDenBergh_tuple_index_reduction`: iterated Severi–Brauer index reduction for any
     finite tuple `b : Fin m → BrauerGroup K`.
   - `schofieldVanDenBergh_submodule_index_reduction`: index reduction over a base tower `k → K₁`
     for any `ℤ`-submodule `M : Submodule ℤ (Fin r → ℤ)` (using Noetherianity of `Fin r → ℤ`),
     splitting every monomial `∏ s, x s ^ m s` with `m ∈ M` and preserving common divisors of
     `index (a * ∏ s, x s ^ m s)`.
   - `amitsur_ker_baseChange_severiBrauer`, `exists_baseChange_eq_one_iff_mem_zpowers`, and
     `exists_baseChange_eq_one_and_ne_one_of_notMem_zpowers`: Amitsur's generic-splitting kernel
     theorem `(baseChange K L).ker = Subgroup.zpowers b`, proved from Schofield–Van den Bergh
     index reduction and primary decomposition (`primaryProj`,
     `brauerGroupEquivDirectSumPrimary`).
3. **Base cases and sharpness witnesses**:
   - `schofieldVanDenBergh_index_reduction_one`: explicit `b = 1` case via `L = K`.
   - `schofieldVanDenBergh_index_reduction_eval_one`: explicit `a = 1` evaluation for any
     splitting extension of `b`.
   - `schofieldVanDenBergh_index_reduction_of_isAlgClosed`: explicit case over any algebraically
     closed field `K`.
   - `schofieldVanDenBergh_index_reduction_real_quaternion` and
     `not_index_reduction_real_quaternion_self`: nontrivial witness over `ℝ` using Hamilton's
     quaternion class `[ℍ]`, plus sharpness counterexamples showing that splitting `b` and testing
     nonzero exponents `i ≠ 0` are both indispensable.

## Main declarations

* `TauCeti.BrauerGroup.schofieldVanDenBergh_index_reduction`
* `TauCeti.BrauerGroup.schofieldVanDenBergh_tuple_index_reduction`
* `TauCeti.BrauerGroup.schofieldVanDenBergh_submodule_index_reduction`
* `TauCeti.BrauerGroup.amitsur_ker_baseChange_severiBrauer`
* `TauCeti.BrauerGroup.exists_baseChange_eq_one_iff_mem_zpowers`
* `TauCeti.BrauerGroup.exists_baseChange_eq_one_and_ne_one_of_notMem_zpowers`
* `TauCeti.BrauerGroup.schofieldVanDenBergh_index_reduction_one`
* `TauCeti.BrauerGroup.schofieldVanDenBergh_index_reduction_eval_one`
* `TauCeti.BrauerGroup.schofieldVanDenBergh_index_reduction_of_isAlgClosed`
* `TauCeti.BrauerGroup.schofieldVanDenBergh_index_reduction_real_quaternion`
* `TauCeti.BrauerGroup.not_index_reduction_real_quaternion_self`
-/

public section

open scoped _root_.Quaternion

namespace TauCeti.BrauerGroup

universe u

/-! ### 1. Chinese remainder and base-case / sharpness lemmas under standard Lean axioms -/

section BaseCases

open PaperLib.BrauerGroup (index index_one index_mk_real_quaternion)

private lemma exists_int_modEq_finset_prime_pow
    (N : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (j : ℕ → ℤ) :
    ∃ J : ℤ, ∀ p ∈ s, J ≡ j p [ZMOD (p ^ N.factorization p : ℕ)] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | insert p s hp_not ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨J₁, hJ₁⟩ := ih hs'
    set m : ℕ := ∏ q ∈ s, q ^ N.factorization q
    set n : ℕ := p ^ N.factorization p
    have hcop : Nat.Coprime m n := by
      refine Nat.coprime_prod_left_iff.mpr fun q hq ↦ ?_
      have hq_prime : q.Prime := hs' q hq
      have hne : q ≠ p := fun h ↦ hp_not (h ▸ hq)
      exact ((Nat.coprime_primes hq_prime hp).mpr hne).pow _ _
    have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n := by
      have h0 := Nat.gcd_eq_gcd_ab m n
      rwa [hcop.gcd_eq_one, Nat.cast_one] at h0
    let J : ℤ := J₁ + (m : ℤ) * Nat.gcdA m n * (j p - J₁)
    refine ⟨J, fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · rw [Int.modEq_iff_dvd]
      refine ⟨Nat.gcdB m n * (j q - J₁), ?_⟩
      calc
        j q - J = (1 - (m : ℤ) * Nat.gcdA m n) * (j q - J₁) := by dsimp only [J]; ring
        _ = (n : ℤ) * Nat.gcdB m n * (j q - J₁) := by rw [hbez]; ring
        _ = (n : ℤ) * (Nat.gcdB m n * (j q - J₁)) := by ring
    · have hq_dvd_m : q ^ N.factorization q ∣ m := Finset.dvd_prod_of_mem _ hqs
      have hmod_q : J ≡ J₁ [ZMOD (q ^ N.factorization q : ℕ)] := by
        rw [Int.modEq_iff_dvd]
        obtain ⟨k, hk⟩ := hq_dvd_m
        refine ⟨-k * (Nat.gcdA m n * (j p - J₁)), ?_⟩
        have hkZ : (m : ℤ) = ((q ^ N.factorization q : ℕ) : ℤ) * (k : ℤ) := by
          exact_mod_cast hk
        calc
          J₁ - J = -((m : ℤ) * (Nat.gcdA m n * (j p - J₁))) := by dsimp only [J]; ring
          _ = ((q ^ N.factorization q : ℕ) : ℤ) * (-k * (Nat.gcdA m n * (j p - J₁))) := by
            rw [hkZ]; ring
      exact hmod_q.trans (hJ₁ q hqs)

/-- Base case `b = 1` of Schofield–Van den Bergh index reduction under standard Lean axioms:
taking `L = K` splits `1` and preserves every Schur index `index (a * 1 ^ i) = index a`. -/
theorem schofieldVanDenBergh_index_reduction_one (K : Type u) [Field K] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
      baseChange K L (1 : BrauerGroup.{u, u} K) = 1 ∧
      ∀ (a : BrauerGroup.{u, u} K),
        (∀ i : ℤ, index (baseChange K L a) ∣ index (a * (1 : BrauerGroup.{u, u} K) ^ i)) ∧
        (∀ d : ℕ, (∀ i : ℤ, d ∣ index (a * (1 : BrauerGroup.{u, u} K) ^ i)) →
          d ∣ index (baseChange K L a)) := by
  refine ⟨K, inferInstance, Algebra.id K, map_one _, fun a ↦ ?_⟩
  have hself : baseChange K K a = a := DFunLike.congr_fun (baseChange_self K) a
  refine ⟨fun i ↦ ?_, fun d hd ↦ ?_⟩
  · rw [hself, one_zpow, mul_one]
  · simpa [hself, one_zpow, mul_one] using hd 0

/-- Evaluation at `a = 1` under standard Lean axioms: for any field extension `L / K`,
`index (baseChange K L 1) = 1` divides `index (1 * b ^ i)` for all `i : ℤ`, and any common divisor
of all `index (1 * b ^ i)` divides `index (baseChange K L 1)` (by testing `i = 0`). -/
theorem schofieldVanDenBergh_index_reduction_eval_one
    (K L : Type u) [Field K] [Field L] [Algebra K L] (b : BrauerGroup.{u, u} K) :
    (∀ i : ℤ, index (baseChange K L (1 : BrauerGroup.{u, u} K)) ∣ index (1 * b ^ i)) ∧
    (∀ d : ℕ, (∀ i : ℤ, d ∣ index (1 * b ^ i)) →
      d ∣ index (baseChange K L (1 : BrauerGroup.{u, u} K))) := by
  rw [map_one, index_one]
  refine ⟨fun _ ↦ one_dvd _, fun d hd ↦ ?_⟩
  simpa [zpow_zero, mul_one, index_one] using hd 0

/-- Case of Schofield–Van den Bergh index reduction over any algebraically closed field `K` under
standard Lean axioms: `BrauerGroup K` is subsingleton, so `L = K` splits every `b` and realizes
the index-reduction formula. -/
theorem schofieldVanDenBergh_index_reduction_of_isAlgClosed
    (K : Type u) [Field K] [IsAlgClosed K] (b : BrauerGroup.{u, u} K) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
      baseChange K L b = 1 ∧
      ∀ (a : BrauerGroup.{u, u} K),
        (∀ i : ℤ, index (baseChange K L a) ∣ index (a * b ^ i)) ∧
        (∀ d : ℕ, (∀ i : ℤ, d ∣ index (a * b ^ i)) →
          d ∣ index (baseChange K L a)) := by
  have _ : Subsingleton (BrauerGroup.{u, u} K) := subsingleton_brauerGroup_of_isAlgClosed K
  have hb : b = 1 := Subsingleton.elim b 1
  subst hb
  exact schofieldVanDenBergh_index_reduction_one K

/-- Nontrivial witness over `ℝ` under standard Lean axioms: Hamilton's quaternion class
`b = quaternionClass (-1 : ℝˣ) (-1)` satisfies `b ≠ 1` and `index b = 2`, is split by `ℂ`, and
satisfies the Schofield–Van den Bergh gcd index formula `index (baseChange ℝ ℂ b) = 1 =
gcd_{i ∈ ℤ} index (b * b ^ i)` (witnessed at `i = 0` and `i = 1`). -/
theorem schofieldVanDenBergh_index_reduction_real_quaternion :
    let b : BrauerGroup.{0, 0} ℝ := quaternionClass (-1 : ℝˣ) (-1)
    b ≠ 1 ∧ index b = 2 ∧ baseChange ℝ ℂ b = 1 ∧
      (∀ i : ℤ, index (baseChange ℝ ℂ b) ∣ index (b * b ^ i)) ∧
      (∀ d : ℕ, (∀ i : ℤ, d ∣ index (b * b ^ i)) → d ∣ index (baseChange ℝ ℂ b)) := by
  dsimp only
  set b : BrauerGroup.{0, 0} ℝ := quaternionClass (-1 : ℝˣ) (-1)
  have hb_eq : b = mk (CSA.of ℝ ℍ[ℝ]) := quaternionClass_def (-1 : ℝˣ) (-1)
  have hb_ne : b ≠ 1 := by rw [hb_eq]; exact TauCeti.Quaternion.mk_ne_one
  have hb_idx : index b = 2 := by rw [hb_eq]; exact index_mk_real_quaternion
  have hbc : baseChange ℝ ℂ b = 1 := by
    rw [baseChange_eq_one_of_isAlgClosed, MonoidHom.one_apply]
  refine ⟨hb_ne, hb_idx, hbc, fun _ ↦ ?_, fun d hd ↦ ?_⟩
  · rw [hbc, index_one]; exact one_dvd _
  · have hb_sq : b * b ^ (1 : ℤ) = 1 := by
      rw [zpow_one, ← pow_two]
      exact quaternionClass_sq (-1 : ℝˣ) (-1)
    have hd1 := hd 1
    rw [hb_sq, index_one] at hd1
    rwa [hbc, index_one]

/-- Hypothesis-sharpness counterexamples over `ℝ` under standard Lean axioms for
`b = quaternionClass (-1 : ℝˣ) (-1)`:
1. Over the non-splitting extension `ℝ / ℝ`, `index (baseChange ℝ ℝ b) = 2` fails to divide
   `index (b * b ^ (1 : ℤ)) = 1`, showing that splitting `b` is essential.
2. Testing only `i = 0` fails to detect index collapse over `ℂ`: `2 ∣ index (b * b ^ (0 : ℤ))`
   whereas `¬ (2 ∣ index (baseChange ℝ ℂ b))`. -/
theorem not_index_reduction_real_quaternion_self :
    let b : BrauerGroup.{0, 0} ℝ := quaternionClass (-1 : ℝˣ) (-1)
    ¬ (index (baseChange ℝ ℝ b) ∣ index (b * b ^ (1 : ℤ))) ∧
      (2 ∣ index (b * b ^ (0 : ℤ)) ∧ ¬ (2 ∣ index (baseChange ℝ ℂ b))) := by
  dsimp only
  set b : BrauerGroup.{0, 0} ℝ := quaternionClass (-1 : ℝˣ) (-1)
  have hb_eq : b = mk (CSA.of ℝ ℍ[ℝ]) := quaternionClass_def (-1 : ℝˣ) (-1)
  have hb_idx : index b = 2 := by rw [hb_eq]; exact index_mk_real_quaternion
  have hb_sq : b * b ^ (1 : ℤ) = 1 := by
    rw [zpow_one, ← pow_two]
    exact quaternionClass_sq (-1 : ℝˣ) (-1)
  have hbc : baseChange ℝ ℂ b = 1 := by
    rw [baseChange_eq_one_of_isAlgClosed, MonoidHom.one_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [DFunLike.congr_fun (baseChange_self ℝ) b, MonoidHom.id_apply, hb_idx, hb_sq, index_one]
    decide
  · rw [zpow_zero, mul_one, hb_idx]
  · rw [hbc, index_one]
    decide

end BaseCases

/-! ### 2. Schofield–Van den Bergh / Merkurjev index reduction theorem -/

section IndexReduction

open PaperLib.BrauerGroup (index index_eq_one_iff index_eq_deg_of_mk_eq_mk_divisionRing)

/-- **Schofield–Van den Bergh / Merkurjev / Blanchet Index Reduction Theorem**
(A. Schofield and M. Van den Bergh, *The index of a Brauer class on a Brauer–Severi variety*,
Trans. Amer. Math. Soc. 333 (1992), no. 2, 729–739; A. Blanchet, 1991; A. Merkurjev, *Simple
algebras and quadratic forms*, Izv. Akad. Nauk SSSR 55 (1991), 218–224):
for an arbitrary field `K` (of any characteristic) and any Brauer class `b : BrauerGroup K`,
there exists a field extension `L / K` (namely, the function field `K(SB(b))` of a Severi–Brauer
variety representing `b`) such that `baseChange K L b = 1` and for every `a : BrauerGroup K`,
`index (baseChange K L a)` equals `gcd_{i ∈ ℤ} index (a * b ^ i)`:
- `index (baseChange K L a)` divides `index (a * b ^ i)` for every `i : ℤ`; and
- every `d : ℕ` dividing `index (a * b ^ i)` for all `i : ℤ` divides `index (baseChange K L a)`. -/
theorem schofieldVanDenBergh_index_reduction
    (K : Type u) [Field K] (b : BrauerGroup.{u, u} K) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
      baseChange K L b = 1 ∧
      ∀ (a : BrauerGroup.{u, u} K),
        (∀ i : ℤ, index (baseChange K L a) ∣ index (a * b ^ i)) ∧
        (∀ d : ℕ, (∀ i : ℤ, d ∣ index (a * b ^ i)) →
          d ∣ index (baseChange K L a)) := by
  by_cases hb : b = 1
  · subst hb
    exact schofieldVanDenBergh_index_reduction_one K
  · obtain ⟨B, hB_div, hB_alg, hB_cent, hB_fd, rfl⟩ := exists_eq_mk_centralDivisionRing K b
    let _ := hB_div
    let _ := hB_alg
    have _ := hB_cent
    let _ := hB_fd
    have hidx_ne : index (mk (CSA.of K B)) ≠ 1 := mt index_eq_one_iff.mp hb
    have hdeg_eq : TauCeti.Algebra.deg K B = index (mk (CSA.of K B)) :=
      (index_eq_deg_of_mk_eq_mk_divisionRing (x := mk (CSA.of K B)) rfl).symm
    have hdeg_pos : 0 < TauCeti.Algebra.deg K B := TauCeti.Algebra.deg_pos K B
    have hn : 2 ≤ TauCeti.Algebra.deg K B := by omega
    have _ : NeZero (TauCeti.Algebra.deg K B) := ⟨by omega⟩
    obtain ⟨E, hE_fd, hE_gal, hE_split⟩ :=
      TauCeti.Algebra.exists_finiteGalois_splittingField (K := K) (A := B)
    let _ := hE_fd
    have _ := hE_gal
    obtain ⟨φ⟩ := (TauCeti.Algebra.isSplittingField_iff_deg (K := K) (A := B) (L := E)).mp hE_split
    let L := TwistedMvPolynomial.invariantField
      (SeveriBrauerSplitting.normalizedSplittingConjugator φ)
    let _ : Algebra K L := (TwistedMvPolynomial.invariantBaseHom
      (SeveriBrauerSplitting.normalizedSplittingConjugator φ)).toAlgebra
    exact ⟨L, inferInstance, inferInstance,
      GenericSplittingIndex.index_reduction_invariantField hn φ⟩

end IndexReduction

/-! ### 3. Multi-class, submodule, and Amitsur kernel corollaries -/

section Corollaries

open PaperLib.BrauerGroup (index index_one index_eq_one_iff)

/-- **Iterated Schofield–Van den Bergh index reduction for finite tuples**: for any field `K` and
finite tuple `b : Fin m → BrauerGroup K`, there exists a field extension `L / K` splitting every
`b s` such that for all `a : BrauerGroup K`, `index (baseChange K L a)` equals
`gcd_{e : Fin m → ℤ} index (a * ∏ s, b s ^ e s)`. -/
theorem schofieldVanDenBergh_tuple_index_reduction
    (K : Type u) [Field K] {m : ℕ} (b : Fin m → BrauerGroup.{u, u} K) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
      (∀ s : Fin m, baseChange K L (b s) = 1) ∧
      ∀ (a : BrauerGroup.{u, u} K),
        (∀ e : Fin m → ℤ, index (baseChange K L a) ∣ index (a * ∏ s : Fin m, b s ^ e s)) ∧
        (∀ d : ℕ, (∀ e : Fin m → ℤ, d ∣ index (a * ∏ s : Fin m, b s ^ e s)) →
          d ∣ index (baseChange K L a)) := by
  induction m generalizing K with
  | zero =>
    refine ⟨K, inferInstance, Algebra.id K, fun s ↦ Fin.elim0 s, fun a ↦ ?_⟩
    refine ⟨fun e ↦ ?_, fun d hd ↦ ?_⟩
    · simp
    · simpa using hd Fin.elim0
  | succ m ih =>
    let b₀ : Fin m → BrauerGroup.{u, u} K := fun s ↦ b s.castSucc
    let bm : BrauerGroup.{u, u} K := b (Fin.last m)
    obtain ⟨L₁, hL₁f, hL₁a, hsplit₀, hidx₀⟩ := ih K b₀
    let _ := hL₁f
    let _ := hL₁a
    obtain ⟨L, hLf, hLa, hsplitm, hidxm⟩ :=
      schofieldVanDenBergh_index_reduction L₁ (baseChange K L₁ bm)
    let _ := hLf
    let _ := hLa
    let _ : Algebra K L := ((algebraMap L₁ L).comp (algebraMap K L₁)).toAlgebra
    have _ : IsScalarTower K L₁ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hcomp : ∀ x : BrauerGroup.{u, u} K,
        baseChange K L x = baseChange L₁ L (baseChange K L₁ x) := fun x ↦
      (DFunLike.congr_fun (baseChange_comp K L₁ L) x).symm
    refine ⟨L, inferInstance, inferInstance, fun s ↦ ?_, fun a ↦ ⟨fun e ↦ ?_, fun d hd ↦ ?_⟩⟩
    · refine Fin.lastCases ?_ (fun t ↦ ?_) s
      · rw [hcomp]; exact hsplitm
      · rw [hcomp, hsplit₀ t, map_one]
    · have hprod : ∏ s : Fin (m + 1), b s ^ e s =
          (∏ s : Fin m, b₀ s ^ e s.castSucc) * bm ^ e (Fin.last m) :=
        Fin.prod_univ_castSucc (fun s ↦ b s ^ e s)
      have hdvd₁ : index (baseChange K L a) ∣
          index (baseChange K L₁ (a * bm ^ e (Fin.last m))) := by
        rw [hcomp, map_mul, map_zpow]
        exact (hidxm (baseChange K L₁ a)).1 (e (Fin.last m))
      have hdvd₂ : index (baseChange K L₁ (a * bm ^ e (Fin.last m))) ∣
          index ((a * bm ^ e (Fin.last m)) * ∏ s : Fin m, b₀ s ^ e s.castSucc) :=
        (hidx₀ (a * bm ^ e (Fin.last m))).1 (fun s ↦ e s.castSucc)
      have heq : (a * bm ^ e (Fin.last m)) * ∏ s : Fin m, b₀ s ^ e s.castSucc =
          a * ∏ s : Fin (m + 1), b s ^ e s := by
        rw [hprod]; ac_rfl
      rw [heq] at hdvd₂
      exact hdvd₁.trans hdvd₂
    · rw [hcomp]
      refine (hidxm (baseChange K L₁ a)).2 d fun i ↦ ?_
      rw [← map_zpow, ← map_mul]
      refine (hidx₀ (a * bm ^ i)).2 d fun e₀ ↦ ?_
      let e : Fin (m + 1) → ℤ := Fin.snoc e₀ i
      have hprod : ∏ s : Fin (m + 1), b s ^ e s =
          (∏ s : Fin m, b₀ s ^ e₀ s) * bm ^ i := by
        rw [Fin.prod_univ_castSucc]
        simp [e, b₀, bm]
      have heq : (a * bm ^ i) * ∏ s : Fin m, b₀ s ^ e₀ s =
          a * ∏ s : Fin (m + 1), b s ^ e s := by
        rw [hprod]; ac_rfl
      rw [heq]
      exact hd e

/-- **Submodule form of Schofield–Van den Bergh index reduction**: over any field extension
`K₁ / k`, for any tuple `x : Fin r → BrauerGroup K₁` and any `ℤ`-submodule
`M : Submodule ℤ (Fin r → ℤ)`, there exists a field extension `K / K₁` (with `IsScalarTower k K₁ K`)
splitting every monomial `∏ s, x s ^ m s` with `m ∈ M` such that any `d : ℕ` dividing
`index (a * ∏ s, x s ^ m s)` for all `m ∈ M` also divides `index (baseChange K₁ K a)`. -/
theorem schofieldVanDenBergh_submodule_index_reduction
    (k K₁ : Type u) [Field k] [Field K₁] [Algebra k K₁]
    {r : ℕ} (x : Fin r → BrauerGroup.{u, u} K₁)
    (M : Submodule ℤ (Fin r → ℤ)) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : Algebra K₁ K)
      (_ : IsScalarTower k K₁ K),
      (∀ m ∈ M, ∏ s : Fin r, baseChange K₁ K (x s) ^ m s = 1) ∧
      (∀ (a : BrauerGroup.{u, u} K₁) (d : ℕ),
        (∀ m ∈ M, d ∣ index (a * ∏ s : Fin r, x s ^ m s)) →
        d ∣ index (baseChange K₁ K a)) := by
  have _ : IsNoetherian ℤ (Fin r → ℤ) := isNoetherian_of_isNoetherianRing_of_finite ℤ (Fin r → ℤ)
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian M
  let m : ℕ := S.card
  let eS : S ≃ Fin m := S.equivFin
  let g : Fin m → (Fin r → ℤ) := fun i ↦ (eS.symm i).1
  have hg_mem : ∀ i : Fin m, g i ∈ M := fun i ↦ by
    have hmem : g i ∈ (S : Set (Fin r → ℤ)) := (eS.symm i).2
    rw [← hS]
    exact Submodule.subset_span hmem
  have hspan : Submodule.span ℤ (Set.range g) = M := by
    have hrange : Set.range g = (S : Set (Fin r → ℤ)) := by
      ext v
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eS.symm i).2, fun hv ↦ ⟨eS ⟨v, hv⟩, ?_⟩⟩
      simp [g]
    rw [hrange, hS]
  let b : Fin m → BrauerGroup.{u, u} K₁ := fun i ↦ ∏ s : Fin r, x s ^ g i s
  obtain ⟨K, hKf, hKa, hsplit, hidx⟩ := schofieldVanDenBergh_tuple_index_reduction K₁ b
  let _ := hKf
  let _ := hKa
  let _ : Algebra k K := ((algebraMap K₁ K).comp (algebraMap k K₁)).toAlgebra
  have _ : IsScalarTower k K₁ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro v hv
    rw [← hspan] at hv
    induction hv using Submodule.span_induction with
    | mem v hv_range =>
      obtain ⟨i, rfl⟩ := hv_range
      have hbi := hsplit i
      simpa only [b, map_prod, map_zpow] using hbi
    | zero => simp
    | add u v _ _ hu hv =>
      have hprod : ∏ s : Fin r, baseChange K₁ K (x s) ^ (u + v) s =
          (∏ s : Fin r, baseChange K₁ K (x s) ^ u s) *
            (∏ s : Fin r, baseChange K₁ K (x s) ^ v s) := by
        simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
      rw [hprod, hu, hv, mul_one]
    | smul c v _ hv =>
      have hprod : ∏ s : Fin r, baseChange K₁ K (x s) ^ (c • v) s =
          (∏ s : Fin r, baseChange K₁ K (x s) ^ v s) ^ c := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_comm c, zpow_mul, Finset.prod_zpow]
      rw [hprod, hv, one_zpow]
  · intro a d hd
    refine (hidx a).2 d fun e ↦ ?_
    let v : Fin r → ℤ := ∑ i : Fin m, e i • g i
    have hv : v ∈ M := M.sum_mem fun i _ ↦ M.smul_mem (e i) (hg_mem i)
    have hzpow_sum : ∀ (y : BrauerGroup.{u, u} K₁) (t : Finset (Fin m)) (f : Fin m → ℤ),
        ∏ i ∈ t, y ^ f i = y ^ (∑ i ∈ t, f i) := by
      intro y t f
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hit ih => rw [Finset.prod_insert hit, Finset.sum_insert hit, ih, zpow_add]
    have hprod : ∏ i : Fin m, b i ^ e i = ∏ s : Fin r, x s ^ v s := by
      calc
        ∏ i : Fin m, (∏ s : Fin r, x s ^ g i s) ^ e i
            = ∏ i : Fin m, ∏ s : Fin r, x s ^ (g i s * e i) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [← Finset.prod_zpow]
              exact Finset.prod_congr rfl fun s _ ↦ (zpow_mul (x s) (g i s) (e i)).symm
        _ = ∏ s : Fin r, ∏ i : Fin m, x s ^ (e i * g i s) := by
              rw [Finset.prod_comm]
              exact Finset.prod_congr rfl fun s _ ↦ Finset.prod_congr rfl fun i _ ↦ by
                rw [mul_comm]
        _ = ∏ s : Fin r, x s ^ v s := by
              refine Finset.prod_congr rfl fun s _ ↦ ?_
              rw [hzpow_sum]
              simp [v, Finset.sum_apply]
    rw [hprod]
    exact hd v hv

/-- **Amitsur's Kernel Theorem for Severi–Brauer varieties**: for any field `K` and Brauer class
`b : BrauerGroup K`, there exists a field extension `L / K` (realized by `K(SB(b))`) such that
the kernel of `baseChange K L` is exactly the cyclic subgroup `Subgroup.zpowers b`. -/
theorem amitsur_ker_baseChange_severiBrauer
    (K : Type u) [Field K] (b : BrauerGroup.{u, u} K) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
      (baseChange K L).ker = Subgroup.zpowers b := by
  obtain ⟨L, hLf, hLa, hsplit, hidx⟩ := schofieldVanDenBergh_index_reduction K b
  let _ := hLf
  let _ := hLa
  refine ⟨L, inferInstance, inferInstance, ?_⟩
  ext a
  rw [MonoidHom.mem_ker]
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · have hidx_a : index (baseChange K L a) = 1 := by rw [ha, index_one]
    have hex_loc : ∀ p : ℕ, p.Prime →
        ∃ i : ℤ, ¬ p ∣ index (a * b ^ i) := by
      intro p hp
      by_contra h_all
      push Not at h_all
      have hdvd := (hidx a).2 p h_all
      rw [hidx_a] at hdvd
      exact hp.not_dvd_one hdvd
    have hproj_pow : ∀ (p : ℕ) (hp : p.Prime),
        ∃ j : ℤ, primaryProj K p hp a = (primaryProj K p hp b) ^ j := by
      intro p hp
      obtain ⟨i, hi⟩ := hex_loc p hp
      have hfact : (index (a * b ^ i)).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hi
      have hpi : index (primaryProj K p hp (a * b ^ i)) = 1 := by
        rw [index_primaryProj hp, hfact, pow_zero]
      have hproj1 : primaryProj K p hp (a * b ^ i) = 1 := index_eq_one_iff.mp hpi
      rw [map_mul, map_zpow] at hproj1
      refine ⟨-i, ?_⟩
      rw [zpow_neg]
      exact eq_inv_of_mul_eq_one_left hproj1
    set N : ℕ := _root_.orderOf b
    have hN_ne : N ≠ 0 := (orderOf_pos b).ne'
    choose jfun hjfun using fun p : {p // p ∈ N.primeFactors} ↦
      hproj_pow p.1 (Nat.prime_of_mem_primeFactors p.2)
    let j : ℕ → ℤ := fun p ↦ if hp : p ∈ N.primeFactors then jfun ⟨p, hp⟩ else 0
    have hj_mem : ∀ p (hp : p ∈ N.primeFactors),
        primaryProj K p (Nat.prime_of_mem_primeFactors hp) a =
          (primaryProj K p (Nat.prime_of_mem_primeFactors hp) b) ^ j p := by
      intro p hp
      simp only [j, hp, ↓reduceDIte]
      exact hjfun ⟨p, hp⟩
    obtain ⟨J, hJ⟩ := exists_int_modEq_finset_prime_pow N N.primeFactors
      (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) j
    have hproj_eq : ∀ (p : ℕ) (hp : p.Prime),
        primaryProj K p hp (b ^ J) = primaryProj K p hp a := by
      intro p hp
      by_cases hpm : p ∈ N.primeFactors
      · obtain ⟨k, hk⟩ := (Int.ModEq.dvd (hJ p hpm).symm :
            ((p ^ N.factorization p : ℕ) : ℤ) ∣ J - j p)
        have hJeq : J = j p + (p ^ N.factorization p : ℕ) * k := eq_add_of_sub_eq' hk
        rw [map_zpow, hJeq, zpow_add, zpow_mul, zpow_natCast,
          pow_primaryProj_factorization_orderOf_eq_one hp b, one_zpow, mul_one]
        exact (hj_mem p hpm).symm
      · have hp_ndvd : ¬ p ∣ N := fun hdvd ↦ hpm (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hN_ne⟩)
        have hb1 : primaryProj K p hp b = 1 :=
          not_not.mp (mt (primaryProj_ne_one_iff_dvd_orderOf hp b).mp hp_ndvd)
        obtain ⟨jp, hjp⟩ := hproj_pow p hp
        have ha1 : primaryProj K p hp a = 1 := by rw [hjp, hb1, one_zpow]
        rw [map_zpow, hb1, one_zpow, ha1]
    have hpow_eq : b ^ J = a := by
      apply Additive.ofMul.injective
      apply (brauerGroupEquivDirectSumPrimary K).injective
      refine DirectSum.ext fun p ↦ Additive.toMul.injective (Subtype.ext ?_)
      have h1 := brauerGroupEquivDirectSumPrimary_apply K (b ^ J) p
      have h2 := brauerGroupEquivDirectSumPrimary_apply K a p
      rw [h1, h2]
      exact hproj_eq (p : ℕ) p.prop
    exact Subgroup.mem_zpowers_iff.mpr ⟨J, hpow_eq⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    rw [map_zpow, hsplit, one_zpow]

/-- Explicit elementwise form of `amitsur_ker_baseChange_severiBrauer`: for any field `K` and
Brauer class `b : BrauerGroup K`, there exists a field extension `L / K` such that
`baseChange K L a = 1 ↔ a ∈ Subgroup.zpowers b` for all `a : BrauerGroup K`. -/
theorem exists_baseChange_eq_one_iff_mem_zpowers
    (K : Type u) [Field K] (b : BrauerGroup.{u, u} K) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
      ∀ a : BrauerGroup.{u, u} K, baseChange K L a = 1 ↔ a ∈ Subgroup.zpowers b := by
  obtain ⟨L, hLf, hLa, hker⟩ := amitsur_ker_baseChange_severiBrauer K b
  refine ⟨L, hLf, hLa, fun a ↦ ?_⟩
  rw [← MonoidHom.mem_ker, hker]

/-- **Amitsur separation corollary**: if `c ∉ Subgroup.zpowers b` in `BrauerGroup K`, then there
exists a field extension `L / K` splitting `b` (`baseChange K L b = 1`) without splitting `c`
(`baseChange K L c ≠ 1`). -/
theorem exists_baseChange_eq_one_and_ne_one_of_notMem_zpowers
    (K : Type u) [Field K] {b c : BrauerGroup.{u, u} K}
    (hc : c ∉ Subgroup.zpowers b) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L),
      baseChange K L b = 1 ∧ baseChange K L c ≠ 1 := by
  obtain ⟨L, hLf, hLa, hiff⟩ := exists_baseChange_eq_one_iff_mem_zpowers K b
  exact ⟨L, hLf, hLa, (hiff b).2 (Subgroup.mem_zpowers b), mt (hiff c).1 hc⟩

end Corollaries

end TauCeti.BrauerGroup
