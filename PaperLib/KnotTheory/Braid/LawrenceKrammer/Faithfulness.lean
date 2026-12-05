/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Braid.ArtinMonoid.Basic
public import PaperLib.GroupTheory.Braid.GarsideTwist
public import PaperLib.RepresentationTheory.Braid.LawrenceKrammer.Representation
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.GroupTheory.Perm.Coxeter

import PaperLib.RepresentationTheory.Braid.LawrenceKrammer.Specialization
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Coxeter.BraidEquivalence

/-!
# Lawrence–Krammer–Bigelow Monoid Action, Garside Twist Action, and Low-Strand Faithfulness

This module develops foundational results for the Lawrence–Krammer–Bigelow (LKB) representation of
Artin braid groups `TauCeti.BraidGroup n` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Positive-monoid representation**: proves Coxeter braid-word compatibility for `krammerMatrix`
   and constructs the positive Artin–Tits monoid representation `krammerMonoidRep` on
   `TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))`, compatible with `krammerRep` along
   `ArtinMonoid.toArtinGroup`.
2. **Two-strand criterion and general Garside twist action**: proves injectivity of
   `krammerRep 2 q t` whenever `t * q ^ 2` has infinite order in `Rˣ`, and proves for every
   `n : ℕ` that `krammerRep n q t (halfTwist n)` acts on basis vectors by
   `(t * q ^ n) • Pi.single p.rev 1`, whence `krammerRep n q t (fullTwist n)` acts by the scalar
   `(t * q ^ n) ^ 2`.
3. **Universal two-variable representation and faithfulness**: defines `krammerTwoVarRep n` and
   `krammerTwoVarMonoidRep n` over `LaurentPolynomial (LaurentPolynomial ℤ)`, proves injectivity of
   `krammerMonoidRep n 1 1` (`n ≠ 2`) and `krammerTwoVarMonoidRep n` (all `n : ℕ`) on Matsumoto
   simple elements `ArtinMonoid.simpleLift (permCoxeterSystem n)`, and proves faithfulness of
   `krammerTwoVarRep 2` and `krammerTwoVarRep 3`.

## Main declarations

- `PaperLib.KnotTheory.Braid.LawrenceKrammer.krammerMatrix_braidWord`,
  `PaperLib.KnotTheory.Braid.LawrenceKrammer.krammerMonoidRep`,
  `PaperLib.KnotTheory.Braid.LawrenceKrammer.krammerMonoidRep_gen`,
  `PaperLib.KnotTheory.Braid.LawrenceKrammer.krammerMonoidRep_ofWord`,
  `PaperLib.KnotTheory.Braid.LawrenceKrammer.coe_krammerRep_toArtinGroup`:
  positive Artin–Tits monoid LKB representation and compatibility with `krammerRep`.
- `PaperLib.KnotTheory.Braid.LawrenceKrammer.krammerRep_two_injective_of_zpow`,
  `PaperLib.KnotTheory.Braid.LawrenceKrammer.krammerRep_halfTwist_mulVec_single`,
  `PaperLib.KnotTheory.Braid.LawrenceKrammer.krammerRep_fullTwist`:
  two-strand infinite-order faithfulness criterion and general `n`-strand Garside half/full-twist
  scalar actions.
- `PaperLib.KnotTheory.Braid.LawrenceKrammer.krammerMonoidRep_one_one_simpleLift_injective`,
  `PaperLib.KnotTheory.Braid.LawrenceKrammer.twoVarQ`,
  `PaperLib.KnotTheory.Braid.LawrenceKrammer.twoVarT`,
  `PaperLib.KnotTheory.Braid.LawrenceKrammer.krammerTwoVarRep`,
  `PaperLib.KnotTheory.Braid.LawrenceKrammer.krammerTwoVarMonoidRep`,
  `PaperLib.KnotTheory.Braid.LawrenceKrammer.krammerTwoVarRep_two_injective`,
  `PaperLib.KnotTheory.Braid.LawrenceKrammer.krammerTwoVarMonoidRep_simpleLift_injective`,
  `PaperLib.KnotTheory.Braid.LawrenceKrammer.krammerTwoVarRep_three_injective`:
  universal two-variable LKB representations, simple-element injectivity, and faithfulness on
  `BraidGroup 2` and `BraidGroup 3`.

## References

- R. J. Lawrence, "Homological representations of the Hecke algebra", *Comm. Math. Phys.* **135**
  (1990), 141–191 (DOI: `10.1007/bf02097660`).
- S. J. Bigelow, "Braid groups are linear", *J. Amer. Math. Soc.* **14** (2001), no. 2, 471–486
  (DOI: `10.1090/s0894-0347-00-00361-1`).
- D. Krammer, "Braid groups are linear", *Ann. of Math.* (2) **155** (2002), no. 1, 131–156
  (DOI: `10.2307/3062152`).
- C. Kassel and V. Turaev, *Braid Groups*, Graduate Texts in Mathematics **247**, Springer, 2008,
  Ch. 3 (DOI: `10.1007/978-0-387-68548-9`).
-/

public section

namespace PaperLib.KnotTheory.Braid.LawrenceKrammer

open Matrix TauCeti TauCeti.BraidGroup

/-! ### 1. Positive Braid Monoid Representation -/

section KrammerMonoid

private lemma coxeterMatrix_A_apply_of_dist_ge_two {m : ℕ} {i j : Fin m}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : CoxeterMatrix.A m i j = 2 := by
  have hne : i ≠ j := fun heq ↦ by subst heq; omega
  have hnot1 : (i : ℕ) + 1 ≠ j ∧ (j : ℕ) + 1 ≠ i := ⟨by omega, by omega⟩
  simp [CoxeterMatrix.A, hne, hnot1.1, hnot1.2]

private lemma coxeterMatrix_A_apply_of_adj {m : ℕ} {i j : Fin m}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) : CoxeterMatrix.A m i j = 3 := by
  have hne : i ≠ j := fun heq ↦ by subst heq; omega
  rcases h with h1 | h2 <;> simp [CoxeterMatrix.A, *]

/-- Each pair of elementary LKB matrices `krammerMatrix q t` satisfies the Artin–Tits Coxeter
braid-word relation of type $A_{n-1}$. -/
theorem krammerMatrix_braidWord {n : ℕ} {R : Type*} [CommRing R] (q t : R)
    (i j : Fin (n - 1)) :
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j).map (krammerMatrix q t)).prod =
      ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i).map
        (krammerMatrix q t)).prod := by
  rw [prod_map_braidWord_eq_iff_alternatingProd]
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    · rw [coxeterMatrix_A_apply_of_adj hadj, Monoid.alternatingProd_three,
        Monoid.alternatingProd_three]
      exact (krammerMatrix_braid q t hadj.symm).symm
    · have hdist : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by
        have hv : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h); omega
      rw [coxeterMatrix_A_apply_of_dist_ge_two hdist, Monoid.alternatingProd_two,
        Monoid.alternatingProd_two]
      exact krammerMatrix_mul_comm q t hdist

/-- The Lawrence–Krammer–Bigelow representation of the positive Artin–Tits braid monoid
`TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))` into `Matrix (StrandPair n) (StrandPair n) R`. -/
def krammerMonoidRep (n : ℕ) {R : Type*} [CommRing R] (q t : R) :
    ArtinMonoid (CoxeterMatrix.A (n - 1)) →* Matrix (StrandPair n) (StrandPair n) R :=
  ArtinMonoid.lift (CoxeterMatrix.A (n - 1)) (krammerMatrix q t) (krammerMatrix_braidWord q t)

/-- Evaluating `krammerMonoidRep n q t` on a standard generator `ArtinMonoid.gen _ i`. -/
@[simp, grind =]
theorem krammerMonoidRep_gen (n : ℕ) {R : Type*} [CommRing R] (q t : R) (i : Fin (n - 1)) :
    krammerMonoidRep n q t (ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i) = krammerMatrix q t i :=
  ArtinMonoid.lift_gen _ _ _ i

/-- Evaluating `krammerMonoidRep n q t` on a word `ArtinMonoid.ofWord _ w`. -/
@[simp, grind =]
theorem krammerMonoidRep_ofWord (n : ℕ) {R : Type*} [CommRing R] (q t : R)
    (w : List (Fin (n - 1))) :
    krammerMonoidRep n q t (ArtinMonoid.ofWord (CoxeterMatrix.A (n - 1)) w) =
      (w.map (krammerMatrix q t)).prod :=
  ArtinMonoid.lift_ofWord _ _ _ w

/-- Compatibility of `krammerRep` and `krammerMonoidRep` along `ArtinMonoid.toArtinGroup`. -/
@[simp, grind =]
theorem coe_krammerRep_toArtinGroup (n : ℕ) {R : Type*} [CommRing R] (q t : Rˣ)
    (x : ArtinMonoid (CoxeterMatrix.A (n - 1))) :
    (krammerRep n q t (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x) :
        Matrix (StrandPair n) (StrandPair n) R) = krammerMonoidRep n (q : R) (t : R) x := by
  have hhom : (Units.coeHom (Matrix (StrandPair n) (StrandPair n) R)).comp
      ((krammerRep n q t).comp (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)))) =
        krammerMonoidRep n (q : R) (t : R) :=
    ArtinMonoid.hom_ext fun i ↦ by simp [ArtinMonoid.toArtinGroup_gen, ← sigma_eq_gen]
  exact DFunLike.congr_fun hhom x

end KrammerMonoid

/-! ### 2. Two-Strand Faithfulness Criterion and General Garside Twist Action -/

section TwoStrandAndGarsideTwist

private lemma braidGroup_two_eq_zpow_sigma_zero (b : BraidGroup 2) :
    b = sigma 0 ^ Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (2 - 1)) b) := by
  let revHom : Multiplicative ℤ →* BraidGroup 2 :=
    ⟨⟨fun k ↦ sigma 0 ^ Multiplicative.toAdd k, by simp⟩, fun _ _ ↦ by simp [zpow_add]⟩
  have hcomp : revHom.comp (ArtinGroup.exponentSum (CoxeterMatrix.A (2 - 1))) =
      MonoidHom.id (BraidGroup 2) := BraidGroup.hom_ext fun i ↦ by
    have hi : i = 0 := Fin.ext (by omega); subst hi
    change revHom (ArtinGroup.exponentSum (CoxeterMatrix.A (2 - 1)) (sigma 0)) = sigma 0
    rw [exponentSum_sigma]; simp [revHom]
  exact (DFunLike.congr_fun hcomp b).symm

/-- Injectivity of `krammerRep 2 q t` whenever `t * q ^ 2` has infinite order in `Rˣ`. -/
theorem krammerRep_two_injective_of_zpow {R : Type*} [CommRing R] {q t : Rˣ}
    (htq : ∀ k : ℤ, (t * q ^ 2) ^ k = 1 → k = 0) : Function.Injective (krammerRep 2 q t) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro b hb
  rw [MonoidHom.mem_ker] at hb
  set k : ℤ := Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (2 - 1)) b)
  have hbk : b = sigma 0 ^ k := braidGroup_two_eq_zpow_sigma_zero b
  let sc : Rˣ →* GL (StrandPair 2) R := Units.map (Matrix.scalar (StrandPair 2)).toMonoidHom
  have htwo_eq : ∀ p : StrandPair 2, p = adjPair 0 := fun ⟨⟨a, c⟩, hac⟩ ↦ by
    rw [Fin.lt_def] at hac
    have hac_eq : a = 0 ∧ c = 1 := by fin_cases a <;> fin_cases c <;> simp_all
    exact StrandPair.ext (Fin.ext (by simp [hac_eq.1])) (Fin.ext (by simp [hac_eq.2]))
  have hgen : krammerRep 2 q t (sigma 0) = sc (t * q ^ 2) := Units.ext <| by
    ext r p; rw [htwo_eq r, htwo_eq p, krammerRep_sigma, coe_krammerGL, krammerMatrix_apply,
      krammerVec_adjPair, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Units.val_mul, Units.val_pow_eq_pow_val]
  have hk_gl : sc ((t * q ^ 2) ^ k) = 1 := by rw [map_zpow, ← hgen, ← map_zpow, ← hbk, hb]
  have hsc_inj : Function.Injective sc := fun u v huv ↦ Units.ext <| by
    have hent := congrArg (fun g : GL (StrandPair 2) R ↦ (g : Matrix (StrandPair 2) (StrandPair 2)
      R) (adjPair 0) (adjPair 0)) huv
    simpa [sc, Matrix.scalar_apply] using hent
  rw [hbk, htq k (hsc_inj (hk_gl.trans (map_one sc).symm)), zpow_zero]

private lemma ext_of_mulVec_single {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    {A B : Matrix α α R} (h : ∀ p : α, A *ᵥ Pi.single p 1 = B *ᵥ Pi.single p 1) : A = B := by
  ext r p; simpa [Matrix.mulVec_single_one] using congrFun (h p) r

private def pairAt (N a b : ℕ) (hab : a < b) (hb : b < N) : StrandPair N :=
  StrandPair.mk' ⟨a, by omega⟩ ⟨b, hb⟩ (Fin.mk_lt_mk.mpr hab)

private lemma pairAt_ext {N a₁ b₁ a₂ b₂ : ℕ} {h₁ : a₁ < b₁} {hb₁ : b₁ < N}
    {h₂ : a₂ < b₂} {hb₂ : b₂ < N} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    pairAt N a₁ b₁ h₁ hb₁ = pairAt N a₂ b₂ h₂ hb₂ := by
  subst ha hb; rfl

private lemma pairAt_rev {N a b : ℕ} (hab : a < b) (hb : b < N) :
    (pairAt N a b hab hb).rev = pairAt N (N - 1 - b) (N - 1 - a) (by omega) (by omega) :=
  StrandPair.ext (Fin.ext (by simp [pairAt, Fin.val_rev]; omega))
    (Fin.ext (by simp [pairAt, Fin.val_rev]; omega))

private lemma adjPair_eq_pairAt {N i : ℕ} (hi : i < N - 1) :
    adjPair (n := N) ⟨i, hi⟩ = pairAt N i (i + 1) (Nat.lt_succ_self i) (by omega) :=
  StrandPair.ext (Fin.ext (val_strand _)) (Fin.ext (val_strandSucc _))

private lemma krammerMatrix_pairAt_disjoint {R : Type*} [CommRing R] (q₀ t₀ : R) {N i : ℕ}
    (hi : i < N - 1) {a b : ℕ} (hab : a < b) (hb : b < N) (h : b < i ∨ i + 1 < a) :
    krammerMatrix (n := N) q₀ t₀ ⟨i, hi⟩ *ᵥ Pi.single (pairAt N a b hab hb) 1 =
      Pi.single (pairAt N a b hab hb) 1 := by
  rw [krammerMatrix_mulVec_single, krammerVec_of_disjoint]
  rcases h with hbi | hia
  · exact Or.inl (Fin.lt_def.mpr (by simpa [pairAt, val_strand] using hbi))
  · exact Or.inr (Fin.lt_def.mpr (by simpa [pairAt, val_strandSucc] using hia))

private lemma krammerMatrix_pairAt_lt_eq {R : Type*} [CommRing R] (q₀ t₀ : R) {N i : ℕ}
    (hi : i < N - 1) {a : ℕ} (hai : a < i) :
    krammerMatrix (n := N) q₀ t₀ ⟨i, hi⟩ *ᵥ Pi.single (pairAt N a i hai (by omega)) 1 =
      (1 - q₀) • Pi.single (pairAt N a i hai (by omega)) 1 +
        q₀ • Pi.single (pairAt N a (i + 1) (by omega) (by omega)) 1 := by
  rw [krammerMatrix_mulVec_single,
    krammerVec_of_lt_eq_strand q₀ t₀ ⟨i, hi⟩ (Fin.ext (by simp [pairAt, val_strand]))]
  congr 3
  exact StrandPair.ext rfl (Fin.ext (by simp [pairAt, val_strandSucc]))

private lemma krammerMatrix_pairAt_lt_succ {R : Type*} [CommRing R] (q₀ t₀ : R) {N i : ℕ}
    (hi : i < N - 1) {a : ℕ} (hai : a < i) :
    krammerMatrix (n := N) q₀ t₀ ⟨i, hi⟩ *ᵥ Pi.single (pairAt N a (i + 1) (by omega) (by omega)) 1 =
      Pi.single (pairAt N a i hai (by omega)) 1 +
        (t₀ * q₀ * (q₀ - 1)) •
          Pi.single (pairAt N i (i + 1) (Nat.lt_succ_self i) (by omega)) 1 := by
  rw [krammerMatrix_mulVec_single,
    krammerVec_of_lt_eq_strandSucc q₀ t₀ ⟨i, hi⟩
      (Fin.lt_def.mpr (by simpa [pairAt, val_strand] using hai))
      (Fin.ext (by simp [pairAt, val_strandSucc])),
    adjPair_eq_pairAt]
  congr 2
  exact StrandPair.ext rfl (Fin.ext (by simp [pairAt, val_strand]))

private lemma krammerMatrix_pairAt_straddle {R : Type*} [CommRing R] (q₀ t₀ : R) {N i : ℕ}
    (hi : i < N - 1) {a b : ℕ} (hai : a < i) (hib : i + 1 < b) (hb : b < N) :
    krammerMatrix (n := N) q₀ t₀ ⟨i, hi⟩ *ᵥ Pi.single (pairAt N a b (by omega) hb) 1 =
      Pi.single (pairAt N a b (by omega) hb) 1 +
        (t₀ * (q₀ - 1) ^ 2) •
          Pi.single (pairAt N i (i + 1) (Nat.lt_succ_self i) (by omega)) 1 := by
  rw [krammerMatrix_mulVec_single,
    krammerVec_of_straddle q₀ t₀ ⟨i, hi⟩
      (Fin.lt_def.mpr (by simpa [pairAt, val_strand] using hai))
      (Fin.lt_def.mpr (by simpa [pairAt, val_strandSucc] using hib)),
    adjPair_eq_pairAt]

private lemma krammerMatrix_pairAt_adj {R : Type*} [CommRing R] (q₀ t₀ : R) {N i : ℕ}
    (hi : i < N - 1) :
    krammerMatrix (n := N) q₀ t₀ ⟨i, hi⟩ *ᵥ
        Pi.single (pairAt N i (i + 1) (Nat.lt_succ_self i) (by omega)) 1 =
      (t₀ * q₀ ^ 2) • Pi.single (pairAt N i (i + 1) (Nat.lt_succ_self i) (by omega)) 1 := by
  rw [← adjPair_eq_pairAt hi, krammerMatrix_mulVec_single, krammerVec_adjPair]

private lemma krammerMatrix_pairAt_eq_lt {R : Type*} [CommRing R] (q₀ t₀ : R) {N i : ℕ}
    (hi : i < N - 1) {b : ℕ} (hib : i + 1 < b) (hb : b < N) :
    krammerMatrix (n := N) q₀ t₀ ⟨i, hi⟩ *ᵥ Pi.single (pairAt N i b (by omega) hb) 1 =
      Pi.single (pairAt N (i + 1) b hib hb) 1 +
        (t₀ * q₀ * (q₀ - 1)) •
          Pi.single (pairAt N i (i + 1) (Nat.lt_succ_self i) (by omega)) 1 := by
  rw [krammerMatrix_mulVec_single,
    krammerVec_of_eq_strand_lt q₀ t₀ ⟨i, hi⟩
      (Fin.ext (by simp [pairAt, val_strand]))
      (Fin.lt_def.mpr (by simpa [pairAt, val_strandSucc] using hib)),
    adjPair_eq_pairAt]
  congr 2
  exact StrandPair.ext (Fin.ext (by simp [pairAt, val_strandSucc])) rfl

private lemma krammerMatrix_pairAt_succ_lt {R : Type*} [CommRing R] (q₀ t₀ : R) {N i : ℕ}
    (hi : i < N - 1) {b : ℕ} (hib : i + 1 < b) (hb : b < N) :
    krammerMatrix (n := N) q₀ t₀ ⟨i, hi⟩ *ᵥ Pi.single (pairAt N (i + 1) b hib hb) 1 =
      q₀ • Pi.single (pairAt N i b (by omega) hb) 1 +
        (1 - q₀) • Pi.single (pairAt N (i + 1) b hib hb) 1 := by
  rw [krammerMatrix_mulVec_single,
    krammerVec_of_eq_strandSucc_lt q₀ t₀ ⟨i, hi⟩ (Fin.ext (by simp [pairAt, val_strandSucc]))]
  congr 3
  exact StrandPair.ext (Fin.ext (by simp [pairAt, val_strand])) rfl

private lemma krammerRep_descSweep_succ {R : Type*} [CommRing R] (n : ℕ) (q t : Rˣ)
    {j k len : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ n) (hlen : len ≤ n) :
    (krammerRep (n + 1) q t (descSweep (n + 1) 0 len) :
        Matrix (StrandPair (n + 1)) (StrandPair (n + 1)) R) *ᵥ
        Pi.single (pairAt (n + 1) j k hjk (by omega)) 1 =
      if _ : len < j then Pi.single (pairAt (n + 1) j k hjk (by omega)) 1
      else if hlk : len < k then
        (q : R) • Pi.single (pairAt (n + 1) (j - 1) k (by omega) (by omega)) 1 +
          (1 - (q : R)) • Pi.single (pairAt (n + 1) len k hlk (by omega)) 1
      else (q : R) • Pi.single (pairAt (n + 1) (j - 1) (k - 1) (by omega) (by omega)) 1 := by
  induction len with
  | zero =>
    rw [descSweep_zero, map_one, Units.val_one, Matrix.one_mulVec, dite_eq_left (by omega)]
  | succ m ih =>
    have hms : m < (n + 1) - 1 := by omega
    rw [descSweep_succ, zero_add, sigmaNat_eq_sigma hms, map_mul, Units.val_mul,
      ← Matrix.mulVec_mulVec, coe_krammerRep_sigma, ih (by omega)]
    by_cases hm1 : m + 1 < j
    · rw [dite_eq_left (by omega), dite_eq_left hm1,
        krammerMatrix_pairAt_disjoint _ _ hms hjk (by omega) (Or.inr (by omega))]
    · by_cases hm0 : m < j
      · have hmj : m + 1 = j := by omega
        rw [dite_eq_left hm0, dite_eq_right hm1, dite_eq_left (by omega),
          show pairAt (n + 1) j k hjk (by omega) =
            pairAt (n + 1) (m + 1) k (hmj ▸ hjk) (by omega) from pairAt_ext hmj.symm rfl,
          krammerMatrix_pairAt_succ_lt _ _ hms (b := k) (by omega) (by omega)]
        congr 1
        exact congrArg (fun x ↦ _ • Pi.single x 1) (pairAt_ext (by omega) rfl)
      · by_cases hmk : m + 1 < k
        · rw [dite_eq_right hm0, dite_eq_left (by omega), dite_eq_right hm1, dite_eq_left hmk,
            Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            krammerMatrix_pairAt_straddle _ _ hms (by omega) (by omega) (by omega),
            krammerMatrix_pairAt_eq_lt _ _ hms (by omega) (by omega)]
          module
        · by_cases hm_lt_k : m < k
          · have hmk1 : m + 1 = k := by omega
            rw [dite_eq_right hm0, dite_eq_left hm_lt_k, dite_eq_right hm1, dite_eq_right hmk,
              Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
              show pairAt (n + 1) (j - 1) k (by omega) (by omega) =
                pairAt (n + 1) (j - 1) (m + 1) (by omega) (by omega) from
                  pairAt_ext rfl hmk1.symm,
              krammerMatrix_pairAt_lt_succ _ _ hms (a := j - 1) (by omega)]
            have hadj : pairAt (n + 1) m k hm_lt_k (by omega) =
                pairAt (n + 1) m (m + 1) (Nat.lt_succ_self m) (by omega) :=
              pairAt_ext rfl hmk1.symm
            rw [hadj, krammerMatrix_pairAt_adj _ _ hms]
            have hres : pairAt (n + 1) (j - 1) m (by omega) (by omega) =
                pairAt (n + 1) (j - 1) (k - 1) (by omega) (by omega) :=
              pairAt_ext rfl (by omega)
            rw [hres]; module
          · rw [dite_eq_right hm0, dite_eq_right hm_lt_k, dite_eq_right hm1, dite_eq_right hmk,
              Matrix.mulVec_smul,
              krammerMatrix_pairAt_disjoint _ _ hms (by omega) (by omega) (Or.inl (by omega))]

private lemma krammerRep_halfTwist_succ_step {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (q t : Rˣ) (ih : ∀ p : StrandPair n,
      (krammerRep n q t (halfTwist n) : Matrix (StrandPair n) (StrandPair n) R) *ᵥ
          Pi.single p 1 =
        ((t : R) * (q : R) ^ n) • Pi.single p.rev 1) :
    ∀ p : StrandPair (n + 1),
      (krammerRep (n + 1) q t (halfTwist (n + 1)) :
          Matrix (StrandPair (n + 1)) (StrandPair (n + 1)) R) *ᵥ Pi.single p 1 =
        ((t : R) * (q : R) ^ (n + 1)) • Pi.single p.rev 1 := by
  have hfact : halfTwist (n + 1) = castSuccHom n (halfTwist n) * descSweep (n + 1) 0 n := by
    rcases n with _ | m; · omega
    rw [halfTwist_def, partialHalfTwist_succ, ← strandIncl_halfTwist m, ← castSuccHom_succ]
  have hcast : ∀ p₀ : StrandPair n,
      (krammerRep (n + 1) q t (castSuccHom n (halfTwist n)) :
          Matrix (StrandPair (n + 1)) (StrandPair (n + 1)) R) *ᵥ Pi.single p₀.castSucc 1 =
        ((t : R) * (q : R) ^ n) • Pi.single p₀.rev.castSucc 1 := fun p₀ ↦ by
    rw [← krammerModuleRep_apply, ← BraidGroup.strandPairCastSuccLinearMap_single,
      BraidGroup.krammerModuleRep_castSuccHom_comp, krammerModuleRep_apply, ih p₀, map_smul,
      BraidGroup.strandPairCastSuccLinearMap_single]
  have hsucc : ∀ {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ n),
      (krammerRep (n + 1) q t (halfTwist (n + 1)) :
          Matrix (StrandPair (n + 1)) (StrandPair (n + 1)) R) *ᵥ
          Pi.single (pairAt (n + 1) j k hjk (by omega)) 1 =
        ((t : R) * (q : R) ^ (n + 1)) •
          Pi.single (pairAt (n + 1) (n - k) (n - j) (by omega) (by omega)) 1 := by
    intro j k hj hjk hk
    let p₀ : StrandPair n := pairAt n (j - 1) (k - 1) (by omega) (by omega)
    have hds := krammerRep_descSweep_succ n q t hj hjk hk le_rfl
    have hnj : ¬(n < j) := by omega
    have hnk : ¬(n < k) := by omega
    rw [dite_eq_right hnj, dite_eq_right hnk] at hds
    have hp₀c : p₀.castSucc = pairAt (n + 1) (j - 1) (k - 1) (by omega) (by omega) :=
      StrandPair.ext (Fin.ext rfl) (Fin.ext rfl)
    have hp₀r : p₀.rev.castSucc =
        pairAt (n + 1) (n - k) (n - j) (by omega) (by omega) := by
      rw [pairAt_rev]
      exact StrandPair.ext (Fin.ext (by simp [pairAt]; omega))
        (Fin.ext (by simp [pairAt]; omega))
    rw [hfact, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hds, Matrix.mulVec_smul,
      ← hp₀c, hcast p₀, hp₀r, smul_smul]
    congr 1; ring
  have hzero_ge_two : ∀ {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ n),
      (krammerRep (n + 1) q t (halfTwist (n + 1)) :
          Matrix (StrandPair (n + 1)) (StrandPair (n + 1)) R) *ᵥ
          Pi.single (pairAt (n + 1) 0 k (by omega) (by omega)) 1 =
        ((t : R) * (q : R) ^ (n + 1)) •
          Pi.single (pairAt (n + 1) (n - k) n (by omega) (by omega)) 1 := by
    intro k hk2 hk
    let M : Matrix (StrandPair (n + 1)) (StrandPair (n + 1)) R :=
      krammerRep (n + 1) q t (halfTwist (n + 1))
    let p₀ := pairAt (n + 1) 0 k (by omega) (by omega)
    let p₁ := pairAt (n + 1) 1 k (by omega) (by omega)
    have hk0 : krammerMatrix (n := n + 1) (q : R) (t : R) ⟨0, by omega⟩ *ᵥ Pi.single p₁ 1 =
        (q : R) • Pi.single p₀ 1 + (1 - (q : R)) • Pi.single p₁ 1 :=
      krammerMatrix_pairAt_succ_lt (q : R) (t : R) (by omega) (by omega) (by omega)
    have hM0 : M *ᵥ (krammerMatrix (n := n + 1) (q : R) (t : R) ⟨0, by omega⟩ *ᵥ
        Pi.single p₁ 1) =
        ((t : R) * (q : R) ^ (n + 1)) •
          (krammerMatrix (n := n + 1) (q : R) (t : R) ⟨n - 1, by omega⟩ *ᵥ
            Pi.single (pairAt (n + 1) (n - k) (n - 1) (by omega) (by omega)) 1) := by
      have hbraid : halfTwist (n + 1) * sigma (n := n + 1) ⟨0, by omega⟩ =
          sigma ⟨n - 1, by omega⟩ * halfTwist (n + 1) := by
        have h := halfTwist_mul_sigma (n + 1) ⟨0, by omega⟩
        rwa [show (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ from Fin.ext (by simp)] at h
      calc
        M *ᵥ (krammerMatrix (n := n + 1) (q : R) (t : R) ⟨0, by omega⟩ *ᵥ Pi.single p₁ 1)
          = (krammerRep (n + 1) q t (halfTwist (n + 1) * sigma ⟨0, by omega⟩) :
              Matrix (StrandPair (n + 1)) (StrandPair (n + 1)) R) *ᵥ Pi.single p₁ 1 := by
            rw [map_mul, Units.val_mul, coe_krammerRep_sigma, Matrix.mulVec_mulVec]
        _ = (krammerRep (n + 1) q t (sigma ⟨n - 1, by omega⟩ * halfTwist (n + 1)) :
              Matrix (StrandPair (n + 1)) (StrandPair (n + 1)) R) *ᵥ Pi.single p₁ 1 := by
            rw [hbraid]
        _ = krammerMatrix (n := n + 1) (q : R) (t : R) ⟨n - 1, by omega⟩ *ᵥ
              (M *ᵥ Pi.single p₁ 1) := by
            rw [map_mul, Units.val_mul, coe_krammerRep_sigma, Matrix.mulVec_mulVec]
        _ = _ := by
            rw [hsucc le_rfl (by omega) hk, Matrix.mulVec_smul]
    rw [hk0, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      krammerMatrix_pairAt_lt_eq (q : R) (t : R) (by omega) (by omega),
      hsucc le_rfl (by omega) hk] at hM0
    have hq_mul : (q : R) • (M *ᵥ Pi.single p₀ 1) =
        (q : R) • (((t : R) * (q : R) ^ (n + 1)) •
          Pi.single (pairAt (n + 1) (n - k) n (by omega) (by omega)) 1) := by
      have heq := congrArg (· - (1 - (q : R)) • (((t : R) * (q : R) ^ (n + 1)) •
        Pi.single (pairAt (n + 1) (n - k) (n - 1) (by omega) (by omega)) 1)) hM0
      calc
        (q : R) • (M *ᵥ Pi.single p₀ 1)
          = (q : R) • (M *ᵥ Pi.single p₀ 1) +
              (1 - (q : R)) • (((t : R) * (q : R) ^ (n + 1)) •
                Pi.single (pairAt (n + 1) (n - k) (n - 1) (by omega) (by omega)) 1) -
              (1 - (q : R)) • (((t : R) * (q : R) ^ (n + 1)) •
                Pi.single (pairAt (n + 1) (n - k) (n - 1) (by omega) (by omega)) 1) := by
            module
        _ = (q : R) • (((t : R) * (q : R) ^ (n + 1)) •
              Pi.single (pairAt (n + 1) (n - k) n (by omega) (by omega)) 1) := by
            have hpair : pairAt (n + 1) (n - k) (n - 1 + 1) (by omega) (by omega) =
                pairAt (n + 1) (n - k) n (by omega) (by omega) := pairAt_ext rfl (by omega)
            rw [heq, hpair]; module
    have hinv := congrArg (((q⁻¹ : Rˣ) : R) • ·) hq_mul
    simpa [smul_smul, Units.inv_mul] using hinv
  have hzero_one :
      (krammerRep (n + 1) q t (halfTwist (n + 1)) :
          Matrix (StrandPair (n + 1)) (StrandPair (n + 1)) R) *ᵥ
          Pi.single (pairAt (n + 1) 0 1 (by decide) (by omega)) 1 =
        ((t : R) * (q : R) ^ (n + 1)) •
          Pi.single (pairAt (n + 1) (n - 1) n (by omega) (by omega)) 1 := by
    let M : Matrix (StrandPair (n + 1)) (StrandPair (n + 1)) R :=
      krammerRep (n + 1) q t (halfTwist (n + 1))
    let p₀ := pairAt (n + 1) 0 1 (by decide) (by omega)
    let p₂ := pairAt (n + 1) 0 2 (by decide) (by omega)
    let p₁₂ := pairAt (n + 1) 1 2 (by decide) (by omega)
    have hk1 : krammerMatrix (n := n + 1) (q : R) (t : R) ⟨1, by omega⟩ *ᵥ Pi.single p₂ 1 =
        Pi.single p₀ 1 + ((t : R) * (q : R) * ((q : R) - 1)) • Pi.single p₁₂ 1 :=
      krammerMatrix_pairAt_lt_succ (q : R) (t : R) (by omega) (by decide)
    have hM1 : M *ᵥ (krammerMatrix (n := n + 1) (q : R) (t : R) ⟨1, by omega⟩ *ᵥ
        Pi.single p₂ 1) =
        ((t : R) * (q : R) ^ (n + 1)) •
          (krammerMatrix (n := n + 1) (q : R) (t : R) ⟨n - 2, by omega⟩ *ᵥ
            Pi.single (pairAt (n + 1) (n - 2) n (by omega) (by omega)) 1) := by
      have hbraid : halfTwist (n + 1) * sigma (n := n + 1) ⟨1, by omega⟩ =
          sigma ⟨n - 2, by omega⟩ * halfTwist (n + 1) := by
        have h := halfTwist_mul_sigma (n + 1) ⟨1, by omega⟩
        rwa [show (⟨1, by omega⟩ : Fin n).rev = ⟨n - 2, by omega⟩ from Fin.ext (by simp)] at h
      calc
        M *ᵥ (krammerMatrix (n := n + 1) (q : R) (t : R) ⟨1, by omega⟩ *ᵥ Pi.single p₂ 1)
          = (krammerRep (n + 1) q t (halfTwist (n + 1) * sigma ⟨1, by omega⟩) :
              Matrix (StrandPair (n + 1)) (StrandPair (n + 1)) R) *ᵥ Pi.single p₂ 1 := by
            rw [map_mul, Units.val_mul, coe_krammerRep_sigma, Matrix.mulVec_mulVec]
        _ = (krammerRep (n + 1) q t (sigma ⟨n - 2, by omega⟩ * halfTwist (n + 1)) :
              Matrix (StrandPair (n + 1)) (StrandPair (n + 1)) R) *ᵥ Pi.single p₂ 1 := by
            rw [hbraid]
        _ = krammerMatrix (n := n + 1) (q : R) (t : R) ⟨n - 2, by omega⟩ *ᵥ
              (M *ᵥ Pi.single p₂ 1) := by
            rw [map_mul, Units.val_mul, coe_krammerRep_sigma, Matrix.mulVec_mulVec]
        _ = _ := by
            rw [hzero_ge_two le_rfl hn, Matrix.mulVec_smul]
    rw [hk1, Matrix.mulVec_add, Matrix.mulVec_smul,
      krammerMatrix_pairAt_eq_lt (q : R) (t : R) (by omega) (by omega) (by omega),
      hsucc le_rfl (by decide) hn] at hM1
    have hsub := congrArg (· - ((t : R) * (q : R) * ((q : R) - 1)) •
      (((t : R) * (q : R) ^ (n + 1)) •
        Pi.single (pairAt (n + 1) (n - 2) (n - 1) (by omega) (by omega)) 1)) hM1
    calc
      M *ᵥ Pi.single p₀ 1
        = M *ᵥ Pi.single p₀ 1 +
            ((t : R) * (q : R) * ((q : R) - 1)) • (((t : R) * (q : R) ^ (n + 1)) •
              Pi.single (pairAt (n + 1) (n - 2) (n - 1) (by omega) (by omega)) 1) -
            ((t : R) * (q : R) * ((q : R) - 1)) • (((t : R) * (q : R) ^ (n + 1)) •
              Pi.single (pairAt (n + 1) (n - 2) (n - 1) (by omega) (by omega)) 1) := by
          module
      _ = ((t : R) * (q : R) ^ (n + 1)) •
            Pi.single (pairAt (n + 1) (n - 1) n (by omega) (by omega)) 1 := by
          rw [hsub]
          have hpair1 : pairAt (n + 1) (n - 2 + 1) n (by omega) (by omega) =
              pairAt (n + 1) (n - 1) n (by omega) (by omega) := pairAt_ext (by omega) rfl
          have hpair2 : pairAt (n + 1) (n - 2) (n - 2 + 1) (by omega) (by omega) =
              pairAt (n + 1) (n - 2) (n - 1) (by omega) (by omega) := pairAt_ext rfl (by omega)
          rw [hpair1, hpair2]; module
  intro p
  rcases Nat.eq_zero_or_pos p.1.1.1 with hj0 | hjpos
  · by_cases hk1 : p.1.2.1 = 1
    · have hp1 : p = pairAt (n + 1) 0 1 (by decide) (by omega) :=
        StrandPair.ext (Fin.ext hj0) (Fin.ext hk1)
      rw [hp1, pairAt_rev (by decide) (by omega),
        show pairAt (n + 1) (n + 1 - 1 - 1) (n + 1 - 1 - 0) (by omega) (by omega) =
          pairAt (n + 1) (n - 1) n (by omega) (by omega) from pairAt_ext (by omega) (by omega)]
      exact hzero_one
    · have hk2 : 2 ≤ p.1.2.1 := by have : p.1.1.1 < p.1.2.1 := p.2; omega
      have hp2 : p = pairAt (n + 1) 0 p.1.2.1 (by omega) p.1.2.isLt :=
        StrandPair.ext (Fin.ext hj0) rfl
      rw [hp2, pairAt_rev (by omega) p.1.2.isLt,
        show pairAt (n + 1) (n + 1 - 1 - p.1.2.1) (n + 1 - 1 - 0) (by omega) (by omega) =
          pairAt (n + 1) (n - p.1.2.1) n (by omega) (by omega) from
            pairAt_ext (by omega) (by omega)]
      exact hzero_ge_two hk2 (by omega)
  · have hp3 : p = pairAt (n + 1) p.1.1.1 p.1.2.1 p.2 p.1.2.isLt := StrandPair.ext rfl rfl
    rw [hp3, pairAt_rev p.2 p.1.2.isLt,
      show pairAt (n + 1) (n + 1 - 1 - p.1.2.1) (n + 1 - 1 - p.1.1.1) (by omega) (by omega) =
        pairAt (n + 1) (n - p.1.2.1) (n - p.1.1.1) (by omega) (by omega) from
          pairAt_ext (by omega) (by omega)]
    exact hsucc hjpos p.2 (by omega)

/-- On `n` strands, `krammerRep n q t (halfTwist n)` sends the standard basis vector `Pi.single p 1`
to `((t : R) * (q : R) ^ n) • Pi.single p.rev 1`. -/
theorem krammerRep_halfTwist_mulVec_single {R : Type*} [CommRing R] (n : ℕ) (q t : Rˣ)
    (p : StrandPair n) :
    (krammerRep n q t (halfTwist n) : Matrix (StrandPair n) (StrandPair n) R) *ᵥ
        Pi.single p 1 =
      ((t : R) * (q : R) ^ n) • Pi.single p.rev 1 := by
  induction n with
  | zero => exact (isEmpty_strandPair_of_le_one (by omega)).elim p
  | succ m ih =>
    rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm1
    · exact (isEmpty_strandPair_of_le_one (by omega)).elim p
    · have hp : p = adjPair 0 := by
        rcases p with ⟨⟨a, c⟩, hac⟩
        rw [Fin.lt_def] at hac
        have hac_eq : a = 0 ∧ c = 1 := by fin_cases a <;> fin_cases c <;> simp_all
        exact StrandPair.ext (Fin.ext (by simp [hac_eq.1])) (Fin.ext (by simp [hac_eq.2]))
      have hrev : (adjPair (n := 2) 0).rev = adjPair 0 :=
        StrandPair.ext
          (Fin.ext (by simp [adjPair_fst, adjPair_snd, val_strand, val_strandSucc]))
          (Fin.ext (by simp [adjPair_fst, adjPair_snd, val_strand, val_strandSucc]))
      rw [hp, hrev, halfTwist_two, coe_krammerRep_sigma, krammerMatrix_mulVec_single,
        krammerVec_adjPair]
    · exact krammerRep_halfTwist_succ_step (by omega) q t ih p

/-- On `n` strands, `krammerRep n q t (fullTwist n)` acts by the scalar `(t * q ^ n) ^ 2`. -/
theorem krammerRep_fullTwist {R : Type*} [CommRing R] (n : ℕ) (q t : Rˣ) :
    (krammerRep n q t (fullTwist n) : Matrix (StrandPair n) (StrandPair n) R) =
      (((t : R) * (q : R) ^ n) ^ 2) • (1 : Matrix (StrandPair n) (StrandPair n) R) := by
  apply ext_of_mulVec_single; intro p
  rw [fullTwist_def, sq, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
    krammerRep_halfTwist_mulVec_single, Matrix.mulVec_smul,
    krammerRep_halfTwist_mulVec_single, StrandPair.rev_rev, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, sq]

end TwoStrandAndGarsideTwist

/-! ### 3. Two-Variable LKB Representation and Faithfulness -/

section TwoVariableAndFaithfulness

private lemma permAct_injective_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (StrandPair.permAct (n := n)) := by
  intro u v huv; apply Equiv.ext; intro x
  have hxy : ∃ y z : Fin n, y ≠ x ∧ z ≠ x ∧ y ≠ z := by
    by_cases hx0 : x.1 = 0
    · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff, hx0],
        by simp [Fin.ext_iff, hx0], by simp [Fin.ext_iff]⟩
    · by_cases hx1 : x.1 = 1
      · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff, hx1],
          by simp [Fin.ext_iff, hx1], by simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff, Ne.symm hx0],
          by simp [Fin.ext_iff, Ne.symm hx1], by simp [Fin.ext_iff]⟩
  rcases hxy with ⟨y, z, hyx, hzx, hyz⟩
  have hlt_pair : ∀ {a b : Fin n} (h : a < b), ({u a, u b} : Finset (Fin n)) = {v a, v b} := by
    intro a b h
    have hp := congrArg (fun f : StrandPair n ≃ StrandPair n ↦ f (StrandPair.mk' a b h)) huv
    have h1 := congrArg (fun q : StrandPair n ↦ q.1.1) hp
    have h2 := congrArg (fun q : StrandPair n ↦ q.1.2) hp
    simp only [StrandPair.permAct_fst, StrandPair.permAct_snd, StrandPair.mk'_fst,
      StrandPair.mk'_snd] at h1 h2
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
    have hmin : ∀ r s : Fin n, w = r ∨ w = s ↔ w = min r s ∨ w = max r s := fun r s ↦ by
      rcases le_total r s with hrs | hrs <;> simp [hrs, or_comm]
    rw [hmin (u a) (u b), hmin (v a) (v b), h1, h2]
  have hpair : ∀ a b : Fin n, a ≠ b → ({u a, u b} : Finset (Fin n)) = {v a, v b} := fun a b hab ↦
    (lt_or_gt_of_ne hab).elim hlt_pair fun h ↦ by
      rw [Finset.pair_comm (u a), Finset.pair_comm (v a)]; exact hlt_pair h
  have hmy : v x ∈ ({u x, u y} : Finset (Fin n)) :=
    (hpair x y hyx.symm).symm ▸ Finset.mem_insert_self _ _
  have hmz : v x ∈ ({u x, u z} : Finset (Fin n)) :=
    (hpair x z hzx.symm).symm ▸ Finset.mem_insert_self _ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmy hmz
  rcases hmy with h | h
  · exact h.symm
  · rcases hmz with h' | h'
    · exact h'.symm
    · exact absurd (u.injective (h.symm.trans h')) hyz

/-- At specialization `(q, t) = (1, 1)`, `krammerMonoidRep n 1 1` is injective on the Matsumoto
simple elements `ArtinMonoid.simpleLift (permCoxeterSystem n)` for every `n ≠ 2`. -/
theorem krammerMonoidRep_one_one_simpleLift_injective {n : ℕ} (hn : n ≠ 2)
    {R : Type*} [CommRing R] [Nontrivial R] :
    Function.Injective (fun w : Equiv.Perm (Fin n) ↦
      krammerMonoidRep n (1 : R) (1 : R) (ArtinMonoid.simpleLift (permCoxeterSystem n) w)) := by
  intro u v huv
  rcases (by omega : n ≤ 1 ∨ 3 ≤ n) with hle1 | hge3
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hle1
    exact Equiv.ext fun _ ↦ Subsingleton.elim _ _
  · apply permAct_injective_of_three_le hge3; apply Equiv.ext; intro p
    have hcoe : ∀ w : Equiv.Perm (Fin n),
        krammerMonoidRep n (1 : R) (1 : R) (ArtinMonoid.simpleLift (permCoxeterSystem n) w) =
          (krammerRep n (1 : Rˣ) (1 : Rˣ)
            (ArtinMonoid.toArtinGroup _ (ArtinMonoid.simpleLift (permCoxeterSystem n) w)) :
              Matrix (StrandPair n) (StrandPair n) R) := fun w ↦ by
      rw [coe_krammerRep_toArtinGroup]; rfl
    have hperm : ∀ w : Equiv.Perm (Fin n),
        permHom n (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1))
          (ArtinMonoid.simpleLift (permCoxeterSystem n) w)) = w := fun w ↦ by
      have hcomp : permHom n = ArtinGroup.toCoxeterGroup (permCoxeterSystem n) :=
        BraidGroup.hom_ext fun i ↦ by
          rw [permHom_sigma, sigma_eq_gen, ArtinGroup.toCoxeterGroup_gen, permCoxeterSystem_simple]
      rw [hcomp, ArtinMonoid.toCoxeterGroup_toArtinGroup, ArtinMonoid.toCoxeterGroup_simpleLift]
    have hp := congrFun (congrFun ((hcoe u).symm.trans (huv.trans (hcoe v)))
      (StrandPair.permAct u p)) p
    rw [BraidGroup.krammerRep_one_one_apply, BraidGroup.krammerRep_one_one_apply, hperm u, hperm v,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hp
    split_ifs at hp with heq
    · exact heq
    · exact absurd hp one_ne_zero

/-- The first indeterminate `q = C (T 1)` in `(LaurentPolynomial (LaurentPolynomial ℤ))ˣ`. -/
noncomputable def twoVarQ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ :=
  Units.mk (LaurentPolynomial.C (LaurentPolynomial.T 1))
    (LaurentPolynomial.C (LaurentPolynomial.T (-1)))
    (by rw [← map_mul, ← LaurentPolynomial.T_add]; simp)
    (by rw [← map_mul, ← LaurentPolynomial.T_add]; simp)

/-- Underlying Laurent polynomial of `twoVarQ`. -/
@[simp, grind =]
theorem coe_twoVarQ :
    (twoVarQ : LaurentPolynomial (LaurentPolynomial ℤ)) =
      LaurentPolynomial.C (LaurentPolynomial.T 1) := (rfl)

/-- The second indeterminate `t = T 1` in `(LaurentPolynomial (LaurentPolynomial ℤ))ˣ`. -/
noncomputable def twoVarT : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ :=
  Units.mk (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))
    (by rw [← LaurentPolynomial.T_add]; simp) (by rw [← LaurentPolynomial.T_add]; simp)

/-- Underlying Laurent polynomial of `twoVarT`. -/
@[simp, grind =]
theorem coe_twoVarT : (twoVarT : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.T 1 :=
  (rfl)

/-- The genuine two-variable Lawrence–Krammer–Bigelow representation of `BraidGroup n` over
`ℤ[q^{±1}, t^{±1}] = LaurentPolynomial (LaurentPolynomial ℤ)`. -/
noncomputable def krammerTwoVarRep (n : ℕ) :
    BraidGroup n →* GL (StrandPair n) (LaurentPolynomial (LaurentPolynomial ℤ)) :=
  krammerRep n twoVarQ twoVarT

/-- Evaluating `krammerTwoVarRep n` on a standard Artin generator `sigma i`. -/
@[simp, grind =]
theorem krammerTwoVarRep_sigma (n : ℕ) (i : Fin (n - 1)) :
    krammerTwoVarRep n (sigma i) = krammerGL twoVarQ twoVarT i := krammerRep_sigma twoVarQ twoVarT i

/-- The genuine two-variable Lawrence–Krammer–Bigelow representation of the positive braid monoid
`ArtinMonoid (CoxeterMatrix.A (n - 1))` over `LaurentPolynomial (LaurentPolynomial ℤ)`. -/
noncomputable def krammerTwoVarMonoidRep (n : ℕ) :
    ArtinMonoid (CoxeterMatrix.A (n - 1)) →*
      Matrix (StrandPair n) (StrandPair n) (LaurentPolynomial (LaurentPolynomial ℤ)) :=
  krammerMonoidRep n (twoVarQ : LaurentPolynomial (LaurentPolynomial ℤ))
    (twoVarT : LaurentPolynomial (LaurentPolynomial ℤ))

/-- Evaluating `krammerTwoVarMonoidRep n` on a positive Artin generator. -/
@[simp, grind =]
theorem krammerTwoVarMonoidRep_gen (n : ℕ) (i : Fin (n - 1)) :
    krammerTwoVarMonoidRep n (ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) i) =
      krammerMatrix (twoVarQ : LaurentPolynomial (LaurentPolynomial ℤ))
        (twoVarT : LaurentPolynomial (LaurentPolynomial ℤ)) i := krammerMonoidRep_gen n _ _ i

/-- Evaluating `krammerTwoVarMonoidRep n` on a word `ArtinMonoid.ofWord _ w`. -/
@[simp, grind =]
theorem krammerTwoVarMonoidRep_ofWord (n : ℕ) (w : List (Fin (n - 1))) :
    krammerTwoVarMonoidRep n (ArtinMonoid.ofWord (CoxeterMatrix.A (n - 1)) w) =
      (w.map (krammerMatrix (twoVarQ : LaurentPolynomial (LaurentPolynomial ℤ))
        (twoVarT : LaurentPolynomial (LaurentPolynomial ℤ)))).prod :=
  krammerMonoidRep_ofWord n _ _ w

/-- Compatibility of `krammerTwoVarRep` with `krammerTwoVarMonoidRep` along `toArtinGroup`. -/
@[simp, grind =]
theorem coe_krammerTwoVarRep_toArtinGroup (n : ℕ) (x : ArtinMonoid (CoxeterMatrix.A (n - 1))) :
    (krammerTwoVarRep n (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1)) x) :
        Matrix (StrandPair n) (StrandPair n) (LaurentPolynomial (LaurentPolynomial ℤ))) =
      krammerTwoVarMonoidRep n x := coe_krammerRep_toArtinGroup n twoVarQ twoVarT x

private lemma map_krammerMonoidRep {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (q t : R) (x : ArtinMonoid (CoxeterMatrix.A (n - 1))) :
    (krammerMonoidRep n q t x).map φ = krammerMonoidRep n (φ q) (φ t) x := by
  let lhs : ArtinMonoid (CoxeterMatrix.A (n - 1)) →* Matrix (StrandPair n) (StrandPair n) S :=
    φ.mapMatrix.toMonoidHom.comp (krammerMonoidRep n q t)
  suffices lhs = krammerMonoidRep n (φ q) (φ t) from DFunLike.congr_fun this x
  apply ArtinMonoid.hom_ext; intro i
  simp only [lhs, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    RingHom.mapMatrix_apply, krammerMonoidRep_gen]
  ext r p; simp only [Matrix.map_apply, krammerMatrix_apply, krammerVec_def]
  split_ifs <;> simp [Pi.single_apply, apply_ite φ]

private lemma map_krammerRep {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (q t : Rˣ) (b : BraidGroup n) :
    Units.map φ.mapMatrix.toMonoidHom (krammerRep n q t b) =
      krammerRep n (Units.map φ.toMonoidHom q) (Units.map φ.toMonoidHom t) b := by
  have hhom : (Units.map φ.mapMatrix.toMonoidHom).comp (krammerRep n q t) =
      krammerRep n (Units.map φ.toMonoidHom q) (Units.map φ.toMonoidHom t) := by
    apply BraidGroup.hom_ext; intro i; apply Units.ext; ext r p
    simp only [MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, RingHom.mapMatrix_apply, coe_krammerRep_sigma,
      Matrix.map_apply, krammerMatrix_apply, krammerVec_def]
    split_ifs <;> simp [Pi.single_apply, apply_ite φ]
  exact DFunLike.congr_fun hhom b

private noncomputable def twoVarEval {R : Type*} [CommRing R] (q t : Rˣ) :
    LaurentPolynomial (LaurentPolynomial ℤ) →+* R :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom R) q) t

private lemma map_twoVarQ_eval {R : Type*} [CommRing R] (q t : Rˣ) :
    Units.map (twoVarEval q t).toMonoidHom twoVarQ = q := by
  apply Units.ext
  change twoVarEval q t (LaurentPolynomial.C (LaurentPolynomial.T 1)) = _; simp [twoVarEval]

private lemma map_twoVarT_eval {R : Type*} [CommRing R] (q t : Rˣ) :
    Units.map (twoVarEval q t).toMonoidHom twoVarT = t :=
  Units.ext (by change twoVarEval q t (LaurentPolynomial.T 1) = _; simp [twoVarEval])

/-- Faithfulness of the two-variable Lawrence–Krammer–Bigelow representation on `BraidGroup 2`
over `ℤ[q^{±1}, t^{±1}] = LaurentPolynomial (LaurentPolynomial ℤ)`. -/
theorem krammerTwoVarRep_two_injective : Function.Injective (krammerTwoVarRep 2) := by
  refine krammerRep_two_injective_of_zpow fun k hk ↦ ?_
  let q1 : ℚˣ := (1 : ℚˣ)
  let t2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  have h := congrArg (fun u : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ ↦
    (Units.map (twoVarEval q1 t2).toMonoidHom u : ℚ)) hk
  simp only [map_zpow, map_mul, map_pow, map_one, Units.val_zpow_eq_zpow_val, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    coe_twoVarQ, coe_twoVarT, twoVarEval, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
    Units.val_one] at h
  have hval : (q1 : ℚ) = 1 ∧ (t2 : ℚ) = 2 := ⟨rfl, rfl⟩
  rw [hval.1, hval.2] at h; norm_num at h
  exact (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℚ) ≤ 2) (by norm_num)).mp h

/-- For every `n : ℕ`, the two-variable LKB monoid representation `krammerTwoVarMonoidRep n` is
injective on the Matsumoto simple elements `ArtinMonoid.simpleLift (permCoxeterSystem n)`. -/
theorem krammerTwoVarMonoidRep_simpleLift_injective (n : ℕ) :
    Function.Injective (fun w : Equiv.Perm (Fin n) ↦
      krammerTwoVarMonoidRep n (ArtinMonoid.simpleLift (permCoxeterSystem n) w)) := by
  intro u v huv
  by_cases hn : n = 2
  · subst hn
    have hrep : krammerTwoVarRep 2
        (ArtinMonoid.toArtinGroup _ (ArtinMonoid.simpleLift (permCoxeterSystem 2) u)) =
        krammerTwoVarRep 2
          (ArtinMonoid.toArtinGroup _ (ArtinMonoid.simpleLift (permCoxeterSystem 2) v)) :=
      Units.ext (by
        rw [coe_krammerTwoVarRep_toArtinGroup, coe_krammerTwoVarRep_toArtinGroup]
        exact huv)
    have hgrp := krammerTwoVarRep_two_injective hrep
    have hperm : ∀ w : Equiv.Perm (Fin 2),
        permHom 2 (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (2 - 1))
          (ArtinMonoid.simpleLift (permCoxeterSystem 2) w)) = w := fun w ↦ by
      have hcomp : permHom 2 = ArtinGroup.toCoxeterGroup (permCoxeterSystem 2) :=
        BraidGroup.hom_ext fun i ↦ by
          rw [permHom_sigma, sigma_eq_gen, ArtinGroup.toCoxeterGroup_gen, permCoxeterSystem_simple]
      rw [hcomp, ArtinMonoid.toCoxeterGroup_toArtinGroup, ArtinMonoid.toCoxeterGroup_simpleLift]
    exact (hperm u).symm.trans ((congrArg (permHom 2) hgrp).trans (hperm v))
  · refine krammerMonoidRep_one_one_simpleLift_injective hn (R := ℤ) ?_
    have hev := congrArg (Matrix.map · (twoVarEval (1 : ℤˣ) (1 : ℤˣ))) huv
    dsimp only [krammerTwoVarMonoidRep] at hev
    rw [map_krammerMonoidRep, map_krammerMonoidRep] at hev
    have hq : twoVarEval (1 : ℤˣ) (1 : ℤˣ)
        (twoVarQ : LaurentPolynomial (LaurentPolynomial ℤ)) = 1 := by
      simpa using congrArg Units.val (map_twoVarQ_eval (1 : ℤˣ) (1 : ℤˣ))
    have ht : twoVarEval (1 : ℤˣ) (1 : ℤˣ)
        (twoVarT : LaurentPolynomial (LaurentPolynomial ℤ)) = 1 := by
      simpa using congrArg Units.val (map_twoVarT_eval (1 : ℤˣ) (1 : ℤˣ))
    simpa only [hq, ht] using hev

private def y3 : BraidGroup 3 := sigma 0 * sigma 1

private lemma braid3_rel : sigma (n := 3) 0 * sigma 1 * sigma 0 = sigma 1 * sigma 0 * sigma 1 :=
  sigma_braid (Or.inl rfl)

private lemma halfTwist3_eq : halfTwist 3 = sigma (n := 3) 0 * sigma 1 * sigma 0 := by
  rw [halfTwist_def, partialHalfTwist_succ, partialHalfTwist_two, descSweep_succ, descSweep_one,
    zero_add, sigmaNat_eq_sigma (by decide), sigmaNat_eq_sigma (by decide), mul_assoc]
  rfl

private lemma halfTwist3_sq_eq_y3_cube : halfTwist 3 ^ 2 = y3 ^ 3 := by
  rw [halfTwist3_eq, y3, sq, pow_succ, pow_succ, pow_one]; nth_rw 2 [braid3_rel]; group

private inductive Syl3 | x | y1 | y2 deriving DecidableEq

private def Syl3.eval : Syl3 → BraidGroup 3
  | .x => halfTwist 3 | .y1 => y3 | .y2 => y3 ^ 2

private def isAlt3 : List Syl3 → Prop
  | [] => True
  | .x :: .x :: _ => False
  | .y1 :: .y1 :: _ | .y1 :: .y2 :: _ | .y2 :: .y1 :: _ | .y2 :: .y2 :: _ => False
  | _ :: rest => isAlt3 rest

private lemma isAlt3_tail {s : Syl3} {rest : List Syl3} (h : isAlt3 (s :: rest)) : isAlt3 rest := by
  cases rest with
  | nil => trivial
  | cons t ts => cases s <;> cases t <;> first | exact False.elim h | exact h

private lemma isAlt3_of_append_left : ∀ {u v : List Syl3}, isAlt3 (u ++ v) → isAlt3 u
  | [], _, _ => trivial
  | [s], _, _ => by cases s <;> trivial
  | a :: b :: _, v, h => by
    cases a <;> cases b <;> simp only [List.cons_append, isAlt3] at h ⊢ <;>
      exact isAlt3_of_append_left (v := v) h

private lemma getLast_ne_x_of_append_x :
    ∀ {u : List Syl3} (hne : u ≠ []), isAlt3 (u ++ [.x]) → u.getLast hne ≠ .x
  | [], hne, _ => (hne rfl).elim
  | [s], _, h => by intro hs; subst hs; exact h
  | _ :: s2 :: rest, _, h => by
    simpa using getLast_ne_x_of_append_x (u := s2 :: rest) (List.cons_ne_nil _ _) (isAlt3_tail h)

private lemma mul_left_x_normal (k : ℤ) (w : List Syl3) (hw : isAlt3 w) :
    ∃ (k' : ℤ) (w' : List Syl3), isAlt3 w' ∧
      halfTwist 3 * (fullTwist 3 ^ k * (w.map Syl3.eval).prod) =
        fullTwist 3 ^ k' * (w'.map Syl3.eval).prod := by
  have hcomm := (Commute.zpow_right (commute_fullTwist 3 (halfTwist 3)).symm k).eq
  cases w with
  | nil => exact ⟨k, [.x], trivial, by simp [Syl3.eval, hcomm]⟩
  | cons s rest =>
    cases s with
    | x =>
      refine ⟨k + 1, rest, isAlt3_tail hw, ?_⟩
      simp only [List.map_cons, List.prod_cons, Syl3.eval]
      rw [← mul_assoc, hcomm, mul_assoc, ← mul_assoc (halfTwist 3), ← sq, ← fullTwist_def,
        ← mul_assoc, ← zpow_add_one]
    | y1 => exact ⟨k, .x :: .y1 :: rest, hw, by simp [Syl3.eval, ← mul_assoc, hcomm]⟩
    | y2 => exact ⟨k, .x :: .y2 :: rest, hw, by simp [Syl3.eval, ← mul_assoc, hcomm]⟩

private lemma mul_left_y_normal (k : ℤ) (w : List Syl3) (hw : isAlt3 w) :
    ∃ (k' : ℤ) (w' : List Syl3), isAlt3 w' ∧
      y3 * (fullTwist 3 ^ k * (w.map Syl3.eval).prod) =
        fullTwist 3 ^ k' * (w'.map Syl3.eval).prod := by
  have hcomm := (Commute.zpow_right (commute_fullTwist 3 y3).symm k).eq
  cases w with
  | nil => exact ⟨k, [.y1], trivial, by simp [Syl3.eval, hcomm]⟩
  | cons s rest =>
    cases s with
    | x => exact ⟨k, .y1 :: .x :: rest, hw, by simp [Syl3.eval, ← mul_assoc, hcomm]⟩
    | y1 =>
      have h2 : isAlt3 (.y2 :: rest) := by
        cases rest with
        | nil => trivial
        | cons t _ => cases t <;> first | exact hw.elim | exact hw
      refine ⟨k, .y2 :: rest, h2, ?_⟩
      simp only [List.map_cons, List.prod_cons, Syl3.eval]
      rw [← mul_assoc, hcomm, mul_assoc, ← mul_assoc y3, ← sq]
    | y2 =>
      refine ⟨k + 1, rest, isAlt3_tail hw, ?_⟩
      simp only [List.map_cons, List.prod_cons, Syl3.eval]
      have hcube : y3 * y3 ^ 2 = fullTwist 3 := by
        rw [fullTwist_def, halfTwist3_sq_eq_y3_cube]; group
      rw [← mul_assoc, hcomm, mul_assoc, ← mul_assoc y3, hcube, ← mul_assoc, ← zpow_add_one]

private lemma braid3_normal_form (b : BraidGroup 3) :
    ∃ (k : ℤ) (w : List Syl3), isAlt3 w ∧ b = fullTwist 3 ^ k * (w.map Syl3.eval).prod := by
  let S : Set (BraidGroup 3) :=
    {c | ∃ (k : ℤ) (w : List Syl3), isAlt3 w ∧ c = fullTwist 3 ^ k * (w.map Syl3.eval).prod}
  have hx : ∀ c ∈ S, halfTwist 3 * c ∈ S := by
    rintro _ ⟨k, w, hw, rfl⟩; exact mul_left_x_normal k w hw
  have hy : ∀ c ∈ S, y3 * c ∈ S := by rintro _ ⟨k, w, hw, rfl⟩; exact mul_left_y_normal k w hw
  have hfz : ∀ (m : ℤ) {c}, c ∈ S → fullTwist 3 ^ m * c ∈ S := by
    rintro m _ ⟨k, w, hw, rfl⟩; exact ⟨m + k, w, hw, by rw [← mul_assoc, ← zpow_add]⟩
  have hxi : ∀ c ∈ S, (halfTwist 3)⁻¹ * c ∈ S := fun c hc ↦ by
    have : (halfTwist 3)⁻¹ = fullTwist 3 ^ (-1 : ℤ) * halfTwist 3 := by
      rw [zpow_neg_one, fullTwist_def, sq]; group
    rw [this, mul_assoc]; exact hfz _ (hx c hc)
  have hyi : ∀ c ∈ S, y3⁻¹ * c ∈ S := fun c hc ↦ by
    have : y3⁻¹ = fullTwist 3 ^ (-1 : ℤ) * (y3 * y3) := by
      rw [zpow_neg_one, fullTwist_def, halfTwist3_sq_eq_y3_cube]; group
    rw [this, mul_assoc, mul_assoc]; exact hfz _ (hy _ (hy c hc))
  have hact : ∀ g : BraidGroup 3, (∀ c ∈ S, g * c ∈ S) ∧ (∀ c ∈ S, g⁻¹ * c ∈ S) := fun g ↦ by
    refine BraidGroup.sigma_induction_on
      (p := fun g ↦ (∀ c ∈ S, g * c ∈ S) ∧ (∀ c ∈ S, g⁻¹ * c ∈ S)) g ?_ ?_ ?_ ?_
    · intro i; fin_cases i
      · have hs0 : sigma (n := 3) 0 = y3⁻¹ * halfTwist 3 := by rw [y3, halfTwist3_eq]; group
        have hs0i : (sigma (n := 3) 0)⁻¹ = (halfTwist 3)⁻¹ * y3 := by rw [hs0]; group
        refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
        · change sigma (n := 3) 0 * c ∈ S; rw [hs0, mul_assoc]; exact hyi _ (hx c hc)
        · change (sigma (n := 3) 0)⁻¹ * c ∈ S; rw [hs0i, mul_assoc]; exact hxi _ (hy c hc)
      · have hs1 : sigma (n := 3) 1 = halfTwist 3 * y3⁻¹ := by
          rw [y3, halfTwist3_eq, braid3_rel]; group
        have hs1i : (sigma (n := 3) 1)⁻¹ = y3 * (halfTwist 3)⁻¹ := by rw [hs1]; group
        refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
        · change sigma (n := 3) 1 * c ∈ S; rw [hs1, mul_assoc]; exact hx _ (hyi c hc)
        · change (sigma (n := 3) 1)⁻¹ * c ∈ S; rw [hs1i, mul_assoc]; exact hy _ (hxi c hc)
    · exact ⟨fun _ hc ↦ by simpa using hc, fun _ hc ↦ by simpa using hc⟩
    · intro _ _ hu hv
      exact ⟨fun c hc ↦ by rw [mul_assoc]; exact hu.1 _ (hv.1 c hc),
        fun c hc ↦ by rw [_root_.mul_inv_rev, mul_assoc]; exact hv.2 _ (hu.2 c hc)⟩
    · intro _ hu; exact ⟨hu.2, fun c hc ↦ by simpa using hu.1 c hc⟩
  have hb : b ∈ S := by simpa using (hact b).1 1 ⟨0, [], trivial, by simp⟩
  exact hb

private def vec3 (a b c : ℚ) : StrandPair 3 → ℚ :=
  a • Pi.single (StrandPair.mk' 0 1 (by decide)) 1 +
    b • Pi.single (StrandPair.mk' 0 2 (by decide)) 1 +
    c • Pi.single (StrandPair.mk' 1 2 (by decide)) 1

private lemma vec3_injective {a₁ b₁ c₁ a₂ b₂ c₂ : ℚ}
    (h : vec3 a₁ b₁ c₁ = vec3 a₂ b₂ c₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h01 := congrFun h (StrandPair.mk' 0 1 (by decide))
  have h02 := congrFun h (StrandPair.mk' 0 2 (by decide))
  have h12 := congrFun h (StrandPair.mk' 1 2 (by decide))
  have n1 : StrandPair.mk' (n := 3) 0 1 (by decide) ≠ StrandPair.mk' 0 2 (by decide) := by decide
  have n2 : StrandPair.mk' (n := 3) 0 1 (by decide) ≠ StrandPair.mk' 1 2 (by decide) := by decide
  have n3 : StrandPair.mk' (n := 3) 0 2 (by decide) ≠ StrandPair.mk' 1 2 (by decide) := by decide
  simp only [vec3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne n1, Pi.single_eq_of_ne n1.symm, Pi.single_eq_of_ne n2,
    Pi.single_eq_of_ne n2.symm, Pi.single_eq_of_ne n3, Pi.single_eq_of_ne n3.symm,
    mul_one, mul_zero, add_zero, zero_add] at h01 h02 h12
  exact ⟨h01, h02, h12⟩

private lemma krammerRep3_x_vec3 (q t : ℚˣ) (a b c : ℚ) :
    (krammerRep 3 q t (halfTwist 3) : Matrix (StrandPair 3) (StrandPair 3) ℚ) *ᵥ vec3 a b c =
      vec3 (((t : ℚ) * (q : ℚ) ^ 3) * c) (((t : ℚ) * (q : ℚ) ^ 3) * b)
        (((t : ℚ) * (q : ℚ) ^ 3) * a) := by
  simp only [vec3, Matrix.mulVec_add, Matrix.mulVec_smul, krammerRep_halfTwist_mulVec_single]
  rw [show (StrandPair.mk' (n := 3) 0 1 (by decide)).rev = StrandPair.mk' 1 2 (by decide) from
      StrandPair.ext (by decide) (by decide),
    show (StrandPair.mk' (n := 3) 0 2 (by decide)).rev = StrandPair.mk' 0 2 (by decide) from
      StrandPair.ext (by decide) (by decide),
    show (StrandPair.mk' (n := 3) 1 2 (by decide)).rev = StrandPair.mk' 0 1 (by decide) from
      StrandPair.ext (by decide) (by decide)]
  module

private lemma krammerRep3_y_vec3 (q t : ℚˣ) (a b c : ℚ) :
    (krammerRep 3 q t y3 : Matrix (StrandPair 3) (StrandPair 3) ℚ) *ᵥ vec3 a b c =
      vec3 ((t : ℚ) * (q : ℚ) ^ 2 * b)
        ((t : ℚ) * (q : ℚ) ^ 2 * ((q : ℚ) - 1) * b + (t : ℚ) * (q : ℚ) ^ 3 * c)
        ((q : ℚ) * a - (t : ℚ) * (q : ℚ) * ((q : ℚ) - 1) ^ 2 * b +
          (t : ℚ) * (q : ℚ) ^ 2 * (1 - (q : ℚ)) * c) := by
  let e01 := pairAt 3 0 1 (by decide) (by decide)
  let e02 := pairAt 3 0 2 (by decide) (by decide)
  let e12 := pairAt 3 1 2 (by decide) (by decide)
  have h01 : krammerMatrix (n := 3) (q : ℚ) (t : ℚ) 0 *ᵥ Pi.single e01 1 =
      ((t : ℚ) * (q : ℚ) ^ 2) • Pi.single e01 1 :=
    krammerMatrix_pairAt_adj (N := 3) (q : ℚ) (t : ℚ) (i := 0) (by decide)
  have h02 : krammerMatrix (n := 3) (q : ℚ) (t : ℚ) 0 *ᵥ Pi.single e02 1 =
      Pi.single e12 1 + ((t : ℚ) * (q : ℚ) * ((q : ℚ) - 1)) • Pi.single e01 1 :=
    krammerMatrix_pairAt_eq_lt (N := 3) (q : ℚ) (t : ℚ) (i := 0) (by decide)
      (b := 2) (by decide) (by decide)
  have h12 : krammerMatrix (n := 3) (q : ℚ) (t : ℚ) 0 *ᵥ Pi.single e12 1 =
      (q : ℚ) • Pi.single e02 1 + (1 - (q : ℚ)) • Pi.single e12 1 :=
    krammerMatrix_pairAt_succ_lt (N := 3) (q : ℚ) (t : ℚ) (i := 0) (by decide)
      (b := 2) (by decide) (by decide)
  have k01 : krammerMatrix (n := 3) (q : ℚ) (t : ℚ) 1 *ᵥ Pi.single e01 1 =
      (1 - (q : ℚ)) • Pi.single e01 1 + (q : ℚ) • Pi.single e02 1 := by
    simpa [e01, e02, pairAt] using
      krammerMatrix_pairAt_lt_eq (N := 3) (q : ℚ) (t : ℚ) (i := 1) (by decide) (a := 0) (by decide)
  have k02 : krammerMatrix (n := 3) (q : ℚ) (t : ℚ) 1 *ᵥ Pi.single e02 1 =
      Pi.single e01 1 + ((t : ℚ) * (q : ℚ) * ((q : ℚ) - 1)) • Pi.single e12 1 := by
    simpa [e01, e02, e12, pairAt] using
      krammerMatrix_pairAt_lt_succ (N := 3) (q : ℚ) (t : ℚ) (i := 1) (by decide)
        (a := 0) (by decide)
  have k12 : krammerMatrix (n := 3) (q : ℚ) (t : ℚ) 1 *ᵥ Pi.single e12 1 =
      ((t : ℚ) * (q : ℚ) ^ 2) • Pi.single e12 1 := by
    simpa [e12, pairAt] using
      krammerMatrix_pairAt_adj (N := 3) (q : ℚ) (t : ℚ) (i := 1) (by decide)
  have hv : ∀ x y z : ℚ, vec3 x y z =
      x • Pi.single e01 1 + y • Pi.single e02 1 + z • Pi.single e12 1 := fun _ _ _ ↦ rfl
  rw [hv, hv]
  simp only [y3, map_mul, Units.val_mul, coe_krammerRep_sigma, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, k01, k02, k12, h01, h02, h12]
  module

private lemma krammerRep3_y2_vec3 (q t : ℚˣ) (a b c : ℚ) :
    (krammerRep 3 q t (y3 ^ 2) : Matrix (StrandPair 3) (StrandPair 3) ℚ) *ᵥ vec3 a b c =
      vec3 ((t : ℚ) ^ 2 * (q : ℚ) ^ 4 * ((q : ℚ) - 1) * b + (t : ℚ) ^ 2 * (q : ℚ) ^ 5 * c)
        ((t : ℚ) * (q : ℚ) ^ 4 * a)
        ((t : ℚ) * (q : ℚ) ^ 3 * (1 - (q : ℚ)) * a + (t : ℚ) * (q : ℚ) ^ 3 * b) := by
  rw [sq, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, krammerRep3_y_vec3, krammerRep3_y_vec3]
  congr 1 <;> ring

private def inUx (a b c : ℚ) : Prop := |b| < |a| ∧ |c| < |a|

private def inUy (a b c : ℚ) : Prop := |a| < |c| ∧ |b| < |c|

private lemma pingPong_step_x {q t : ℚˣ} {a b c : ℚ}
    (hs : 0 < (t : ℚ) * (q : ℚ) ^ 3) (h : inUy a b c) :
    ∃ a' b' c', inUx a' b' c' ∧
      (krammerRep 3 q t (halfTwist 3) : Matrix (StrandPair 3) (StrandPair 3) ℚ) *ᵥ vec3 a b c =
        vec3 a' b' c' := by
  refine ⟨_, _, _, ?_, krammerRep3_x_vec3 q t a b c⟩
  simp only [inUx, abs_mul, abs_of_pos hs]
  exact ⟨mul_lt_mul_of_pos_left h.2 hs, mul_lt_mul_of_pos_left h.1 hs⟩

private lemma pingPong_step_y1 {q t : ℚˣ} {a b c : ℚ}
    (hq : (q : ℚ) = -10) (hs1 : 0 < (t : ℚ) * (q : ℚ) ^ 3)
    (hs2 : (t : ℚ) * (q : ℚ) ^ 3 ≤ 2) (h : inUx a b c) :
    ∃ a' b' c', inUy a' b' c' ∧
      (krammerRep 3 q t y3 : Matrix (StrandPair 3) (StrandPair 3) ℚ) *ᵥ vec3 a b c =
        vec3 a' b' c' := by
  refine ⟨_, _, _, ?_, krammerRep3_y_vec3 q t a b c⟩
  set s : ℚ := (t : ℚ) * (q : ℚ) ^ 3; have ht : (t : ℚ) = -s / 1000 := by dsimp [s]; rw [hq]; ring
  have ha_pos : 0 < |a| := lt_of_le_of_lt (abs_nonneg b) h.1
  have ha' : |(t : ℚ) * (q : ℚ) ^ 2 * b| ≤ (s / 10) * |b| := by
    rw [hq, ht, show -s / 1000 * (-10) ^ 2 * b = -(s / 10) * b by ring, abs_mul, abs_neg,
      abs_of_pos (show 0 < s / 10 by linarith)]
  have hb' : |(t : ℚ) * (q : ℚ) ^ 2 * ((q : ℚ) - 1) * b + s * c| ≤
      (11 * s / 10) * |b| + s * |c| := by
    rw [hq, ht, show -s / 1000 * (-10) ^ 2 * (-10 - 1) * b + s * c =
      (11 * s / 10) * b + s * c by ring]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < 11 * s / 10 by linarith), abs_of_pos hs1])
  have hc' : 10 * |a| - (121 * s / 100) * |b| - (11 * s / 10) * |c| ≤
      |(q : ℚ) * a - (t : ℚ) * (q : ℚ) * ((q : ℚ) - 1) ^ 2 * b +
        (t : ℚ) * (q : ℚ) ^ 2 * (1 - (q : ℚ)) * c| := by
    rw [hq, ht, show -10 * a - -s / 1000 * -10 * (-10 - 1) ^ 2 * b +
        -s / 1000 * (-10) ^ 2 * (1 - -10) * c =
        (-10 * a) - ((121 * s / 100) * b + (11 * s / 10) * c) by ring]
    have htri := abs_sub_abs_le_abs_sub (-10 * a) ((121 * s / 100) * b + (11 * s / 10) * c)
    have h1 : |-10 * a| = 10 * |a| := by rw [abs_mul]; norm_num
    have h2 : |(121 * s / 100) * b + (11 * s / 10) * c| ≤
        (121 * s / 100) * |b| + (11 * s / 10) * |c| := (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < 121 * s / 100 by linarith),
        abs_of_pos (show 0 < 11 * s / 10 by linarith)])
    linarith
  have h1 := mul_lt_mul_of_pos_left h.1 hs1; have h2 := mul_lt_mul_of_pos_left h.2 hs1
  have h3 := mul_le_mul_of_nonneg_right hs2 (le_of_lt ha_pos)
  exact ⟨by linarith, by linarith⟩

private lemma pingPong_step_y2 {q t : ℚˣ} {a b c : ℚ}
    (hq : (q : ℚ) = -10) (hs1 : 0 < (t : ℚ) * (q : ℚ) ^ 3)
    (hs2 : (t : ℚ) * (q : ℚ) ^ 3 ≤ 2) (h : inUx a b c) :
    ∃ a' b' c', inUy a' b' c' ∧
      (krammerRep 3 q t (y3 ^ 2) : Matrix (StrandPair 3) (StrandPair 3) ℚ) *ᵥ vec3 a b c =
        vec3 a' b' c' := by
  refine ⟨_, _, _, ?_, krammerRep3_y2_vec3 q t a b c⟩
  set s : ℚ := (t : ℚ) * (q : ℚ) ^ 3; have ht : (t : ℚ) = -s / 1000 := by dsimp [s]; rw [hq]; ring
  have ha_pos : 0 < |a| := lt_of_le_of_lt (abs_nonneg b) h.1
  have ha' : |(t : ℚ) ^ 2 * (q : ℚ) ^ 4 * ((q : ℚ) - 1) * b + (t : ℚ) ^ 2 * (q : ℚ) ^ 5 * c| ≤
      (11 * s ^ 2 / 100) * |b| + (s ^ 2 / 10) * |c| := by
    rw [hq, ht, show (-s / 1000) ^ 2 * (-10) ^ 4 * (-10 - 1) * b +
        (-s / 1000) ^ 2 * (-10) ^ 5 * c = -(11 * s ^ 2 / 100) * b + -(s ^ 2 / 10) * c by ring]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_pos (show 0 < 11 * s ^ 2 / 100 by positivity),
        abs_of_pos (show 0 < s ^ 2 / 10 by positivity)])
  have hb' : |(t : ℚ) * (q : ℚ) ^ 4 * a| = 10 * s * |a| := by
    rw [hq, ht, show -s / 1000 * (-10) ^ 4 * a = -(10 * s) * a by ring, abs_mul, abs_neg,
      abs_of_pos (show 0 < 10 * s by linarith)]
  have hc' : 11 * s * |a| - s * |b| ≤ |s * (1 - (q : ℚ)) * a + s * b| := by
    rw [hq, show s * (1 - -10) * a + s * b = (11 * s * a) - (-s * b) by ring]
    have htri := abs_sub_abs_le_abs_sub (11 * s * a) (-s * b)
    have h1 : |11 * s * a| = 11 * s * |a| := by
      rw [abs_mul, abs_of_pos (show 0 < 11 * s by linarith)]
    have h2 : |-s * b| = s * |b| := by rw [abs_mul, abs_neg, abs_of_pos hs1]
    linarith
  have hsa : 0 < s * |a| := mul_pos hs1 ha_pos
  have h1 := mul_lt_mul_of_pos_left h.1 hs1
  have h2 := mul_lt_mul_of_pos_left h.1 (show 0 < s ^ 2 by positivity)
  have h3 := mul_lt_mul_of_pos_left h.2 (show 0 < s ^ 2 by positivity)
  have h4 : s ^ 2 * |a| ≤ 2 * s * |a| := mul_le_mul_of_nonneg_right (by nlinarith) (le_of_lt ha_pos)
  exact ⟨by linarith, by linarith⟩

private lemma pingPong_base_y {q t : ℚˣ}
    (hq : (q : ℚ) = -10) (hs1 : 0 < (t : ℚ) * (q : ℚ) ^ 3) (hs2 : (t : ℚ) * (q : ℚ) ^ 3 ≤ 2) :
    (∃ a b c, inUy a b c ∧ (krammerRep 3 q t y3 : Matrix (StrandPair 3) (StrandPair 3) ℚ) *ᵥ
        vec3 1 0 (-1) = vec3 a b c) ∧
    (∃ a b c, inUy a b c ∧ (krammerRep 3 q t (y3 ^ 2) : Matrix (StrandPair 3) (StrandPair 3) ℚ) *ᵥ
        vec3 1 0 (-1) = vec3 a b c) := by
  set s : ℚ := (t : ℚ) * (q : ℚ) ^ 3; have ht : (t : ℚ) = -s / 1000 := by dsimp [s]; rw [hq]; ring
  refine ⟨⟨_, _, _, ?_, krammerRep3_y_vec3 q t 1 0 (-1)⟩,
    ⟨_, _, _, ?_, krammerRep3_y2_vec3 q t 1 0 (-1)⟩⟩
  · rw [hq, ht, show (-s / 1000) * (-10) ^ 2 * 0 = 0 by ring,
      show (-s / 1000) * (-10) ^ 2 * (-10 - 1) * 0 + -s / 1000 * (-10) ^ 3 * -1 = -s by ring,
      show -10 * 1 - -s / 1000 * -10 * (-10 - 1) ^ 2 * 0 +
        -s / 1000 * (-10) ^ 2 * (1 - -10) * -1 = -(10 - 11 * s / 10) by ring]
    exact ⟨by rw [abs_zero, abs_neg, abs_of_pos (by linarith)]; linarith,
      by rw [abs_neg, abs_neg, abs_of_pos hs1, abs_of_pos (by linarith)]; linarith⟩
  · rw [hq, ht, show (-s / 1000) ^ 2 * (-10) ^ 4 * (-10 - 1) * 0 +
        (-s / 1000) ^ 2 * (-10) ^ 5 * -1 = s ^ 2 / 10 by ring,
      show (-s / 1000) * (-10) ^ 4 * 1 = -(10 * s) by ring,
      show (-s / 1000) * (-10) ^ 3 * (1 - -10) * 1 + -s / 1000 * (-10) ^ 3 * 0 = 11 * s by ring]
    exact ⟨by rw [abs_of_pos (by positivity), abs_of_pos (by linarith)]; nlinarith,
      by rw [abs_neg, abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith⟩

private lemma pingPong_word_ends_y {q t : ℚˣ}
    (hq : (q : ℚ) = -10) (hs1 : 0 < (t : ℚ) * (q : ℚ) ^ 3) (hs2 : (t : ℚ) * (q : ℚ) ^ 3 ≤ 2) :
    ∀ (w : List Syl3), isAlt3 w → (hne : w ≠ []) → w.getLast hne ≠ .x →
      ∃ a b c, (if w.head hne = .x then inUx a b c else inUy a b c) ∧
        (krammerRep 3 q t (w.map Syl3.eval).prod : Matrix (StrandPair 3) (StrandPair 3) ℚ) *ᵥ
            vec3 1 0 (-1) = vec3 a b c
  | [], _, hne, _ => (hne rfl).elim
  | [s], _, _, hlast => by
    cases s with
    | x => exact (hlast rfl).elim
    | y1 =>
      obtain ⟨a, b, c, hu, heq⟩ := (pingPong_base_y hq hs1 hs2).1
      exact ⟨a, b, c, hu, by simpa [Syl3.eval] using heq⟩
    | y2 =>
      obtain ⟨a, b, c, hu, heq⟩ := (pingPong_base_y hq hs1 hs2).2
      exact ⟨a, b, c, hu, by simpa [Syl3.eval] using heq⟩
  | s :: s' :: rest, hw, _, hlast => by
    obtain ⟨a, b, c, hu, heq⟩ := pingPong_word_ends_y hq hs1 hs2 (s' :: rest) (isAlt3_tail hw)
      (List.cons_ne_nil _ _) (by simpa using hlast)
    cases s with
    | x =>
      have hs' : s' ≠ .x := fun h ↦ by subst h; exact hw
      obtain ⟨a', b', c', hu', hstep⟩ := pingPong_step_x hs1 (by simpa [hs'] using hu)
      exact ⟨a', b', c', hu', by
        rw [List.map_cons, List.prod_cons, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, heq]
        exact hstep⟩
    | y1 =>
      have hs' : s' = .x := by cases s' <;> first | rfl | exact False.elim hw
      obtain ⟨a', b', c', hu', hstep⟩ := pingPong_step_y1 hq hs1 hs2 (by simpa [hs'] using hu)
      exact ⟨a', b', c', hu', by
        rw [List.map_cons, List.prod_cons, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, heq]
        exact hstep⟩
    | y2 =>
      have hs' : s' = .x := by cases s' <;> first | rfl | exact False.elim hw
      obtain ⟨a', b', c', hu', hstep⟩ := pingPong_step_y2 hq hs1 hs2 (by simpa [hs'] using hu)
      exact ⟨a', b', c', hu', by
        rw [List.map_cons, List.prod_cons, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, heq]
        exact hstep⟩

private lemma pingPong_not_scalar_ends_y {q t : ℚˣ}
    (hq : (q : ℚ) = -10) (hs1 : 0 < (t : ℚ) * (q : ℚ) ^ 3)
    (hs2 : (t : ℚ) * (q : ℚ) ^ 3 ≤ 2) {w : List Syl3} (hw : isAlt3 w) (hne : w ≠ [])
    (hlast : w.getLast hne ≠ .x) (c : ℚ) :
    (krammerRep 3 q t (w.map Syl3.eval).prod : Matrix (StrandPair 3) (StrandPair 3) ℚ) ≠
      c • (1 : Matrix (StrandPair 3) (StrandPair 3) ℚ) := by
  intro hsc
  obtain ⟨a, b, d, hu, heq⟩ := pingPong_word_ends_y hq hs1 hs2 w hw hne hlast
  have h1 : vec3 c 0 (-c) = vec3 a b d := by
    have hmv := congrArg (· *ᵥ vec3 1 0 (-1)) hsc
    rw [heq, Matrix.smul_mulVec, Matrix.one_mulVec] at hmv
    exact (show c • vec3 1 0 (-1) = vec3 c 0 (-c) by simp [vec3]).symm.trans hmv.symm
  obtain ⟨rfl, rfl, rfl⟩ := vec3_injective h1
  split_ifs at hu with _
  · have := hu.2; rw [abs_neg] at this; exact lt_irrefl _ this
  · have := hu.1; rw [abs_neg] at this; exact lt_irrefl _ this

private lemma pingPong_alt_eq_nil_of_scalar {q t : ℚˣ}
    (hq : (q : ℚ) = -10) (hs1 : 0 < (t : ℚ) * (q : ℚ) ^ 3)
    (hs2 : (t : ℚ) * (q : ℚ) ^ 3 ≤ 2) {w : List Syl3} (hw : isAlt3 w) {c : ℚ}
    (hsc : (krammerRep 3 q t (w.map Syl3.eval).prod : Matrix (StrandPair 3) (StrandPair 3) ℚ) =
      c • (1 : Matrix (StrandPair 3) (StrandPair 3) ℚ)) : w = [] := by
  by_contra hne
  by_cases hlast : w.getLast hne = .x
  · obtain ⟨u, rfl⟩ : ∃ u, w = u ++ [.x] :=
      ⟨w.dropLast, by rw [← hlast]; exact (List.dropLast_append_getLast hne).symm⟩
    cases u with
    | nil =>
      have hmv := congrArg (· *ᵥ vec3 1 0 0) hsc
      simp only [List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, Syl3.eval, krammerRep3_x_vec3, Matrix.smul_mulVec, Matrix.one_mulVec] at hmv
      rw [show c • vec3 1 0 0 = vec3 c 0 0 by simp [vec3]] at hmv
      obtain ⟨_, _, h3⟩ := vec3_injective hmv; linarith
    | cons s rest =>
      have hu_alt := isAlt3_of_append_left hw
      have hu_last := getLast_ne_x_of_append_x (List.cons_ne_nil _ _) hw
      have hconj : (krammerRep 3 q t (halfTwist 3 * ((s :: rest).map Syl3.eval).prod) :
            Matrix (StrandPair 3) (StrandPair 3) ℚ) =
          c • (1 : Matrix (StrandPair 3) (StrandPair 3) ℚ) := by
        have hrel : halfTwist 3 * ((s :: rest).map Syl3.eval).prod =
            halfTwist 3 * ((s :: rest ++ [Syl3.x]).map Syl3.eval).prod * (halfTwist 3)⁻¹ := by
          simp [Syl3.eval, mul_assoc]
        rw [hrel, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, hsc, Matrix.mul_smul,
          Matrix.mul_one, Matrix.smul_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      cases s with
      | x =>
        cases rest with
        | nil => exact hu_last rfl
        | cons s2 ts =>
          have hsc2 : (krammerRep 3 q t ((s2 :: ts).map Syl3.eval).prod :
                Matrix (StrandPair 3) (StrandPair 3) ℚ) =
              (c / ((t : ℚ) * (q : ℚ) ^ 3) ^ 2) • (1 : Matrix (StrandPair 3) (StrandPair 3) ℚ) := by
            have hmul : halfTwist 3 * ((Syl3.x :: s2 :: ts).map Syl3.eval).prod =
                fullTwist 3 * ((s2 :: ts).map Syl3.eval).prod := by
              simp [Syl3.eval, fullTwist_def, sq, mul_assoc]
            rw [hmul, map_mul, Units.val_mul, krammerRep_fullTwist, Matrix.smul_mul,
              Matrix.one_mul] at hconj
            have hne0 : ((t : ℚ) * (q : ℚ) ^ 3) ^ 2 ≠ 0 := by positivity
            calc _ = (((t : ℚ) * (q : ℚ) ^ 3) ^ 2)⁻¹ • ((((t : ℚ) * (q : ℚ) ^ 3) ^ 2) • _) := by
                  rw [smul_smul, inv_mul_cancel₀ hne0, one_smul]
              _ = _ := by rw [hconj, smul_smul, div_eq_inv_mul]
          exact pingPong_not_scalar_ends_y hq hs1 hs2 (isAlt3_tail hu_alt) (List.cons_ne_nil _ _)
            (by simpa using hu_last) _ hsc2
      | y1 =>
        exact pingPong_not_scalar_ends_y hq hs1 hs2 (w := .x :: .y1 :: rest) hu_alt
          (List.cons_ne_nil _ _) (by simpa using hu_last) c (by simpa [Syl3.eval] using hconj)
      | y2 =>
        exact pingPong_not_scalar_ends_y hq hs1 hs2 (w := .x :: .y2 :: rest) hu_alt
          (List.cons_ne_nil _ _) (by simpa using hu_last) c (by simpa [Syl3.eval] using hconj)
  · exact pingPong_not_scalar_ends_y hq hs1 hs2 hw hne hlast c hsc

private lemma krammerRep_three_fullTwist_zpow (q t : ℚˣ) (k : ℤ) :
    (krammerRep 3 q t (fullTwist 3 ^ k) : Matrix (StrandPair 3) (StrandPair 3) ℚ) =
      ((((t : ℚ) * (q : ℚ) ^ 3) ^ 2) ^ k) • (1 : Matrix (StrandPair 3) (StrandPair 3) ℚ) := by
  let sc : ℚˣ →* GL (StrandPair 3) ℚ := Units.map (Matrix.scalar (StrandPair 3)).toMonoidHom
  let u : ℚˣ := (t * q ^ 3) ^ 2
  have hsc_val : ∀ v : ℚˣ, (sc v : Matrix (StrandPair 3) (StrandPair 3) ℚ) = (v : ℚ) • 1 := by
    intro v; ext r p
    simp only [sc, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hft : krammerRep 3 q t (fullTwist 3) = sc u :=
    Units.ext (by rw [krammerRep_fullTwist, hsc_val u]; simp [u])
  rw [map_zpow, hft, ← map_zpow, hsc_val]; simp [u]

private lemma krammerRep_three_ker_le_zpowers {q t : ℚˣ}
    (hq : (q : ℚ) = -10) (hs1 : 0 < (t : ℚ) * (q : ℚ) ^ 3)
    (hs2 : (t : ℚ) * (q : ℚ) ^ 3 ≤ 2) {b : BraidGroup 3}
    (hb : krammerRep 3 q t b = 1) : b ∈ Subgroup.zpowers (fullTwist 3) := by
  obtain ⟨k, w, hw, rfl⟩ := braid3_normal_form b
  have hsc : (krammerRep 3 q t (w.map Syl3.eval).prod : Matrix (StrandPair 3) (StrandPair 3) ℚ) =
      ((((t : ℚ) * (q : ℚ) ^ 3) ^ 2) ^ (-k)) • (1 : Matrix (StrandPair 3) (StrandPair 3) ℚ) := by
    have hmul : krammerRep 3 q t (w.map Syl3.eval).prod =
        krammerRep 3 q t (fullTwist 3 ^ (-k)) := by
      rw [map_mul] at hb; rw [map_zpow, zpow_neg, ← map_zpow]; exact eq_inv_of_mul_eq_one_right hb
    rw [hmul, krammerRep_three_fullTwist_zpow]
  rw [pingPong_alt_eq_nil_of_scalar hq hs1 hs2 hw hsc, List.map_nil, List.prod_nil, mul_one]
  exact ⟨k, rfl⟩

private lemma krammerRep_three_injective_of_params {q t : ℚˣ}
    (hq : (q : ℚ) = -10) (hs_pos : 0 < (t : ℚ) * (q : ℚ) ^ 3)
    (hs_le : (t : ℚ) * (q : ℚ) ^ 3 ≤ 2) (hs_ne : (t : ℚ) * (q : ℚ) ^ 3 ≠ 1) :
    Function.Injective (krammerRep 3 q t) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro b hb; rw [MonoidHom.mem_ker] at hb
  obtain ⟨k, rfl⟩ :=
    Subgroup.mem_zpowers_iff.mp (krammerRep_three_ker_le_zpowers hq hs_pos hs_le hb)
  have hent := congrArg (fun g : GL (StrandPair 3) ℚ ↦ (g : Matrix (StrandPair 3) (StrandPair 3) ℚ)
    (StrandPair.mk' 0 1 (by decide)) (StrandPair.mk' 0 1 (by decide))) hb
  rw [krammerRep_three_fullTwist_zpow] at hent
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Units.val_one] at hent
  have hsq_ne : ((t : ℚ) * (q : ℚ) ^ 3) ^ 2 ≠ 1 := fun h1 ↦ hs_ne (by nlinarith)
  rw [(zpow_eq_one_iff_right₀ (by positivity : (0 : ℚ) ≤ ((t : ℚ) * (q : ℚ) ^ 3) ^ 2) hsq_ne).mp
    hent, zpow_zero]

/-- Full faithfulness of the two-variable Lawrence–Krammer–Bigelow representation on `BraidGroup 3`
over `ℤ[q^{±1}, t^{±1}] = LaurentPolynomial (LaurentPolynomial ℤ)`. -/
theorem krammerTwoVarRep_three_injective : Function.Injective (krammerTwoVarRep 3) := by
  let q0 : ℚˣ := Units.mk0 (-10 : ℚ) (by norm_num)
  let t0 : ℚˣ := Units.mk0 (-1 / 500 : ℚ) (by norm_num)
  intro b₁ b₂ h
  apply krammerRep_three_injective_of_params (q := q0) (t := t0) (by simp [q0])
    (by simp [q0, t0]; norm_num) (by simp [q0, t0]; norm_num) (by simp [q0, t0]; norm_num)
  have hev := congrArg (Units.map (twoVarEval q0 t0).mapMatrix.toMonoidHom) h
  simpa only [krammerTwoVarRep, map_krammerRep, map_twoVarQ_eval, map_twoVarT_eval] using hev

end TwoVariableAndFaithfulness

end PaperLib.KnotTheory.Braid.LawrenceKrammer
