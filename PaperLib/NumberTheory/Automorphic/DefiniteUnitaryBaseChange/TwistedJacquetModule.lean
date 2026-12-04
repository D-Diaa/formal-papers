/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Matrix.Basic
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArchimedeanBorelWeight

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parabolic Modulus Characters, Twisted Jacquet Modules, and Langlands Quotients

Algebraic and combinatorial theory of standard parabolics of $\mathrm{GL}_n$, modulus characters,
Bernstein--Zelevinsky double-coset strata, twisted $\theta$-stable Jacquet modules, Casselman's
temperedness criterion, and conjugate-self-dual Langlands quotients (Arthur--Clozel 1989, Ch. 1,
§§4–6; Rogawski 1990, Ch. 12; Clozel 1990; Shahidi 1990; Labesse 2011, Ch. [L.IV.A], §2;
Mok 2015, §§2.3–2.4):

1. **Standard parabolic compositions, $\theta$-stability, and exact modulus exponents**:
   `ParabolicComp r n`, reversal `ParabolicComp.rev`, $\theta$-stability
   `ParabolicComp.IsThetaStable`, unipotent dimension `parabolicUnipotentDim`, refinement
   `parabolicCompRefine`, and modulus exponents `parabolicModExp` (unimodularity, strict
   monotonicity, Clozel parity, match with `borelWeightChar`, $\theta$-symmetry,
   and transitivity in stages).
2. **Normalized parabolic modulus characters and inducing-in-stages compatibility**:
   `parabolicHalfModulus`, unramified determinant twist `parabolicModChar`, and normalized
   induction character `parabolicNormIndChar` (multiplicativity, central-scaling triviality,
   $\theta$-duality, and induction-in-stages factorization).
3. **Bernstein--Zelevinsky double-coset matrices and $\theta$-invariant strata**:
   `BZDoubleCosetMatrix μ ν`, $\theta$-reversal `bzThetaDual`, $\theta$-self-dual strata
   `BZDoubleCosetMatrix.IsThetaSelfDual`, Bruhat inversion dimension `bzInversionDim`, diagonal
   length-zero uniqueness, anti-diagonal evaluation, $\theta$-invariance, and stratum exponent
   majorization via `twistedJacquetBlockExp`.
4. **Casselman temperedness criterion and conjugate-self-dual Langlands quotients**:
   `LanglandsQuotParam`, conjugate-dual involution `langlandsQuotDual`, conjugate-self-dual
   symmetry, odd-length middle-block vanishing, Abel-summation equivalence of Casselman's
   dominant-coweight pairing with prefix non-positivity, and exact temperedness equivalence.
5. **Concrete low-rank realizations ($n = 1, 2, 3, 4$) and sharpness counterexamples**:
   explicit Borel and parabolic modulus vectors, classification of
   $P_{(2, 1)} \backslash \mathrm{GL}_3 / P_{(1, 2)}$, intermediate $\theta$-self-dual stratum on
   $(1, 2, 1)$, Casselman failure on $(1, 2, 1)$ at $\sigma = (1, 0, -1)$, and sharpness witnesses.

## Main definitions

- `ParabolicComp`, `ParabolicComp.rev`, `ParabolicComp.IsThetaStable`, `borelComp`,
  `twoBlockComp`, `threeBlockComp`, `parabolicCompRefine`, `parabolicUnipotentDim`,
  `parabolicModExp`, `parabolicModValExp`, `parabolicModThetaAct`, `parabolicHalfModulus`,
  `parabolicModChar`, `parabolicNormIndChar`
- `BZDoubleCosetMatrix`, `bzThetaDual`, `bzThetaDualSelf`, `BZDoubleCosetMatrix.IsThetaSelfDual`,
  `bzDiagMatrix`, `bzAntiDiagMatrix`, `bzInversionDim`, `twistedJacquetBlockExp`,
  `LanglandsQuotParam`, `langlandsQuotDualExp`, `langlandsQuotDual`, `IsConjSelfDualLanglands`,
  `parabolicHalfModLanglandsParam`, `casselmanPrefixSum`, `casselmanPairing`, `IsCasselmanTempered`

## References

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies **120**, Princeton University Press (1989), Ch. 1, §§4–6.
- L. Clozel, *Motifs et formes automorphes: applications du principe de fonctorialité*,
  Perspectives in Mathematics **10**, Academic Press (1990), 77–159.
- J.-P. Labesse, *Changement de base CM et séries discrètes*, Ch. [L.IV.A], in *On the
  Stabilization of the Trace Formula*, Vol. 1, International Press, Somerville, MA (2011),
  ISBN 978-1-57146-227-5, pp. 429–470, §2.
- C. P. Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*,
  Memoirs of the American Mathematical Society **235**, no. 1108 (2015),
  ISBN 978-1-4704-1041-4, §§2.3–2.4.
- J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*,
  Annals of Mathematics Studies **123**, Princeton University Press (1990), Ch. 12.
- F. Shahidi, *A proof of Langlands' conjecture on Plancherel measures; Complementary series of
  p-adic groups*, Annals of Mathematics (2) **132**(2) (1990), 273–330.

## Tags

parabolic composition, modulus character, twisted Jacquet module, Bernstein--Zelevinsky double
coset, Bruhat inversion dimension, Casselman criterion, Langlands quotient, conjugate-self-dual
-/

public noncomputable section

open Complex Matrix
open scoped BigOperators ComplexConjugate MatrixGroups

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Standard Parabolic Compositions, $\theta$-Stability, and Exact Modulus Exponents -/

section ParabolicCompositions

private lemma sum_fin_split_Iio_Ioi {r : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin r → M) (a : Fin r) :
    ∑ b : Fin r, f b = (∑ b ∈ Finset.Iio a, f b) + f a + ∑ b ∈ Finset.Ioi a, f b := by
  have h1 : Disjoint (Finset.Iio a) ({a} : Finset (Fin r)) := by
    simp [Finset.disjoint_singleton_right]
  have h2 : Disjoint (Finset.Iio a ∪ {a}) (Finset.Ioi a) :=
    Finset.disjoint_left.mpr fun _ hb hgt ↦ (Finset.mem_union.mp hb).elim
      (fun h ↦ lt_asymm (Finset.mem_Iio.mp h) (Finset.mem_Ioi.mp hgt))
      (fun h ↦ lt_irrefl _ (Finset.mem_singleton.mp h ▸ Finset.mem_Ioi.mp hgt))
  have hu : (Finset.Iio a ∪ {a}) ∪ Finset.Ioi a = Finset.univ := by
    ext b; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton, Finset.mem_Ioi,
      Finset.mem_univ, iff_true]
    rcases lt_trichotomy b a with h | h | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
  rw [← hu, Finset.sum_union h2, Finset.sum_union h1, Finset.sum_singleton]

private lemma sum_Iio_eq_sum_ite {r : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin r → M) (a : Fin r) :
    ∑ b ∈ Finset.Iio a, f b = ∑ b : Fin r, if b < a then f b else 0 := by
  rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext b; simp) fun _ _ ↦ rfl

private lemma sum_Ioi_eq_sum_ite {r : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin r → M) (a : Fin r) :
    ∑ b ∈ Finset.Ioi a, f b = ∑ b : Fin r, if a < b then f b else 0 := by
  rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext b; simp) fun _ _ ↦ rfl

/-- Standard parabolic block composition of $n$ into $r$ positive blocks $\mu_a > 0$ summing to
$n$, indexing $P_\mu \le \mathrm{GL}_n$ with Levi $M_\mu \cong \prod_a \mathrm{GL}_{\mu_a}$. -/
@[ext]
structure ParabolicComp (r n : ℕ) where
  /-- Block sizes $\mu_a$ for $a \in \{0, \dots, r - 1\}$. -/
  block : Fin r → ℕ
  /-- Strict positivity of every Levi block size. -/
  block_pos : ∀ a : Fin r, 0 < block a
  /-- Total rank constraint $\sum_a \mu_a = n$. -/
  sum_block : ∑ a : Fin r, block a = n

/-- Reversal $\mu^{\mathrm{rev}}_a = \mu_{r - 1 - a}$, corresponding to
$\theta(P_\mu) = P_{\mu^{\mathrm{rev}}}$. -/
def ParabolicComp.rev {r n : ℕ} (μ : ParabolicComp r n) : ParabolicComp r n where
  block a := μ.block (Fin.rev a)
  block_pos a := μ.block_pos (Fin.rev a)
  sum_block := by
    change ∑ a : Fin r, μ.block (Fin.revPerm a) = n
    rw [Equiv.sum_comp Fin.revPerm μ.block, μ.sum_block]

/-- Block evaluation of $\mu^{\mathrm{rev}}$. -/
@[simp] theorem ParabolicComp.rev_block {r n : ℕ} (μ : ParabolicComp r n) (a : Fin r) :
    μ.rev.block a = μ.block (Fin.rev a) := by rfl

/-- Composition reversal is an involution: $(\mu^{\mathrm{rev}})^{\mathrm{rev}} = \mu$. -/
@[simp] theorem ParabolicComp.rev_rev {r n : ℕ} (μ : ParabolicComp r n) : μ.rev.rev = μ := by
  ext a; simp

/-- A standard parabolic composition $\mu$ is $\theta$-stable iff it is palindromic:
$\mu^{\mathrm{rev}} = \mu$. -/
def ParabolicComp.IsThetaStable {r n : ℕ} (μ : ParabolicComp r n) : Prop := μ.rev = μ

/-- Pointwise palindromic characterization of `ParabolicComp.IsThetaStable`. -/
theorem ParabolicComp.isThetaStable_iff {r n : ℕ} (μ : ParabolicComp r n) :
    μ.IsThetaStable ↔ ∀ a : Fin r, μ.block (Fin.rev a) = μ.block a :=
  ⟨fun h a ↦ congrFun (congrArg ParabolicComp.block h) a, fun h ↦ ParabolicComp.ext (funext h)⟩

/-- Standard Borel composition $(1, \dots, 1)$ of rank $n$. -/
def borelComp (n : ℕ) : ParabolicComp n n where
  block _ := 1
  block_pos _ := Nat.one_pos
  sum_block := by simp

/-- Every block of `borelComp n` has size $1$. -/
@[simp] theorem borelComp_block (n : ℕ) (k : Fin n) : (borelComp n).block k = 1 := by rfl

/-- The Borel composition is $\theta$-stable at every rank $n$. -/
theorem isThetaStable_borelComp (n : ℕ) : (borelComp n).IsThetaStable :=
  (borelComp n).isThetaStable_iff.mpr fun _ ↦ rfl

/-- Maximal standard two-block parabolic composition $(p, q)$ of rank $p + q$. -/
def twoBlockComp (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : ParabolicComp 2 (p + q) where
  block := ![p, q]
  block_pos a := by fin_cases a <;> assumption
  sum_block := by simp [Fin.sum_univ_two]

/-- Block sizes of `twoBlockComp p q hp hq`. -/
@[simp] theorem twoBlockComp_block (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (twoBlockComp p q hp hq).block = ![p, q] := by rfl

/-- The maximal two-block composition $(p, q)$ is $\theta$-stable iff $p = q$. -/
theorem twoBlockComp_isThetaStable_iff (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (twoBlockComp p q hp hq).IsThetaStable ↔ p = q := by
  rw [ParabolicComp.isThetaStable_iff]
  exact ⟨fun h ↦ by simpa [twoBlockComp] using (h 0).symm,
    fun hpq a ↦ by fin_cases a <;> simp [twoBlockComp, hpq]⟩

/-- Three-block parabolic composition $(p, q, s)$ of rank $p + q + s$. -/
def threeBlockComp (p q s : ℕ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    ParabolicComp 3 (p + q + s) where
  block := ![p, q, s]
  block_pos a := by fin_cases a <;> assumption
  sum_block := by simp [Fin.sum_univ_three]

/-- Block sizes of `threeBlockComp p q s hp hq hs`. -/
@[simp] theorem threeBlockComp_block (p q s : ℕ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    (threeBlockComp p q s hp hq hs).block = ![p, q, s] := by rfl

/-- The three-block composition $(p, q, s)$ is $\theta$-stable iff $p = s$. -/
theorem threeBlockComp_isThetaStable_iff (p q s : ℕ) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    (threeBlockComp p q s hp hq hs).IsThetaStable ↔ p = s := by
  rw [ParabolicComp.isThetaStable_iff]
  exact ⟨fun h ↦ by simpa [threeBlockComp] using (h 0).symm,
    fun hps a ↦ by fin_cases a <;> simp [threeBlockComp, hps]⟩

private lemma finSigmaFinEquiv_val_eq {m : ℕ} {f : Fin m → ℕ} (x : (a : Fin m) × Fin (f a)) :
    (finSigmaFinEquiv x : ℕ) = (∑ b ∈ Finset.Iio x.1, f b) + x.2.1 := by
  rw [finSigmaFinEquiv_apply]; congr 1
  exact Finset.sum_bij (fun i _ ↦ Fin.castLE x.1.2.le i) (fun i _ ↦ Finset.mem_Iio.mpr i.2)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val h))
    (fun b hb ↦ ⟨⟨b.1, Fin.lt_def.mp (Finset.mem_Iio.mp hb)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma finSigmaFinEquiv_lt_iff {m : ℕ} {f : Fin m → ℕ} (x y : (a : Fin m) × Fin (f a)) :
    finSigmaFinEquiv x < finSigmaFinEquiv y ↔
      x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2 : ℕ) < (y.2 : ℕ)) := by
  rw [Fin.lt_def, finSigmaFinEquiv_val_eq, finSigmaFinEquiv_val_eq]
  have hstep : ∀ {a b : Fin m}, a < b →
      f a + ∑ c ∈ Finset.Iio a, f c ≤ ∑ c ∈ Finset.Iio b, f c := fun hab ↦ by
    rw [← Finset.sum_insert (by simp)]
    exact Finset.sum_le_sum_of_subset fun c hc ↦ (Finset.mem_insert.mp hc).elim
      (fun h ↦ Finset.mem_Iio.mpr (h ▸ hab))
      (fun h ↦ Finset.mem_Iio.mpr (lt_trans (Finset.mem_Iio.mp h) hab))
  constructor
  · intro hlt; rcases lt_trichotomy x.1 y.1 with h | h | h
    · exact Or.inl h
    · have : ∑ b ∈ Finset.Iio x.1, f b = ∑ b ∈ Finset.Iio y.1, f b := by
        congr 1; exact congrArg Finset.Iio h
      exact Or.inr ⟨h, by omega⟩
    · have := hstep h; have := y.2.2; omega
  · rintro (h | ⟨h, hj⟩)
    · have := hstep h; have := x.2.2; omega
    · have : ∑ b ∈ Finset.Iio x.1, f b = ∑ b ∈ Finset.Iio y.1, f b := by
        congr 1; exact congrArg Finset.Iio h
      omega

/-- Refinement of $\mu$ by sub-compositions $\nu_a$ of each block $\mu_a$, indexing
$P_{\mu \circ \nu} \le P_\mu$. -/
def parabolicCompRefine {r n : ℕ} (μ : ParabolicComp r n) {s : Fin r → ℕ}
    (ν : ∀ a : Fin r, ParabolicComp (s a) (μ.block a)) : ParabolicComp (∑ a : Fin r, s a) n where
  block k := (ν (finSigmaFinEquiv.symm k).1).block (finSigmaFinEquiv.symm k).2
  block_pos k := (ν (finSigmaFinEquiv.symm k).1).block_pos _
  sum_block := by
    rw [← Equiv.sum_comp finSigmaFinEquiv]
    have hpt : ∀ x : (a : Fin r) × Fin (s a),
        (ν (finSigmaFinEquiv.symm (finSigmaFinEquiv x)).1).block
          (finSigmaFinEquiv.symm (finSigmaFinEquiv x)).2 = (ν x.1).block x.2 := fun x ↦ by
      rw [Equiv.symm_apply_apply]
    simp_rw [hpt]; rw [Fintype.sum_sigma]; simp_rw [(ν _).sum_block]; exact μ.sum_block

/-- Block evaluation of `parabolicCompRefine μ ν` at `finSigmaFinEquiv ⟨a, j⟩`. -/
@[simp] theorem parabolicCompRefine_block {r n : ℕ} (μ : ParabolicComp r n) {s : Fin r → ℕ}
    (ν : ∀ a : Fin r, ParabolicComp (s a) (μ.block a)) (a : Fin r) (j : Fin (s a)) :
    (parabolicCompRefine μ ν).block (finSigmaFinEquiv ⟨a, j⟩) = (ν a).block j := by
  change (ν (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨a, j⟩)).1).block
    (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨a, j⟩)).2 = (ν a).block j
  rw [Equiv.symm_apply_apply]

/-- Dimension $\dim N_\mu = \sum_{a < b} \mu_a \mu_b$ of the unipotent radical $N_\mu$ of $P_\mu$.
-/
def parabolicUnipotentDim {r n : ℕ} (μ : ParabolicComp r n) : ℕ :=
  ∑ a : Fin r, ∑ b ∈ Finset.Ioi a, μ.block a * μ.block b

/-- Exact block-matrix dimension decomposition $\dim \mathrm{GL}_n = \dim M_\mu + 2 \dim N_\mu$. -/
theorem two_mul_parabolicUnipotentDim_add_sum_sq {r n : ℕ} (μ : ParabolicComp r n) :
    2 * parabolicUnipotentDim μ + ∑ a : Fin r, μ.block a ^ 2 = n ^ 2 := by
  have hsq : ∑ a : Fin r, ∑ b : Fin r, μ.block a * μ.block b = n ^ 2 := by
    calc ∑ a : Fin r, ∑ b : Fin r, μ.block a * μ.block b
        = (∑ a : Fin r, μ.block a) * (∑ b : Fin r, μ.block b) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = n ^ 2 := by rw [μ.sum_block, sq]
  have hsym : ∑ a : Fin r, ∑ b ∈ Finset.Iio a, μ.block a * μ.block b =
      parabolicUnipotentDim μ := by
    unfold parabolicUnipotentDim; simp_rw [sum_Iio_eq_sum_ite, sum_Ioi_eq_sum_ite]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hsp : ∀ a : Fin r, ∑ b : Fin r, μ.block a * μ.block b =
      (∑ b ∈ Finset.Iio a, μ.block a * μ.block b) + μ.block a ^ 2 +
        ∑ b ∈ Finset.Ioi a, μ.block a * μ.block b := fun a ↦ by
    rw [sum_fin_split_Iio_Ioi (fun b ↦ μ.block a * μ.block b) a, sq]
  rw [← hsq]; simp_rw [hsp, Finset.sum_add_distrib]; rw [hsym]; unfold parabolicUnipotentDim; ring

/-- Exact parabolic modulus exponent on Levi block $a$:
$\rho_\mu(a) = \sum_{b > a} \mu_b - \sum_{b < a} \mu_b \in \mathbb{Z}$. -/
def parabolicModExp {r n : ℕ} (μ : ParabolicComp r n) (a : Fin r) : ℤ :=
  (∑ b ∈ Finset.Ioi a, (μ.block b : ℤ)) - (∑ b ∈ Finset.Iio a, (μ.block b : ℤ))

/-- Rank-prefix formula: $\rho_\mu(a) = n - \mu_a - 2 \sum_{b < a} \mu_b$. -/
theorem parabolicModExp_eq_rank_sub {r n : ℕ} (μ : ParabolicComp r n) (a : Fin r) :
    parabolicModExp μ a =
      (n : ℤ) - (μ.block a : ℤ) - 2 * ∑ b ∈ Finset.Iio a, (μ.block b : ℤ) := by
  have hsum : (∑ b ∈ Finset.Iio a, (μ.block b : ℤ)) + (μ.block a : ℤ) +
      (∑ b ∈ Finset.Ioi a, (μ.block b : ℤ)) = (n : ℤ) := by
    rw [← sum_fin_split_Iio_Ioi (fun b ↦ (μ.block b : ℤ)) a]; exact_mod_cast μ.sum_block
  unfold parabolicModExp; linarith

/-- **Unimodularity on the center**: $\sum_{a = 0}^{r - 1} \mu_a \rho_\mu(a) = 0$. -/
theorem sum_block_mul_parabolicModExp {r n : ℕ} (μ : ParabolicComp r n) :
    ∑ a : Fin r, (μ.block a : ℤ) * parabolicModExp μ a = 0 := by
  unfold parabolicModExp
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, sum_Iio_eq_sum_ite, sum_Ioi_eq_sum_ite]
  have hswap :
      ∑ a : Fin r, ∑ b : Fin r, (if b < a then (μ.block a : ℤ) * (μ.block b : ℤ) else 0) =
        ∑ a : Fin r, ∑ b : Fin r, (if a < b then (μ.block a : ℤ) * (μ.block b : ℤ) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hswap, sub_self]

/-- Exact separation formula: for $a < b$,
$\rho_\mu(a) - \rho_\mu(b) = \mu_a + \mu_b + 2 \sum_{a < c < b} \mu_c$. -/
theorem parabolicModExp_sub_of_lt {r n : ℕ} (μ : ParabolicComp r n) {a b : Fin r} (hab : a < b) :
    parabolicModExp μ a - parabolicModExp μ b =
      (μ.block a : ℤ) + (μ.block b : ℤ) + 2 * ∑ c ∈ Finset.Ioo a b, (μ.block c : ℤ) := by
  rw [parabolicModExp_eq_rank_sub μ a, parabolicModExp_eq_rank_sub μ b]
  have hpart : Finset.Iio b = Finset.Iio a ∪ {a} ∪ Finset.Ioo a b := by
    ext c; simp only [Finset.mem_Iio, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
    constructor
    · intro hcb; rcases lt_trichotomy c a with h | rfl | h
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr rfl), Or.inr ⟨h, hcb⟩]
    · rintro ((h | rfl) | ⟨_, h⟩); exacts [lt_trans h hab, hab, h]
  have hsum : ∑ c ∈ Finset.Iio b, (μ.block c : ℤ) =
      (∑ c ∈ Finset.Iio a, (μ.block c : ℤ)) + (μ.block a : ℤ) +
        ∑ c ∈ Finset.Ioo a b, (μ.block c : ℤ) := by
    rw [hpart, Finset.sum_union (Finset.disjoint_left.mpr fun _ hc hoo ↦
      (Finset.mem_union.mp hc).elim
        (fun h ↦ lt_asymm (Finset.mem_Iio.mp h) (Finset.mem_Ioo.mp hoo).1)
        (fun h ↦ lt_irrefl _ (Finset.mem_singleton.mp h ▸ (Finset.mem_Ioo.mp hoo).1))),
      Finset.sum_union (by simp [Finset.disjoint_singleton_right]), Finset.sum_singleton]
  linarith

/-- Quantitative strict monotonicity: for $a < b$,
$\rho_\mu(b) + (\mu_a + \mu_b) \le \rho_\mu(a)$. -/
theorem parabolicModExp_add_blocks_le_of_lt {r n : ℕ} (μ : ParabolicComp r n) {a b : Fin r}
    (hab : a < b) :
    parabolicModExp μ b + (μ.block a + μ.block b : ℤ) ≤ parabolicModExp μ a := by
  have hsub := parabolicModExp_sub_of_lt μ hab
  have hnn : 0 ≤ ∑ c ∈ Finset.Ioo a b, (μ.block c : ℤ) :=
    Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
  linarith

/-- Parabolic modulus exponents are strictly decreasing across Levi blocks. -/
theorem strictAnti_parabolicModExp {r n : ℕ} (μ : ParabolicComp r n) :
    StrictAnti (parabolicModExp μ) := fun a b hab ↦ by
  have hle := parabolicModExp_add_blocks_le_of_lt μ hab
  have ha : (0 : ℤ) < μ.block a := Int.natCast_pos.mpr (μ.block_pos a)
  have hb : (0 : ℤ) < μ.block b := Int.natCast_pos.mpr (μ.block_pos b)
  linarith

/-- Exact Borel specialization: $\rho_{B_n}(k) = n - 1 - 2k$, matching
`borelWeightChar`. -/
@[simp] theorem parabolicModExp_borelComp (n : ℕ) (k : Fin n) :
    parabolicModExp (borelComp n) k = (n : ℤ) - 1 - 2 * (k.1 : ℤ) := by
  rw [parabolicModExp_eq_rank_sub]
  simp only [borelComp_block, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_Iio]

/-- At zero algebraic weight $a = 0$, `borelWeightChar` evaluates on diagonal tori
purely via the Borel modulus exponents `parabolicModExp (borelComp n) k`. -/
theorem borelWeightChar_zero_diagToBorel_eq_parabolicModExp {E : Type*} [Field E] {n : ℕ}
    (τ : E →+* ℂ) (t : Fin n → ℂˣ) :
    borelWeightChar (fun _ _ ↦ (0 : ℤ)) τ (diagToBorel n ℂ t) =
      ∏ k : Fin n,
        (Units.map (starRingEnd ℂ).toMonoidHom (t k)) ^ parabolicModExp (borelComp n) k := by
  rw [borelWeightChar_diagToBorel]
  exact Finset.prod_congr rfl fun k _ ↦ by simp [parabolicModExp_borelComp]

/-- **$\theta$-contragredient symmetry**: $\rho_{\mu^{\mathrm{rev}}}(\mathrm{rev}(a)) =
-\rho_\mu(a)$. -/
theorem parabolicModExp_rev {r n : ℕ} (μ : ParabolicComp r n) (a : Fin r) :
    parabolicModExp μ.rev (Fin.rev a) = -parabolicModExp μ a := by
  unfold parabolicModExp
  rw [sum_Ioi_eq_sum_ite, sum_Iio_eq_sum_ite, sum_Ioi_eq_sum_ite, sum_Iio_eq_sum_ite]
  have hrev : ∀ (P : Fin r → Fin r → Prop) [∀ x y, Decidable (P x y)],
      (∑ b : Fin r, if P (Fin.rev a) b then (μ.rev.block b : ℤ) else 0) =
        ∑ c : Fin r, if P (Fin.rev a) (Fin.rev c) then (μ.block c : ℤ) else 0 := fun P _ ↦ by
    rw [← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Fin.revPerm_apply, ParabolicComp.rev_block, Fin.rev_rev]
  rw [hrev (· < ·), hrev (fun x y ↦ y < x)]
  simp only [Fin.rev_lt_rev]; ring

/-- For any $\theta$-stable parabolic $\mu$, $\rho_\mu(\mathrm{rev}(a)) = -\rho_\mu(a)$. -/
theorem parabolicModExp_rev_of_isThetaStable {r n : ℕ} {μ : ParabolicComp r n}
    (hμ : μ.IsThetaStable) (a : Fin r) :
    parabolicModExp μ (Fin.rev a) = -parabolicModExp μ a := by
  have h := parabolicModExp_rev μ a; have hrev : μ.rev = μ := hμ; rw [hrev] at h; exact h

/-- **Transitivity in stages**: refining block $a$ of $\mu$ by $\nu_a$ adds $\rho_{\nu_a}(j)$ to
$\rho_\mu(a)$ identically. -/
theorem parabolicModExp_refine {r n : ℕ} (μ : ParabolicComp r n) {s : Fin r → ℕ}
    (ν : ∀ a : Fin r, ParabolicComp (s a) (μ.block a)) (a : Fin r) (j : Fin (s a)) :
    parabolicModExp (parabolicCompRefine μ ν) (finSigmaFinEquiv ⟨a, j⟩) =
      parabolicModExp μ a + parabolicModExp (ν a) j := by
  have hside : ∀ (P : Fin r → Prop) [DecidablePred P] (Q : ℕ → Prop) [DecidablePred Q], ¬P a →
      (∑ b : Fin r, ∑ j' : Fin (s b),
          if P b ∨ (b = a ∧ Q (j' : ℕ)) then ((ν b).block j' : ℤ) else 0) =
        (∑ b : Fin r, if P b then (μ.block b : ℤ) else 0) +
          ∑ j' : Fin (s a), if Q (j' : ℕ) then ((ν a).block j' : ℤ) else 0 := by
    intro P _ Q _ hP
    have h1 : ∀ b : Fin r,
        (∑ j' : Fin (s b), if P b ∨ (b = a ∧ Q (j' : ℕ)) then ((ν b).block j' : ℤ) else 0) =
          (if P b then (μ.block b : ℤ) else 0) + (if b = a then ∑ j' : Fin (s a),
              if Q (j' : ℕ) then ((ν a).block j' : ℤ) else 0 else 0) := by
      intro b; by_cases hb : P b
      · simp only [hb, true_or, ↓reduceIte, show b ≠ a from fun h ↦ hP (h ▸ hb), add_zero]
        exact_mod_cast (ν b).sum_block
      · by_cases heq : b = a
        · subst heq; simp [hb]
        · simp [hb, heq]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a]; simp
  have hioi : ∑ k ∈ Finset.Ioi (finSigmaFinEquiv ⟨a, j⟩), ((parabolicCompRefine μ ν).block k : ℤ) =
      (∑ b ∈ Finset.Ioi a, (μ.block b : ℤ)) + ∑ j' ∈ Finset.Ioi j, ((ν a).block j' : ℤ) := by
    rw [sum_Ioi_eq_sum_ite, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
    simp_rw [parabolicCompRefine_block, finSigmaFinEquiv_lt_iff, eq_comm (a := a)]
    simpa only [sum_Ioi_eq_sum_ite, Fin.lt_def] using
      hside (fun b ↦ a < b) (fun m ↦ (j : ℕ) < m) (lt_irrefl a)
  have hiio : ∑ k ∈ Finset.Iio (finSigmaFinEquiv ⟨a, j⟩), ((parabolicCompRefine μ ν).block k : ℤ) =
      (∑ b ∈ Finset.Iio a, (μ.block b : ℤ)) + ∑ j' ∈ Finset.Iio j, ((ν a).block j' : ℤ) := by
    rw [sum_Iio_eq_sum_ite, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
    simp_rw [parabolicCompRefine_block, finSigmaFinEquiv_lt_iff]
    simpa only [sum_Iio_eq_sum_ite, Fin.lt_def] using
      hside (fun b ↦ b < a) (fun m ↦ m < (j : ℕ)) (lt_irrefl a)
  unfold parabolicModExp; rw [hioi, hiio]; ring

end ParabolicCompositions

/-! ### 2. Normalized Parabolic Modulus Characters and Inducing-in-Stages Compatibility -/

section NormalizedModulusCharacters

/-- Total integer modulus exponent $\sum_a \rho_\mu(a) d_a \in \mathbb{Z}$ on block determinant
exponents $d : \mathrm{Fin}\,r \to \mathbb{Z}$. -/
def parabolicModValExp {r n : ℕ} (μ : ParabolicComp r n) (d : Fin r → ℤ) : ℤ :=
  ∑ a : Fin r, parabolicModExp μ a * d a

/-- **Central-scaling triviality**: $\sum_a \rho_\mu(a) (c \mu_a) = 0$ for every $c \in \mathbb{Z}$.
-/
theorem parabolicModValExp_central {r n : ℕ} (μ : ParabolicComp r n) (c : ℤ) :
    parabolicModValExp μ (fun a ↦ c * (μ.block a : ℤ)) = 0 := by
  unfold parabolicModValExp
  rw [show ∑ a : Fin r, parabolicModExp μ a * (c * (μ.block a : ℤ)) =
      c * ∑ a : Fin r, (μ.block a : ℤ) * parabolicModExp μ a by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    sum_block_mul_parabolicModExp, mul_zero]

/-- Outer involution action $(\theta \cdot d)_a = -d(\mathrm{rev}(a))$ on Levi determinant tuples.
-/
def parabolicModThetaAct {r : ℕ} (d : Fin r → ℤ) : Fin r → ℤ := fun a ↦ -d (Fin.rev a)

/-- $\theta$-action on Levi determinant exponent tuples is an involution. -/
@[simp] theorem parabolicModThetaAct_involutive {r : ℕ} (d : Fin r → ℤ) :
    parabolicModThetaAct (parabolicModThetaAct d) = d :=
  funext fun a ↦ by simp [parabolicModThetaAct]

/-- **$\theta$-duality of total modulus exponents**. -/
theorem parabolicModValExp_thetaAct {r n : ℕ} (μ : ParabolicComp r n) (d : Fin r → ℤ) :
    parabolicModValExp μ (parabolicModThetaAct d) = parabolicModValExp μ.rev d := by
  unfold parabolicModValExp parabolicModThetaAct; rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hrev : parabolicModExp μ (Fin.rev a) = -parabolicModExp μ.rev a := by
    have h := parabolicModExp_rev μ.rev a; rw [ParabolicComp.rev_rev] at h; exact h
  simp only [Fin.revPerm_apply, Fin.rev_rev, hrev]; ring

/-- Coarse block-determinant exponent sum $\sum_j d_{a, j}$ on Levi block $a$ of $M_\mu$. -/
def parabolicCoarseVal {r : ℕ} (s : Fin r → ℕ) (d : Fin (∑ a : Fin r, s a) → ℤ) (a : Fin r) : ℤ :=
  ∑ j : Fin (s a), d (finSigmaFinEquiv ⟨a, j⟩)

/-- Fine block-$a$ determinant exponent slice $j \mapsto d_{a, j}$ inside $M_{\nu_a}$. -/
def parabolicFineSlice {r : ℕ} (s : Fin r → ℕ) (d : Fin (∑ a : Fin r, s a) → ℤ)
    (a : Fin r) (j : Fin (s a)) : ℤ := d (finSigmaFinEquiv ⟨a, j⟩)

/-- **Induction-in-stages additivity** for total modulus exponents under refinement. -/
theorem parabolicModValExp_refine {r n : ℕ} (μ : ParabolicComp r n) {s : Fin r → ℕ}
    (ν : ∀ a : Fin r, ParabolicComp (s a) (μ.block a)) (d : Fin (∑ a : Fin r, s a) → ℤ) :
    parabolicModValExp (parabolicCompRefine μ ν) d =
      parabolicModValExp μ (parabolicCoarseVal s d) +
        ∑ a : Fin r, parabolicModValExp (ν a) (parabolicFineSlice s d a) := by
  unfold parabolicModValExp parabolicCoarseVal parabolicFineSlice
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  simp_rw [parabolicModExp_refine, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Normalized real parabolic half-modulus character
$\delta_{P_\mu}^{1/2}(q; d) = \prod_a q^{(\rho_\mu(a) \cdot d_a) / 2}$. -/
def parabolicHalfModulus {r n : ℕ} (μ : ParabolicComp r n) (q : ℝ) (d : Fin r → ℤ) : ℝ :=
  ∏ a : Fin r, q ^ (((parabolicModExp μ a * d a : ℤ) : ℝ) / 2)

/-- Collapsed exponential form $\delta_{P_\mu}^{1/2}(q; d) = q^{(\sum_a \rho_\mu(a) d_a) / 2}$. -/
theorem parabolicHalfModulus_eq_rpow {r n : ℕ} (μ : ParabolicComp r n) {q : ℝ} (hq : 0 < q)
    (d : Fin r → ℤ) :
    parabolicHalfModulus μ q d = q ^ ((parabolicModValExp μ d : ℝ) / 2) := by
  unfold parabolicHalfModulus parabolicModValExp
  rw [← Real.rpow_sum_of_pos hq, Int.cast_sum, Finset.sum_div]

/-- **Multiplicativity** of $\delta_{P_\mu}^{1/2}(q; \cdot)$ in Levi determinant exponents. -/
theorem parabolicHalfModulus_add {r n : ℕ} (μ : ParabolicComp r n) {q : ℝ} (hq : 0 < q)
    (d₁ d₂ : Fin r → ℤ) :
    parabolicHalfModulus μ q (d₁ + d₂) =
      parabolicHalfModulus μ q d₁ * parabolicHalfModulus μ q d₂ := by
  have hadd : parabolicModValExp μ (d₁ + d₂) =
      parabolicModValExp μ d₁ + parabolicModValExp μ d₂ := by
    unfold parabolicModValExp; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [parabolicHalfModulus_eq_rpow μ hq, parabolicHalfModulus_eq_rpow μ hq,
    parabolicHalfModulus_eq_rpow μ hq, hadd, Int.cast_add, add_div, Real.rpow_add hq]

/-- **Central-scaling triviality**: $\delta_{P_\mu}^{1/2}(q; c \cdot \mu) = 1$ and central shift
invariance for every $c \in \mathbb{Z}$ and $q > 0$. -/
theorem parabolicHalfModulus_central {r n : ℕ} (μ : ParabolicComp r n) {q : ℝ} (hq : 0 < q)
    (d : Fin r → ℤ) (c : ℤ) :
    parabolicHalfModulus μ q (fun a ↦ c * (μ.block a : ℤ)) = 1 ∧
      parabolicHalfModulus μ q (fun a ↦ d a + c * (μ.block a : ℤ)) =
        parabolicHalfModulus μ q d := by
  have hc : parabolicHalfModulus μ q (fun a ↦ c * (μ.block a : ℤ)) = 1 := by
    rw [parabolicHalfModulus_eq_rpow μ hq, parabolicModValExp_central]; simp
  refine ⟨hc, ?_⟩
  change parabolicHalfModulus μ q (d + fun a ↦ c * (μ.block a : ℤ)) = _
  rw [parabolicHalfModulus_add μ hq, hc, mul_one]

/-- **$\theta$-duality**: $\delta_{P_\mu}^{1/2}(q; \theta \cdot d) =
\delta_{P_{\mu^{\mathrm{rev}}}}^{1/2}(q; d)$ for every $q \in \mathbb{R}$. -/
theorem parabolicHalfModulus_thetaAct {r n : ℕ} (μ : ParabolicComp r n) (q : ℝ)
    (d : Fin r → ℤ) :
    parabolicHalfModulus μ q (parabolicModThetaAct d) = parabolicHalfModulus μ.rev q d := by
  unfold parabolicHalfModulus parabolicModThetaAct; rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hrev : parabolicModExp μ (Fin.rev a) = -parabolicModExp μ.rev a := by
    have h := parabolicModExp_rev μ.rev a; rw [ParabolicComp.rev_rev] at h; exact h
  simp only [Fin.revPerm_apply, Fin.rev_rev, hrev, neg_mul_neg]

/-- On any $\theta$-stable parabolic $P_\mu$, $\delta_{P_\mu}^{1/2}$ is $\theta$-invariant for
every $q \in \mathbb{R}$. -/
theorem parabolicHalfModulus_thetaAct_of_isThetaStable {r n : ℕ} {μ : ParabolicComp r n}
    (hμ : μ.IsThetaStable) (q : ℝ) (d : Fin r → ℤ) :
    parabolicHalfModulus μ q (parabolicModThetaAct d) = parabolicHalfModulus μ q d := by
  have hrev : μ.rev = μ := hμ; rw [parabolicHalfModulus_thetaAct μ q, hrev]

/-- **Exact induction-in-stages factorization** of $\delta_{P_{\mu \circ \nu}}^{1/2}$. -/
theorem parabolicHalfModulus_refine {r n : ℕ} (μ : ParabolicComp r n) {s : Fin r → ℕ}
    (ν : ∀ a : Fin r, ParabolicComp (s a) (μ.block a)) {q : ℝ} (hq : 0 < q)
    (d : Fin (∑ a : Fin r, s a) → ℤ) :
    parabolicHalfModulus (parabolicCompRefine μ ν) q d =
      parabolicHalfModulus μ q (parabolicCoarseVal s d) *
        ∏ a : Fin r, parabolicHalfModulus (ν a) q (parabolicFineSlice s d a) := by
  rw [parabolicHalfModulus_eq_rpow _ hq, parabolicHalfModulus_eq_rpow μ hq,
    Finset.prod_congr rfl fun a _ ↦ parabolicHalfModulus_eq_rpow (ν a) hq _,
    ← Real.rpow_sum_of_pos hq, ← Finset.sum_div, ← Real.rpow_add hq, parabolicModValExp_refine,
    Int.cast_add, Int.cast_sum, add_div]

/-- Unramified complex determinant character twist $\chi_s(q; d) = \prod_a q^{s_a d_a}$. -/
def parabolicModChar {r : ℕ} (q : ℝ) (s : Fin r → ℂ) (d : Fin r → ℤ) : ℂ :=
  ∏ a : Fin r, (q : ℂ) ^ (s a * (d a : ℂ))

/-- $\theta$-duality of unramified determinant character twists. -/
theorem parabolicModChar_thetaAct {r : ℕ} (q : ℝ) (s : Fin r → ℂ) (d : Fin r → ℤ) :
    parabolicModChar q s (parabolicModThetaAct d) =
      parabolicModChar q (fun a ↦ -s (Fin.rev a)) d := by
  unfold parabolicModChar parabolicModThetaAct; rw [← Equiv.prod_comp Fin.revPerm]
  exact Finset.prod_congr rfl fun _ _ ↦ by
    simp only [Fin.revPerm_apply, Fin.rev_rev, Int.cast_neg]; congr 1; ring

/-- Normalized parabolic induction character $\delta_{P_\mu}^{1/2}(q; d) \cdot \chi_s(q; d)$. -/
def parabolicNormIndChar {r n : ℕ} (μ : ParabolicComp r n) (q : ℝ) (s : Fin r → ℂ)
    (d : Fin r → ℤ) : ℂ := (parabolicHalfModulus μ q d : ℂ) * parabolicModChar q s d

/-- **$\theta$-duality of normalized parabolic induction characters** for every $q \in \mathbb{R}$.
-/
theorem parabolicNormIndChar_thetaAct {r n : ℕ} (μ : ParabolicComp r n) (q : ℝ)
    (s : Fin r → ℂ) (d : Fin r → ℤ) :
    parabolicNormIndChar μ q s (parabolicModThetaAct d) =
      parabolicNormIndChar μ.rev q (fun a ↦ -s (Fin.rev a)) d := by
  unfold parabolicNormIndChar; rw [parabolicHalfModulus_thetaAct μ q, parabolicModChar_thetaAct]

private lemma prod_cpow_eq_cpow_sum {ι : Type*} {z : ℂ} (hz : z ≠ 0) (f : ι → ℂ) (S : Finset ι) :
    ∏ i ∈ S, z ^ f i = z ^ ∑ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Complex.cpow_add _ _ hz]

/-- **Inducing-in-stages compatibility for normalized parabolic induction characters**. -/
theorem parabolicNormIndChar_refine {r n : ℕ} (μ : ParabolicComp r n) {s : Fin r → ℕ}
    (ν : ∀ a : Fin r, ParabolicComp (s a) (μ.block a)) {q : ℝ} (hq : 0 < q)
    (u : Fin r → ℂ) (t : ∀ a : Fin r, Fin (s a) → ℂ) (d : Fin (∑ a : Fin r, s a) → ℤ) :
    parabolicNormIndChar (parabolicCompRefine μ ν) q
        (fun k ↦ u (finSigmaFinEquiv.symm k).1 +
          t (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) d =
      parabolicNormIndChar μ q u (parabolicCoarseVal s d) *
        ∏ a : Fin r, parabolicNormIndChar (ν a) q (t a) (parabolicFineSlice s d a) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  unfold parabolicNormIndChar
  rw [parabolicHalfModulus_refine μ ν hq, Complex.ofReal_mul, Complex.ofReal_prod,
    Finset.prod_mul_distrib]
  have hchar :
      parabolicModChar q (fun k ↦ u (finSigmaFinEquiv.symm k).1 +
          t (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) d =
        parabolicModChar q u (parabolicCoarseVal s d) *
          ∏ a : Fin r, parabolicModChar q (t a) (parabolicFineSlice s d a) := by
    unfold parabolicModChar parabolicCoarseVal parabolicFineSlice
    rw [← Equiv.prod_comp finSigmaFinEquiv, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hpt : ∀ j : Fin (s a),
        (q : ℂ) ^ ((u (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨a, j⟩)).1 +
            t (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨a, j⟩)).1
              (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨a, j⟩)).2) *
            (d (finSigmaFinEquiv ⟨a, j⟩) : ℂ)) =
          (q : ℂ) ^ (u a * (d (finSigmaFinEquiv ⟨a, j⟩) : ℂ)) *
            (q : ℂ) ^ (t a j * (d (finSigmaFinEquiv ⟨a, j⟩) : ℂ)) := fun j ↦ by
      rw [Equiv.symm_apply_apply, add_mul, Complex.cpow_add _ _ hq0]
    simp_rw [hpt, Finset.prod_mul_distrib]
    rw [prod_cpow_eq_cpow_sum hq0, ← Finset.mul_sum, Int.cast_sum]
  rw [hchar]; ring

end NormalizedModulusCharacters

/-! ### 3. Bernstein--Zelevinsky Double-Coset Matrices and $\theta$-Invariant Strata -/

section BZDoubleCosets

/-- Bernstein--Zelevinsky double-coset matrix indexing $P_\mu \backslash \mathrm{GL}_n / P_\nu$:
nonnegative integer matrix $A \in \mathrm{Mat}_{r \times s}(\mathbb{N})$ with row sums $\mu$ and
column sums $\nu$. -/
@[ext]
structure BZDoubleCosetMatrix {r s n : ℕ} (μ : ParabolicComp r n) (ν : ParabolicComp s n) where
  /-- Nonnegative integer block-intersection entries $A_{i, j}$. -/
  entry : Matrix (Fin r) (Fin s) ℕ
  /-- Row sums recover the left parabolic composition $\mu$. -/
  row_sum : ∀ i : Fin r, ∑ j : Fin s, entry i j = μ.block i
  /-- Column sums recover the right parabolic composition $\nu$. -/
  col_sum : ∀ j : Fin s, ∑ i : Fin r, entry i j = ν.block j

/-- $\theta$-reversal $(\theta \cdot A)_{i, j} = A_{\mathrm{rev}(i), \mathrm{rev}(j)}$. -/
def bzThetaDual {r s n : ℕ} {μ : ParabolicComp r n} {ν : ParabolicComp s n}
    (A : BZDoubleCosetMatrix μ ν) : BZDoubleCosetMatrix μ.rev ν.rev where
  entry i j := A.entry (Fin.rev i) (Fin.rev j)
  row_sum i := by
    change ∑ j : Fin s, A.entry (Fin.rev i) (Fin.revPerm j) = μ.block (Fin.rev i)
    rw [Equiv.sum_comp Fin.revPerm (fun j ↦ A.entry (Fin.rev i) j), A.row_sum]
  col_sum j := by
    change ∑ i : Fin r, A.entry (Fin.revPerm i) (Fin.rev j) = ν.block (Fin.rev j)
    rw [Equiv.sum_comp Fin.revPerm (fun i ↦ A.entry i (Fin.rev j)), A.col_sum]

/-- Entry evaluation of `bzThetaDual A`. -/
@[simp] theorem bzThetaDual_entry {r s n : ℕ} {μ : ParabolicComp r n} {ν : ParabolicComp s n}
    (A : BZDoubleCosetMatrix μ ν) (i : Fin r) (j : Fin s) :
    (bzThetaDual A).entry i j = A.entry (Fin.rev i) (Fin.rev j) := by rfl

/-- Double application of `bzThetaDual` recovers the exact underlying matrix $A$. -/
@[simp] theorem bzThetaDual_bzThetaDual_entry {r s n : ℕ} {μ : ParabolicComp r n}
    {ν : ParabolicComp s n} (A : BZDoubleCosetMatrix μ ν) :
    (bzThetaDual (bzThetaDual A)).entry = A.entry := by ext i j; simp

/-- Predicate that a double-coset matrix $A$ is $\theta$-self-dual:
$A_{\mathrm{rev}(i), \mathrm{rev}(j)} = A_{i, j}$. -/
def BZDoubleCosetMatrix.IsThetaSelfDual {r s n : ℕ} {μ : ParabolicComp r n}
    {ν : ParabolicComp s n} (A : BZDoubleCosetMatrix μ ν) : Prop :=
  ∀ (i : Fin r) (j : Fin s), A.entry (Fin.rev i) (Fin.rev j) = A.entry i j

/-- On $\theta$-stable parabolics $\mu, \nu$, $\theta$-duality gives an involutive equivalence on
`BZDoubleCosetMatrix μ ν`. -/
def bzThetaDualSelf {r s n : ℕ} {μ : ParabolicComp r n} {ν : ParabolicComp s n}
    (hμ : μ.IsThetaStable) (hν : ν.IsThetaStable) :
    BZDoubleCosetMatrix μ ν ≃ BZDoubleCosetMatrix μ ν :=
  let f : BZDoubleCosetMatrix μ ν → BZDoubleCosetMatrix μ ν := fun A ↦
    { entry i j := A.entry (Fin.rev i) (Fin.rev j)
      row_sum i := by
        change ∑ j : Fin s, A.entry (Fin.rev i) (Fin.revPerm j) = μ.block i
        rw [Equiv.sum_comp Fin.revPerm (fun j ↦ A.entry (Fin.rev i) j), A.row_sum]
        exact (ParabolicComp.isThetaStable_iff μ).mp hμ i
      col_sum j := by
        change ∑ i : Fin r, A.entry (Fin.revPerm i) (Fin.rev j) = ν.block j
        rw [Equiv.sum_comp Fin.revPerm (fun i ↦ A.entry i (Fin.rev j)), A.col_sum]
        exact (ParabolicComp.isThetaStable_iff ν).mp hν j }
  { toFun := f, invFun := f, left_inv := fun A ↦ by ext i j; simp [f],
    right_inv := fun A ↦ by ext i j; simp [f] }

/-- `bzThetaDualSelf hμ hν` is an involution whose fixed points are `IsThetaSelfDual`. -/
theorem bzThetaDualSelf_involutive_and_fixed {r s n : ℕ} {μ : ParabolicComp r n}
    {ν : ParabolicComp s n} (hμ : μ.IsThetaStable) (hν : ν.IsThetaStable)
    (A : BZDoubleCosetMatrix μ ν) :
    bzThetaDualSelf hμ hν (bzThetaDualSelf hμ hν A) = A ∧
      (A.IsThetaSelfDual ↔ bzThetaDualSelf hμ hν A = A) :=
  ⟨by ext i j; simp [bzThetaDualSelf],
   ⟨fun h ↦ BZDoubleCosetMatrix.ext (Matrix.ext fun i j ↦ h i j),
    fun h i j ↦ congrFun (congrFun (congrArg BZDoubleCosetMatrix.entry h) i) j⟩⟩

/-- The diagonal identity double-coset matrix $\mathrm{diag}(\mu)$. -/
def bzDiagMatrix {r n : ℕ} (μ : ParabolicComp r n) : BZDoubleCosetMatrix μ μ where
  entry := Matrix.diagonal μ.block
  row_sum i := by simp [Matrix.diagonal]
  col_sum j := by simp [Matrix.diagonal]

/-- Entry evaluation of `bzDiagMatrix μ`. -/
@[simp] theorem bzDiagMatrix_entry {r n : ℕ} (μ : ParabolicComp r n) (i j : Fin r) :
    (bzDiagMatrix μ).entry i j = if i = j then μ.block i else 0 := by rfl

/-- On a $\theta$-stable parabolic $\mu$, `bzDiagMatrix μ` is $\theta$-self-dual. -/
theorem isThetaSelfDual_bzDiagMatrix {r n : ℕ} {μ : ParabolicComp r n} (hμ : μ.IsThetaStable) :
    (bzDiagMatrix μ).IsThetaSelfDual := fun i j ↦ by
  simp only [bzDiagMatrix_entry]; by_cases hij : i = j
  · subst hij; simpa using (ParabolicComp.isThetaStable_iff μ).mp hμ i
  · simp [hij, show Fin.rev i ≠ Fin.rev j from fun h ↦ hij (Fin.rev_injective h)]

private lemma sum_if_rev_eq {r : ℕ} (f : Fin r → ℕ) (j : Fin r) :
    ∑ i : Fin r, (if Fin.rev i = j then f i else 0) = f (Fin.rev j) := by
  rw [Finset.sum_eq_single (Fin.rev j)]
  · simp
  · intro i _ hij; simp [show Fin.rev i ≠ j from fun h ↦ hij (by rw [← h, Fin.rev_rev])]
  · exact fun hj ↦ absurd (Finset.mem_univ _) hj

/-- The anti-diagonal reversal double-coset matrix indexing $P_\mu w_0 P_{\mu^{\mathrm{rev}}}$. -/
def bzAntiDiagMatrix {r n : ℕ} (μ : ParabolicComp r n) : BZDoubleCosetMatrix μ μ.rev where
  entry i j := if Fin.rev i = j then μ.block i else 0
  row_sum i := by simp
  col_sum j := sum_if_rev_eq μ.block j

/-- Entry evaluation of `bzAntiDiagMatrix μ`. -/
@[simp] theorem bzAntiDiagMatrix_entry {r n : ℕ} (μ : ParabolicComp r n) (i j : Fin r) :
    (bzAntiDiagMatrix μ).entry i j = if Fin.rev i = j then μ.block i else 0 := by rfl

/-- Bruhat / inversion dimension $\ell(w_A) = \sum_{i_1 < i_2} \sum_{j_2 < j_1}
A_{i_1, j_1} A_{i_2, j_2}$. -/
def bzInversionDim {r s n : ℕ} {μ : ParabolicComp r n} {ν : ParabolicComp s n}
    (A : BZDoubleCosetMatrix μ ν) : ℕ :=
  ∑ i₁ : Fin r, ∑ i₂ ∈ Finset.Ioi i₁,
    ∑ j₁ : Fin s, ∑ j₂ ∈ Finset.Iio j₁, A.entry i₁ j₁ * A.entry i₂ j₂

private lemma bzInversionDim_eq_sum_ite {r s n : ℕ} {μ : ParabolicComp r n} {ν : ParabolicComp s n}
    (A : BZDoubleCosetMatrix μ ν) :
    bzInversionDim A =
      ∑ i₁ : Fin r, ∑ i₂ : Fin r, ∑ j₁ : Fin s, ∑ j₂ : Fin s,
        if i₁ < i₂ ∧ j₂ < j₁ then A.entry i₁ j₁ * A.entry i₂ j₂ else 0 := by
  unfold bzInversionDim
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; rw [sum_Ioi_eq_sum_ite]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  by_cases hi : i₁ < i₂
  · simp only [hi, true_and, ↓reduceIte]
    exact Finset.sum_congr rfl fun _ _ ↦ sum_Iio_eq_sum_ite _ _
  · simp [hi]

/-- Zero-inversion characterization: $\ell(w_A) = 0$ iff $A$ has no south-west/north-east positive
entry pair ($i_1 < i_2$, $j_2 < j_1$). -/
theorem bzInversionDim_eq_zero_iff {r s n : ℕ} {μ : ParabolicComp r n} {ν : ParabolicComp s n}
    (A : BZDoubleCosetMatrix μ ν) :
    bzInversionDim A = 0 ↔
      ∀ (i₁ i₂ : Fin r), i₁ < i₂ → ∀ (j₁ j₂ : Fin s), j₂ < j₁ →
        A.entry i₁ j₁ = 0 ∨ A.entry i₂ j₂ = 0 := by
  unfold bzInversionDim
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left, Finset.mem_Ioi,
    Finset.mem_Iio, mul_eq_zero]

/-- The diagonal identity double-coset matrix has zero Bruhat inversion dimension. -/
@[simp] theorem bzInversionDim_bzDiagMatrix {r n : ℕ} (μ : ParabolicComp r n) :
    bzInversionDim (bzDiagMatrix μ) = 0 := by
  rw [bzInversionDim_eq_zero_iff]; intro i₁ i₂ hi j₁ j₂ hj
  by_cases h1 : i₁ = j₁
  · right; simp [bzDiagMatrix, ne_of_gt (lt_trans (h1 ▸ hj) hi)]
  · left; simp [bzDiagMatrix, h1]

/-- **Uniqueness of the length-zero double coset on $P_\mu \backslash \mathrm{GL}_n / P_\mu$**:
$A \in \mathrm{BZDoubleCosetMatrix}\,\mu\,\mu$ has $\ell(w_A) = 0$ iff $A = \mathrm{diag}(\mu)$.
-/
theorem bzInversionDim_eq_zero_iff_eq_bzDiagMatrix {r n : ℕ} {μ : ParabolicComp r n}
    (A : BZDoubleCosetMatrix μ μ) :
    bzInversionDim A = 0 ↔ A = bzDiagMatrix μ := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ by rw [h, bzInversionDim_bzDiagMatrix]⟩
  have hinv := (bzInversionDim_eq_zero_iff A).mp hzero
  have hstep : ∀ m : ℕ, ∀ k : Fin r, k.1 < m →
      (∀ j : Fin r, j ≠ k → A.entry k j = 0) ∧ (∀ i : Fin r, i ≠ k → A.entry i k = 0) := by
    intro m; induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk; by_cases hkm : k.1 < m
      · exact ih k hkm
      · have hrl : ∀ j : Fin r, j < k → A.entry k j = 0 := fun j h ↦
          (ih j (by omega)).2 k (ne_of_gt h)
        have hcl : ∀ i : Fin r, i < k → A.entry i k = 0 := fun i h ↦
          (ih i (by omega)).1 k (ne_of_gt h)
        have hor : (∀ j : Fin r, k < j → A.entry k j = 0) ∨
            (∀ i : Fin r, k < i → A.entry i k = 0) := by
          by_contra hnot
          obtain ⟨j₁, hj₁, _⟩ : ∃ j₁, k < j₁ ∧ A.entry k j₁ ≠ 0 := by
            by_contra hall; exact hnot (Or.inl fun j h ↦ by by_contra hn; exact hall ⟨j, h, hn⟩)
          obtain ⟨i₂, hi₂, _⟩ : ∃ i₂, k < i₂ ∧ A.entry i₂ k ≠ 0 := by
            by_contra hall; exact hnot (Or.inr fun i h ↦ by by_contra hn; exact hall ⟨i, h, hn⟩)
          rcases hinv k i₂ hi₂ j₁ k hj₁ with h0 | h0 <;> contradiction
        have hrs : A.entry k k + ∑ j ∈ Finset.Ioi k, A.entry k j = μ.block k := by
          have hs := sum_fin_split_Iio_Ioi (fun j ↦ A.entry k j) k
          rw [A.row_sum k, Finset.sum_eq_zero fun j hj ↦ hrl j (Finset.mem_Iio.mp hj),
            zero_add] at hs; exact hs.symm
        have hcs : A.entry k k + ∑ i ∈ Finset.Ioi k, A.entry i k = μ.block k := by
          have hs := sum_fin_split_Iio_Ioi (fun i ↦ A.entry i k) k
          rw [A.col_sum k, Finset.sum_eq_zero fun i hi ↦ hcl i (Finset.mem_Iio.mp hi),
            zero_add] at hs; exact hs.symm
        have hboth : (∀ j : Fin r, k < j → A.entry k j = 0) ∧
            (∀ i : Fin r, k < i → A.entry i k = 0) := by
          rcases hor with hr | hc
          · have h0 : ∑ j ∈ Finset.Ioi k, A.entry k j = 0 :=
              Finset.sum_eq_zero fun j hj ↦ hr j (Finset.mem_Ioi.mp hj)
            exact ⟨hr, fun i hi ↦ (Finset.sum_eq_zero_iff.mp (by omega :
              ∑ i ∈ Finset.Ioi k, A.entry i k = 0)) i (Finset.mem_Ioi.mpr hi)⟩
          · have h0 : ∑ i ∈ Finset.Ioi k, A.entry i k = 0 :=
              Finset.sum_eq_zero fun i hi ↦ hc i (Finset.mem_Ioi.mp hi)
            exact ⟨fun j hj ↦ (Finset.sum_eq_zero_iff.mp (by omega :
              ∑ j ∈ Finset.Ioi k, A.entry k j = 0)) j (Finset.mem_Ioi.mpr hj), hc⟩
        exact ⟨fun j h ↦ (lt_or_gt_of_ne h).elim (hrl j) (hboth.1 j),
          fun i h ↦ (lt_or_gt_of_ne h).elim (hcl i) (hboth.2 i)⟩
  ext i j; simp only [bzDiagMatrix_entry]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [← A.row_sum i, Finset.sum_eq_single i]
    · exact fun k _ hki ↦ (hstep r i i.2).1 k hki
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte]; exact (hstep r i i.2).1 j (Ne.symm hij)

/-- The anti-diagonal matrix attains $\ell(w_{\mathrm{antiDiag}(\mu)}) = \dim N_\mu$. -/
@[simp] theorem bzInversionDim_bzAntiDiagMatrix {r n : ℕ} (μ : ParabolicComp r n) :
    bzInversionDim (bzAntiDiagMatrix μ) = parabolicUnipotentDim μ := by
  unfold bzInversionDim parabolicUnipotentDim
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ hi₂ ↦ ?_
  have hrev_lt : Fin.rev i₂ < Fin.rev i₁ := Fin.rev_lt_rev.mpr (Finset.mem_Ioi.mp hi₂)
  rw [Finset.sum_eq_single (Fin.rev i₁)]
  · rw [Finset.sum_eq_single (Fin.rev i₂)]
    · simp
    · exact fun _ _ hj₂ ↦ by simp [Ne.symm hj₂]
    · exact fun hnot ↦ absurd (Finset.mem_Iio.mpr hrev_lt) hnot
  · exact fun _ _ hj₁ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hj₁]
  · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot

/-- Upper bound on Bruhat inversion dimension by the left unipotent radical dimension:
$\ell(w_A) \le \dim N_\mu$. -/
theorem bzInversionDim_le_parabolicUnipotentDim_left {r s n : ℕ} {μ : ParabolicComp r n}
    {ν : ParabolicComp s n} (A : BZDoubleCosetMatrix μ ν) :
    bzInversionDim A ≤ parabolicUnipotentDim μ := by
  unfold bzInversionDim parabolicUnipotentDim
  refine Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦ ?_
  calc ∑ j₁, ∑ j₂ ∈ Finset.Iio j₁, A.entry i₁ j₁ * A.entry i₂ j₂
      ≤ ∑ j₁, ∑ j₂, A.entry i₁ j₁ * A.entry i₂ j₂ :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = (∑ j₁, A.entry i₁ j₁) * (∑ j₂, A.entry i₂ j₂) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = μ.block i₁ * μ.block i₂ := by rw [A.row_sum, A.row_sum]

/-- **$\theta$-invariance of Bruhat inversion dimension**: $\ell(w_{\theta \cdot A}) = \ell(w_A)$.
-/
@[simp] theorem bzInversionDim_bzThetaDual {r s n : ℕ} {μ : ParabolicComp r n}
    {ν : ParabolicComp s n} (A : BZDoubleCosetMatrix μ ν) :
    bzInversionDim (bzThetaDual A) = bzInversionDim A := by
  rw [bzInversionDim_eq_sum_ite, bzInversionDim_eq_sum_ite, ← Equiv.sum_comp Fin.revPerm]
  trans (∑ i₁ : Fin r, ∑ i₂ : Fin r, ∑ j₁ : Fin s, ∑ j₂ : Fin s,
      if i₂ < i₁ ∧ j₁ < j₂ then A.entry i₁ j₁ * A.entry i₂ j₂ else 0)
  · refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [bzThetaDual_entry, Fin.revPerm_apply, Fin.rev_rev, Fin.rev_lt_rev]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  by_cases h : i₁ < i₂ ∧ j₂ < j₁ <;> simp [h, mul_comm]

/-- Total real exponent on block $j$ of $M_\nu$ for the Bernstein--Zelevinsky stratum $A$. -/
def twistedJacquetBlockExp {r s n : ℕ} {μ : ParabolicComp r n} {ν : ParabolicComp s n}
    (A : BZDoubleCosetMatrix μ ν) (σ : Fin r → ℝ) (j : Fin s) : ℝ :=
  ∑ i : Fin r, (A.entry i j : ℝ) * σ i

/-- **Central-character conservation** across every Bernstein--Zelevinsky stratum. -/
theorem sum_twistedJacquetBlockExp {r s n : ℕ} {μ : ParabolicComp r n} {ν : ParabolicComp s n}
    (A : BZDoubleCosetMatrix μ ν) (σ : Fin r → ℝ) :
    ∑ j : Fin s, twistedJacquetBlockExp A σ j = ∑ i : Fin r, (μ.block i : ℝ) * σ i := by
  unfold twistedJacquetBlockExp; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, ← Nat.cast_sum, A.row_sum]

/-- On the diagonal stratum, `twistedJacquetBlockExp` recovers $\mu_j \sigma_j$. -/
@[simp] theorem twistedJacquetBlockExp_bzDiagMatrix {r n : ℕ} (μ : ParabolicComp r n)
    (σ : Fin r → ℝ) (j : Fin r) :
    twistedJacquetBlockExp (bzDiagMatrix μ) σ j = (μ.block j : ℝ) * σ j := by
  unfold twistedJacquetBlockExp; rw [Finset.sum_eq_single j]
  · simp
  · exact fun _ _ hij ↦ by simp [hij]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- **$\theta$-duality of twisted Jacquet stratum exponents**. -/
theorem twistedJacquetBlockExp_bzThetaDual {r s n : ℕ} {μ : ParabolicComp r n}
    {ν : ParabolicComp s n} (A : BZDoubleCosetMatrix μ ν) (σ : Fin r → ℝ) (j : Fin s) :
    twistedJacquetBlockExp (bzThetaDual A) (fun i ↦ -σ (Fin.rev i)) (Fin.rev j) =
      -twistedJacquetBlockExp A σ j := by
  unfold twistedJacquetBlockExp; rw [← Equiv.sum_comp Fin.revPerm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Fin.revPerm_apply, bzThetaDual_entry, Fin.rev_rev, mul_neg]

/-- Any $\theta$-self-dual double-coset stratum preserves conjugate-self-dual antisymmetry. -/
theorem twistedJacquetBlockExp_rev_of_isThetaSelfDual {r s n : ℕ} {μ : ParabolicComp r n}
    {ν : ParabolicComp s n} {A : BZDoubleCosetMatrix μ ν} (hA : A.IsThetaSelfDual)
    {σ : Fin r → ℝ} (hσ : ∀ i : Fin r, σ (Fin.rev i) = -σ i) (j : Fin s) :
    twistedJacquetBlockExp A σ (Fin.rev j) = -twistedJacquetBlockExp A σ j := by
  have hdual := twistedJacquetBlockExp_bzThetaDual A σ j
  rw [show (fun i ↦ -σ (Fin.rev i)) = σ from funext fun i ↦ by rw [hσ i, neg_neg]] at hdual
  rw [← hdual]; unfold twistedJacquetBlockExp
  exact Finset.sum_congr rfl fun i _ ↦ by rw [bzThetaDual_entry, hA i (Fin.rev j)]

private lemma sum_weighted_majorization_prefix {r : ℕ} {w c σ : Fin r → ℝ} (k : Fin r)
    (hσ : Antitone σ) (hc0 : ∀ i, 0 ≤ c i) (hcw : ∀ i, c i ≤ w i)
    (htot : ∑ i : Fin r, c i = ∑ i ∈ Finset.Iic k, w i) :
    ∑ i : Fin r, c i * σ i ≤ ∑ i ∈ Finset.Iic k, w i * σ i := by
  have hu : Finset.Iic k ∪ Finset.Ioi k = Finset.univ := by ext i; simp [le_or_gt i k]
  have hd : Disjoint (Finset.Iic k) (Finset.Ioi k) :=
    Finset.disjoint_left.mpr fun _ hi hgt ↦
      not_lt_of_ge (Finset.mem_Iic.mp hi) (Finset.mem_Ioi.mp hgt)
  rw [← hu, Finset.sum_union hd] at htot ⊢
  have h1 : ∑ i ∈ Finset.Iic k, (w i - c i) * σ k ≤ ∑ i ∈ Finset.Iic k, (w i - c i) * σ i :=
    Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hσ (Finset.mem_Iic.mp hi)) (sub_nonneg.mpr (hcw i))
  have h2 : ∑ i ∈ Finset.Ioi k, c i * σ i ≤ ∑ i ∈ Finset.Ioi k, c i * σ k :=
    Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hσ (le_of_lt (Finset.mem_Ioi.mp hi))) (hc0 i)
  have hbal : ∑ i ∈ Finset.Iic k, (w i - c i) = ∑ i ∈ Finset.Ioi k, c i := by
    rw [Finset.sum_sub_distrib]; linarith
  have h0 : ∑ i ∈ Finset.Iic k, (w i - c i) * σ k - ∑ i ∈ Finset.Ioi k, c i * σ k = 0 := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, hbal, sub_self]
  have hexp : ∑ i ∈ Finset.Iic k, (w i - c i) * σ i =
      (∑ i ∈ Finset.Iic k, w i * σ i) - ∑ i ∈ Finset.Iic k, c i * σ i := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  linarith

/-- **Bernstein--Zelevinsky--Casselman Maximal-Exponent Stratum Theorem**: for antitone $\sigma$
and $A \in P_\mu \backslash \mathrm{GL}_n / P_\mu$, every prefix sum is bounded above by the
diagonal stratum prefix sum $\sum_{i \le k} \mu_i \sigma_i$. -/
theorem sum_twistedJacquetBlockExp_le_diag {r n : ℕ} {μ : ParabolicComp r n}
    (A : BZDoubleCosetMatrix μ μ) {σ : Fin r → ℝ} (hσ : Antitone σ) (k : Fin r) :
    ∑ j ∈ Finset.Iic k, twistedJacquetBlockExp A σ j ≤
      ∑ i ∈ Finset.Iic k, (μ.block i : ℝ) * σ i := by
  let c : Fin r → ℝ := fun i ↦ ∑ j ∈ Finset.Iic k, (A.entry i j : ℝ)
  rw [show ∑ j ∈ Finset.Iic k, twistedJacquetBlockExp A σ j = ∑ i : Fin r, c i * σ i by
    unfold twistedJacquetBlockExp; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm]
  exact sum_weighted_majorization_prefix k hσ
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (fun i ↦ by
      dsimp only [c]; rw [← A.row_sum i, Nat.cast_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        Nat.cast_nonneg _)
    (by
      dsimp only [c]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Nat.cast_sum, A.col_sum])

end BZDoubleCosets

/-! ### 4. Casselman Temperedness Criterion and Conjugate-Self-Dual Langlands Quotients -/

section CasselmanAndLanglands

/-- Langlands standard-module exponent parameter on $\mu$: strictly decreasing real exponents
$\sigma_0 > \dots > \sigma_{r - 1}$ indexing $J(\mu, \sigma)$. -/
@[ext]
structure LanglandsQuotParam {r n : ℕ} (μ : ParabolicComp r n) where
  /-- Strictly decreasing real Langlands exponents $\sigma_0 > \dots > \sigma_{r - 1}$. -/
  exp : Fin r → ℝ
  /-- Strict Langlands dominance ordering $\sigma_a > \sigma_b$ for $a < b$. -/
  strictAnti_exp : StrictAnti exp

/-- Conjugate-dual exponent involution $\sigma^\vee_a = -\sigma(\mathrm{rev}(a))$. -/
def langlandsQuotDualExp {r : ℕ} (σ : Fin r → ℝ) : Fin r → ℝ := fun a ↦ -σ (Fin.rev a)

/-- Conjugate-dual reversal-negation on real exponent tuples is an involution. -/
@[simp] theorem langlandsQuotDualExp_involutive {r : ℕ} (σ : Fin r → ℝ) :
    langlandsQuotDualExp (langlandsQuotDualExp σ) = σ :=
  funext fun a ↦ by simp [langlandsQuotDualExp]

/-- Conjugate-dual reversal-negation preserves strict Langlands ordering `StrictAnti σ`. -/
theorem strictAnti_langlandsQuotDualExp {r : ℕ} {σ : Fin r → ℝ} (hσ : StrictAnti σ) :
    StrictAnti (langlandsQuotDualExp σ) := fun _ _ hab ↦ neg_lt_neg (hσ (Fin.rev_lt_rev.mpr hab))

/-- Conjugate-dual Langlands parameter on $\mu^{\mathrm{rev}}$ attached to $L$ on $\mu$. -/
def langlandsQuotDual {r n : ℕ} {μ : ParabolicComp r n} (L : LanglandsQuotParam μ) :
    LanglandsQuotParam μ.rev where
  exp := langlandsQuotDualExp L.exp
  strictAnti_exp := strictAnti_langlandsQuotDualExp L.strictAnti_exp

/-- Exponent evaluation of `langlandsQuotDual L`. -/
@[simp] theorem langlandsQuotDual_exp {r n : ℕ} {μ : ParabolicComp r n} (L : LanglandsQuotParam μ) :
    (langlandsQuotDual L).exp = langlandsQuotDualExp L.exp := by rfl

/-- Conjugate-self-dual predicate for a standard Langlands parameter $L$ on $\mu$. -/
def IsConjSelfDualLanglands {r n : ℕ} {μ : ParabolicComp r n} (L : LanglandsQuotParam μ) : Prop :=
  μ.IsThetaStable ∧ ∀ a : Fin r, L.exp (Fin.rev a) = -L.exp a

private lemma langlands_exp_eq_of_sigma_eq {r n : ℕ} {μ ν : ParabolicComp r n}
    {L₁ : LanglandsQuotParam μ} {L₂ : LanglandsQuotParam ν}
    (h : (⟨μ, L₁⟩ : Σ τ : ParabolicComp r n, LanglandsQuotParam τ) = ⟨ν, L₂⟩) :
    L₁.exp = L₂.exp := by cases h; rfl

private lemma langlands_sigma_eq_of_eq {r n : ℕ} {μ ν : ParabolicComp r n}
    {L₁ : LanglandsQuotParam μ} {L₂ : LanglandsQuotParam ν}
    (hμν : μ = ν) (he : L₁.exp = L₂.exp) :
    (⟨μ, L₁⟩ : Σ τ : ParabolicComp r n, LanglandsQuotParam τ) = ⟨ν, L₂⟩ := by
  subst hμν; congr 1; exact LanglandsQuotParam.ext he

/-- **Conjugate-Self-Dual Langlands Symmetry**: $(\mu, L) = (\mu^{\mathrm{rev}}, L^\vee)$ iff
$\mu$ is $\theta$-stable and $\sigma(\mathrm{rev}(a)) = -\sigma(a)$ for every $a$. -/
theorem sigma_eq_langlandsQuotDual_iff {r n : ℕ} {μ : ParabolicComp r n}
    (L : LanglandsQuotParam μ) :
    ((⟨μ, L⟩ : Σ τ : ParabolicComp r n, LanglandsQuotParam τ) = ⟨μ.rev, langlandsQuotDual L⟩) ↔
      IsConjSelfDualLanglands L := by
  constructor
  · intro h; refine ⟨(congrArg Sigma.fst h).symm, fun a ↦ ?_⟩
    have hexp := congrFun (langlands_exp_eq_of_sigma_eq h) a
    simp only [langlandsQuotDual_exp, langlandsQuotDualExp] at hexp; linarith
  · rintro ⟨hμ, hexp⟩
    exact langlands_sigma_eq_of_eq hμ.symm
      (funext fun a ↦ by simp only [langlandsQuotDual_exp, langlandsQuotDualExp, hexp a, neg_neg])

/-- Unitary central character: $\sum_a \mu_a \sigma_a = 0$ for every conjugate-self-dual $L$. -/
theorem sum_block_mul_exp_eq_zero_of_isConjSelfDual {r n : ℕ} {μ : ParabolicComp r n}
    {L : LanglandsQuotParam μ} (hL : IsConjSelfDualLanglands L) :
    ∑ a : Fin r, (μ.block a : ℝ) * L.exp a = 0 := by
  have hneg : ∑ a : Fin r, (μ.block a : ℝ) * L.exp a =
      -(∑ a : Fin r, (μ.block a : ℝ) * L.exp a) := by
    conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp only [Fin.revPerm_apply, (ParabolicComp.isThetaStable_iff μ).mp hL.1 a, hL.2 a, mul_neg]
  linarith

/-- **Middle-block temperedness for odd $r$**: if $r = 2m + 1$ and $(\mu, L)$ is
conjugate-self-dual, then $\sigma(m) = 0$. -/
theorem middle_exp_eq_zero_of_isConjSelfDual_odd {r n : ℕ} {μ : ParabolicComp r n}
    {L : LanglandsQuotParam μ} (hL : IsConjSelfDualLanglands L) (hodd : Odd r) :
    L.exp ⟨r / 2, by obtain ⟨m, hm⟩ := hodd; omega⟩ = 0 := by
  obtain ⟨m, hm⟩ := hodd
  let a₀ : Fin r := ⟨r / 2, by omega⟩
  have hrev : Fin.rev a₀ = a₀ := by ext; simp only [Fin.val_rev, a₀]; omega
  have h := hL.2 a₀; rw [hrev] at h; linarith

/-- Canonical half-modulus Langlands parameter $\rho_{P_\mu} / 2$ on $\mu$. -/
def parabolicHalfModLanglandsParam {r n : ℕ} (μ : ParabolicComp r n) : LanglandsQuotParam μ where
  exp a := (parabolicModExp μ a : ℝ) / 2
  strictAnti_exp _ _ hab := by
    have : (parabolicModExp μ _ : ℝ) < (parabolicModExp μ _ : ℝ) :=
      Int.cast_lt.mpr (strictAnti_parabolicModExp μ hab)
    linarith

/-- `parabolicHalfModLanglandsParam μ` is conjugate-self-dual iff $\mu$ is $\theta$-stable. -/
theorem isConjSelfDual_parabolicHalfModLanglandsParam_iff {r n : ℕ} (μ : ParabolicComp r n) :
    IsConjSelfDualLanglands (parabolicHalfModLanglandsParam μ) ↔ μ.IsThetaStable := by
  refine ⟨fun h ↦ h.1, fun hμ ↦ ⟨hμ, fun a ↦ ?_⟩⟩
  change (parabolicModExp μ (Fin.rev a) : ℝ) / 2 = -((parabolicModExp μ a : ℝ) / 2)
  rw [parabolicModExp_rev_of_isThetaStable hμ a, Int.cast_neg, neg_div]

/-- Casselman prefix sum $\sum_{a \le k} \mu_a \sigma_a$ at block index $k \in \mathrm{Fin}\,r$. -/
def casselmanPrefixSum {r n : ℕ} (μ : ParabolicComp r n) (σ : Fin r → ℝ) (k : Fin r) : ℝ :=
  ∑ a ∈ Finset.Iic k, (μ.block a : ℝ) * σ a

/-- Casselman positive-chamber coweight pairing $\sum_a \mu_a \sigma_a c_a$. -/
def casselmanPairing {r n : ℕ} (μ : ParabolicComp r n) (σ c : Fin r → ℝ) : ℝ :=
  ∑ a : Fin r, (μ.block a : ℝ) * σ a * c a

/-- **Casselman's Temperedness Condition**: $\sum_a \mu_a \sigma_a = 0$ and
$\sum_{a \le k} \mu_a \sigma_a \le 0$ for every $k$. -/
def IsCasselmanTempered {r n : ℕ} (μ : ParabolicComp r n) (σ : Fin r → ℝ) : Prop :=
  (∑ a : Fin r, (μ.block a : ℝ) * σ a = 0) ∧ ∀ k : Fin r, casselmanPrefixSum μ σ k ≤ 0

private lemma abel_summation_fin : ∀ (m : ℕ) (w c : Fin (m + 1) → ℝ),
    ∑ a : Fin (m + 1), w a * c a =
      (∑ a : Fin (m + 1), w a) * c (Fin.last m) +
        ∑ k : Fin m, (∑ a ∈ Finset.Iic k.castSucc, w a) * (c k.castSucc - c k.succ)
  | 0, _, _ => by simp
  | m + 1, w, c => by
    rw [Fin.sum_univ_castSucc, abel_summation_fin m (fun a ↦ w a.castSucc) (fun a ↦ c a.castSucc)]
    have hpref : ∀ k : Fin m,
        ∑ a ∈ Finset.Iic k.castSucc, w a.castSucc =
          ∑ a ∈ Finset.Iic k.castSucc.castSucc, w a := fun k ↦
      Finset.sum_bij (fun a _ ↦ a.castSucc)
        (fun a ha ↦ Finset.mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Iic.mp ha)))
        (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
        (fun b hb ↦ by
          have h1 : b.1 ≤ k.1 := Fin.le_def.mp (Finset.mem_Iic.mp hb)
          exact ⟨⟨b.1, by omega⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr h1), Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hlast : ∑ a : Fin (m + 1), w a.castSucc =
        ∑ a ∈ Finset.Iic (Fin.last m).castSucc, w a :=
      Finset.sum_bij (fun a _ ↦ a.castSucc)
        (fun a _ ↦ Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.le_of_lt_succ a.2)))
        (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
        (fun b hb ↦ ⟨⟨b.1, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hb))⟩,
          Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
    rw [Fin.sum_univ_castSucc (f := fun a : Fin (m + 2) ↦ w a),
      Fin.sum_univ_castSucc (f := fun k : Fin (m + 1) ↦
        (∑ a ∈ Finset.Iic k.castSucc, w a) * (c k.castSucc - c k.succ))]
    simp_rw [hpref, Fin.castSucc_succ]; rw [← hlast]
    have hsucc : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    rw [hsucc]; ring

private lemma antitone_indicator_Iic {r : ℕ} (k : Fin r) :
    Antitone (fun a : Fin r ↦ if a ≤ k then (1 : ℝ) else 0) := fun a b hab ↦ by
  by_cases hb : b ≤ k
  · simp [hb, le_trans hab hb]
  · by_cases ha : a ≤ k <;> simp [ha, hb]

private lemma sum_mul_indicator_Iic {r : ℕ} (f : Fin r → ℝ) (k : Fin r) :
    ∑ a : Fin r, f a * (if a ≤ k then (1 : ℝ) else 0) = ∑ a ∈ Finset.Iic k, f a := by
  have h : ∀ a : Fin r, f a * (if a ≤ k then (1 : ℝ) else 0) = if a ≤ k then f a else 0 :=
    fun _ ↦ by split_ifs <;> ring
  simp_rw [h, ← Finset.sum_filter]; exact Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl

/-- **Abel-Summation Equivalence for Casselman's Criterion**: `IsCasselmanTempered μ σ` iff
`casselmanPairing μ σ c ≤ 0` for every dominant (antitone) coweight $c$ (equivalently, when
$\sum_a \mu_a \sigma_a = 0$, every traceless dominant coweight with $\sum_a \mu_a c_a = 0$). -/
theorem isCasselmanTempered_iff_forall_antitone_pairing {r n : ℕ} (μ : ParabolicComp r n)
    (σ : Fin r → ℝ) :
    IsCasselmanTempered μ σ ↔ ∀ c : Fin r → ℝ, Antitone c → casselmanPairing μ σ c ≤ 0 := by
  constructor
  · rintro ⟨hsum, hpref⟩ c hc; cases r with
    | zero => simp [casselmanPairing]
    | succ m =>
      unfold casselmanPairing
      rw [abel_summation_fin m (fun a ↦ (μ.block a : ℝ) * σ a) c, hsum, zero_mul, zero_add]
      exact Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg (hpref k.castSucc)
        (sub_nonneg.mpr (hc (Fin.castSucc_le_succ k)))
  · intro hall
    have h1 : ∑ a : Fin r, (μ.block a : ℝ) * σ a ≤ 0 := by
      simpa [casselmanPairing] using hall (fun _ ↦ 1) (fun _ _ _ ↦ le_rfl)
    have h2 : -(∑ a : Fin r, (μ.block a : ℝ) * σ a) ≤ 0 := by
      simpa [casselmanPairing, Finset.sum_neg_distrib] using hall (fun _ ↦ -1) (fun _ _ _ ↦ le_rfl)
    refine ⟨by linarith, fun k ↦ ?_⟩
    rw [show casselmanPrefixSum μ σ k =
        casselmanPairing μ σ (fun a ↦ if a ≤ k then 1 else 0) from
      (sum_mul_indicator_Iic (fun a ↦ (μ.block a : ℝ) * σ a) k).symm]
    exact hall _ (antitone_indicator_Iic k)

/-- **Traceless Dominant-Coweight Equivalence** for Casselman's criterion on $\mathfrak{a}_M^+ \cap
\mathfrak{a}_G^0$ ($\sum_a \mu_a \sigma_a = 0$). -/
theorem isCasselmanTempered_iff_forall_antitone_zeroSum_pairing {r n : ℕ} (μ : ParabolicComp r n)
    {σ : Fin r → ℝ} (hsum : ∑ a : Fin r, (μ.block a : ℝ) * σ a = 0) :
    IsCasselmanTempered μ σ ↔
      ∀ c : Fin r → ℝ, Antitone c → (∑ a : Fin r, (μ.block a : ℝ) * c a = 0) →
        casselmanPairing μ σ c ≤ 0 := by
  refine ⟨fun hT c hc _ ↦ (isCasselmanTempered_iff_forall_antitone_pairing μ σ).mp hT c hc,
    fun hall ↦ ⟨hsum, fun k ↦ ?_⟩⟩
  have hn : 0 < n := by
    rw [← μ.sum_block]
    exact lt_of_lt_of_le (μ.block_pos k)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let avg : ℝ := (∑ b ∈ Finset.Iic k, (μ.block b : ℝ)) / (n : ℝ)
  let c : Fin r → ℝ := fun a ↦ (if a ≤ k then (1 : ℝ) else 0) - avg
  have hc_sum : ∑ a : Fin r, (μ.block a : ℝ) * c a = 0 := by
    dsimp only [c]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [sum_mul_indicator_Iic (fun a ↦ (μ.block a : ℝ)) k,
      show ∑ a : Fin r, (μ.block a : ℝ) = (n : ℝ) by exact_mod_cast μ.sum_block]
    dsimp only [avg]; field_simp [hnR.ne']; ring
  have hpair : casselmanPairing μ σ c = casselmanPrefixSum μ σ k := by
    unfold casselmanPairing casselmanPrefixSum; dsimp only [c]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero]
    exact sum_mul_indicator_Iic (fun a ↦ (μ.block a : ℝ) * σ a) k
  rw [← hpair]; exact hall c (fun _ _ hab ↦ sub_le_sub_right (antitone_indicator_Iic k hab) avg)
    hc_sum

/-- **Casselman's Temperedness Criterion for Antitone Parameters**: for any antitone $\sigma$,
`IsCasselmanTempered μ σ` iff $\sigma = 0$ identically. -/
theorem isCasselmanTempered_iff_eq_zero_of_antitone {r n : ℕ} (μ : ParabolicComp r n)
    {σ : Fin r → ℝ} (hσ : Antitone σ) :
    IsCasselmanTempered μ σ ↔ ∀ a : Fin r, σ a = 0 := by
  refine ⟨fun ⟨hsum, hpref⟩ a ↦ ?_,
    fun h0 ↦ ⟨by simp [h0], fun _ ↦ by simp [casselmanPrefixSum, h0]⟩⟩
  let a₀ : Fin r := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) a.2⟩
  have h0_np : σ a₀ ≤ 0 := by
    have hk := hpref a₀; unfold casselmanPrefixSum at hk
    rw [show Finset.Iic a₀ = {a₀} by ext b; simp [Fin.ext_iff, Fin.le_def, a₀],
      Finset.sum_singleton] at hk
    have : (0 : ℝ) < μ.block a₀ := Nat.cast_pos.mpr (μ.block_pos a₀); nlinarith
  have hnonpos : ∀ b : Fin r, (μ.block b : ℝ) * σ b ≤ 0 := fun b ↦
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_trans (hσ (Nat.zero_le b.1)) h0_np)
  have hneg_eq := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ neg_nonneg.mpr (hnonpos b)).mp
    (by rw [Finset.sum_neg_distrib, hsum, neg_zero]) a (Finset.mem_univ a)
  exact (mul_eq_zero.mp (by linarith)).resolve_left (Nat.cast_pos.mpr (μ.block_pos a)).ne'

/-- A conjugate-self-dual Langlands parameter $L$ on $\mu$ is Casselman-tempered iff $r \le 1$. -/
theorem isCasselmanTempered_langlandsQuotParam_iff_le_one {r n : ℕ} {μ : ParabolicComp r n}
    {L : LanglandsQuotParam μ} (hL : IsConjSelfDualLanglands L) :
    IsCasselmanTempered μ L.exp ↔ r ≤ 1 := by
  rw [isCasselmanTempered_iff_eq_zero_of_antitone μ L.strictAnti_exp.antitone]
  refine ⟨fun h0 ↦ ?_, fun hle a ↦ ?_⟩
  · by_contra hgt; have hr : 1 < r := Nat.lt_of_not_ge hgt
    have hlt : L.exp ⟨1, hr⟩ < L.exp ⟨0, Nat.lt_trans Nat.zero_lt_one hr⟩ :=
      L.strictAnti_exp (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    rw [h0 ⟨1, hr⟩, h0 ⟨0, Nat.lt_trans Nat.zero_lt_one hr⟩] at hlt; exact lt_irrefl _ hlt
  · have hrev : Fin.rev a = a := by ext; simp only [Fin.val_rev]; omega
    have h := hL.2 a; rw [hrev] at h; linarith

/-- **Temperedness of $r = 1$ cuspidal conjugate-self-dual parameters**: $\sigma_0 = 0$ and
`IsCasselmanTempered μ L.exp`. -/
theorem isCasselmanTempered_of_length_one {n : ℕ} {μ : ParabolicComp 1 n}
    {L : LanglandsQuotParam μ} (hL : IsConjSelfDualLanglands L) :
    (∀ a : Fin 1, L.exp a = 0) ∧ IsCasselmanTempered μ L.exp := by
  have hT := (isCasselmanTempered_langlandsQuotParam_iff_le_one hL).mpr le_rfl
  exact ⟨(isCasselmanTempered_iff_eq_zero_of_antitone μ L.strictAnti_exp.antitone).mp hT, hT⟩

/-- **Two-Sided Bernstein--Zelevinsky Dominance Sandwich**: for $\theta$-stable $\mu$, antitone
$\sigma$ with $\sigma(\mathrm{rev}(a)) = -\sigma(a)$, and any double-coset stratum
$A \in \mathcal{M}(\mu, \mu)$, every prefix sum lies in
$[-S_{\mu, \sigma}(k), S_{\mu, \sigma}(k)]$. -/
theorem sum_twistedJacquetBlockExp_bounds_of_isThetaStable {r n : ℕ} {μ : ParabolicComp r n}
    (hμ : μ.IsThetaStable) (A : BZDoubleCosetMatrix μ μ) {σ : Fin r → ℝ} (hσ : Antitone σ)
    (hcsd : ∀ a : Fin r, σ (Fin.rev a) = -σ a) (k : Fin r) :
    -casselmanPrefixSum μ σ k ≤ ∑ j ∈ Finset.Iic k, twistedJacquetBlockExp A σ j ∧
      ∑ j ∈ Finset.Iic k, twistedJacquetBlockExp A σ j ≤ casselmanPrefixSum μ σ k := by
  refine ⟨?_, sum_twistedJacquetBlockExp_le_diag A hσ k⟩
  let c : Fin r → ℝ := fun i ↦ ∑ j ∈ Finset.Iic k, (A.entry (Fin.rev i) j : ℝ)
  have hneg : -(∑ j ∈ Finset.Iic k, twistedJacquetBlockExp A σ j) = ∑ i : Fin r, c i * σ i := by
    rw [show ∑ j ∈ Finset.Iic k, twistedJacquetBlockExp A σ j =
        ∑ i : Fin r, (∑ j ∈ Finset.Iic k, (A.entry i j : ℝ)) * σ i by
      unfold twistedJacquetBlockExp; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm,
      ← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.revPerm_apply, hcsd i, c]; ring
  have hle : ∑ i : Fin r, c i * σ i ≤ casselmanPrefixSum μ σ k :=
    sum_weighted_majorization_prefix k hσ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (fun i ↦ by
        dsimp only [c]
        rw [← (ParabolicComp.isThetaStable_iff μ).mp hμ i, ← A.row_sum (Fin.rev i), Nat.cast_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
          Nat.cast_nonneg _)
      (by
        dsimp only [c]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by
          change ∑ i : Fin r, (A.entry (Fin.revPerm i) j : ℝ) = (μ.block j : ℝ)
          rw [Equiv.sum_comp Fin.revPerm (fun i ↦ (A.entry i j : ℝ)), ← Nat.cast_sum, A.col_sum])
  linarith

/-- **Anti-Diagonal Stratum Temperedness**: for $\theta$-stable $\mu$ and antitone
conjugate-self-dual $\sigma$, the negated anti-diagonal stratum tuple $-\sigma$ is
Casselman-tempered (`IsCasselmanTempered μ (fun a ↦ -σ a)`). -/
theorem isCasselmanTempered_neg_of_antitone_conjSelfDual {r n : ℕ} {μ : ParabolicComp r n}
    (hμ : μ.IsThetaStable) {σ : Fin r → ℝ} (hσ : Antitone σ)
    (hcsd : ∀ a : Fin r, σ (Fin.rev a) = -σ a) :
    IsCasselmanTempered μ (fun a ↦ -σ a) := by
  have hsum : ∑ a : Fin r, (μ.block a : ℝ) * σ a = 0 := by
    have hneg : ∑ a : Fin r, (μ.block a : ℝ) * σ a = -(∑ a : Fin r, (μ.block a : ℝ) * σ a) := by
      conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [Fin.revPerm_apply, (ParabolicComp.isThetaStable_iff μ).mp hμ a, hcsd a, mul_neg]
    linarith
  refine ⟨by simp_rw [mul_neg, Finset.sum_neg_distrib, hsum, neg_zero], fun k ↦ ?_⟩
  have hlo := (sum_twistedJacquetBlockExp_bounds_of_isThetaStable hμ (bzDiagMatrix μ) hσ hcsd k).1
  rw [Finset.sum_congr rfl fun j _ ↦ twistedJacquetBlockExp_bzDiagMatrix μ σ j] at hlo
  have hneg_pref : casselmanPrefixSum μ (fun a ↦ -σ a) k = -casselmanPrefixSum μ σ k := by
    unfold casselmanPrefixSum; simp_rw [mul_neg, Finset.sum_neg_distrib]
  change -casselmanPrefixSum μ σ k ≤ casselmanPrefixSum μ σ k at hlo; linarith

end CasselmanAndLanglands

/-! ### 5. Concrete Low-Rank Realizations ($n = 1, 2, 3, 4$) and Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness

/-- Low-rank Borel modulus exponent vectors for $n = 1, 2, 3, 4$: `![0]`, `![1, -1]`,
`![2, 0, -2]`, and `![3, 1, -1, -3]`. -/
theorem parabolicModExp_borelComp_low_ranks :
    parabolicModExp (borelComp 1) = ![0] ∧ parabolicModExp (borelComp 2) = ![1, -1] ∧
      parabolicModExp (borelComp 3) = ![2, 0, -2] ∧
      parabolicModExp (borelComp 4) = ![3, 1, -1, -3] :=
  ⟨by ext k; fin_cases k; simp, by ext k; fin_cases k <;> simp,
   by ext k; fin_cases k <;> simp, by ext k; fin_cases k <;> simp⟩

/-- The $\theta$-stable parabolic composition $(1, 2, 1)$ of rank $4$. -/
def comp121 : ParabolicComp 3 4 := threeBlockComp 1 2 1 (by norm_num) (by norm_num) (by norm_num)

/-- The non-$\theta$-stable maximal parabolic composition $(2, 1)$ of rank $3$. -/
def comp21 : ParabolicComp 2 3 := twoBlockComp 2 1 (by norm_num) (by norm_num)

/-- The opposite maximal parabolic composition $(1, 2) = (2, 1)^{\mathrm{rev}}$ of rank $3$. -/
def comp12 : ParabolicComp 2 3 := twoBlockComp 1 2 (by norm_num) (by norm_num)

/-- `comp121` is $\theta$-stable with modulus exponents `![3, 0, -3]` and unipotent dimension $5$.
-/
theorem comp121_properties :
    comp121.IsThetaStable ∧ parabolicModExp comp121 = ![3, 0, -3] ∧
      parabolicUnipotentDim comp121 = 5 := by
  refine ⟨(threeBlockComp_isThetaStable_iff 1 2 1 _ _ _).mpr rfl, ?_, ?_⟩
  · ext a; fin_cases a <;> simp [parabolicModExp_eq_rank_sub, comp121,
      show (Finset.Iio (0 : Fin 3)) = ∅ by ext x; fin_cases x <;> simp,
      show (Finset.Iio (1 : Fin 3)) = {0} by ext x; fin_cases x <;> simp,
      show (Finset.Iio (2 : Fin 3)) = {0, 1} by ext x; fin_cases x <;> simp]
  · have h := two_mul_parabolicUnipotentDim_add_sum_sq comp121
    have hsq : ∑ a : Fin 3, comp121.block a ^ 2 = 6 := by simp [Fin.sum_univ_three, comp121]
    rw [hsq] at h; omega

/-- Sharpness for $\theta$-stability and weighted unimodularity: `comp21` is NOT $\theta$-stable,
has modulus exponents `![1, -2]`, and has unweighted sum $-1 \neq 0$. -/
theorem comp21_sharpness_properties :
    ¬comp21.IsThetaStable ∧ parabolicModExp comp21 = ![1, -2] ∧
      ∑ a : Fin 2, parabolicModExp comp21 a = -1 := by
  have hmod : parabolicModExp comp21 = ![1, -2] := by
    ext a; fin_cases a <;> simp [parabolicModExp_eq_rank_sub, comp21,
      show (Finset.Iio (0 : Fin 2)) = ∅ by ext x; fin_cases x <;> simp,
      show (Finset.Iio (1 : Fin 2)) = {0} by ext x; fin_cases x <;> simp]
  refine ⟨by rw [comp21, twoBlockComp_isThetaStable_iff]; norm_num, hmod, ?_⟩
  rw [hmod, Fin.sum_univ_two]; norm_num

/-- Closed (length-$0$, non-diagonal) double-coset matrix $\begin{pmatrix} 1 & 1 \\ 0 & 1
\end{pmatrix} \in P_{(2, 1)} \backslash \mathrm{GL}_3 / P_{(1, 2)}$. -/
def bzMatrixTwoOneClosed : BZDoubleCosetMatrix comp21 comp12 where
  entry := !![1, 1; 0, 1]
  row_sum i := by fin_cases i <;> simp [Fin.sum_univ_two, comp21]
  col_sum j := by fin_cases j <;> simp [Fin.sum_univ_two, comp12]

/-- Open (length-$2$) double-coset matrix $\begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix} \in
P_{(2, 1)} \backslash \mathrm{GL}_3 / P_{(1, 2)}$. -/
def bzMatrixTwoOneOpen : BZDoubleCosetMatrix comp21 comp12 where
  entry := !![0, 2; 1, 0]
  row_sum i := by fin_cases i <;> simp [Fin.sum_univ_two, comp21]
  col_sum j := by fin_cases j <;> simp [Fin.sum_univ_two, comp12]

/-- Exact Bruhat dimensions and complete classification of
$P_{(2, 1)} \backslash \mathrm{GL}_3 / P_{(1, 2)}$: inversion dimensions $0$ and $2$, exhausting
all double-coset matrices. -/
theorem bzDoubleCosetMatrix_comp21_comp12_dichotomy (A : BZDoubleCosetMatrix comp21 comp12) :
    bzInversionDim bzMatrixTwoOneClosed = 0 ∧ bzInversionDim bzMatrixTwoOneOpen = 2 ∧
      (A = bzMatrixTwoOneClosed ∨ A = bzMatrixTwoOneOpen) := by
  have hdim : ∀ (B : BZDoubleCosetMatrix comp21 comp12),
      bzInversionDim B = B.entry 0 1 * B.entry 1 0 := fun B ↦ by
    unfold bzInversionDim; simp [Fin.sum_univ_two,
      show (Finset.Ioi (0 : Fin 2)) = {1} by ext x; fin_cases x <;> simp,
      show (Finset.Ioi (1 : Fin 2)) = ∅ by ext x; fin_cases x <;> simp,
      show (Finset.Iio (0 : Fin 2)) = ∅ by ext x; fin_cases x <;> simp,
      show (Finset.Iio (1 : Fin 2)) = {0} by ext x; fin_cases x <;> simp]
  refine ⟨by rw [hdim]; simp [bzMatrixTwoOneClosed], by rw [hdim]; simp [bzMatrixTwoOneOpen], ?_⟩
  have hr0 := A.row_sum 0; have hr1 := A.row_sum 1; have hc0 := A.col_sum 0
  simp only [Fin.sum_univ_two, comp21, comp12, twoBlockComp_block, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hr0 hr1 hc0
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : A.entry 0 0 ≤ 1) with h00 | h00
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [bzMatrixTwoOneOpen] <;> omega
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [bzMatrixTwoOneClosed] <;> omega

/-- Intermediate $\theta$-self-dual double-coset matrix on $(1, 2, 1)$:
$\begin{pmatrix} 0 & 1 & 0 \\ 1 & 0 & 1 \\ 0 & 1 & 0 \end{pmatrix}$. -/
def bzMatrixOneTwoOneMid : BZDoubleCosetMatrix comp121 comp121 where
  entry := !![0, 1, 0; 1, 0, 1; 0, 1, 0]
  row_sum i := by fin_cases i <;> simp [Fin.sum_univ_three, comp121]
  col_sum j := by fin_cases j <;> simp [Fin.sum_univ_three, comp121]

/-- `bzMatrixOneTwoOneMid` is $\theta$-self-dual with strictly intermediate Bruhat dimension
$2 \in (0, 5)$, sends $\sigma = (1, 0, -1)$ to $(0, 0, 0)$ strictly inside the two-sided dominance
sandwich $[-1, 1]$ at $k = 0$, and witnesses `IsCasselmanTempered comp121 (-σ)`. -/
theorem bzMatrixOneTwoOneMid_properties :
    bzMatrixOneTwoOneMid.IsThetaSelfDual ∧ bzInversionDim bzMatrixOneTwoOneMid = 2 ∧
      twistedJacquetBlockExp bzMatrixOneTwoOneMid ![(1 : ℝ), 0, -1] = ![0, 0, 0] ∧
      (∀ k : Fin 3,
        -casselmanPrefixSum comp121 ![(1 : ℝ), 0, -1] k ≤
          ∑ j ∈ Finset.Iic k, twistedJacquetBlockExp bzMatrixOneTwoOneMid ![(1 : ℝ), 0, -1] j ∧
        ∑ j ∈ Finset.Iic k, twistedJacquetBlockExp bzMatrixOneTwoOneMid ![(1 : ℝ), 0, -1] j ≤
          casselmanPrefixSum comp121 ![(1 : ℝ), 0, -1] k) ∧
      (-casselmanPrefixSum comp121 ![(1 : ℝ), 0, -1] 0 <
        ∑ j ∈ Finset.Iic (0 : Fin 3),
          twistedJacquetBlockExp bzMatrixOneTwoOneMid ![(1 : ℝ), 0, -1] j ∧
        ∑ j ∈ Finset.Iic (0 : Fin 3),
          twistedJacquetBlockExp bzMatrixOneTwoOneMid ![(1 : ℝ), 0, -1] j <
          casselmanPrefixSum comp121 ![(1 : ℝ), 0, -1] 0) ∧
      IsCasselmanTempered comp121 (fun a ↦ -![(1 : ℝ), 0, -1] a) := by
  have hanti : Antitone ![(1 : ℝ), 0, -1] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hcsd : ∀ a : Fin 3, (![(1 : ℝ), 0, -1] : Fin 3 → ℝ) (Fin.rev a) = -![(1 : ℝ), 0, -1] a :=
    fun a ↦ by fin_cases a <;> simp
  have hzero : twistedJacquetBlockExp bzMatrixOneTwoOneMid ![(1 : ℝ), 0, -1] = ![0, 0, 0] := by
    ext j; fin_cases j <;> simp [twistedJacquetBlockExp, Fin.sum_univ_three, bzMatrixOneTwoOneMid]
  have hIic0 : (Finset.Iic (0 : Fin 3)) = {0} := by ext x; fin_cases x <;> simp
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl, ?_, hzero,
    fun k ↦ sum_twistedJacquetBlockExp_bounds_of_isThetaStable comp121_properties.1
      bzMatrixOneTwoOneMid hanti hcsd k,
    by rw [hzero, casselmanPrefixSum, hIic0]; simp [comp121],
    isCasselmanTempered_neg_of_antitone_conjSelfDual comp121_properties.1 hanti hcsd⟩
  unfold bzInversionDim
  have ho0 : (Finset.Ioi (0 : Fin 3)) = {1, 2} := by ext x; fin_cases x <;> simp
  have ho1 : (Finset.Ioi (1 : Fin 3)) = {2} := by ext x; fin_cases x <;> simp
  have ho2 : (Finset.Ioi (2 : Fin 3)) = ∅ := by ext x; fin_cases x <;> simp
  have hi0 : (Finset.Iio (0 : Fin 3)) = ∅ := by ext x; fin_cases x <;> simp
  have hi1 : (Finset.Iio (1 : Fin 3)) = {0} := by ext x; fin_cases x <;> simp
  have hi2 : (Finset.Iio (2 : Fin 3)) = {0, 1} := by ext x; fin_cases x <;> simp
  simp [Fin.sum_univ_three, ho0, ho1, ho2, hi0, hi1, hi2, bzMatrixOneTwoOneMid]

/-- Concrete conjugate-self-dual Langlands parameter on $(1, 2, 1)$ with $\sigma = (1, 0, -1)$. -/
def langlandsParam121 : LanglandsQuotParam comp121 where
  exp := ![(1 : ℝ), 0, -1]
  strictAnti_exp a b hab := by fin_cases a <;> fin_cases b <;> simp at hab ⊢

/-- `langlandsParam121` is conjugate-self-dual with middle exponent $0$, yet violates Casselman's
criterion at $k = 0$ ($\mathrm{casselmanPrefixSum} = 1 > 0$) and is non-tempered. -/
theorem not_isCasselmanTempered_langlandsParam121 :
    IsConjSelfDualLanglands langlandsParam121 ∧ langlandsParam121.exp 1 = 0 ∧
      casselmanPrefixSum comp121 langlandsParam121.exp 0 = 1 ∧
      ¬IsCasselmanTempered comp121 langlandsParam121.exp := by
  have hpref0 : casselmanPrefixSum comp121 langlandsParam121.exp 0 = 1 := by
    unfold casselmanPrefixSum
    rw [show (Finset.Iic (0 : Fin 3)) = {0} by ext x; fin_cases x <;> simp]
    simp [comp121, langlandsParam121]
  exact ⟨⟨comp121_properties.1, fun a ↦ by fin_cases a <;> simp [langlandsParam121]⟩, rfl, hpref0,
    fun hT ↦ by linarith [hT.2 0]⟩

/-- **Non-degenerate sharpness of `Antitone` in Casselman's criterion**: on $\theta$-stable
$(1, 2, 1)$, $\sigma = (-1, 0, 1)$ is conjugate-self-dual and satisfies `IsCasselmanTempered`
despite $\sigma_0 = -1 \neq 0$. -/
theorem isCasselmanTempered_nonAntitone_counterexample :
    (∀ a : Fin 3, (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) (Fin.rev a) = -![(-1 : ℝ), 0, 1] a) ∧
      IsCasselmanTempered comp121 ![(-1 : ℝ), 0, 1] ∧ (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) 0 ≠ 0 := by
  have heq : (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) = fun a ↦ -![(1 : ℝ), 0, -1] a := by
    ext a; fin_cases a <;> simp
  exact ⟨fun a ↦ by fin_cases a <;> simp, heq ▸ bzMatrixOneTwoOneMid_properties.2.2.2.2.2,
    by norm_num⟩

/-- **Sharpness of conjugate-self-duality vs. unitary central character**: on $\theta$-stable
$(1, 2, 1)$, there exists a strictly decreasing parameter (e.g., $\sigma = (2, -1/2, -1)$) with
$\sum_a \mu_a \sigma_a = 0$ that is NOT conjugate-self-dual. -/
theorem not_isConjSelfDual_zeroSum_counterexample :
    ∃ L : LanglandsQuotParam comp121,
      (∑ a : Fin 3, (comp121.block a : ℝ) * L.exp a = 0) ∧ ¬IsConjSelfDualLanglands L := by
  refine ⟨⟨![(2 : ℝ), -(1 / 2), -1], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num⟩, ?_, ?_⟩
  · simp [Fin.sum_univ_three, comp121]; norm_num
  · intro hcsd; have h0 := hcsd.2 0; simp at h0

/-- The trivial representation $\mathbf{1}_{\mathrm{GL}_n}$ realized via the Borel half-modulus
parameter is Casselman-tempered for $n = 1$ and strictly non-tempered for every $n \ge 2$. -/
theorem not_isCasselmanTempered_borelHalfMod_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    IsCasselmanTempered (borelComp 1) (parabolicHalfModLanglandsParam (borelComp 1)).exp ∧
      ¬IsCasselmanTempered (borelComp n) (parabolicHalfModLanglandsParam (borelComp n)).exp := by
  have h1 := (isConjSelfDual_parabolicHalfModLanglandsParam_iff _).mpr (isThetaStable_borelComp 1)
  have hn' := (isConjSelfDual_parabolicHalfModLanglandsParam_iff _).mpr (isThetaStable_borelComp n)
  exact ⟨(isCasselmanTempered_langlandsQuotParam_iff_le_one h1).mpr le_rfl,
    by rw [isCasselmanTempered_langlandsQuotParam_iff_le_one hn']; omega⟩

end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
