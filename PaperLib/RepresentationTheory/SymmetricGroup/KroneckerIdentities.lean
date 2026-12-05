module

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.RepresentationTheory.Symmetric.LittlewoodRichardson
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker

import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
import PaperLib.RepresentationTheory.SymmetricGroup.Plethysm.RectangularKronecker
import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

/-!
# Kronecker Coefficient Identities, Bounds, and Durfee-Split LR Positivity

Structural identities and quantitative upper bounds for symmetric-group Kronecker coefficients
$g_{\lambda, \mu, \nu}$, together with the horizontal–vertical Durfee-square row split:

1. **Dimension and factorial bounds**: $|\chi^\lambda(\sigma)| \le f^\lambda$,
   $g_{\lambda, \mu, \nu} \le f^\lambda$ (and in $\mu, \nu$), $g_{\lambda, \mu, \nu}^2 \le n!$,
   and $g_{\lambda, \mu, \nu} \le \sqrt{n!}$.
2. **Product-alphabet Schur expansion and triple Cauchy identities**:
   $s_\lambda(x \otimes y) = \sum_{\mu, \nu \vdash n} g_{\lambda, \mu, \nu} s_\mu(x) s_\nu(y)$,
   the triple Cauchy identity for $h_n(x \otimes y \otimes z)$, and the dual triple Cauchy
   identity for $e_n(x \otimes y \otimes z)$ over any commutative semiring `R` and `R`-algebra `S`.
3. **3D contingency arrays**: `SymmetricGroup.rectPart`, `SymmetricGroup.contingencyArrays3D`, and
   `SymmetricGroup.binaryContingencyArrays3D`, identifying nonnegative and binary 3D
   contingency-array counts with Kronecker–Kostka sums.
4. **Littlewood's identity**: block-permutation character branching and
   $\sum_{\kappa \vdash a + b} c^\kappa_{\alpha \beta} g_{\lambda, \kappa, \nu} =
   \sum_{\theta, \gamma \vdash a} \sum_{\eta, \xi \vdash b} c^\lambda_{\theta \eta}
   c^\nu_{\gamma \xi} g_{\theta, \alpha, \gamma} g_{\eta, \beta, \xi}$.
5. **Contingency and transposed Kronecker bounds**: binomial bounds
   $g_{\lambda, \mu, \nu} \le \binom{n + a b c - 1}{a b c - 1}$, the Pak–Panova real product bound,
   and $g_{\lambda, \mu, \nu'} \le \binom{a b c}{n} \le 2^{a b c}$ with vanishing for $a b c < n$.
6. **Durfee-square row split**: `YoungDiagram.topRows`, `YoungDiagram.bottomRows`, and an explicit
   Littlewood–Richardson tableau for `ν / topRows k ν` of content `bottomRows k ν`.

## Main declarations

* `SymmetricGroup.natAbs_spechtChar_le_standardCount`,
  `SymmetricGroup.spechtKroneckerCoeff_le_standardCount_left`, `_mid`, `_right`,
  `SymmetricGroup.spechtKroneckerCoeff_sq_le_factorial`,
  `SymmetricGroup.spechtKroneckerCoeff_le_sqrt_factorial`.
* `SymmetricGroup.aeval_mul_schurPoly_eq_sum_spechtKroneckerCoeff`,
  `SymmetricGroup.sum_spechtKroneckerCoeff_mul_aeval_schurPoly`,
  `SymmetricGroup.sum_spechtKroneckerCoeff_conjugate_mul_aeval_schurPoly`.
* `SymmetricGroup.rectPart`, `SymmetricGroup.contingencyArrays3D`,
  `SymmetricGroup.binaryContingencyArrays3D`,
  `SymmetricGroup.card_contingencyArrays3D_eq_sum_diagramKostkaNumber`,
  `SymmetricGroup.card_contingencyArrays3D_partWeight_eq_sum`,
  `SymmetricGroup.card_contingencyArray_eq_sum_spechtKroneckerCoeff_mul_kostkaNumber`,
  `SymmetricGroup.card_binaryContingencyArrays3D_eq_sum_diagramKostkaNumber`,
  `SymmetricGroup.card_binaryContingencyArrays3D_partWeight_eq_sum`.
* `SymmetricGroup.spechtChar_finSumPerm`,
  `SymmetricGroup.sum_littlewoodRichardsonCoeff_mul_spechtKroneckerCoeff`.
* `SymmetricGroup.spechtKroneckerCoeff_le_choose`,
  `SymmetricGroup.spechtKroneckerCoeff_le_choose_add`,
  `SymmetricGroup.spechtKroneckerCoeff_le_real_prod_of_parts_card_le`,
  `SymmetricGroup.spechtKroneckerCoeff_le_real_prod`,
  `SymmetricGroup.spechtKroneckerCoeff_conjugate_le_choose`,
  `SymmetricGroup.spechtKroneckerCoeff_conjugate_eq_zero_of_mul_lt`,
  `SymmetricGroup.spechtKroneckerCoeff_conjugate_le_two_pow`.
* `YoungDiagram.topRows`, `YoungDiagram.bottomRows`,
  `YoungDiagram.card_topRows_add_card_bottomRows`,
  `YoungDiagram.rowLen_zero_bottomRows_le_of_durfee_le`,
  `YoungDiagram.colLen_zero_transpose_bottomRows_le_of_durfee_le`,
  `SymmetricGroup.durfeeSplitLRTableau`,
  `SymmetricGroup.one_le_natCard_lrTableau_topRows_bottomRows`,
  `SymmetricGroup.exists_durfee_split_littlewoodRichardsonCoeff_pos`.
-/

public section

open MvPolynomial Finset
open scoped BigOperators

namespace SymmetricGroup
open TauCeti

/-! ### Part 1: Dimension and factorial bounds for Kronecker coefficients -/

section DimensionBounds

variable {n : ℕ}

/-- Every integer Specht character value is bounded in magnitude by the Specht degree $f^\lambda$:
$|\chi^\lambda(\sigma)| \le f^\lambda$. -/
theorem natAbs_spechtChar_le_standardCount (lam : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtChar lam σ).natAbs ≤ standardCount (YoungDiagram.ofPartition lam) := by
  have h := FDRep.norm_char_le_finrank (spechtModuleℂ lam) σ
  rw [character_spechtModuleℂ_intCast, finrank_spechtModuleℂ, finrank_spechtModule,
    Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h
  exact_mod_cast h

private theorem sum_spechtChar_sq (μ : n.Partition) :
    ∑ σ : Equiv.Perm (Fin n), spechtChar μ σ ^ 2 = (n.factorial : ℤ) := by
  have h := factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar (Nat.Partition.indiscrete n) μ μ
  rw [spechtKroneckerCoeff_indiscrete_left, ite_eq_left rfl, Nat.cast_one, mul_one] at h
  exact (Finset.sum_congr rfl fun σ _ ↦ by rw [spechtChar_indiscrete, one_mul, sq]).trans h.symm

/-- **Left dimension bound for Kronecker coefficients**:
$g_{\lambda, \mu, \nu} \le f^\lambda = \mathrm{standardCount}(D(\lambda))$. -/
theorem spechtKroneckerCoeff_le_standardCount_left (lam μ ν : n.Partition) :
    spechtKroneckerCoeff lam μ ν ≤ standardCount (YoungDiagram.ofPartition lam) := by
  set f : ℕ := standardCount (YoungDiagram.ofPartition lam)
  have hle : 2 * (n.factorial : ℤ) * (spechtKroneckerCoeff lam μ ν : ℤ) ≤
      2 * (n.factorial : ℤ) * (f : ℤ) := by
    calc 2 * (n.factorial : ℤ) * (spechtKroneckerCoeff lam μ ν : ℤ)
        = ∑ σ : Equiv.Perm (Fin n),
            2 * (spechtChar lam σ * spechtChar μ σ * spechtChar ν σ) := by
          rw [mul_assoc, factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar, Finset.mul_sum]
      _ ≤ ∑ σ : Equiv.Perm (Fin n),
            (f : ℤ) * (spechtChar μ σ ^ 2 + spechtChar ν σ ^ 2) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have ha : |spechtChar lam σ| ≤ (f : ℤ) := by
            rw [Int.abs_eq_natAbs]
            exact_mod_cast natAbs_spechtChar_le_standardCount lam σ
          have habs := abs_le.mp ha
          nlinarith [sq_nonneg (spechtChar μ σ - spechtChar ν σ),
            sq_nonneg (spechtChar μ σ + spechtChar ν σ),
            sq_nonneg (spechtChar μ σ), sq_nonneg (spechtChar ν σ)]
      _ = (f : ℤ) * ((∑ σ : Equiv.Perm (Fin n), spechtChar μ σ ^ 2) +
            (∑ σ : Equiv.Perm (Fin n), spechtChar ν σ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * (n.factorial : ℤ) * (f : ℤ) := by
          rw [sum_spechtChar_sq μ, sum_spechtChar_sq ν]; ring
  have hpos : (0 : ℤ) < 2 * (n.factorial : ℤ) := by
    have : 0 < n.factorial := n.factorial_pos
    omega
  exact_mod_cast le_of_mul_le_mul_left hle hpos

/-- **Middle dimension bound for Kronecker coefficients**:
$g_{\lambda, \mu, \nu} \le f^\mu = \mathrm{standardCount}(D(\mu))$. -/
theorem spechtKroneckerCoeff_le_standardCount_mid (lam μ ν : n.Partition) :
    spechtKroneckerCoeff lam μ ν ≤ standardCount (YoungDiagram.ofPartition μ) := by
  rw [spechtKroneckerCoeff_comm_left]
  exact spechtKroneckerCoeff_le_standardCount_left μ lam ν

/-- **Right dimension bound for Kronecker coefficients**:
$g_{\lambda, \mu, \nu} \le f^\nu = \mathrm{standardCount}(D(\nu))$. -/
theorem spechtKroneckerCoeff_le_standardCount_right (lam μ ν : n.Partition) :
    spechtKroneckerCoeff lam μ ν ≤ standardCount (YoungDiagram.ofPartition ν) := by
  rw [spechtKroneckerCoeff_swap_outer]
  exact spechtKroneckerCoeff_le_standardCount_left ν μ lam

/-- **Squared factorial bound for Kronecker coefficients**:
$g_{\lambda, \mu, \nu}^2 \le n!$. -/
theorem spechtKroneckerCoeff_sq_le_factorial (lam μ ν : n.Partition) :
    spechtKroneckerCoeff lam μ ν ^ 2 ≤ n.factorial := by
  have h1 : spechtKroneckerCoeff lam μ ν ^ 2 ≤ standardCount (YoungDiagram.ofPartition lam) ^ 2 :=
    Nat.pow_le_pow_left (spechtKroneckerCoeff_le_standardCount_left lam μ ν) 2
  have h2 := standardCount_sq_le_factorial (YoungDiagram.ofPartition lam)
  rw [YoungDiagram.card_ofPartition] at h2
  exact h1.trans h2

/-- **Square-root factorial bound for Kronecker coefficients**:
$g_{\lambda, \mu, \nu} \le \sqrt{n!}$. -/
theorem spechtKroneckerCoeff_le_sqrt_factorial (lam μ ν : n.Partition) :
    (spechtKroneckerCoeff lam μ ν : ℝ) ≤ Real.sqrt (n.factorial : ℝ) := by
  refine Real.le_sqrt_of_sq_le ?_
  exact_mod_cast spechtKroneckerCoeff_sq_le_factorial lam μ ν

end DimensionBounds

/-! ### Part 2: Product-alphabet Schur expansion and triple Cauchy identities -/

section TripleCauchy

private theorem aeval_mul_psum {σ τ R S : Type*} [Fintype σ] [Fintype τ]
    [CommSemiring R] [CommSemiring S] [Algebra R S] (x : σ → S) (y : τ → S) (k : ℕ) :
    aeval (fun p : σ × τ ↦ x p.1 * y p.2) (psum (σ × τ) R k) =
      aeval x (psum σ R k) * aeval y (psum τ R k) := by
  simp only [psum, map_sum, map_pow, aeval_X, Fintype.sum_prod_type, mul_pow]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private theorem multiset_prod_map_mul {α M : Type*} [CommMonoid M]
    (s : Multiset α) (f g : α → M) :
    (s.map fun a ↦ f a * g a).prod = (s.map f).prod * (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih]; ac_rfl

private theorem aeval_mul_psumPart {σ τ R S : Type*} [Fintype σ] [Fintype τ]
    [CommSemiring R] [CommSemiring S] [Algebra R S] {n : ℕ}
    (x : σ → S) (y : τ → S) (ρ : n.Partition) :
    aeval (fun p : σ × τ ↦ x p.1 * y p.2) (psumPart (σ × τ) R ρ) =
      aeval x (psumPart σ R ρ) * aeval y (psumPart τ R ρ) := by
  simp only [psumPart, map_multiset_prod, Multiset.map_map, Function.comp_def, aeval_mul_psum]
  exact multiset_prod_map_mul ρ.parts _ _

private theorem map_aeval_nat_int {α β : Type*} (f : α → MvPolynomial β ℕ) (p : MvPolynomial α ℕ) :
    map (Nat.castRingHom ℤ) (aeval f p) =
      aeval (fun a ↦ map (Nat.castRingHom ℤ) (f a)) (map (Nat.castRingHom ℤ) p) := by
  induction p using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p a hp => rw [map_mul, map_mul, map_mul, map_mul, aeval_X, map_X, aeval_X, hp]

private theorem eval₂Hom_aeval_nat {α β R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (f : α → MvPolynomial β ℕ) (g : β → S) (p : MvPolynomial α ℕ) :
    eval₂Hom (Nat.castRingHom S) g (aeval f p) =
      aeval (fun a ↦ eval₂Hom (Nat.castRingHom S) g (f a)) (map (Nat.castRingHom R) p) := by
  induction p using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p a hp => rw [map_mul, map_mul, map_mul, map_mul, aeval_X, map_X, aeval_X, hp]

private theorem aeval_psumPart_eq_sum_schurPoly {ι γ : Type*} [Fintype ι] {n : ℕ}
    (u : ι → MvPolynomial γ ℤ) (π : Equiv.Perm (Fin n)) :
    aeval u (psumPart ι ℤ π.partition) =
      ∑ μ : n.Partition, spechtChar μ π • aeval u (schurPoly ι ℤ μ) := by
  have hp : psumPart ι ℤ π.partition =
      psumPart ι ℤ ((partitionEquivConjClasses n).symm (ConjClasses.mk π)) :=
    (psumPart_eq_psumPart_partition ℤ ((partitionEquivConjClasses n).apply_symm_apply _).symm).symm
  rw [hp, psumPart_eq_sum_spechtCharValue_smul_schurPoly ℤ, map_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [map_zsmul, spechtChar_eq_value]

private theorem aeval_mul_schurPoly_int {σ τ : Type*} [Fintype σ] [Fintype τ] {n : ℕ}
    (lam : n.Partition) :
    aeval (fun p : σ × τ ↦ (X (Sum.inl p.1) : MvPolynomial (σ ⊕ τ) ℤ) * X (Sum.inr p.2))
        (schurPoly (σ × τ) ℤ lam) =
      ∑ μ : n.Partition, ∑ ν : n.Partition,
        (spechtKroneckerCoeff lam μ ν : MvPolynomial (σ ⊕ τ) ℤ) *
          aeval (X ∘ Sum.inl) (schurPoly σ ℤ μ) *
          aeval (X ∘ Sum.inr) (schurPoly τ ℤ ν) := by
  let x : σ → MvPolynomial (σ ⊕ τ) ℤ := X ∘ Sum.inl
  let y : τ → MvPolynomial (σ ⊕ τ) ℤ := X ∘ Sum.inr
  let xy : σ × τ → MvPolynomial (σ ⊕ τ) ℤ := fun p ↦ x p.1 * y p.2
  have hscaled : n.factorial • aeval xy (schurPoly (σ × τ) ℤ lam) =
      n.factorial • ∑ μ : n.Partition, ∑ ν : n.Partition,
        (spechtKroneckerCoeff lam μ ν : MvPolynomial (σ ⊕ τ) ℤ) *
          aeval x (schurPoly σ ℤ μ) * aeval y (schurPoly τ ℤ ν) := by
    have hinv := congrArg (aeval xy) (sum_spechtChar_smul_psumPart (σ := σ × τ) ℤ lam)
    rw [map_nsmul, map_sum] at hinv; rw [← hinv]
    calc ∑ π : Equiv.Perm (Fin n),
            aeval xy (spechtChar lam π • psumPart (σ × τ) ℤ π.partition)
        = ∑ π : Equiv.Perm (Fin n),
            spechtChar lam π • (aeval x (psumPart σ ℤ π.partition) *
              aeval y (psumPart τ ℤ π.partition)) :=
          Finset.sum_congr rfl fun π _ ↦ by rw [map_zsmul, aeval_mul_psumPart]
      _ = ∑ π : Equiv.Perm (Fin n), ∑ μ : n.Partition, ∑ ν : n.Partition,
            (spechtChar lam π * spechtChar μ π * spechtChar ν π) •
              (aeval x (schurPoly σ ℤ μ) * aeval y (schurPoly τ ℤ ν)) := by
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          rw [aeval_psumPart_eq_sum_schurPoly x π, aeval_psumPart_eq_sum_schurPoly y π,
            Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.mul_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun ν _ ↦ by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, mul_assoc]
      _ = ∑ μ : n.Partition, ∑ ν : n.Partition,
            (∑ π : Equiv.Perm (Fin n),
              spechtChar lam π * spechtChar μ π * spechtChar ν π) •
              (aeval x (schurPoly σ ℤ μ) * aeval y (schurPoly τ ℤ ν)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ν _ ↦ Finset.sum_smul.symm
      _ = n.factorial • ∑ μ : n.Partition, ∑ ν : n.Partition,
            (spechtKroneckerCoeff lam μ ν : MvPolynomial (σ ⊕ τ) ℤ) *
              aeval x (schurPoly σ ℤ μ) * aeval y (schurPoly τ ℤ ν) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [← factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar, mul_smul,
            natCast_zsmul, natCast_zsmul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, mul_assoc]
  ext d
  have hd := congrArg (fun p : MvPolynomial (σ ⊕ τ) ℤ ↦ p.coeff d) hscaled
  rw [nsmul_eq_mul, nsmul_eq_mul, ← C_eq_natCast, coeff_C_mul, coeff_C_mul] at hd
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero) hd

private theorem aeval_mul_schurPoly_nat {σ τ : Type*} [Fintype σ] [Fintype τ] {n : ℕ}
    (lam : n.Partition) :
    aeval (fun p : σ × τ ↦ (X (Sum.inl p.1) : MvPolynomial (σ ⊕ τ) ℕ) * X (Sum.inr p.2))
        (schurPoly (σ × τ) ℕ lam) =
      ∑ μ : n.Partition, ∑ ν : n.Partition,
        (spechtKroneckerCoeff lam μ ν : MvPolynomial (σ ⊕ τ) ℕ) *
          aeval (X ∘ Sum.inl) (schurPoly σ ℕ μ) *
          aeval (X ∘ Sum.inr) (schurPoly τ ℕ ν) := by
  refine MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective ?_
  rw [map_aeval_nat_int, map_schurPoly, map_sum]
  simp only [map_mul, map_X, map_sum, map_natCast, map_aeval_nat_int, map_schurPoly,
    Function.comp_def]
  exact aeval_mul_schurPoly_int lam

/-- **Product-alphabet Schur expansion via Kronecker coefficients**: for finite alphabets `σ, τ`,
any commutative semiring `R`, commutative `R`-algebra `S`, and families `x : σ → S`, `y : τ → S`,
$s_\lambda(x \otimes y) = \sum_{\mu, \nu \vdash n} g_{\lambda, \mu, \nu} s_\mu(x) s_\nu(y)$. -/
theorem aeval_mul_schurPoly_eq_sum_spechtKroneckerCoeff
    {σ τ R S : Type*} [Fintype σ] [Fintype τ] [CommSemiring R] [CommSemiring S] [Algebra R S]
    {n : ℕ} (x : σ → S) (y : τ → S) (lam : n.Partition) :
    aeval (fun p : σ × τ ↦ x p.1 * y p.2) (schurPoly (σ × τ) R lam) =
      ∑ μ : n.Partition, ∑ ν : n.Partition,
        (spechtKroneckerCoeff lam μ ν : S) *
          aeval x (schurPoly σ R μ) * aeval y (schurPoly τ R ν) := by
  have h := congrArg (eval₂Hom (Nat.castRingHom S) (Sum.elim x y))
    (aeval_mul_schurPoly_nat (σ := σ) (τ := τ) lam)
  rw [eval₂Hom_aeval_nat (R := R), map_schurPoly, map_sum] at h
  simp only [map_sum, map_mul, map_natCast, eval₂Hom_aeval_nat (R := R), map_schurPoly,
    Function.comp_def, eval₂Hom_X', Sum.elim_inl, Sum.elim_inr] at h
  exact h

private theorem triple_sum_reassoc {S : Type*} [CommSemiring S] {n : ℕ}
    (c : n.Partition → n.Partition → n.Partition → S)
    (a b d : n.Partition → S) :
    ∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν : n.Partition, c lam μ ν * a lam * b μ * d ν =
      ∑ ν : n.Partition, (∑ lam : n.Partition, ∑ μ : n.Partition, c lam μ ν * a lam * b μ) *
        d ν := by
  calc ∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν : n.Partition, c lam μ ν * a lam * b μ * d ν
      = ∑ lam : n.Partition, ∑ ν : n.Partition, ∑ μ : n.Partition, c lam μ ν * a lam * b μ * d ν :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ ν : n.Partition, ∑ lam : n.Partition, ∑ μ : n.Partition, c lam μ ν * a lam * b μ * d ν :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun ν _ ↦ by simp_rw [Finset.sum_mul]

/-- **Triple Cauchy identity**: for finite alphabets `σ, τ, υ`, any commutative semiring `R`,
commutative `R`-algebra `S`, and families `x : σ → S`, `y : τ → S`, `z : υ → S`,
$\sum_{\lambda, \mu, \nu \vdash n} g_{\lambda, \mu, \nu}\, s_\lambda(x)\, s_\mu(y)\, s_\nu(z) =
h_n((x_i y_j z_k)_{(i, j, k) \in \sigma \times \tau \times \upsilon})$. -/
theorem sum_spechtKroneckerCoeff_mul_aeval_schurPoly
    {σ τ υ R S : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype υ] [DecidableEq υ] [CommSemiring R] [CommSemiring S] [Algebra R S]
    (x : σ → S) (y : τ → S) (z : υ → S) (n : ℕ) :
    ∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν : n.Partition,
        (spechtKroneckerCoeff lam μ ν : S) *
          aeval x (schurPoly σ R lam) * aeval y (schurPoly τ R μ) * aeval z (schurPoly υ R ν) =
      aeval (fun p : σ × τ × υ ↦ x p.1 * y p.2.1 * z p.2.2) (hsymm (σ × τ × υ) R n) := by
  have hren : aeval (fun p : σ × τ × υ ↦ x p.1 * y p.2.1 * z p.2.2) (hsymm (σ × τ × υ) R n) =
      aeval (fun p : (σ × τ) × υ ↦ (x p.1.1 * y p.1.2) * z p.2) (hsymm ((σ × τ) × υ) R n) := by
    rw [← rename_hsymm ((σ × τ) × υ) R n (Equiv.prodAssoc σ τ υ), aeval_rename]; rfl
  rw [hren, ← sum_aeval_schurPoly_mul_aeval_schurPoly (fun p : σ × τ ↦ x p.1 * y p.2) z n,
    triple_sum_reassoc]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [aeval_mul_schurPoly_eq_sum_spechtKroneckerCoeff]
  exact congrArg (· * _) (Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun μ _ ↦ by
    rw [spechtKroneckerCoeff_rotate_right lam μ ν])

/-- **Dual triple Cauchy identity**: for finite alphabets `σ, τ, υ`, any commutative semiring `R`,
commutative `R`-algebra `S`, and families `x : σ → S`, `y : τ → S`, `z : υ → S`,
$\sum_{\lambda, \mu, \nu \vdash n} g_{\lambda, \mu, \nu'}\, s_\lambda(x)\, s_\mu(y)\, s_\nu(z) =
e_n((x_i y_j z_k)_{(i, j, k) \in \sigma \times \tau \times \upsilon})$. -/
theorem sum_spechtKroneckerCoeff_conjugate_mul_aeval_schurPoly
    {σ τ υ R S : Type*} [Fintype σ] [Fintype τ] [Fintype υ]
    [CommSemiring R] [CommSemiring S] [Algebra R S]
    (x : σ → S) (y : τ → S) (z : υ → S) (n : ℕ) :
    ∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν : n.Partition,
        (spechtKroneckerCoeff lam μ ν.conjugate : S) *
          aeval x (schurPoly σ R lam) * aeval y (schurPoly τ R μ) * aeval z (schurPoly υ R ν) =
      aeval (fun p : σ × τ × υ ↦ x p.1 * y p.2.1 * z p.2.2) (esymm (σ × τ × υ) R n) := by
  have hren : aeval (fun p : σ × τ × υ ↦ x p.1 * y p.2.1 * z p.2.2) (esymm (σ × τ × υ) R n) =
      aeval (fun p : (σ × τ) × υ ↦ (x p.1.1 * y p.1.2) * z p.2) (esymm ((σ × τ) × υ) R n) := by
    rw [← rename_esymm ((σ × τ) × υ) R n (Equiv.prodAssoc σ τ υ), aeval_rename]; rfl
  rw [hren, ← sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate
    (fun p : σ × τ ↦ x p.1 * y p.2) z n, triple_sum_reassoc]
  have hinv : Function.Involutive (Nat.Partition.conjugate (n := n)) :=
    Nat.Partition.conjugate_conjugate
  have hreidx : ∑ ν : n.Partition,
      aeval (fun p : σ × τ ↦ x p.1 * y p.2) (schurPoly (σ × τ) R ν) *
        aeval z (schurPoly υ R ν.conjugate) =
      ∑ ν : n.Partition,
        aeval (fun p : σ × τ ↦ x p.1 * y p.2) (schurPoly (σ × τ) R ν.conjugate) *
          aeval z (schurPoly υ R ν) :=
    Fintype.sum_equiv (hinv.toPerm _) _ _ fun ν ↦ by
      simp [Function.Involutive.coe_toPerm, Nat.Partition.conjugate_conjugate]
  rw [hreidx]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [aeval_mul_schurPoly_eq_sum_spechtKroneckerCoeff]
  exact congrArg (· * _) (Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun μ _ ↦ by
    rw [spechtKroneckerCoeff_rotate_right lam μ ν.conjugate])

end TripleCauchy

/-! ### Part 3: Rectangular partitions and 3D contingency-array Kronecker–Kostka identities -/

section ContingencyArrays

/-- The rectangular partition `(a^k) ⊢ a * k` consisting of `k` parts equal to `a` (and empty
when `a = 0`). -/
def rectPart (a k : ℕ) : (a * k).Partition :=
  Nat.Partition.ofSums (a * k) (Multiset.replicate k a) (by simp [mul_comm])

/-- Defining formula for `SymmetricGroup.rectPart` via `Nat.Partition.ofSums`. -/
theorem rectPart_def (a k : ℕ) :
    rectPart a k = Nat.Partition.ofSums (a * k) (Multiset.replicate k a) (by simp [mul_comm]) :=
  (rfl)

/-- The parts multiset of `SymmetricGroup.rectPart a k`. -/
@[simp, grind =]
theorem rectPart_parts (a k : ℕ) :
    (rectPart a k).parts = if a = 0 then 0 else Multiset.replicate k a := by
  rw [rectPart_def]
  split_ifs with ha
  · subst ha
    simp only [Nat.Partition.ofSums, Multiset.filter_eq_nil]
    intro x hx; exact not_not.mpr (Multiset.mem_replicate.mp hx).2
  · simp only [Nat.Partition.ofSums, Multiset.filter_eq_self]
    intro x hx; rw [(Multiset.mem_replicate.mp hx).2]; exact ha

/-- The Young diagram of `SymmetricGroup.rectPart a k` is `YoungDiagram.rectangle k a`. -/
@[simp, grind =]
theorem ofPartition_rectPart (a k : ℕ) :
    YoungDiagram.ofPartition (rectPart a k) = YoungDiagram.rectangle k a := by
  by_cases ha : a = 0
  · subst ha
    ext ⟨i, j⟩
    have hcard : (YoungDiagram.ofPartition (rectPart 0 k)).cells.card = 0 := by
      simp
    simp [Finset.card_eq_zero.mp hcard]
  · refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [YoungDiagram.rowLen_ofPartition, rectPart_parts, ite_eq_right ha,
      YoungDiagram.rowLen_rectangle]
    have hsort : (Multiset.replicate k a).sort (· ≥ ·) = List.replicate k a := by
      refine List.eq_replicate_iff.mpr ⟨by rw [Multiset.length_sort, Multiset.card_replicate],
        fun x hx ↦ (Multiset.mem_replicate.mp ((Multiset.mem_sort _).mp hx)).2⟩
    rw [hsort]
    by_cases hi : i < k
    · simp [hi]
    · rw [List.getD_eq_default _ _ (by simp; omega), ite_eq_right hi]

/-- Evaluating `partWeight (Fin k) (rectPart a k)` at every coordinate gives `a`. -/
theorem partWeight_rectPart (a k : ℕ) (i : Fin k) :
    partWeight (Fin k) (rectPart a k) i = a := by
  rw [partWeight_apply, ofPartition_rectPart, YoungDiagram.rowLen_rectangle]
  have hlt : (Fintype.equivFin (Fin k) i : ℕ) < k := by
    simpa [Fintype.card_fin] using (Fintype.equivFin (Fin k) i).isLt
  rw [ite_eq_left hlt]

/-- The finset of 3D nonnegative integer contingency arrays `A : σ × τ × υ → ℕ` whose three
families of 2D slice sums equal `u`, `v`, and `w`. -/
def contingencyArrays3D {σ τ υ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype υ] [DecidableEq υ] (u : σ → ℕ) (v : τ → ℕ) (w : υ → ℕ) :
    Finset (σ × τ × υ → ℕ) :=
  (Finset.piAntidiag (Finset.univ : Finset (σ × τ × υ)) (∑ i, u i)).filter fun A ↦
    (∀ i, ∑ j, ∑ k, A (i, j, k) = u i) ∧
    (∀ j, ∑ i, ∑ k, A (i, j, k) = v j) ∧
    (∀ k, ∑ i, ∑ j, A (i, j, k) = w k)

/-- Defining filter formula for `SymmetricGroup.contingencyArrays3D`. -/
theorem contingencyArrays3D_def {σ τ υ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]
    (u : σ → ℕ) (v : τ → ℕ) (w : υ → ℕ) :
    contingencyArrays3D u v w =
      (Finset.piAntidiag (Finset.univ : Finset (σ × τ × υ)) (∑ i, u i)).filter fun A ↦
        (∀ i, ∑ j, ∑ k, A (i, j, k) = u i) ∧
        (∀ j, ∑ i, ∑ k, A (i, j, k) = v j) ∧
        (∀ k, ∑ i, ∑ j, A (i, j, k) = w k) := (rfl)

/-- Membership criterion for `SymmetricGroup.contingencyArrays3D`. -/
@[simp, grind =]
theorem mem_contingencyArrays3D_iff {σ τ υ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]
    {u : σ → ℕ} {v : τ → ℕ} {w : υ → ℕ} {A : σ × τ × υ → ℕ} :
    A ∈ contingencyArrays3D u v w ↔
      (∀ i, ∑ j, ∑ k, A (i, j, k) = u i) ∧
      (∀ j, ∑ i, ∑ k, A (i, j, k) = v j) ∧
      (∀ k, ∑ i, ∑ j, A (i, j, k) = w k) := by
  rw [contingencyArrays3D_def, Finset.mem_filter, Finset.mem_piAntidiag]
  refine ⟨And.right, fun h ↦ ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, h⟩⟩
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fintype.sum_prod_type, h.1 i]

/-- The finset of 3D binary (`0`–`1`) contingency arrays, represented as subsets
`S ⊆ σ × τ × υ`, whose three families of 2D slice counts equal `u`, `v`, and `w`. -/
def binaryContingencyArrays3D {σ τ υ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]
    (u : σ → ℕ) (v : τ → ℕ) (w : υ → ℕ) : Finset (Finset (σ × τ × υ)) :=
  (Finset.powersetCard (∑ i, u i) (Finset.univ : Finset (σ × τ × υ))).filter fun S ↦
    (∀ i, #{p ∈ S | p.1 = i} = u i) ∧
    (∀ j, #{p ∈ S | p.2.1 = j} = v j) ∧
    (∀ k, #{p ∈ S | p.2.2 = k} = w k)

/-- Defining filter formula for `SymmetricGroup.binaryContingencyArrays3D`. -/
theorem binaryContingencyArrays3D_def {σ τ υ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]
    (u : σ → ℕ) (v : τ → ℕ) (w : υ → ℕ) :
    binaryContingencyArrays3D u v w =
      (Finset.powersetCard (∑ i, u i) (Finset.univ : Finset (σ × τ × υ))).filter fun S ↦
        (∀ i, #{p ∈ S | p.1 = i} = u i) ∧
        (∀ j, #{p ∈ S | p.2.1 = j} = v j) ∧
        (∀ k, #{p ∈ S | p.2.2 = k} = w k) := (rfl)

/-- Membership criterion for `SymmetricGroup.binaryContingencyArrays3D`. -/
@[simp, grind =]
theorem mem_binaryContingencyArrays3D_iff {σ τ υ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]
    {u : σ → ℕ} {v : τ → ℕ} {w : υ → ℕ} {S : Finset (σ × τ × υ)} :
    S ∈ binaryContingencyArrays3D u v w ↔
      (∀ i, #{p ∈ S | p.1 = i} = u i) ∧
      (∀ j, #{p ∈ S | p.2.1 = j} = v j) ∧
      (∀ k, #{p ∈ S | p.2.2 = k} = w k) := by
  rw [binaryContingencyArrays3D_def, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨And.right, fun h ↦ ⟨⟨Finset.subset_univ S, ?_⟩, h⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun i _ ↦ h.1 i

private theorem mapDomain_inl_add_inr_eq_iff {α β : Type*} {c₁ d₁ : α →₀ ℕ} {c₂ d₂ : β →₀ ℕ} :
    Finsupp.mapDomain Sum.inl c₁ + Finsupp.mapDomain Sum.inr c₂ =
      Finsupp.mapDomain Sum.inl d₁ + Finsupp.mapDomain Sum.inr d₂ ↔ c₁ = d₁ ∧ c₂ = d₂ := by
  constructor
  · intro h
    refine ⟨Finsupp.ext fun a ↦ ?_, Finsupp.ext fun b ↦ ?_⟩
    · have ha := DFunLike.congr_fun h (Sum.inl a)
      rw [Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range c₂ (Sum.inl a) (by simp),
        Finsupp.mapDomain_of_notMem_range d₂ (Sum.inl a) (by simp), add_zero, add_zero] at ha
      exact ha
    · have hb := DFunLike.congr_fun h (Sum.inr b)
      rw [Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range c₁ (Sum.inr b) (by simp),
        Finsupp.mapDomain_of_notMem_range d₁ (Sum.inr b) (by simp), zero_add, zero_add] at hb
      exact hb
  · rintro ⟨rfl, rfl⟩; rfl

private theorem coeff_rename_inl_mul_rename_inr {α β R : Type*} [CommSemiring R]
    (f : MvPolynomial α R) (g : MvPolynomial β R) (d₁ : α →₀ ℕ) (d₂ : β →₀ ℕ) :
    (rename Sum.inl f * rename Sum.inr g).coeff
        (Finsupp.mapDomain Sum.inl d₁ + Finsupp.mapDomain Sum.inr d₂) =
      f.coeff d₁ * g.coeff d₂ := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, add_mul, hp, hq]
  | monomial c₁ r₁ =>
    induction g using MvPolynomial.induction_on' with
    | add p q hp hq => simp [map_add, mul_add, hp, hq]
    | monomial c₂ r₂ =>
      rw [rename_monomial, rename_monomial, monomial_mul_monomial, coeff_monomial, coeff_monomial,
        coeff_monomial]
      simp only [mapDomain_inl_add_inr_eq_iff]
      by_cases h1 : c₁ = d₁ <;> by_cases h2 : c₂ = d₂ <;> simp [h1, h2]

private noncomputable def tripleExponent {σ τ υ : Type*} [Fintype σ] [Fintype τ] [Fintype υ]
    (u : σ → ℕ) (v : τ → ℕ) (w : υ → ℕ) : (σ ⊕ τ ⊕ υ) →₀ ℕ :=
  Finsupp.mapDomain Sum.inl (Finsupp.equivFunOnFinite.symm u) +
    Finsupp.mapDomain Sum.inr
      (Finsupp.mapDomain Sum.inl (Finsupp.equivFunOnFinite.symm v) +
        Finsupp.mapDomain Sum.inr (Finsupp.equivFunOnFinite.symm w))

private theorem tripleExponent_eq_iff {σ τ υ : Type*} [Fintype σ] [Fintype τ] [Fintype υ]
    {u₁ u₂ : σ → ℕ} {v₁ v₂ : τ → ℕ} {w₁ w₂ : υ → ℕ} :
    tripleExponent u₁ v₁ w₁ = tripleExponent u₂ v₂ w₂ ↔
      (∀ i, u₁ i = u₂ i) ∧ (∀ j, v₁ j = v₂ j) ∧ (∀ k, w₁ k = w₂ k) := by
  rw [tripleExponent, tripleExponent, mapDomain_inl_add_inr_eq_iff, mapDomain_inl_add_inr_eq_iff]
  simp only [Equiv.apply_eq_iff_eq, funext_iff]

private theorem coeff_triple_sum_schurPoly {σ τ υ : Type*} [Fintype σ] [Fintype τ] [Fintype υ]
    {n : ℕ} (c : n.Partition → n.Partition → n.Partition → ℕ)
    (u : σ → ℕ) (v : τ → ℕ) (w : υ → ℕ) :
    (∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν : n.Partition,
        (c lam μ ν : MvPolynomial (σ ⊕ τ ⊕ υ) ℕ) *
          aeval (X ∘ Sum.inl) (schurPoly σ ℕ lam) *
          aeval (X ∘ (Sum.inr ∘ Sum.inl)) (schurPoly τ ℕ μ) *
          aeval (X ∘ (Sum.inr ∘ Sum.inr)) (schurPoly υ ℕ ν)).coeff (tripleExponent u v w) =
      ∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν : n.Partition,
        c lam μ ν *
          diagramKostkaNumber (YoungDiagram.ofPartition lam)
            (Finsupp.mapDomain (fun a ↦ (Fintype.equivFin σ a : ℕ))
              (Finsupp.equivFunOnFinite.symm u)) *
          diagramKostkaNumber (YoungDiagram.ofPartition μ)
            (Finsupp.mapDomain (fun b ↦ (Fintype.equivFin τ b : ℕ))
              (Finsupp.equivFunOnFinite.symm v)) *
          diagramKostkaNumber (YoungDiagram.ofPartition ν)
            (Finsupp.mapDomain (fun z ↦ (Fintype.equivFin υ z : ℕ))
              (Finsupp.equivFunOnFinite.symm w)) := by
  simp only [coeff_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun ν _ ↦ ?_
  have hre : (c lam μ ν : MvPolynomial (σ ⊕ τ ⊕ υ) ℕ) *
        aeval (X ∘ Sum.inl) (schurPoly σ ℕ lam) *
        aeval (X ∘ (Sum.inr ∘ Sum.inl)) (schurPoly τ ℕ μ) *
        aeval (X ∘ (Sum.inr ∘ Sum.inr)) (schurPoly υ ℕ ν) =
      C (c lam μ ν) * (rename Sum.inl (schurPoly σ ℕ lam) *
        rename Sum.inr (rename Sum.inl (schurPoly τ ℕ μ) * rename Sum.inr (schurPoly υ ℕ ν))) := by
    simp only [← C_eq_natCast, Nat.cast_id, ← rename_eq_aeval, map_mul, rename_rename, mul_assoc]
  rw [hre, coeff_C_mul, tripleExponent, coeff_rename_inl_mul_rename_inr,
    coeff_rename_inl_mul_rename_inr, coeff_schurPoly, coeff_schurPoly, coeff_schurPoly]
  simp [mul_assoc]

private theorem prod_X_pow_eq_monomial_mapDomain {α β : Type*} [Fintype α]
    (f : α → β) (c : α → ℕ) :
    (∏ a : α, (X (f a) : MvPolynomial β ℕ) ^ c a) =
      monomial (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm c)) 1 := by
  classical
  have hprod (s : Finset α) : (∏ a ∈ s, (X (f a) : MvPolynomial β ℕ) ^ c a) =
      monomial (∑ a ∈ s, Finsupp.single (f a) (c a)) 1 := by
    induction s using Finset.induction_on with
    | empty => simp [monomial_zero']
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq_monomial,
        monomial_mul_monomial, mul_one]
  rw [hprod, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ Finsupp.single_zero _)]
  rfl

private theorem prod_triple_X_pow_eq_monomial {σ τ υ : Type*} [Fintype σ] [Fintype τ] [Fintype υ]
    (A : σ × τ × υ → ℕ) :
    (∏ p : σ × τ × υ,
        ((X (Sum.inl p.1) : MvPolynomial (σ ⊕ τ ⊕ υ) ℕ) *
          X (Sum.inr (Sum.inl p.2.1)) * X (Sum.inr (Sum.inr p.2.2))) ^ A p) =
      monomial (tripleExponent
        (fun i ↦ ∑ j, ∑ k, A (i, j, k))
        (fun j ↦ ∑ i, ∑ k, A (i, j, k))
        (fun k ↦ ∑ i, ∑ j, A (i, j, k))) 1 := by
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  have h1 : (∏ p : σ × τ × υ, (X (Sum.inl p.1) : MvPolynomial (σ ⊕ τ ⊕ υ) ℕ) ^ A p) =
      monomial (Finsupp.mapDomain Sum.inl
        (Finsupp.equivFunOnFinite.symm fun i ↦ ∑ j, ∑ k, A (i, j, k))) 1 := by
    rw [← prod_X_pow_eq_monomial_mapDomain Sum.inl, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.prod_prod_type]; simp_rw [Finset.prod_pow_eq_pow_sum]
  have h2 : (∏ p : σ × τ × υ, (X (Sum.inr (Sum.inl p.2.1)) : MvPolynomial (σ ⊕ τ ⊕ υ) ℕ) ^ A p) =
      monomial (Finsupp.mapDomain Sum.inr
        (Finsupp.mapDomain Sum.inl
          (Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i, ∑ k, A (i, j, k)))) 1 := by
    rw [← Finsupp.mapDomain_comp, ← prod_X_pow_eq_monomial_mapDomain (Sum.inr ∘ Sum.inl)]
    rw [Fintype.prod_prod_type]; simp_rw [Fintype.prod_prod_type]; rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp_rw [Finset.prod_pow_eq_pow_sum, Function.comp_apply]
  have h3 : (∏ p : σ × τ × υ, (X (Sum.inr (Sum.inr p.2.2)) : MvPolynomial (σ ⊕ τ ⊕ υ) ℕ) ^ A p) =
      monomial (Finsupp.mapDomain Sum.inr
        (Finsupp.mapDomain Sum.inr
          (Finsupp.equivFunOnFinite.symm fun k ↦ ∑ i, ∑ j, A (i, j, k)))) 1 := by
    rw [← Finsupp.mapDomain_comp, ← prod_X_pow_eq_monomial_mapDomain (Sum.inr ∘ Sum.inr)]
    rw [Fintype.prod_prod_type]; simp_rw [Fintype.prod_prod_type]
    calc ∏ i : σ, ∏ j : τ, ∏ k : υ,
            (X (Sum.inr (Sum.inr k)) : MvPolynomial (σ ⊕ τ ⊕ υ) ℕ) ^ A (i, j, k)
        = ∏ i : σ, ∏ k : υ, ∏ j : τ,
            (X (Sum.inr (Sum.inr k)) : MvPolynomial (σ ⊕ τ ⊕ υ) ℕ) ^ A (i, j, k) :=
          Finset.prod_congr rfl fun _ _ ↦ Finset.prod_comm
      _ = ∏ k : υ, ∏ i : σ, ∏ j : τ,
            (X (Sum.inr (Sum.inr k)) : MvPolynomial (σ ⊕ τ ⊕ υ) ℕ) ^ A (i, j, k) :=
          Finset.prod_comm
      _ = _ := Finset.prod_congr rfl fun k _ ↦ by
          simp_rw [Finset.prod_pow_eq_pow_sum, Function.comp_apply]
  rw [h1, h2, h3, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one,
    add_assoc, ← Finsupp.mapDomain_add]
  rfl

private theorem diagramKostkaNumber_mapDomain_partWeight {ι : Type*} [Fintype ι] {n : ℕ}
    (p q : n.Partition) (hq : q.parts.card ≤ Fintype.card ι) :
    diagramKostkaNumber (YoungDiagram.ofPartition p)
      (Finsupp.mapDomain (fun a ↦ (Fintype.equivFin ι a : ℕ))
        (Finsupp.equivFunOnFinite.symm (partWeight ι q : ι → ℕ))) = kostkaNumber p q := by
  have heq : Finsupp.equivFunOnFinite.symm (partWeight ι q : ι → ℕ) = partWeight ι q :=
    Finsupp.equivFunOnFinite.symm_apply_apply (partWeight ι q)
  have h1 := coeff_schurPoly (σ := ι) (R := ℕ) p (partWeight ι q)
  have h2 := coeff_schurPoly_partWeight (σ := ι) (R := ℕ) p q
    (by rwa [YoungDiagram.colLen_zero_ofPartition])
  rw [heq]
  exact_mod_cast h1.symm.trans h2

/-- **General 3D contingency-array Kronecker–Kostka identity**: the number of nonnegative integer
3D arrays `A : σ × τ × υ → ℕ` with 2D slice sums `u`, `v`, `w` (`∑ i, u i = n`) equals
$\sum_{\lambda, \mu, \nu \vdash n} g_{\lambda, \mu, \nu}\, K_{\lambda, u}\, K_{\mu, v}\,
K_{\nu, w}$. -/
theorem card_contingencyArrays3D_eq_sum_diagramKostkaNumber
    {σ τ υ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype υ] [DecidableEq υ] {n : ℕ} (u : σ → ℕ) (v : τ → ℕ) (w : υ → ℕ)
    (hu : ∑ i, u i = n) :
    (contingencyArrays3D u v w).card =
      ∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν : n.Partition,
        spechtKroneckerCoeff lam μ ν *
          diagramKostkaNumber (YoungDiagram.ofPartition lam)
            (Finsupp.mapDomain (fun x ↦ (Fintype.equivFin σ x : ℕ))
              (Finsupp.equivFunOnFinite.symm u)) *
          diagramKostkaNumber (YoungDiagram.ofPartition μ)
            (Finsupp.mapDomain (fun y ↦ (Fintype.equivFin τ y : ℕ))
              (Finsupp.equivFunOnFinite.symm v)) *
          diagramKostkaNumber (YoungDiagram.ofPartition ν)
            (Finsupp.mapDomain (fun z ↦ (Fintype.equivFin υ z : ℕ))
              (Finsupp.equivFunOnFinite.symm w)) := by
  let x : σ → MvPolynomial (σ ⊕ τ ⊕ υ) ℕ := X ∘ Sum.inl
  let y : τ → MvPolynomial (σ ⊕ τ ⊕ υ) ℕ := X ∘ (Sum.inr ∘ Sum.inl)
  let z : υ → MvPolynomial (σ ⊕ τ ⊕ υ) ℕ := X ∘ (Sum.inr ∘ Sum.inr)
  have htc := congrArg (fun p : MvPolynomial (σ ⊕ τ ⊕ υ) ℕ ↦ p.coeff (tripleExponent u v w))
    (sum_spechtKroneckerCoeff_mul_aeval_schurPoly (R := ℕ) x y z n)
  rw [coeff_triple_sum_schurPoly] at htc
  have hrhs : (aeval (fun p : σ × τ × υ ↦ x p.1 * y p.2.1 * z p.2.2)
      (hsymm (σ × τ × υ) ℕ n)).coeff (tripleExponent u v w) = (contingencyArrays3D u v w).card := by
    rw [hsymm_eq_sum_piAntidiag, map_sum, coeff_sum, contingencyArrays3D_def, hu,
      Finset.card_filter]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp only [map_prod, map_pow, aeval_X, x, y, z, Function.comp_apply]
    rw [prod_triple_X_pow_eq_monomial, coeff_monomial]
    simp only [tripleExponent_eq_iff]
  exact hrhs.symm.trans htc.symm

/-- **3D contingency-array identity for partition marginals**: for partitions $\alpha, \beta, \gamma
\vdash n$ with at most $|\sigma|, |\tau|, |\upsilon|$ parts, the number of 3D contingency arrays
with marginals `partWeight σ α`, `partWeight τ β`, `partWeight υ γ` equals
$\sum_{\lambda, \mu, \nu \vdash n} g_{\lambda, \mu, \nu}\, K_{\lambda \alpha}\, K_{\mu \beta}\,
K_{\nu \gamma}$. -/
theorem card_contingencyArrays3D_partWeight_eq_sum
    {σ τ υ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype υ] [DecidableEq υ] {n : ℕ} (α β γ : n.Partition)
    (hα : α.parts.card ≤ Fintype.card σ)
    (hβ : β.parts.card ≤ Fintype.card τ)
    (hγ : γ.parts.card ≤ Fintype.card υ) :
    (contingencyArrays3D (partWeight σ α) (partWeight τ β) (partWeight υ γ)).card =
      ∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν : n.Partition,
        spechtKroneckerCoeff lam μ ν *
          kostkaNumber lam α * kostkaNumber μ β * kostkaNumber ν γ := by
  have hsumα : ∑ i : σ, partWeight σ α i = n := by
    rw [← Finsupp.degree_eq_sum, degree_partWeight α hα]
  rw [card_contingencyArrays3D_eq_sum_diagramKostkaNumber _ _ _ hsumα]
  refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [diagramKostkaNumber_mapDomain_partWeight lam α hα,
    diagramKostkaNumber_mapDomain_partWeight μ β hβ,
    diagramKostkaNumber_mapDomain_partWeight ν γ hγ]

/-- **Uniform-marginal 3D contingency-array identity**: the number of $k \times k \times k$
nonnegative integer arrays whose 2D slice sums all equal $a$ is
$\sum_{\lambda, \mu, \nu \vdash a k} g_{\lambda, \mu, \nu}\, K_{\lambda, (a^k)}\,
K_{\mu, (a^k)}\, K_{\nu, (a^k)}$. -/
theorem card_contingencyArray_eq_sum_spechtKroneckerCoeff_mul_kostkaNumber (a k : ℕ) :
    (contingencyArrays3D (fun _ : Fin k ↦ a) (fun _ : Fin k ↦ a) (fun _ : Fin k ↦ a)).card =
      ∑ lam : (a * k).Partition, ∑ μ : (a * k).Partition, ∑ ν : (a * k).Partition,
        spechtKroneckerCoeff lam μ ν *
          kostkaNumber lam (rectPart a k) *
          kostkaNumber μ (rectPart a k) *
          kostkaNumber ν (rectPart a k) := by
  have hpw : (partWeight (Fin k) (rectPart a k) : Fin k → ℕ) = fun _ : Fin k ↦ a :=
    funext (partWeight_rectPart a k)
  have hcard : (rectPart a k).parts.card ≤ Fintype.card (Fin k) := by
    rw [Fintype.card_fin, rectPart_parts]; split_ifs <;> simp
  rw [← hpw]
  exact card_contingencyArrays3D_partWeight_eq_sum (rectPart a k) (rectPart a k) (rectPart a k)
    hcard hcard hcard

/-- **General 3D binary contingency-array identity**: the number of subsets $S \subseteq
\sigma \times \tau \times \upsilon$ with 2D slice counts `u`, `v`, `w` (`∑ i, u i = n`) equals
$\sum_{\lambda, \mu, \nu \vdash n} g_{\lambda, \mu, \nu'}\, K_{\lambda, u}\, K_{\mu, v}\,
K_{\nu, w}$. -/
theorem card_binaryContingencyArrays3D_eq_sum_diagramKostkaNumber
    {σ τ υ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype υ] [DecidableEq υ] {n : ℕ} (u : σ → ℕ) (v : τ → ℕ) (w : υ → ℕ)
    (hu : ∑ i, u i = n) :
    (binaryContingencyArrays3D u v w).card =
      ∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν : n.Partition,
        spechtKroneckerCoeff lam μ ν.conjugate *
          diagramKostkaNumber (YoungDiagram.ofPartition lam)
            (Finsupp.mapDomain (fun x ↦ (Fintype.equivFin σ x : ℕ))
              (Finsupp.equivFunOnFinite.symm u)) *
          diagramKostkaNumber (YoungDiagram.ofPartition μ)
            (Finsupp.mapDomain (fun y ↦ (Fintype.equivFin τ y : ℕ))
              (Finsupp.equivFunOnFinite.symm v)) *
          diagramKostkaNumber (YoungDiagram.ofPartition ν)
            (Finsupp.mapDomain (fun z ↦ (Fintype.equivFin υ z : ℕ))
              (Finsupp.equivFunOnFinite.symm w)) := by
  let x : σ → MvPolynomial (σ ⊕ τ ⊕ υ) ℕ := X ∘ Sum.inl
  let y : τ → MvPolynomial (σ ⊕ τ ⊕ υ) ℕ := X ∘ (Sum.inr ∘ Sum.inl)
  let z : υ → MvPolynomial (σ ⊕ τ ⊕ υ) ℕ := X ∘ (Sum.inr ∘ Sum.inr)
  have htc := congrArg (fun p : MvPolynomial (σ ⊕ τ ⊕ υ) ℕ ↦ p.coeff (tripleExponent u v w))
    (sum_spechtKroneckerCoeff_conjugate_mul_aeval_schurPoly (R := ℕ) x y z n)
  rw [coeff_triple_sum_schurPoly (fun lam μ ν ↦ spechtKroneckerCoeff lam μ ν.conjugate)] at htc
  have hrhs : (aeval (fun p : σ × τ × υ ↦ x p.1 * y p.2.1 * z p.2.2)
      (esymm (σ × τ × υ) ℕ n)).coeff (tripleExponent u v w) =
      (binaryContingencyArrays3D u v w).card := by
    rw [esymm, map_sum, coeff_sum, binaryContingencyArrays3D_def, hu, Finset.card_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    let ind : σ × τ × υ → ℕ := fun p ↦ if p ∈ S then 1 else 0
    have hprod : aeval (fun p : σ × τ × υ ↦ x p.1 * y p.2.1 * z p.2.2)
        (∏ p ∈ S, (X p : MvPolynomial (σ × τ × υ) ℕ)) =
        ∏ p : σ × τ × υ,
          ((X (Sum.inl p.1) : MvPolynomial (σ ⊕ τ ⊕ υ) ℕ) *
            X (Sum.inr (Sum.inl p.2.1)) * X (Sum.inr (Sum.inr p.2.2))) ^ ind p := by
      rw [map_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
      have hf1 : (Finset.univ.filter (· ∈ S)) = S := by ext p; simp
      have hf2 : ∏ p ∈ Finset.univ.filter (· ∉ S),
          ((X (Sum.inl p.1) : MvPolynomial (σ ⊕ τ ⊕ υ) ℕ) *
            X (Sum.inr (Sum.inl p.2.1)) * X (Sum.inr (Sum.inr p.2.2))) ^ ind p = 1 :=
        Finset.prod_eq_one fun p hp ↦ by simp [ind, (Finset.mem_filter.mp hp).2]
      rw [hf1, hf2, mul_one]
      exact Finset.prod_congr rfl fun p hp ↦ by simp [ind, hp, x, y, z]
    have hcard_eq (P : σ × τ × υ → Prop) [DecidablePred P] :
        #{p ∈ S | P p} = ∑ p : σ × τ × υ, if P p then ind p else 0 := by
      rw [Finset.card_filter]
      refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ by
        by_cases hP : P p <;> simp [ind, hp, hP])
      exact Finset.sum_congr rfl fun p hp ↦ by by_cases hP : P p <;> simp [ind, hp, hP]
    have hsum1 (i : σ) : ∑ j : τ, ∑ k : υ, ind (i, j, k) = #{p ∈ S | p.1 = i} := by
      rw [hcard_eq, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      symm
      rw [Finset.sum_eq_single i (fun a _ hne ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ ite_eq_right hne) (fun hm ↦ absurd (Finset.mem_univ i) hm)]
      simp
    have hsum2 (j : τ) : ∑ i : σ, ∑ k : υ, ind (i, j, k) = #{p ∈ S | p.2.1 = j} := by
      rw [hcard_eq, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      symm
      rw [Finset.sum_eq_single j (fun b _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right hne)
        (fun hm ↦ absurd (Finset.mem_univ j) hm)]
      simp
    have hsum3 (k : υ) : ∑ i : σ, ∑ j : τ, ind (i, j, k) = #{p ∈ S | p.2.2 = k} := by
      rw [hcard_eq, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      symm
      rw [Finset.sum_eq_single k (fun c _ hne ↦ ite_eq_right hne)
        (fun hm ↦ absurd (Finset.mem_univ k) hm)]
      simp
    rw [hprod, prod_triple_X_pow_eq_monomial, coeff_monomial]
    simp only [tripleExponent_eq_iff, hsum1, hsum2, hsum3]
  exact hrhs.symm.trans htc.symm

/-- **3D binary contingency-array identity for partition marginals**: for partitions
$\alpha, \beta, \gamma \vdash n$ with at most $|\sigma|, |\tau|, |\upsilon|$ parts,
the number of binary 3D contingency arrays with marginals `partWeight σ α`, `partWeight τ β`,
`partWeight υ γ` equals
$\sum_{\lambda, \mu, \nu \vdash n} g_{\lambda, \mu, \nu'}\, K_{\lambda \alpha}\, K_{\mu \beta}\,
K_{\nu \gamma}$. -/
theorem card_binaryContingencyArrays3D_partWeight_eq_sum
    {σ τ υ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype υ] [DecidableEq υ] {n : ℕ} (α β γ : n.Partition)
    (hα : α.parts.card ≤ Fintype.card σ)
    (hβ : β.parts.card ≤ Fintype.card τ)
    (hγ : γ.parts.card ≤ Fintype.card υ) :
    (binaryContingencyArrays3D (partWeight σ α) (partWeight τ β) (partWeight υ γ)).card =
      ∑ lam : n.Partition, ∑ μ : n.Partition, ∑ ν : n.Partition,
        spechtKroneckerCoeff lam μ ν.conjugate *
          kostkaNumber lam α * kostkaNumber μ β * kostkaNumber ν γ := by
  have hsumα : ∑ i : σ, partWeight σ α i = n := by
    rw [← Finsupp.degree_eq_sum, degree_partWeight α hα]
  rw [card_binaryContingencyArrays3D_eq_sum_diagramKostkaNumber _ _ _ hsumα]
  refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [diagramKostkaNumber_mapDomain_partWeight lam α hα,
    diagramKostkaNumber_mapDomain_partWeight μ β hβ,
    diagramKostkaNumber_mapDomain_partWeight ν γ hγ]

end ContingencyArrays

/-! ### Part 4: Block-permutation branching and Littlewood's identity -/

section LittlewoodIdentity

/-- **Block-permutation Specht character branching**: evaluating $\chi^\lambda$ on a block
permutation `Equiv.Perm.finSumPerm σ τ` expands via Littlewood–Richardson coefficients as
$\chi^\lambda(\sigma \oplus \tau) = \sum_{\theta \vdash a} \sum_{\eta \vdash b}
c^\lambda_{\theta \eta}\, \chi^\theta(\sigma)\, \chi^\eta(\tau)$. -/
theorem spechtChar_finSumPerm {a b : ℕ} (lam : (a + b).Partition)
    (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    spechtChar lam (Equiv.Perm.finSumPerm σ τ) =
      ∑ θ : a.Partition, ∑ η : b.Partition,
        (littlewoodRichardsonCoeff θ η lam : ℤ) * spechtChar θ σ * spechtChar η τ := by
  set ρ : a.Partition := (partitionEquivConjClasses a).symm (ConjClasses.mk σ)
  set ζ : b.Partition := (partitionEquivConjClasses b).symm (ConjClasses.mk τ)
  have hpart : (partitionEquivConjClasses (a + b)).symm
      (ConjClasses.mk (Equiv.Perm.finSumPerm σ τ)) = PaperLib.Nat.Partition.add ρ ζ := by
    apply Nat.Partition.ext
    rw [parts_partitionEquivConjClasses_symm_mk, Equiv.Perm.parts_partition_finSumPerm,
      PaperLib.Nat.Partition.add_parts, parts_partitionEquivConjClasses_symm_mk,
      parts_partitionEquivConjClasses_symm_mk]
  rw [spechtChar_eq_value lam, hpart,
    PaperLib.RepresentationTheory.SymmetricGroup.spechtCharValue_add]
  refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
  rw [littlewoodRichardsonCoeff_def, spechtChar_eq_value θ σ, spechtChar_eq_value η τ]

private theorem ratCast_spechtKroneckerCoeff_eq_avg {m : ℕ} (p q r : m.Partition) :
    (m.factorial : ℚ)⁻¹ * ∑ π : Equiv.Perm (Fin m),
      (spechtChar p π : ℚ) * (spechtChar q π : ℚ) * (spechtChar r π : ℚ) =
      (spechtKroneckerCoeff p q r : ℚ) := by
  have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hc := congrArg (Int.cast : ℤ → ℚ)
    (factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar p q r)
  push_cast at hc
  rw [← hc, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]

private theorem sum_finSumPerm_spechtChar_quad {a b : ℕ}
    (lam ν : (a + b).Partition) (α : a.Partition) (β : b.Partition) :
    ((a.factorial : ℚ) * (b.factorial : ℚ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin a), ∑ τ : Equiv.Perm (Fin b),
          (spechtChar α σ : ℚ) * (spechtChar β τ : ℚ) *
            (spechtChar lam (Equiv.Perm.finSumPerm σ τ) : ℚ) *
            (spechtChar ν (Equiv.Perm.finSumPerm σ τ) : ℚ) =
      ((∑ θ : a.Partition, ∑ η : b.Partition, ∑ γ : a.Partition, ∑ ξ : b.Partition,
        littlewoodRichardsonCoeff θ η lam * littlewoodRichardsonCoeff γ ξ ν *
          spechtKroneckerCoeff θ α γ * spechtKroneckerCoeff η β ξ : ℕ) : ℚ) := by
  have hbr (p : (a + b).Partition) (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
      (spechtChar p (Equiv.Perm.finSumPerm σ τ) : ℚ) =
        ∑ θ : a.Partition, ∑ η : b.Partition,
          (littlewoodRichardsonCoeff θ η p : ℚ) *
            (spechtChar θ σ : ℚ) * (spechtChar η τ : ℚ) := by
    have hc := congrArg (Int.cast : ℤ → ℚ) (spechtChar_finSumPerm p σ τ)
    push_cast at hc; exact hc
  let T (x : Equiv.Perm (Fin a) × Equiv.Perm (Fin b))
      (q : (a.Partition × b.Partition) × (a.Partition × b.Partition)) : ℚ :=
    (littlewoodRichardsonCoeff q.1.1 q.1.2 lam : ℚ) *
      (littlewoodRichardsonCoeff q.2.1 q.2.2 ν : ℚ) *
      ((spechtChar q.1.1 x.1 : ℚ) * (spechtChar α x.1 : ℚ) * (spechtChar q.2.1 x.1 : ℚ)) *
      ((spechtChar q.1.2 x.2 : ℚ) * (spechtChar β x.2 : ℚ) * (spechtChar q.2.2 x.2 : ℚ))
  have hL : ∑ σ : Equiv.Perm (Fin a), ∑ τ : Equiv.Perm (Fin b),
      (spechtChar α σ : ℚ) * (spechtChar β τ : ℚ) *
        (spechtChar lam (Equiv.Perm.finSumPerm σ τ) : ℚ) *
        (spechtChar ν (Equiv.Perm.finSumPerm σ τ) : ℚ) =
      ∑ x : Equiv.Perm (Fin a) × Equiv.Perm (Fin b),
        ∑ q : (a.Partition × b.Partition) × (a.Partition × b.Partition), T x q := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [hbr lam, hbr ν]
    have h1 : (spechtChar α σ : ℚ) * (spechtChar β τ : ℚ) *
          (∑ θ : a.Partition, ∑ η : b.Partition,
            (littlewoodRichardsonCoeff θ η lam : ℚ) * (spechtChar θ σ : ℚ) *
              (spechtChar η τ : ℚ)) =
        ∑ θ : a.Partition, ∑ η : b.Partition,
          (spechtChar α σ : ℚ) * (spechtChar β τ : ℚ) *
            ((littlewoodRichardsonCoeff θ η lam : ℚ) * (spechtChar θ σ : ℚ) *
              (spechtChar η τ : ℚ)) := by simp_rw [Finset.mul_sum]
    rw [h1, Finset.sum_mul]; simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun η _ ↦ ?_; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun ξ _ ↦ by dsimp only [T]; ring
  rw [hL, Finset.sum_comm, mul_inv]
  simp only [Fintype.sum_prod_type, Nat.cast_sum]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ← ratCast_spechtKroneckerCoeff_eq_avg θ α γ,
    ← ratCast_spechtKroneckerCoeff_eq_avg η β ξ]
  have hmid : (littlewoodRichardsonCoeff θ η lam : ℚ) * (littlewoodRichardsonCoeff γ ξ ν : ℚ) *
        ((a.factorial : ℚ)⁻¹ * ∑ σ : Equiv.Perm (Fin a),
          (spechtChar θ σ : ℚ) * (spechtChar α σ : ℚ) * (spechtChar γ σ : ℚ)) =
      ∑ σ : Equiv.Perm (Fin a), (littlewoodRichardsonCoeff θ η lam : ℚ) *
        (littlewoodRichardsonCoeff γ ξ ν : ℚ) * ((a.factorial : ℚ)⁻¹ *
          ((spechtChar θ σ : ℚ) * (spechtChar α σ : ℚ) * (spechtChar γ σ : ℚ))) := by
    simp_rw [Finset.mul_sum]
  rw [hmid, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ ↦ by dsimp only [T]; ring

/-- **Littlewood's identity**: for $a, b \in \mathbb{N}$, $\lambda, \nu \vdash a + b$,
$\alpha \vdash a$, and $\beta \vdash b$,
$\sum_{\kappa \vdash a + b} c^\kappa_{\alpha \beta}\, g_{\lambda, \kappa, \nu} =
\sum_{\theta, \gamma \vdash a} \sum_{\eta, \xi \vdash b}
c^\lambda_{\theta \eta}\, c^\nu_{\gamma \xi}\, g_{\theta, \alpha, \gamma}\,
g_{\eta, \beta, \xi}$. -/
theorem sum_littlewoodRichardsonCoeff_mul_spechtKroneckerCoeff {a b : ℕ}
    (lam ν : (a + b).Partition) (α : a.Partition) (β : b.Partition) :
    ∑ κ : (a + b).Partition,
        littlewoodRichardsonCoeff α β κ * spechtKroneckerCoeff lam κ ν =
      ∑ θ : a.Partition, ∑ η : b.Partition, ∑ γ : a.Partition, ∑ ξ : b.Partition,
        littlewoodRichardsonCoeff θ η lam * littlewoodRichardsonCoeff γ ξ ν *
          spechtKroneckerCoeff θ α γ * spechtKroneckerCoeff η β ξ := by
  classical
  have hG : IsUnit (Nat.card (Equiv.Perm (Fin (a + b))) : ℚ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let f : ClassFunction ℚ (Equiv.Perm.finBlockSubgroup a b) :=
    ClassFunction.comap (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom
      (ClassFunction.externalProd
        (ClassFunction.ofFDRep (spechtModule (R := ℚ) α))
        (ClassFunction.ofFDRep (spechtModule (R := ℚ) β)))
  let h : ClassFunction ℚ (Equiv.Perm (Fin (a + b))) :=
    ClassFunction.ofFDRep (spechtModule (R := ℚ) lam) *
      ClassFunction.ofFDRep (spechtModule (R := ℚ) ν)
  have hrec := frobenius_reciprocity_classFunction (k := ℚ) hG f h
  have hh (g : Equiv.Perm (Fin (a + b))) :
      h.1 g⁻¹ = (spechtChar lam g : ℚ) * (spechtChar ν g : ℚ) := by
    rw [ClassFunction.coe_mul, Pi.mul_apply, ClassFunction.ofFDRep_apply,
      ClassFunction.ofFDRep_apply, ← spechtChar_cast, ← spechtChar_cast,
      spechtChar_inv, spechtChar_inv]
  have hlhs : ((a + b).factorial : ℚ)⁻¹ *
      ∑ g : Equiv.Perm (Fin (a + b)),
        Subgroup.indClassFun (Equiv.Perm.finBlockSubgroup a b) f.1 g * h.1 g⁻¹ =
      ((∑ κ : (a + b).Partition,
        littlewoodRichardsonCoeff α β κ * spechtKroneckerCoeff lam κ ν : ℕ) : ℚ) := by
    have hind (g : Equiv.Perm (Fin (a + b))) :
        Subgroup.indClassFun (Equiv.Perm.finBlockSubgroup a b) f.1 g =
          ∑ κ : (a + b).Partition,
            (littlewoodRichardsonCoeff α β κ : ℚ) * (spechtChar κ g : ℚ) := by
      have hout := congrArg (fun c : ClassFunction ℚ (Equiv.Perm (Fin (a + b))) ↦ c.1 g)
        (outerIndProd_spechtModule_eq_sum α β)
      rw [ClassFunction.outerIndProd_apply, Submodule.coe_sum, Finset.sum_apply] at hout
      exact hout.trans (Finset.sum_congr rfl fun κ _ ↦ by
        rw [Submodule.coe_smul_of_tower, Pi.smul_apply, ClassFunction.ofFDRep_apply,
          nsmul_eq_mul, ← spechtChar_cast])
    simp_rw [hind, hh, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [Nat.cast_mul, ← ratCast_spechtKroneckerCoeff_eq_avg lam κ ν,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  have hreidx : ∑ s : Equiv.Perm.finBlockSubgroup a b,
      f.1 s * h.1 ((s : Equiv.Perm (Fin (a + b)))⁻¹) =
      ∑ σ : Equiv.Perm (Fin a), ∑ τ : Equiv.Perm (Fin b),
        (spechtChar α σ : ℚ) * (spechtChar β τ : ℚ) *
          (spechtChar lam (Equiv.Perm.finSumPerm σ τ) : ℚ) *
          (spechtChar ν (Equiv.Perm.finSumPerm σ τ) : ℚ) := by
    rw [← Fintype.sum_equiv (Equiv.Perm.finSumPermRangeEquiv a b).toEquiv
      (fun p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) ↦
        (spechtChar α p.1 : ℚ) * (spechtChar β p.2 : ℚ) *
          (spechtChar lam (Equiv.Perm.finSumPerm p.1 p.2) : ℚ) *
          (spechtChar ν (Equiv.Perm.finSumPerm p.1 p.2) : ℚ))
      (fun s : Equiv.Perm.finBlockSubgroup a b ↦
        f.1 s * h.1 ((s : Equiv.Perm (Fin (a + b)))⁻¹))
      (fun p ↦ by
        rw [hh]
        have hinv : (Equiv.Perm.finSumPermRangeEquiv a b).symm
            ((Equiv.Perm.finSumPermRangeEquiv a b).toEquiv p) = p :=
          (Equiv.Perm.finSumPermRangeEquiv a b).symm_apply_apply p
        have hcoe : (((Equiv.Perm.finSumPermRangeEquiv a b).toEquiv p :
            Equiv.Perm.finBlockSubgroup a b) : Equiv.Perm (Fin (a + b))) =
            Equiv.Perm.finSumPerm p.1 p.2 :=
          Equiv.Perm.coe_finSumPermRangeEquiv_apply a b p
        have hf : f.1 ((Equiv.Perm.finSumPermRangeEquiv a b).toEquiv p) =
            (spechtChar α p.1 : ℚ) * (spechtChar β p.2 : ℚ) := by
          simp only [f, ClassFunction.comap_apply, MulEquiv.toMonoidHom_eq_coe,
            MonoidHom.coe_ofClass, hinv, ClassFunction.externalProd_apply,
            ClassFunction.ofFDRep_apply, ← spechtChar_cast]
        rw [hf, hcoe]; ring), Fintype.sum_prod_type]
  rw [Nat.card_perm, Nat.card_fin, Equiv.Perm.natCard_finBlockSubgroup, Nat.cast_mul,
    hlhs, hreidx, sum_finSumPerm_spechtChar_quad] at hrec
  exact_mod_cast hrec

end LittlewoodIdentity

/-! ### Part 5: Contingency-table and transposed Kronecker bounds -/

section KroneckerBounds

private theorem single_le_triple_sum {α : Type*} [Fintype α] (f : α → α → α → ℕ) (a b c : α) :
    f a b c ≤ ∑ x : α, ∑ y : α, ∑ z : α, f x y z := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun x ↦ ∑ y, ∑ z, f x y z)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))
  refine le_trans ?_ (Finset.single_le_sum (f := fun y ↦ ∑ z, f a y z)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b))
  exact Finset.single_le_sum (f := fun z ↦ f a b z)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)

private theorem spechtKroneckerCoeff_le_card_piAntidiag {n a b c : ℕ} {lam μ ν : n.Partition}
    (ha : lam.parts.card ≤ a) (hb : μ.parts.card ≤ b) (hc : ν.parts.card ≤ c) :
    spechtKroneckerCoeff lam μ ν ≤
      (Finset.piAntidiag (Finset.univ : Finset (Fin a × Fin b × Fin c)) n).card := by
  have h1 : spechtKroneckerCoeff lam μ ν ≤
      (contingencyArrays3D (partWeight (Fin a) lam) (partWeight (Fin b) μ)
        (partWeight (Fin c) ν)).card := by
    rw [card_contingencyArrays3D_partWeight_eq_sum lam μ ν
      (by simpa [Fintype.card_fin] using ha)
      (by simpa [Fintype.card_fin] using hb)
      (by simpa [Fintype.card_fin] using hc)]
    simpa only [kostkaNumber_self, mul_one] using
      single_le_triple_sum (fun lam' μ' ν' ↦ spechtKroneckerCoeff lam' μ' ν' *
        kostkaNumber lam' lam * kostkaNumber μ' μ * kostkaNumber ν' ν) lam μ ν
  have hsum : ∑ i : Fin a, partWeight (Fin a) lam i = n := by
    rw [← Finsupp.degree_eq_sum, degree_partWeight lam (by simpa [Fintype.card_fin] using ha)]
  refine h1.trans (Finset.card_le_card fun A hA ↦ Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦
    Finset.mem_univ _⟩)
  rw [Fintype.sum_prod_type, ← hsum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Fintype.sum_prod_type, (mem_contingencyArrays3D_iff.mp hA).1 i]

/-- **Binomial contingency-table upper bound for Kronecker coefficients**:
if $\ell(\lambda) \le a$, $\ell(\mu) \le b$, $\ell(\nu) \le c$, and $1 \le a b c$, then
$g_{\lambda, \mu, \nu} \le \binom{n + a b c - 1}{a b c - 1}$. -/
theorem spechtKroneckerCoeff_le_choose {n a b c : ℕ} {lam μ ν : n.Partition}
    (ha : lam.parts.card ≤ a) (hb : μ.parts.card ≤ b) (hc : ν.parts.card ≤ c)
    (habc : 1 ≤ a * b * c) :
    spechtKroneckerCoeff lam μ ν ≤ (n + a * b * c - 1).choose (a * b * c - 1) := by
  have hcard : (Finset.piAntidiag (Finset.univ : Finset (Fin a × Fin b × Fin c)) n).card =
      (n + a * b * c - 1).choose (a * b * c - 1) := by
    have hfin : (Finset.piAntidiag (Finset.univ : Finset (Fin a × Fin b × Fin c)) n).card =
        (Finset.finsuppAntidiag (Finset.univ : Finset (Fin a × Fin b × Fin c)) n).card := by
      rw [Finset.finsuppAntidiag, Finset.card_map, Finset.card_attach]
    rw [hfin, Finset.card_finsuppAntidiag_nat_eq_choose]
    have hsz : #(Finset.univ : Finset (Fin a × Fin b × Fin c)) = a * b * c := by
      simp [mul_assoc]
    rw [hsz, add_comm (a * b * c) n]
    have hsym := Nat.choose_symm (show n ≤ n + a * b * c - 1 by omega)
    rw [show n + a * b * c - 1 - n = a * b * c - 1 by omega] at hsym
    exact hsym.symm
  exact (spechtKroneckerCoeff_le_card_piAntidiag ha hb hc).trans_eq hcard

/-- **Unconditional binomial upper bound for Kronecker coefficients**:
if $\ell(\lambda) \le a$, $\ell(\mu) \le b$, and $\ell(\nu) \le c$, then
$g_{\lambda, \mu, \nu} \le \binom{n + a b c}{a b c}$. -/
theorem spechtKroneckerCoeff_le_choose_add {n a b c : ℕ} {lam μ ν : n.Partition}
    (ha : lam.parts.card ≤ a) (hb : μ.parts.card ≤ b) (hc : ν.parts.card ≤ c) :
    spechtKroneckerCoeff lam μ ν ≤ (n + a * b * c).choose (a * b * c) := by
  rcases Nat.eq_zero_or_pos (a * b * c) with h0 | hpos
  · have hzero_n (p : n.Partition) (hp : p.parts.card = 0) : n = 0 := by
      have hsum := p.parts_sum
      rw [Multiset.card_eq_zero.mp hp, Multiset.sum_zero] at hsum
      exact hsum.symm
    have hn0 : n = 0 := by
      rcases mul_eq_zero.mp h0 with hab | rfl
      · rcases mul_eq_zero.mp hab with rfl | rfl
        · exact hzero_n lam (Nat.eq_zero_of_le_zero ha)
        · exact hzero_n μ (Nat.eq_zero_of_le_zero hb)
      · exact hzero_n ν (Nat.eq_zero_of_le_zero hc)
    subst hn0
    rw [h0, add_zero, Nat.choose_zero_right]
    have h1 := spechtKroneckerCoeff_sq_le_factorial lam μ ν
    rw [Nat.factorial_zero] at h1
    nlinarith
  · refine (spechtKroneckerCoeff_le_choose ha hb hc hpos).trans ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hm, show n + (m + 1) - 1 = n + m by omega, show m + 1 - 1 = m by omega,
      show n + (m + 1) = (n + m) + 1 by omega, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _

/-- **Pak–Panova real product bound (general length-bound form)**: for $1 \le n$,
$1 \le a b c$, and partitions $\lambda, \mu, \nu \vdash n$ with $\ell(\lambda) \le a$,
$\ell(\mu) \le b$, $\ell(\nu) \le c$,
$g_{\lambda, \mu, \nu} \le (1 + a b c / n)^n (1 + n / (a b c))^{a b c}$. -/
theorem spechtKroneckerCoeff_le_real_prod_of_parts_card_le {n a b c : ℕ} (hn : 1 ≤ n)
    (habc : 1 ≤ a * b * c) {lam μ ν : n.Partition}
    (ha : lam.parts.card ≤ a) (hb : μ.parts.card ≤ b) (hc : ν.parts.card ≤ c) :
    (spechtKroneckerCoeff lam μ ν : ℝ) ≤
      (1 + ((a * b * c : ℕ) : ℝ) / n) ^ n * (1 + (n : ℝ) / (a * b * c : ℕ)) ^ (a * b * c) := by
  set M : ℕ := a * b * c
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast habc
  have hsum_pos : (0 : ℝ) < (n : ℝ) + (M : ℝ) := add_pos hn_pos hM_pos
  have h1 : (spechtKroneckerCoeff lam μ ν : ℝ) ≤ ((n + M).choose M : ℝ) := by
    exact_mod_cast spechtKroneckerCoeff_le_choose_add ha hb hc
  let p : ℝ := (n : ℝ) / ((n : ℝ) + (M : ℝ))
  let q : ℝ := (M : ℝ) / ((n : ℝ) + (M : ℝ))
  have hpq : p + q = 1 := by dsimp only [p, q]; rw [← add_div, div_self hsum_pos.ne']
  have hbinom : ((n + M).choose n : ℝ) * (p ^ n * q ^ M) ≤ 1 := by
    have hpow := add_pow p q (n + M)
    rw [hpq, one_pow] at hpow
    have hsingle := Finset.single_le_sum
      (f := fun k ↦ p ^ k * q ^ (n + M - k) * ((n + M).choose k : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by omega : n < n + M + 1))
    rw [Nat.add_sub_cancel_left] at hsingle
    linarith
  have hchoose_sym : (n + M).choose M = (n + M).choose n := by
    rw [← Nat.choose_symm (Nat.le_add_right n M), Nat.add_sub_cancel_left]
  have hinvp : p⁻¹ = 1 + (M : ℝ) / (n : ℝ) := by
    dsimp only [p]; rw [inv_div, add_div, div_self hn_pos.ne']
  have hinvq : q⁻¹ = 1 + (n : ℝ) / (M : ℝ) := by
    dsimp only [q]; rw [inv_div, add_div, div_self hM_pos.ne', add_comm]
  refine h1.trans ?_
  rw [hchoose_sym, ← hinvp, ← hinvq, inv_pow, inv_pow, ← mul_inv, ← one_div, le_div_iff₀
    (mul_pos (pow_pos (div_pos hn_pos hsum_pos) _) (pow_pos (div_pos hM_pos hsum_pos) _))]
  exact hbinom

/-- **Pak–Panova real product bound**: for $1 \le n$ and partitions $\lambda, \mu, \nu \vdash n$
with lengths $l = \ell(\lambda)$, $m = \ell(\mu)$, $r = \ell(\nu)$,
$g_{\lambda, \mu, \nu} \le (1 + l m r / n)^n (1 + n / (l m r))^{l m r}$. -/
theorem spechtKroneckerCoeff_le_real_prod {n : ℕ} (hn : 1 ≤ n) (lam μ ν : n.Partition) :
    (spechtKroneckerCoeff lam μ ν : ℝ) ≤
      (1 + ((lam.parts.card * μ.parts.card * ν.parts.card : ℕ) : ℝ) / n) ^ n *
        (1 + (n : ℝ) / (lam.parts.card * μ.parts.card * ν.parts.card : ℕ)) ^
          (lam.parts.card * μ.parts.card * ν.parts.card) := by
  have hpos (p : n.Partition) : 1 ≤ p.parts.card := by
    by_contra hlt
    have hzero : p.parts = 0 := Multiset.card_eq_zero.mp (by omega)
    have hsum := p.parts_sum
    rw [hzero, Multiset.sum_zero] at hsum
    omega
  exact spechtKroneckerCoeff_le_real_prod_of_parts_card_le hn
    (Nat.mul_pos (Nat.mul_pos (hpos lam) (hpos μ)) (hpos ν)) le_rfl le_rfl le_rfl

/-- **Binomial upper bound for transposed Kronecker coefficients**:
if $\ell(\lambda) \le a$, $\ell(\mu) \le b$, and $\ell(\nu) \le c$, then
$g_{\lambda, \mu, \nu'} \le \binom{a b c}{n}$. -/
theorem spechtKroneckerCoeff_conjugate_le_choose {n a b c : ℕ} {lam μ ν : n.Partition}
    (ha : lam.parts.card ≤ a) (hb : μ.parts.card ≤ b) (hc : ν.parts.card ≤ c) :
    spechtKroneckerCoeff lam μ ν.conjugate ≤ (a * b * c).choose n := by
  have h1 : spechtKroneckerCoeff lam μ ν.conjugate ≤
      (binaryContingencyArrays3D (partWeight (Fin a) lam) (partWeight (Fin b) μ)
        (partWeight (Fin c) ν)).card := by
    rw [card_binaryContingencyArrays3D_partWeight_eq_sum lam μ ν
      (by simpa [Fintype.card_fin] using ha)
      (by simpa [Fintype.card_fin] using hb)
      (by simpa [Fintype.card_fin] using hc)]
    simpa only [kostkaNumber_self, mul_one] using
      single_le_triple_sum (fun lam' μ' ν' ↦ spechtKroneckerCoeff lam' μ' ν'.conjugate *
        kostkaNumber lam' lam * kostkaNumber μ' μ * kostkaNumber ν' ν) lam μ ν
  have hsum : ∑ i : Fin a, partWeight (Fin a) lam i = n := by
    rw [← Finsupp.degree_eq_sum, degree_partWeight lam (by simpa [Fintype.card_fin] using ha)]
  have hsub : binaryContingencyArrays3D (partWeight (Fin a) lam) (partWeight (Fin b) μ)
      (partWeight (Fin c) ν) ⊆
      Finset.powersetCard n (Finset.univ : Finset (Fin a × Fin b × Fin c)) := by
    intro S hS
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ S, ?_⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), ← hsum]
    exact Finset.sum_congr rfl fun i _ ↦ (mem_binaryContingencyArrays3D_iff.mp hS).1 i
  refine (h1.trans (Finset.card_le_card hsub)).trans_eq ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_assoc]

/-- **Vanishing of transposed Kronecker coefficients beyond the box volume**:
if $\ell(\lambda) \le a$, $\ell(\mu) \le b$, $\ell(\nu) \le c$, and $a b c < n$, then
$g_{\lambda, \mu, \nu'} = 0$. -/
theorem spechtKroneckerCoeff_conjugate_eq_zero_of_mul_lt {n a b c : ℕ} {lam μ ν : n.Partition}
    (ha : lam.parts.card ≤ a) (hb : μ.parts.card ≤ b) (hc : ν.parts.card ≤ c)
    (hlt : a * b * c < n) :
    spechtKroneckerCoeff lam μ ν.conjugate = 0 :=
  Nat.eq_zero_of_le_zero <|
    (spechtKroneckerCoeff_conjugate_le_choose ha hb hc).trans_eq (Nat.choose_eq_zero_of_lt hlt)

/-- **Exponential upper bound for transposed Kronecker coefficients**:
if $\ell(\lambda) \le a$, $\ell(\mu) \le b$, and $\ell(\nu) \le c$, then
$g_{\lambda, \mu, \nu'} \le 2^{a b c}$. -/
theorem spechtKroneckerCoeff_conjugate_le_two_pow {n a b c : ℕ} {lam μ ν : n.Partition}
    (ha : lam.parts.card ≤ a) (hb : μ.parts.card ≤ b) (hc : ν.parts.card ≤ c) :
    spechtKroneckerCoeff lam μ ν.conjugate ≤ 2 ^ (a * b * c) := by
  refine (spechtKroneckerCoeff_conjugate_le_choose ha hb hc).trans ?_
  by_cases hle : n ≤ a * b * c
  · rw [← Nat.sum_range_choose (a * b * c)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hle)]
    exact Nat.zero_le _

end KroneckerBounds
end SymmetricGroup

/-! ### Part 6: Horizontal–vertical Durfee-square split and Littlewood–Richardson positivity -/

namespace YoungDiagram

/-- The top `k` rows of a Young diagram `ν`, consisting of all cells `(i, j) ∈ ν` with `i < k`. -/
def topRows (k : ℕ) (ν : YoungDiagram) : YoungDiagram where
  cells := ν.cells.filter fun c ↦ c.1 < k
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi : i₂ ≤ i₁, hj : j₂ ≤ j₁⟩ hc
    simp only [Finset.mem_coe, Finset.mem_filter, mem_cells] at hc ⊢
    exact ⟨ν.up_left_mem hi hj hc.1, lt_of_le_of_lt hi hc.2⟩

/-- Definitional cell-set formula for `YoungDiagram.topRows`. -/
theorem topRows_def (k : ℕ) (ν : YoungDiagram) :
    (topRows k ν).cells = ν.cells.filter fun c ↦ c.1 < k := (rfl)

/-- Cell membership characterization for `YoungDiagram.topRows`. -/
@[simp, grind =] theorem mem_topRows {k : ℕ} {ν : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ topRows k ν ↔ c ∈ ν ∧ c.1 < k := by simp [← mem_cells, topRows_def]

/-- `topRows k ν` is a subdiagram of `ν`. -/
theorem topRows_le (k : ℕ) (ν : YoungDiagram) : topRows k ν ≤ ν := fun _ hc ↦
  (mem_topRows.mp hc).1

/-- Row lengths of `topRows k ν`: `ν.rowLen i` for `i < k`, and `0` for `i ≥ k`. -/
@[simp, grind =] theorem rowLen_topRows (k : ℕ) (ν : YoungDiagram) (i : ℕ) :
    (topRows k ν).rowLen i = if i < k then ν.rowLen i else 0 := by
  split_ifs with hi
  · refine le_antisymm (Nat.le_of_not_lt fun hgt ↦ ?_) (Nat.le_of_not_lt fun hlt ↦ ?_)
    · exact lt_irrefl _ (mem_iff_lt_rowLen.mp (mem_topRows.mp (mem_iff_lt_rowLen.mpr hgt)).1)
    · exact lt_irrefl _ (mem_iff_lt_rowLen.mp (mem_topRows.mpr ⟨mem_iff_lt_rowLen.mpr hlt, hi⟩))
  · exact Nat.eq_zero_of_not_pos fun hpos ↦ hi (mem_topRows.mp (mem_iff_lt_rowLen.mpr hpos)).2

/-- Column lengths of `topRows k ν`: `min (ν.colLen j) k`. -/
@[simp, grind =] theorem colLen_topRows (k : ℕ) (ν : YoungDiagram) (j : ℕ) :
    (topRows k ν).colLen j = min (ν.colLen j) k := by
  refine le_antisymm (Nat.le_of_not_lt fun hgt ↦ ?_) (Nat.le_of_not_lt fun hlt ↦ ?_)
  · obtain ⟨hν, hk⟩ := mem_topRows.mp (mem_iff_lt_colLen.mpr hgt)
    have h1 := mem_iff_lt_colLen.mp hν; dsimp only at hk; omega
  · exact lt_irrefl _ (mem_iff_lt_colLen.mp (mem_topRows.mpr
      ⟨mem_iff_lt_colLen.mpr (lt_of_lt_of_le hlt (min_le_left _ _)),
        lt_of_lt_of_le hlt (min_le_right _ _)⟩))

/-- `topRows k ν` has height at most `k`. -/
theorem colLen_zero_topRows_le (k : ℕ) (ν : YoungDiagram) : (topRows k ν).colLen 0 ≤ k := by
  rw [colLen_topRows]; exact min_le_right _ _

@[simp] theorem topRows_zero (ν : YoungDiagram) : topRows 0 ν = ⊥ := by ext ⟨i, j⟩; simp

@[simp] theorem topRows_bot (k : ℕ) : topRows k ⊥ = ⊥ := by ext ⟨i, j⟩; simp

/-- The rows of `ν` strictly below height `k` (`k, k + 1, ...`), shifted upward by `k`. -/
def bottomRows (k : ℕ) (ν : YoungDiagram) : YoungDiagram where
  cells := (Finset.range (ν.colLen 0) ×ˢ Finset.range (ν.rowLen 0)).filter
    fun c ↦ (k + c.1, c.2) ∈ ν
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi : i₂ ≤ i₁, hj : j₂ ≤ j₁⟩ hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc ⊢
    exact ⟨⟨lt_of_le_of_lt hi hc.1.1, lt_of_le_of_lt hj hc.1.2⟩,
      ν.up_left_mem (Nat.add_le_add_left hi k) hj hc.2⟩

/-- Definitional cell-set formula for `YoungDiagram.bottomRows`. -/
theorem bottomRows_def (k : ℕ) (ν : YoungDiagram) :
    (bottomRows k ν).cells =
      (Finset.range (ν.colLen 0) ×ˢ Finset.range (ν.rowLen 0)).filter
        fun c ↦ (k + c.1, c.2) ∈ ν := (rfl)

/-- Cell membership characterization for `YoungDiagram.bottomRows`. -/
@[simp, grind =] theorem mem_bottomRows {k : ℕ} {ν : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ bottomRows k ν ↔ (k + c.1, c.2) ∈ ν := by
  simp only [← mem_cells, bottomRows_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨And.right, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · have hcol := lt_colLen_zero_of_mem h; omega
  · exact (mem_iff_lt_rowLen.mp h).trans_le (ν.rowLen_anti 0 (k + c.1) (Nat.zero_le _))

/-- Row lengths of `bottomRows k ν`: row `i` equals row `k + i` of `ν`. -/
@[simp, grind =] theorem rowLen_bottomRows (k : ℕ) (ν : YoungDiagram) (i : ℕ) :
    (bottomRows k ν).rowLen i = ν.rowLen (k + i) := by
  refine le_antisymm (Nat.le_of_not_lt fun hgt ↦ ?_) (Nat.le_of_not_lt fun hlt ↦ ?_)
  · exact lt_irrefl _ (mem_iff_lt_rowLen.mp (mem_bottomRows.mp (mem_iff_lt_rowLen.mpr hgt)))
  · exact lt_irrefl _ (mem_iff_lt_rowLen.mp (mem_bottomRows.mpr (mem_iff_lt_rowLen.mpr hlt)))

/-- Column lengths of `bottomRows k ν`: column `j` has length `ν.colLen j - k`. -/
@[simp, grind =] theorem colLen_bottomRows (k : ℕ) (ν : YoungDiagram) (j : ℕ) :
    (bottomRows k ν).colLen j = ν.colLen j - k := by
  refine le_antisymm (Nat.le_of_not_lt fun hgt ↦ ?_) (Nat.le_of_not_lt fun hlt ↦ ?_)
  · have h1 := mem_iff_lt_colLen.mp (mem_bottomRows.mp (mem_iff_lt_colLen.mpr hgt))
    dsimp only at h1; omega
  · have h2 : k + (bottomRows k ν).colLen j < ν.colLen j := by omega
    exact lt_irrefl _ (mem_iff_lt_colLen.mp (mem_bottomRows.mpr (mem_iff_lt_colLen.mpr h2)))

@[simp] theorem bottomRows_zero (ν : YoungDiagram) : bottomRows 0 ν = ν := by ext ⟨i, j⟩; simp

@[simp] theorem bottomRows_bot (k : ℕ) : bottomRows k ⊥ = ⊥ := by ext ⟨i, j⟩; simp

/-- **Cell-count additivity of the row split**:
$|\mathrm{topRows}_k(\nu)| + |\mathrm{bottomRows}_k(\nu)| = |\nu|$. -/
theorem card_topRows_add_card_bottomRows (k : ℕ) (ν : YoungDiagram) :
    (topRows k ν).card + (bottomRows k ν).card = ν.card := by
  have hbot_card : (bottomRows k ν).card = (ν.cells.filter fun c ↦ ¬ c.1 < k).card := by
    refine Finset.card_bij (fun c _ ↦ (k + c.1, c.2))
      (fun c hc ↦ Finset.mem_filter.mpr
        ⟨(mem_cells _).mpr (mem_bottomRows.mp ((mem_cells _).mp hc)), by dsimp; omega⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Nat.add_left_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      (fun c hc ↦ ?_)
    obtain ⟨hcν, hge⟩ := Finset.mem_filter.mp hc
    refine ⟨(c.1 - k, c.2), (mem_cells _).mpr (mem_bottomRows.mpr ?_),
      Prod.ext (Nat.add_sub_of_le (not_lt.mp hge)) rfl⟩
    simpa [Nat.add_sub_of_le (not_lt.mp hge)] using (mem_cells _).mp hcν
  change (topRows k ν).cells.card + (bottomRows k ν).card = ν.cells.card
  rw [topRows_def, hbot_card]
  exact Finset.card_filter_add_card_filter_not (fun c : ℕ × ℕ ↦ c.1 < k)

/-- **Durfee-square width bound on `bottomRows`**: if `ν.durfee ≤ k`, then
`(bottomRows k ν).rowLen 0 ≤ k`. -/
theorem rowLen_zero_bottomRows_le_of_durfee_le {k : ℕ} {ν : YoungDiagram} (hk : ν.durfee ≤ k) :
    (bottomRows k ν).rowLen 0 ≤ k := by
  rw [rowLen_bottomRows, add_zero]
  by_contra hgt
  exact (not_lt.mpr hk) (lt_durfee_iff.mpr (mem_iff_lt_rowLen.mpr (not_le.mp hgt)))

/-- **Durfee-square transposed-height bound on `bottomRows`**: if `ν.durfee ≤ k`, then
`(bottomRows k ν).transpose.colLen 0 ≤ k`. -/
theorem colLen_zero_transpose_bottomRows_le_of_durfee_le {k : ℕ} {ν : YoungDiagram}
    (hk : ν.durfee ≤ k) : (bottomRows k ν).transpose.colLen 0 ≤ k := by
  rw [colLen_transpose]; exact rowLen_zero_bottomRows_le_of_durfee_le hk

end YoungDiagram

namespace SymmetricGroup
open TauCeti

private def durfeeSplitSkewTableau (k : ℕ) (ν : YoungDiagram) :
    SkewSemistandardYoungTableau (YoungDiagram.topRows k ν) ν where
  entry i j := if (i, j) ∈ ν ∧ k ≤ i then i - k else 0
  le := YoungDiagram.topRows_le k ν
  row_weak' := fun {i j₁ j₂} hj hnot hmem ↦ by
    have h1 : (i, j₁) ∈ ν := ν.up_left_mem le_rfl hj.le hmem
    have hki : k ≤ i := not_lt.mp fun hlt ↦ hnot (YoungDiagram.mem_topRows.mpr ⟨h1, hlt⟩)
    simp [h1, hmem, hki]
  col_strict' := fun {i₁ i₂ j} hi hnot hmem ↦ by
    have h1 : (i₁, j) ∈ ν := ν.up_left_mem hi.le le_rfl hmem
    have hki₁ : k ≤ i₁ := not_lt.mp fun hlt ↦ hnot (YoungDiagram.mem_topRows.mpr ⟨h1, hlt⟩)
    have hki₂ : k ≤ i₂ := hki₁.trans hi.le
    simp only [h1, hmem, hki₁, hki₂, and_self, ↓reduceIte]
    omega
  zeros_inner' := fun {i j} hin ↦ by simp [not_le.mpr (YoungDiagram.mem_topRows.mp hin).2]
  zeros' := fun {i j} hout ↦ by simp [hout]

/-- Explicit Littlewood–Richardson tableau of skew shape `ν / topRows k ν` and content
`bottomRows k ν`, placing entry `i - k` in every cell `(i, j) ∈ ν` with `i ≥ k`. -/
def durfeeSplitLRTableau (k : ℕ) (ν : YoungDiagram) :
    LRTableau (YoungDiagram.topRows k ν) ν (YoungDiagram.bottomRows k ν) :=
  ⟨durfeeSplitSkewTableau k ν, by
    funext m
    rw [SkewSemistandardYoungTableau.content_apply, YoungDiagram.rowLen_bottomRows,
      YoungDiagram.rowLen_eq_card]
    refine congrArg Finset.card (Finset.ext fun ⟨i, j⟩ ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells,
      YoungDiagram.mem_topRows, YoungDiagram.mem_row_iff]
    constructor
    · rintro ⟨⟨hν, hnot⟩, hent⟩
      have hki : k ≤ i := not_lt.mp fun hlt ↦ hnot ⟨hν, hlt⟩
      change (if (i, j) ∈ ν ∧ k ≤ i then i - k else 0) = m at hent
      simp only [hν, hki, and_self, ↓reduceIte] at hent
      exact ⟨hν, by omega⟩
    · rintro ⟨hν, rfl⟩
      refine ⟨⟨hν, fun h ↦ by omega⟩, ?_⟩
      change (if (k + m, j) ∈ ν ∧ k ≤ k + m then k + m - k else 0) = m
      simp [hν], by
    have hrowCount (r m : ℕ) :
        (durfeeSplitSkewTableau k ν).rowCount r m = if r = k + m then ν.rowLen (k + m) else 0 := by
      rw [SkewSemistandardYoungTableau.rowCount_def, YoungDiagram.rowLen_topRows]
      by_cases hr : r < k
      · rw [ite_eq_left hr, ite_eq_right (by omega)]; simp
      · rw [ite_eq_right hr]
        have hki : k ≤ r := not_lt.mp hr
        by_cases hrm : r = k + m
        · rw [ite_eq_left hrm, hrm]
          have hfilt : (Finset.Ico 0 (ν.rowLen (k + m))).filter
              (fun j ↦ durfeeSplitSkewTableau k ν (k + m) j = m) =
              Finset.Ico 0 (ν.rowLen (k + m)) :=
            Finset.filter_true_of_mem fun j hj ↦ by
              have hmem : (k + m, j) ∈ ν :=
                YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_Ico.mp hj).2
              change (if (k + m, j) ∈ ν ∧ k ≤ k + m then k + m - k else 0) = m
              simp [hmem]
          rw [hfilt, Nat.card_Ico, Nat.sub_zero]
        · rw [ite_eq_right hrm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj
          have hmem : (r, j) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_Ico.mp hj).2
          change (if (r, j) ∈ ν ∧ k ≤ r then r - k else 0) ≠ m
          simp only [hmem, hki, and_self, ↓reduceIte]; omega
    rw [SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff]
    intro m x
    simp_rw [hrowCount]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    split_ifs with h1 h2 h2
    · exact ν.rowLen_anti (k + m) (k + (m + 1)) (by omega)
    · omega
    · exact Nat.zero_le _
    · exact le_rfl⟩

/-- Evaluation formula for `SymmetricGroup.durfeeSplitLRTableau`. -/
@[simp]
theorem durfeeSplitLRTableau_apply (k : ℕ) (ν : YoungDiagram) (i j : ℕ) :
    (durfeeSplitLRTableau k ν).1 i j = if (i, j) ∈ ν ∧ k ≤ i then i - k else 0 := (rfl)

/-- **Durfee-split Littlewood–Richardson positivity**: for every Young diagram `ν` and cut height
`k`, there is at least one Littlewood–Richardson tableau of shape `ν / topRows k ν` and content
`bottomRows k ν`. -/
theorem one_le_natCard_lrTableau_topRows_bottomRows (k : ℕ) (ν : YoungDiagram) :
    1 ≤ Nat.card (LRTableau (YoungDiagram.topRows k ν) ν (YoungDiagram.bottomRows k ν)) :=
  Nat.card_pos_iff.mpr ⟨⟨durfeeSplitLRTableau k ν⟩, inferInstance⟩

/-- **Partition-level Durfee-split Littlewood–Richardson positivity**: every partition
$\nu \vdash n$ with Durfee square side length $\le k$ admits a split $n = a + b$ and partitions
$\alpha \vdash a$, $\beta \vdash b$ with $\ell(\alpha) \le k$, $\ell(\beta') \le k$, and
$c^\nu_{\alpha \beta} \ge 1$. -/
theorem exists_durfee_split_littlewoodRichardsonCoeff_pos {n : ℕ} (ν : n.Partition) (k : ℕ)
    (hk : ν.durfee ≤ k) :
    ∃ (a b : ℕ) (hab : a + b = n) (α : a.Partition) (β : b.Partition),
      α.parts.card ≤ k ∧ β.conjugate.parts.card ≤ k ∧
        1 ≤ littlewoodRichardsonCoeff α β (Equiv.cast (congrArg Nat.Partition hab.symm) ν) := by
  let D := YoungDiagram.ofPartition ν
  let T := YoungDiagram.topRows k D
  let B := YoungDiagram.bottomRows k D
  have hab : T.card + B.card = n :=
    (YoungDiagram.card_topRows_add_card_bottomRows k D).trans (YoungDiagram.card_ofPartition ν)
  let α : T.card.Partition := T.toPartition rfl
  let β : B.card.Partition := B.toPartition rfl
  refine ⟨T.card, B.card, hab, α, β, ?_, ?_, ?_⟩
  · rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_toPartition]
    exact YoungDiagram.colLen_zero_topRows_le k D
  · rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_conjugate,
      YoungDiagram.ofPartition_toPartition]
    exact YoungDiagram.colLen_zero_transpose_bottomRows_le_of_durfee_le
      (by rwa [Nat.Partition.durfee_ofPartition])
  · rw [littlewoodRichardsonCoeff_def, YoungDiagram.ofPartition_toPartition,
      YoungDiagram.ofPartition_toPartition]
    have hD : YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition hab.symm) ν) = D := by
      have h : ∀ (m : ℕ) (hm : m = n),
          YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition hm.symm) ν) = D := by
        rintro _ rfl; rfl
      exact h (T.card + B.card) hab
    rw [hD]
    exact one_le_natCard_lrTableau_topRows_bottomRows k D

end SymmetricGroup
