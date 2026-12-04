module

public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Set Partitions, Partition Traces, Complete Bell Polynomials, and Bell Möbius Inversion

This module develops partition monomials, partition traces, block-size integer partitions of finite
set partitions, combinatorial Bell weights, partition Möbius weights, complete Bell polynomials, the
exact set-partition fiber count, and bidirectional Bell Möbius inversion for both exponential and
ordinary generating series over arbitrary commutative $\mathbb{Q}$-algebras.

## Main definitions

- `PaperLib.Nat.Partition.monomial`: partition monomials $F_\beta = \prod_{k \in \beta} F(k)$.
- `PaperLib.Nat.Partition.partitionTrace`: partition traces
  $\mathrm{Tr}_s(\Psi; F) = \sum_{\beta \vdash s} \Psi(\beta) F_\beta$.
- `PaperLib.Finpartition.blockSizePartition`, `PaperLib.Finpartition.univFinBlockSizePartition`:
  block-size integer partition projections of finite set partitions.
- `PaperLib.Nat.Partition.bellWeight`: combinatorial Bell weights $\Psi_B(\beta)$.
- `PaperLib.Nat.Partition.mobiusWeight`: partition Möbius weights
  $\mu(\beta) = (-1)^{\ell(\beta) - 1} (\ell(\beta) - 1)!$.
- `PaperLib.Nat.Partition.completeBell`: complete Bell polynomials $B_s(Y)$.

## Main results

- `PaperLib.Finpartition.card_filter_blockSizePartition_eq`,
  `PaperLib.Nat.Partition.bellWeight_mul_eq`, `PaperLib.Nat.Partition.bellWeight_cast_rat`:
  exact set-partition fiber enumeration and multiplicative/rational formulas for $\Psi_B(\beta)$.
- `PaperLib.PowerSeries.factorial_smul_coeff_exp_subst_egf_eq_completeBell`,
  `PaperLib.PowerSeries.coeff_egf_eq_completeBell`,
  `PaperLib.PowerSeries.bell_mobius_inversion`,
  `PaperLib.PowerSeries.bell_mobius_inversion_prod`: complete Bell exponential generating function
  and bidirectional Bell Möbius inversion.
- `PaperLib.PowerSeries.exp_subst_logOf_eq_of_X_mul_derivative`,
  `PaperLib.PowerSeries.coeff_eq_completeBell_of_X_mul_derivative`,
  `PaperLib.PowerSeries.coeff_eq_sum_partition_of_X_mul_derivative`,
  `PaperLib.PowerSeries.coeff_logDeriv_eq_sum_partition_mobius`: ordinary generating function
  specialization for $X G'(X) = \bigl(\sum_{n \ge 1} a_n X^n\bigr) G(X)$ with $G(0) = 1$.
- `PaperLib.Nat.Partition.completeBell_one`, `PaperLib.Nat.Partition.completeBell_two`:
  low-degree complete Bell polynomial evaluations.

## References

- E. T. Bell, *Exponential Polynomials*, Ann. of Math. **35** (1934), 258--277,
  doi:10.2307/1968431.
- G.-C. Rota, *On the Foundations of Combinatorial Theory I. Theory of Möbius Functions*,
  Z. Wahrscheinlichkeitstheorie und Verw. Gebiete **2** (1964), 340--368, doi:10.1007/bf00531932.
- P. Doubilet, *On the Foundations of Combinatorial Theory. VII: Symmetric Functions through the
  Theory of Distribution and Occupancy*, Stud. Appl. Math. **51** (1972), 377--396,
  doi:10.1002/sapm1972514377.
- L. Comtet, *Advanced Combinatorics*, D. Reidel, 1974, doi:10.1007/978-94-010-2196-8.
- R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Cambridge University Press, 1999,
  doi:10.1017/cbo9780511609589.
-/

public section

open scoped Finset Nat PowerSeries

namespace PaperLib.Nat.Partition

open _root_.Nat.Partition

/-! ### Partition Monomials and Partition Traces -/

section Trace

variable {R : Type*} [CommSemiring R]

/-- The **partition monomial** $F_\beta := \prod_{k \in \beta} F(k)$ attached to an integer
partition $\beta \vdash s$ and a sequence $F : \mathbb{N} \to R$. -/
def monomial {s : ℕ} (F : ℕ → R) (β : Nat.Partition s) : R :=
  (β.parts.map F).prod

/-- Definitional unfolding of `PaperLib.Nat.Partition.monomial`. -/
theorem monomial_def {s : ℕ} (F : ℕ → R) (β : Nat.Partition s) :
    monomial F β = (β.parts.map F).prod := by rw [monomial]

@[simp, grind =]
theorem monomial_zero (F : ℕ → R) (β : Nat.Partition 0) : monomial F β = 1 := by
  simp [monomial_def]

@[simp, grind =]
theorem monomial_indiscrete {s : ℕ} (hs : 1 ≤ s) (F : ℕ → R) :
    monomial F (indiscrete s) = F s := by
  simp [monomial_def, indiscrete_parts (Nat.ne_of_gt hs)]

/-- Monomial product expansion over part multiplicities:
$F_\beta = \prod_{k=1}^{s} F(k)^{m_k(\beta)}$. -/
theorem monomial_eq_prod_Icc {s : ℕ} (F : ℕ → R) (β : Nat.Partition s) :
    monomial F β = ∏ k ∈ Finset.Icc 1 s, F k ^ β.parts.count k := by
  rw [monomial_def, Finset.prod_multiset_map_count]
  refine Finset.prod_subset (fun k hk ↦ ?_) (fun k _ hk ↦ ?_)
  · rw [Multiset.mem_toFinset] at hk
    exact Finset.mem_Icc.mpr ⟨β.parts_pos hk, β.le_of_mem_parts hk⟩
  · rw [Multiset.mem_toFinset] at hk
    rw [Multiset.count_eq_zero.mpr hk, pow_zero]

/-- Congruence of `PaperLib.Nat.Partition.monomial` on positive indices $1 \le k \le s$. -/
theorem monomial_congr {s : ℕ} {F G : ℕ → R} (β : Nat.Partition s)
    (h : ∀ k, 1 ≤ k → k ≤ s → F k = G k) :
    monomial F β = monomial G β := by
  rw [monomial_eq_prod_Icc, monomial_eq_prod_Icc]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [h k hk.1 hk.2]

/-- Scaling property of partition monomials:
$(k \mapsto c^k F(k))_\beta = c^s F_\beta$. -/
theorem monomial_pow_mul {s : ℕ} (c : R) (F : ℕ → R) (β : Nat.Partition s) :
    monomial (fun k ↦ c ^ k * F k) β = c ^ s * monomial F β := by
  suffices h : ∀ t : Multiset ℕ, (t.map (fun k ↦ c ^ k * F k)).prod = c ^ t.sum * (t.map F).prod by
    simpa only [monomial_def, β.parts_sum] using h β.parts
  intro t
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a u ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, pow_add]
    ring

/-- Ring homomorphism compatibility of `PaperLib.Nat.Partition.monomial`. -/
@[simp]
theorem map_monomial {S : Type*} [CommSemiring S] (f : R →+* S) {s : ℕ} (F : ℕ → R)
    (β : Nat.Partition s) :
    f (monomial F β) = monomial (fun k ↦ f (F k)) β := by
  simp only [monomial_def, map_multiset_prod, Multiset.map_map, Function.comp_def]

/-- The **partition trace** $\mathrm{Tr}_s(\Psi; F) := \sum_{\beta \vdash s} \Psi(\beta) F_\beta$
of a weight function $\Psi : \mathcal{P}(s) \to R$ at a sequence $F : \mathbb{N} \to R$. -/
def partitionTrace (s : ℕ) (Ψ : Nat.Partition s → R) (F : ℕ → R) : R :=
  ∑ β : Nat.Partition s, Ψ β * monomial F β

/-- Definitional unfolding of `PaperLib.Nat.Partition.partitionTrace`. -/
theorem partitionTrace_def (s : ℕ) (Ψ : Nat.Partition s → R) (F : ℕ → R) :
    partitionTrace s Ψ F = ∑ β : Nat.Partition s, Ψ β * monomial F β := by rw [partitionTrace]

@[simp, grind =]
theorem partitionTrace_zero (Ψ : Nat.Partition 0 → R) (F : ℕ → R) :
    partitionTrace 0 Ψ F = Ψ default := by
  simp [partitionTrace_def]

/-- Weight-wise congruence for `PaperLib.Nat.Partition.partitionTrace`. -/
theorem partitionTrace_congr {s : ℕ} {Ψ₁ Ψ₂ : Nat.Partition s → R} {F₁ F₂ : ℕ → R}
    (hΨ : ∀ β : Nat.Partition s, Ψ₁ β = Ψ₂ β)
    (hF : ∀ k, 1 ≤ k → k ≤ s → F₁ k = F₂ k) :
    partitionTrace s Ψ₁ F₁ = partitionTrace s Ψ₂ F₂ := by
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [hΨ β, monomial_congr β hF]

/-- Degree homogeneity of partition traces:
$\mathrm{Tr}_s(\Psi; k \mapsto c^k F(k)) = c^s \mathrm{Tr}_s(\Psi; F)$. -/
theorem partitionTrace_pow_mul (s : ℕ) (Ψ : Nat.Partition s → R) (c : R) (F : ℕ → R) :
    partitionTrace s Ψ (fun k ↦ c ^ k * F k) = c ^ s * partitionTrace s Ψ F := by
  simp only [partitionTrace_def, monomial_pow_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  ring

/-- Semiring homomorphism preservation for `PaperLib.Nat.Partition.partitionTrace`. -/
@[simp]
theorem map_partitionTrace {S : Type*} [CommSemiring S] (f : R →+* S) (s : ℕ)
    (Ψ : Nat.Partition s → R) (F : ℕ → R) :
    f (partitionTrace s Ψ F) = partitionTrace s (fun β ↦ f (Ψ β)) (fun k ↦ f (F k)) := by
  simp only [partitionTrace_def, map_sum, map_mul, map_monomial]

end Trace

/-! ### Bell Weights, Möbius Weights, and Complete Bell Polynomials -/

section BellAndMobius

/-- The combinatorial **Bell partition weight** $\Psi_B(\beta)$ of an integer partition
$\beta \vdash s$, counting set partitions of $[s]$ of block-size type $\beta$. -/
def bellWeight {s : ℕ} (β : Nat.Partition s) : ℕ :=
  β.parts.bell

/-- Definitional unfolding of `PaperLib.Nat.Partition.bellWeight`. -/
theorem bellWeight_def {s : ℕ} (β : Nat.Partition s) :
    bellWeight β = β.parts.bell := by rw [bellWeight]

@[simp, grind =]
theorem bellWeight_zero (β : Nat.Partition 0) : bellWeight β = 1 := by
  simp [bellWeight_def, partition_zero_parts]

@[simp, grind =]
theorem bellWeight_indiscrete (s : ℕ) : bellWeight (indiscrete s) = 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · rw [bellWeight_def, Multiset.bell_eq, indiscrete_parts hs.ne', Multiset.sum_singleton,
      Multiset.map_singleton, Multiset.prod_singleton, Multiset.toFinset_singleton,
      Finset.erase_eq_of_notMem (by simp; omega), Finset.prod_singleton,
      Multiset.count_singleton_self, Nat.factorial_one, mul_one,
      Nat.div_self (Nat.factorial_pos s)]

/-- Multiplicative identity for the Bell partition weight:
$\Psi_B(\beta) \prod_{k=1}^{s} m_k(\beta)! (k!)^{m_k(\beta)} = s!$. -/
theorem bellWeight_mul_eq {s : ℕ} (β : Nat.Partition s) :
    bellWeight β * ∏ k ∈ Finset.Icc 1 s, (β.parts.count k)! * (k !) ^ (β.parts.count k) = s ! := by
  have hm : bellWeight β * (β.parts.map Nat.factorial).prod *
      ∏ k ∈ β.parts.toFinset.erase 0, (β.parts.count k)! = s ! := by
    simpa only [bellWeight_def, β.parts_sum] using Multiset.bell_mul_eq β.parts
  have hsub : β.parts.toFinset ⊆ Finset.Icc 1 s := fun k hk ↦ by
    rw [Multiset.mem_toFinset] at hk
    exact Finset.mem_Icc.mpr ⟨β.parts_pos hk, β.le_of_mem_parts hk⟩
  have h0 : 0 ∉ β.parts.toFinset := by
    rw [Multiset.mem_toFinset]
    exact fun h ↦ (β.parts_pos h).ne' rfl
  have herase : β.parts.toFinset.erase 0 = β.parts.toFinset := Finset.erase_eq_of_notMem h0
  have hfac : (β.parts.map Nat.factorial).prod =
      ∏ k ∈ Finset.Icc 1 s, (k !) ^ (β.parts.count k) := by
    rw [Finset.prod_multiset_map_count]
    refine Finset.prod_subset hsub fun k _ hk ↦ ?_
    rw [Multiset.mem_toFinset] at hk
    rw [Multiset.count_eq_zero.mpr hk, pow_zero]
  have hcnt : ∏ k ∈ β.parts.toFinset.erase 0, (β.parts.count k)! =
      ∏ k ∈ Finset.Icc 1 s, (β.parts.count k)! := by
    rw [herase]
    refine Finset.prod_subset hsub fun k _ hk ↦ ?_
    rw [Multiset.mem_toFinset] at hk
    rw [Multiset.count_eq_zero.mpr hk, Nat.factorial_zero]
  rw [hfac, hcnt, mul_assoc, ← Finset.prod_mul_distrib] at hm
  rw [← hm]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ mul_comm _ _

/-- Rational formula for `PaperLib.Nat.Partition.bellWeight`:
$\Psi_B(\beta) = \frac{s!}{\prod_{k=1}^{s} m_k(\beta)! (k!)^{m_k(\beta)}}$. -/
theorem bellWeight_cast_rat {s : ℕ} (β : Nat.Partition s) :
    (bellWeight β : ℚ) =
      (s ! : ℚ) /
        ∏ k ∈ Finset.Icc 1 s, ((β.parts.count k)! : ℚ) * (k ! : ℚ) ^ (β.parts.count k) := by
  have hpos :
      (∏ k ∈ Finset.Icc 1 s, ((β.parts.count k)! : ℚ) * (k ! : ℚ) ^ (β.parts.count k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
  refine eq_div_of_mul_eq hpos ?_
  exact_mod_cast bellWeight_mul_eq β

/-- The **partition Möbius weight** $\mu(\beta) := (-1)^{\ell(\beta) - 1} (\ell(\beta) - 1)!$
for $\beta \vdash s$. -/
def mobiusWeight {s : ℕ} (β : Nat.Partition s) : ℤ :=
  (-1 : ℤ) ^ (β.parts.card - 1) * ((β.parts.card - 1)! : ℤ)

/-- Definitional unfolding of `PaperLib.Nat.Partition.mobiusWeight`. -/
theorem mobiusWeight_def {s : ℕ} (β : Nat.Partition s) :
    mobiusWeight β = (-1 : ℤ) ^ (β.parts.card - 1) * ((β.parts.card - 1)! : ℤ) := by
  rw [mobiusWeight]

@[simp, grind =]
theorem mobiusWeight_zero (β : Nat.Partition 0) : mobiusWeight β = 1 := by
  simp [mobiusWeight_def, partition_zero_parts]

@[simp, grind =]
theorem mobiusWeight_indiscrete (s : ℕ) : mobiusWeight (indiscrete s) = 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · simp [mobiusWeight_def, indiscrete_parts hs.ne']

/-- The $s$-th **complete Bell polynomial** $B_s(Y) := \sum_{\beta \vdash s} \Psi_B(\beta) Y_\beta$
evaluated on a sequence $Y : \mathbb{N} \to R$. -/
def completeBell {R : Type*} [CommSemiring R] (s : ℕ) (Y : ℕ → R) : R :=
  partitionTrace s (fun β ↦ (bellWeight β : R)) Y

/-- Definitional unfolding of `PaperLib.Nat.Partition.completeBell`. -/
theorem completeBell_def {R : Type*} [CommSemiring R] (s : ℕ) (Y : ℕ → R) :
    completeBell s Y = partitionTrace s (fun β ↦ (bellWeight β : R)) Y := by rw [completeBell]

@[simp, grind =]
theorem completeBell_zero {R : Type*} [CommSemiring R] (Y : ℕ → R) :
    completeBell 0 Y = 1 := by
  simp [completeBell_def]

/-- Congruence of `PaperLib.Nat.Partition.completeBell` on indices $1 \le k \le s$. -/
theorem completeBell_congr {R : Type*} [CommSemiring R] {s : ℕ} {Y₁ Y₂ : ℕ → R}
    (h : ∀ k, 1 ≤ k → k ≤ s → Y₁ k = Y₂ k) :
    completeBell s Y₁ = completeBell s Y₂ :=
  partitionTrace_congr (fun _ ↦ rfl) h

/-- Semiring homomorphism preservation for `PaperLib.Nat.Partition.completeBell`. -/
@[simp]
theorem map_completeBell {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (s : ℕ)
    (Y : ℕ → R) :
    f (completeBell s Y) = completeBell s (fun k ↦ f (Y k)) := by
  simp [completeBell_def]

end BellAndMobius

end PaperLib.Nat.Partition

/-! ### Block-Size Projection of Set Partitions -/

namespace PaperLib.Finpartition

open _root_.Finpartition

section BlockSizePartition

variable {α : Type*} [DecidableEq α]

/-- The **block-size integer partition** $\beta(\rho) \vdash |t|$ of a finite set partition
$\rho \in \Pi(t)$, formed by the multiset of block cardinalities $\{|B| : B \in \rho\}$. -/
def blockSizePartition {t : Finset α} (P : Finpartition t) : Nat.Partition t.card where
  parts := P.parts.val.map Finset.card
  parts_pos hi := by
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hi
    exact Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)
  parts_sum := by
    change ∑ B ∈ P.parts, B.card = t.card
    exact P.sum_card_parts

/-- The parts multiset of `PaperLib.Finpartition.blockSizePartition`. -/
@[simp, grind =]
theorem blockSizePartition_parts {t : Finset α} (P : Finpartition t) :
    (blockSizePartition P).parts = P.parts.val.map Finset.card := by rw [blockSizePartition]

/-- The length of `blockSizePartition P` equals the number of blocks of `P`. -/
@[grind =]
theorem card_parts_blockSizePartition {t : Finset α} (P : Finpartition t) :
    (blockSizePartition P).parts.card = P.parts.card := by
  simp [blockSizePartition_parts]

/-- Block-size partition of a `Finpartition` of `Finset.univ : Finset (Fin s)` as an integer
partition of `s`. -/
def univFinBlockSizePartition {s : ℕ} (P : Finpartition (Finset.univ : Finset (Fin s))) :
    Nat.Partition s :=
  Equiv.cast (congrArg Nat.Partition (Finset.card_fin s)) (blockSizePartition P)

@[simp, grind =]
theorem univFinBlockSizePartition_parts {s : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin s))) :
    (univFinBlockSizePartition P).parts = P.parts.val.map Finset.card := by
  simp only [univFinBlockSizePartition]
  have hcast : ∀ {a b : ℕ} (h : a = b) (p : Nat.Partition a),
      (Equiv.cast (congrArg Nat.Partition h) p).parts = p.parts := by
    rintro a _ rfl p; rfl
  rw [hcast (Finset.card_fin s) (blockSizePartition P), blockSizePartition_parts]

@[grind =]
theorem card_parts_univFinBlockSizePartition {s : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin s))) :
    (univFinBlockSizePartition P).parts.card = P.parts.card := by
  simp [univFinBlockSizePartition_parts]

end BlockSizePartition

end PaperLib.Finpartition

/-! ### Exact Set-Partition Fiber Count, Complete Bell EGF, and Bell Möbius Inversion -/

section BellInversion

private lemma exp_subst_add {A : Type*} [CommRing A] [Algebra ℚ A] {f g : A⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp A).subst (f + g) =
      (PowerSeries.exp A).subst f * (PowerSeries.exp A).subst g := by
  have hfg : PowerSeries.constantCoeff (f + g) = 0 := by simp [hf, hg]
  refine (PowerSeries.logOf_inj (PowerSeries.constantCoeff_subst_exp hfg)
    (by rw [map_mul, PowerSeries.constantCoeff_subst_exp hf,
      PowerSeries.constantCoeff_subst_exp hg, mul_one])).mp ?_
  rw [PowerSeries.logOf_mul (PowerSeries.constantCoeff_subst_exp hf)
      (PowerSeries.constantCoeff_subst_exp hg),
    PowerSeries.logOf_subst_exp hf, PowerSeries.logOf_subst_exp hg,
    PowerSeries.logOf_subst_exp hfg]

private lemma exp_subst_sum {ι A : Type*} [CommRing A] [Algebra ℚ A] (t : Finset ι)
    (g : ι → A⟦X⟧) (hg : ∀ i ∈ t, PowerSeries.constantCoeff (g i) = 0) :
    (PowerSeries.exp A).subst (∑ i ∈ t, g i) =
      ∏ i ∈ t, (PowerSeries.exp A).subst (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    ext n
    rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp A) (by simp) n]
    rcases n with _ | m
    · simp
    · rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases k with _ | r
      · simp [PowerSeries.coeff_one]
      · simp
  | @insert a t ha ih =>
    have hga : PowerSeries.constantCoeff (g a) = 0 := hg a (Finset.mem_insert_self a t)
    have hgt : ∀ i ∈ t, PowerSeries.constantCoeff (g i) = 0 :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum0 : PowerSeries.constantCoeff (∑ i ∈ t, g i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi ↦ hgt i hi
    rw [Finset.sum_insert ha, Finset.prod_insert ha, exp_subst_add hga hsum0, ih hgt]

private lemma coeff_exp_subst_C_mul_X_pow {A : Type*} [CommRing A] [Algebra ℚ A]
    (c : A) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp A).subst (PowerSeries.C c * PowerSeries.X ^ k)) =
      if k ∣ n then algebraMap ℚ A (1 / ((n / k)! : ℚ)) * c ^ (n / k) else 0 := by
  have hc0 : PowerSeries.constantCoeff (PowerSeries.C c * PowerSeries.X ^ k) = 0 := by
    simp [Nat.ne_of_gt hk]
  rw [PowerSeries.coeff_subst_eq_sum_range _ hc0 n]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      PowerSeries.coeff m (PowerSeries.exp A) •
          PowerSeries.coeff n ((PowerSeries.C c * PowerSeries.X ^ k) ^ m) =
        if n = k * m then algebraMap ℚ A (1 / (m ! : ℚ)) * c ^ m else 0 := fun m _ ↦ by
    rw [mul_pow, ← map_pow PowerSeries.C, ← pow_mul, PowerSeries.coeff_C_mul_X_pow,
      PowerSeries.coeff_exp, smul_eq_mul]
    split_ifs <;> simp [mul_comm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkn : k ∣ n
  · obtain ⟨d, rfl⟩ := hkn
    have hd_lt : d < k * d + 1 := by nlinarith
    rw [ite_eq_left (dvd_mul_right k d), Nat.mul_div_cancel_left d hk,
      Finset.sum_eq_single d]
    · simp
    · intro m _ hmd
      rw [ite_eq_right]
      intro hkm
      exact hmd (Nat.eq_of_mul_eq_mul_left hk hkm.symm)
    · intro hnot
      exact absurd (Finset.mem_range.mpr hd_lt) hnot
  · rw [ite_eq_right hkn]
    exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun hkm ↦ hkn ⟨m, hkm⟩

private lemma mvCoeff_monomial_mul_of_disjoint_var {k : ℕ} (a : ℚ) (d : ℕ)
    {t : Finset ℕ} (hkt : k ∉ t) {Q : MvPolynomial ℕ ℚ}
    (hQ : ∀ u ∈ Q.support, (u.support : Finset ℕ) ⊆ t) (m : ℕ →₀ ℕ) :
    (MvPolynomial.C a * MvPolynomial.X k ^ d * Q).coeff m =
      if d = m k then a * Q.coeff (m.erase k) else 0 := by
  have hQsum : Q = ∑ u ∈ Q.support, MvPolynomial.monomial u (Q.coeff u) := by
    refine MvPolynomial.ext _ _ fun x ↦ ?_
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hx
    · rfl
    · exact MvPolynomial.notMem_support_iff.mp hx
  have hterm : MvPolynomial.C a * MvPolynomial.X k ^ d * Q =
      ∑ u ∈ Q.support, MvPolynomial.monomial (Finsupp.single k d + u) (a * Q.coeff u) := by
    rw [MvPolynomial.C_mul_X_pow_eq_monomial]
    conv_lhs => rw [hQsum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [MvPolynomial.monomial_mul_monomial]
  rw [hterm, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  have hsingle : ∀ u ∈ Q.support, (Finsupp.single k d + u = m) ↔ (d = m k ∧ u = m.erase k) := by
    intro u hu
    have huk : u k = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ hkt (hQ u hu hmem)
    constructor
    · intro hsum
      have hk_eq : d = m k := by
        have hfk := congrArg (fun f : ℕ →₀ ℕ ↦ f k) hsum
        rw [Finsupp.add_apply, Finsupp.single_eq_same, huk, add_zero] at hfk
        exact hfk
      refine ⟨hk_eq, Finsupp.ext fun j ↦ ?_⟩
      by_cases hj : j = k
      · subst hj; rw [Finsupp.erase_same, huk]
      · have hfj := congrArg (fun f : ℕ →₀ ℕ ↦ f j) hsum
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, zero_add] at hfj
        rw [Finsupp.erase_ne hj]
        exact hfj
    · rintro ⟨hd, rfl⟩
      ext j
      by_cases hj : j = k
      · subst hj; simp [hd]
      · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, Finsupp.erase_ne hj, zero_add]
  have hrew : (∑ u ∈ Q.support, if Finsupp.single k d + u = m then a * Q.coeff u else 0) =
      if d = m k then
        ∑ u ∈ Q.support, if u = m.erase k then a * Q.coeff u else 0
      else 0 := by
    split_ifs with hd
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      by_cases h1 : Finsupp.single k d + u = m
      · rw [ite_eq_left h1, ite_eq_left ((hsingle u hu).mp h1).2]
      · rw [ite_eq_right h1, ite_eq_right fun h2 ↦ h1 ((hsingle u hu).mpr ⟨hd, h2⟩)]
    · refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [ite_eq_right]
      intro hsum
      exact hd ((hsingle u hu).mp hsum).1
  rw [hrew]
  split_ifs with hd
  · by_cases hmem : m.erase k ∈ Q.support
    · rw [Finset.sum_eq_single (m.erase k) (fun _ _ hb ↦ ite_eq_right hb)
        (fun hn ↦ absurd hmem hn), ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun u hu ↦
          ite_eq_right fun (hu_eq : u = m.erase k) ↦ absurd (hu_eq ▸ hu) hmem,
        MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
  · rfl

private lemma mvCoeff_prod_exp_subst_egf (c : ℕ → ℕ → ℚ) :
    ∀ (t : Finset ℕ), (∀ k ∈ t, 1 ≤ k) →
      let g : ℕ → (MvPolynomial ℕ ℚ)⟦X⟧ := fun k ↦
        PowerSeries.mk fun n ↦
          if k ∣ n then MvPolynomial.C (c k (n / k)) * MvPolynomial.X k ^ (n / k) else 0
      (∀ (s : ℕ) {u : ℕ →₀ ℕ}, u ∈ (PowerSeries.coeff s (∏ k ∈ t, g k)).support →
        (u.support : Finset ℕ) ⊆ t) ∧
      (∀ (s : ℕ) (m : ℕ →₀ ℕ), (m.support : Finset ℕ) ⊆ t →
        (PowerSeries.coeff s (∏ k ∈ t, g k)).coeff m =
          if (∑ k ∈ t, k * m k) = s then ∏ k ∈ t, c k (m k) else 0) := by
  classical
  intro t ht
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun s u hu ↦ ?_, fun s m hm ↦ ?_⟩
    · simp only [Finset.prod_empty, PowerSeries.coeff_one] at hu
      split_ifs at hu with hs
      · rw [MvPolynomial.support_one, Finset.mem_singleton] at hu
        subst hu
        simp
      · simp at hu
    · have hm0 : m = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hm)
      subst hm0
      simp only [Finset.prod_empty, PowerSeries.coeff_one, Finset.sum_empty]
      by_cases hs : s = 0 <;> simp [hs, eq_comm]
  | @insert k t hkt ih =>
    have hk1 : 1 ≤ k := ht k (Finset.mem_insert_self k t)
    have ht1 : ∀ j ∈ t, 1 ≤ j := fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)
    obtain ⟨ih_supp, ih_coeff⟩ := ih ht1
    let g : ℕ → (MvPolynomial ℕ ℚ)⟦X⟧ := fun k ↦
      PowerSeries.mk fun n ↦
        if k ∣ n then MvPolynomial.C (c k (n / k)) * MvPolynomial.X k ^ (n / k) else 0
    refine ⟨fun s u hu ↦ ?_, fun s m hm ↦ ?_⟩
    · rw [Finset.prod_insert hkt, PowerSeries.coeff_mul, MvPolynomial.mem_support_iff,
        MvPolynomial.coeff_sum] at hu
      have hex_p : ∃ p ∈ Finset.antidiagonal s,
          (PowerSeries.coeff p.1 (g k) * PowerSeries.coeff p.2 (∏ j ∈ t, g j)).coeff u ≠ 0 := by
        by_contra! h0
        exact hu (Finset.sum_eq_zero h0)
      obtain ⟨p, -, hpu⟩ := hex_p
      dsimp only [g] at hpu
      rw [PowerSeries.coeff_mk] at hpu
      split_ifs at hpu with hk_dvd
      · rw [MvPolynomial.coeff_mul] at hpu
        have hex : ∃ ab ∈ Finset.antidiagonal u,
            (MvPolynomial.C (c k (p.1 / k)) * MvPolynomial.X k ^ (p.1 / k)).coeff ab.1 *
              (PowerSeries.coeff p.2 (∏ j ∈ t, g j)).coeff ab.2 ≠ 0 := by
          by_contra! h0
          exact hpu (Finset.sum_eq_zero h0)
        obtain ⟨ab, hab_mem, hab⟩ := hex
        have hsupp_eq : ab.1 + ab.2 = u := Finset.mem_antidiagonal.mp hab_mem
        have ha : ab.1 ∈ (MvPolynomial.C (c k (p.1 / k)) * MvPolynomial.X k ^ (p.1 / k)).support :=
          MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hab)
        have hb : ab.2 ∈ (PowerSeries.coeff p.2 (∏ j ∈ t, g j)).support :=
          MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hab)
        have ha_sub : (ab.1.support : Finset ℕ) ⊆ {k} := by
          rw [MvPolynomial.C_mul_X_pow_eq_monomial] at ha
          have ha' := MvPolynomial.support_monomial_subset ha
          rw [Finset.mem_singleton] at ha'
          rw [ha']
          exact Finsupp.support_single_subset
        have hb_sub : (ab.2.support : Finset ℕ) ⊆ t := ih_supp p.2 hb
        rw [← hsupp_eq]
        exact (Finsupp.support_add.trans (Finset.union_subset_union ha_sub hb_sub)).trans
          (by rw [Finset.singleton_union])
      · simp at hpu
    · rw [Finset.prod_insert hkt, PowerSeries.coeff_mul, MvPolynomial.coeff_sum]
      have hterm : ∀ p ∈ Finset.antidiagonal s,
          (PowerSeries.coeff p.1 (g k) * PowerSeries.coeff p.2 (∏ j ∈ t, g j)).coeff m =
            if p.1 = k * m k then
              c k (m k) * (PowerSeries.coeff p.2 (∏ j ∈ t, g j)).coeff (m.erase k)
            else 0 := fun p _ ↦ by
        dsimp only [g]
        rw [PowerSeries.coeff_mk]
        by_cases hkp : k ∣ p.1
        · rw [ite_eq_left hkp]
          by_cases hpeq : p.1 = k * m k
          · rw [ite_eq_left hpeq,
              mvCoeff_monomial_mul_of_disjoint_var _ _ hkt (fun _ hu ↦ ih_supp p.2 hu) m, hpeq,
              Nat.mul_div_cancel_left _ hk1, ite_eq_left rfl]
          · rw [ite_eq_right hpeq,
              mvCoeff_monomial_mul_of_disjoint_var _ _ hkt (fun _ hu ↦ ih_supp p.2 hu) m,
              ite_eq_right]
            intro hdk
            apply hpeq
            obtain ⟨d, hd⟩ := hkp
            rw [hd, Nat.mul_div_cancel_left _ hk1] at hdk
            rw [hd, hdk]
        · rw [ite_eq_right hkp, zero_mul]
          by_cases hpeq : p.1 = k * m k
          · exact absurd ⟨m k, hpeq⟩ hkp
          · rw [ite_eq_right hpeq]; rfl
      rw [Finset.sum_congr rfl hterm]
      have hm'_sub : ((m.erase k).support : Finset ℕ) ⊆ t := by
        intro j hj
        have hje := Finsupp.support_erase (a := k) (f := m) ▸ hj
        exact (Finset.mem_insert.mp (hm (Finset.mem_erase.mp hje).2)).resolve_left
          (Finset.mem_erase.mp hje).1
      have hm_sum : (∑ j ∈ insert k t, j * m j) =
          k * m k + ∑ j ∈ t, j * (m.erase k) j := by
        rw [Finset.sum_insert hkt]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := fun h ↦ hkt (h ▸ hj)
        rw [Finsupp.erase_ne hjk]
      have hm_prod : (∏ j ∈ insert k t, c j (m j)) =
          c k (m k) * ∏ j ∈ t, c j ((m.erase k) j) := by
        rw [Finset.prod_insert hkt]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := fun h ↦ hkt (h ▸ hj)
        rw [Finsupp.erase_ne hjk]
      by_cases hkm : k * m k ≤ s
      · have hpair : (k * m k, s - k * m k) ∈ Finset.antidiagonal s :=
          Finset.mem_antidiagonal.mpr (by omega)
        rw [Finset.sum_eq_single (k * m k, s - k * m k)
            (fun p hp hpne ↦ ite_eq_right fun hp1 ↦ hpne (Prod.ext hp1 (by
              have := Finset.mem_antidiagonal.mp hp; omega)))
            (fun hnot ↦ absurd hpair hnot),
          ite_eq_left rfl, ih_coeff (s - k * m k) (m.erase k) hm'_sub, hm_sum, hm_prod]
        split_ifs with hs₁ hs₂
        · rfl
        · omega
        · omega
        · rw [mul_zero]
      · rw [Finset.sum_eq_zero (fun p hp ↦ ite_eq_right fun hp1 ↦ hkm (by
            have := Finset.mem_antidiagonal.mp hp; omega)), hm_sum, ite_eq_right (by omega)]

namespace PaperLib.Finpartition

open _root_.Finpartition

/-- **Set-partition fiber enumeration**: for every integer partition $\beta \vdash s$, the number
of finite set partitions $\rho \in \Pi(\mathrm{Fin}\, s)$ whose block-size partition $\beta(\rho)$
equals $\beta$ is the Bell partition weight $\Psi_B(\beta)$. -/
theorem card_filter_blockSizePartition_eq {s : ℕ} (β : Nat.Partition s) :
    #{P : Finpartition (Finset.univ : Finset (Fin s)) | univFinBlockSizePartition P = β} =
      PaperLib.Nat.Partition.bellWeight β := by
  classical
  let R := MvPolynomial ℕ ℚ
  let a : ℕ → R := fun k ↦ if 1 ≤ k ∧ k ≤ s then MvPolynomial.X k else 0
  have ha0 : a 0 = 0 := by simp [a]
  have hExp := PowerSeries.factorial_smul_coeff_exp_subst_egf (R := R) ha0 s
  let m : ℕ →₀ ℕ := Finsupp.onFinset (Finset.Icc 1 s) (fun k ↦ β.parts.count k) fun k hk ↦ by
    have hk' := Multiset.count_pos.mp (Nat.pos_of_ne_zero hk)
    exact Finset.mem_Icc.mpr ⟨β.parts_pos hk', β.le_of_mem_parts hk'⟩
  have hm_eval : ∀ k : ℕ, m k = β.parts.count k := fun _ ↦ rfl
  have hm_sub : (m.support : Finset ℕ) ⊆ Finset.Icc 1 s := Finsupp.support_onFinset_subset
  have hmono : ∀ (P : Finpartition (Finset.univ : Finset (Fin s))),
      (∏ B ∈ P.parts, a #B) =
        MvPolynomial.monomial (Finsupp.onFinset (Finset.Icc 1 s)
          (fun k ↦ (univFinBlockSizePartition P).parts.count k) fun k hk ↦ by
            have hk' := Multiset.count_pos.mp (Nat.pos_of_ne_zero hk)
            exact Finset.mem_Icc.mpr
              ⟨(univFinBlockSizePartition P).parts_pos hk',
                (univFinBlockSizePartition P).le_of_mem_parts hk'⟩)
          (1 : ℚ) := fun P ↦ by
    have hP : (∏ B ∈ P.parts, a #B) =
        ((univFinBlockSizePartition P).parts.map MvPolynomial.X).prod := by
      rw [univFinBlockSizePartition_parts, Multiset.map_map]
      simp only [Finset.prod_eq_multiset_prod]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun B hB ↦ ?_)
      have hBpos : 1 ≤ #B := Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)
      have hBle : #B ≤ s := by simpa using Finset.card_le_univ B
      simp [a, hBpos, hBle]
    rw [hP, Finset.prod_multiset_map_count]
    have hsubP : (univFinBlockSizePartition P).parts.toFinset ⊆ Finset.Icc 1 s := fun k hk ↦ by
      rw [Multiset.mem_toFinset] at hk
      exact Finset.mem_Icc.mpr
        ⟨(univFinBlockSizePartition P).parts_pos hk,
          (univFinBlockSizePartition P).le_of_mem_parts hk⟩
    rw [Finset.prod_subset hsubP (fun k _ hk ↦ by
      rw [Multiset.mem_toFinset] at hk; rw [Multiset.count_eq_zero.mpr hk, pow_zero])]
    let u : ℕ →₀ ℕ := Finsupp.onFinset (Finset.Icc 1 s)
      (fun k ↦ (univFinBlockSizePartition P).parts.count k) fun k hk ↦ by
        have hk' := Multiset.count_pos.mp (Nat.pos_of_ne_zero hk)
        exact Finset.mem_Icc.mpr
          ⟨(univFinBlockSizePartition P).parts_pos hk',
            (univFinBlockSizePartition P).le_of_mem_parts hk'⟩
    have hsupp : u.support ⊆ Finset.Icc 1 s := Finsupp.support_onFinset_subset
    have hu_eval : ∀ k : ℕ, u k = (univFinBlockSizePartition P).parts.count k := fun _ ↦ rfl
    calc
      ∏ k ∈ Finset.Icc 1 s, (MvPolynomial.X k : R) ^ (univFinBlockSizePartition P).parts.count k
        = ∏ k ∈ Finset.Icc 1 s, (MvPolynomial.X k : R) ^ u k :=
          Finset.prod_congr rfl fun k _ ↦ by rw [hu_eval k]
      _ = ∏ k ∈ u.support, (MvPolynomial.X k : R) ^ u k := by
          symm
          refine Finset.prod_subset hsupp fun k _ hk ↦ ?_
          rw [Finsupp.notMem_support_iff.mp hk, pow_zero]
      _ = MvPolynomial.monomial u (1 : ℚ) := MvPolynomial.prod_X_pow_eq_monomial
  have hRHS_coeff :
      (∑ P : Finpartition (Finset.univ : Finset (Fin s)), ∏ B ∈ P.parts, a #B).coeff m =
        (#{P : Finpartition (Finset.univ : Finset (Fin s)) |
          univFinBlockSizePartition P = β} : ℚ) := by
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ P : Finpartition (Finset.univ : Finset (Fin s)),
        (∏ B ∈ P.parts, a #B).coeff m =
          if univFinBlockSizePartition P = β then 1 else 0 := fun P ↦ by
      rw [hmono P, MvPolynomial.coeff_monomial]
      congr 1
      rw [propext_iff]
      constructor
      · intro h
        refine Nat.Partition.ext (Multiset.ext.mpr fun k ↦ ?_)
        have hk := congrArg (fun f : ℕ →₀ ℕ ↦ f k) h
        simpa [hm_eval] using hk
      · rintro rfl
        ext k
        rfl
    rw [Finset.sum_congr rfl fun P _ ↦ hterm P, Finset.sum_boole]
  have hegf_eq : PowerSeries.egf a =
      ∑ k ∈ Finset.Icc 1 s,
        PowerSeries.C (MvPolynomial.C (1 / (k ! : ℚ)) * MvPolynomial.X k) * PowerSeries.X ^ k := by
    ext n
    rw [PowerSeries.coeff_egf, map_sum]
    by_cases hn : 1 ≤ n ∧ n ≤ s
    · have hmem : n ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr hn
      rw [Finset.sum_eq_single n
          (fun k _ hkn ↦ by rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right hkn.symm])
          (fun hnot ↦ absurd hmem hnot),
        PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
      have halg : algebraMap ℚ R (1 / (n ! : ℚ)) = MvPolynomial.C (1 / (n ! : ℚ)) := rfl
      dsimp only [a]
      rw [halg, ite_eq_left hn, mul_comm]
    · rw [Finset.sum_eq_zero fun k hk ↦ by
        have hkn : k ≠ n := fun h ↦ hn (Finset.mem_Icc.mp (h ▸ hk))
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right hkn.symm]]
      simp [a, hn]
  have hsubst_eq :
      (PowerSeries.exp R).subst (PowerSeries.egf a) =
        ∏ k ∈ Finset.Icc 1 s,
          PowerSeries.mk fun n ↦
            if k ∣ n then
              MvPolynomial.C ((1 / ((n / k)! : ℚ)) * (1 / (k ! : ℚ)) ^ (n / k)) *
                MvPolynomial.X k ^ (n / k)
            else 0 := by
    rw [hegf_eq, exp_subst_sum (Finset.Icc 1 s) _ fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp [Nat.ne_of_gt hk1]]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    ext n
    rw [coeff_exp_subst_C_mul_X_pow _ hk1 n, PowerSeries.coeff_mk]
    split_ifs with hkn
    · have halg : ∀ q : ℚ, algebraMap ℚ R q = MvPolynomial.C q := fun _ ↦ rfl
      rw [mul_pow, ← map_pow MvPolynomial.C, ← mul_assoc, halg, ← MvPolynomial.C_mul]
    · rfl
  let c : ℕ → ℕ → ℚ := fun k d ↦ (1 / (d ! : ℚ)) * (1 / (k ! : ℚ)) ^ d
  obtain ⟨_, hLHS_main⟩ := mvCoeff_prod_exp_subst_egf c (Finset.Icc 1 s)
    (fun k hk ↦ (Finset.mem_Icc.mp hk).1)
  have hLHS_coeff := hLHS_main s m hm_sub
  rw [← hsubst_eq] at hLHS_coeff
  have hsum_deg : ∑ k ∈ Finset.Icc 1 s, k * m k = s := by
    have hsubβ : β.parts.toFinset ⊆ Finset.Icc 1 s := fun k hk ↦ by
      rw [Multiset.mem_toFinset] at hk
      exact Finset.mem_Icc.mpr ⟨β.parts_pos hk, β.le_of_mem_parts hk⟩
    have h1 : ∑ k ∈ Finset.Icc 1 s, k * m k =
        ∑ k ∈ β.parts.toFinset, β.parts.count k * k := by
      rw [← Finset.sum_subset hsubβ (fun k _ hk ↦ by
        rw [Multiset.mem_toFinset] at hk
        rw [hm_eval, Multiset.count_eq_zero.mpr hk, mul_zero])]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hm_eval, mul_comm]
    rw [h1]
    have hsm := Finset.sum_multiset_count β.parts
    rw [β.parts_sum] at hsm
    exact hsm.symm
  rw [ite_eq_left hsum_deg] at hLHS_coeff
  have hExpCoeff := congrArg (fun p : R ↦ p.coeff m) hExp
  have hCast : (s ! : R) = MvPolynomial.C (s ! : ℚ) := by
    rw [MvPolynomial.C_eq_natCast]
  rw [nsmul_eq_mul, hCast, MvPolynomial.coeff_C_mul, hRHS_coeff, hLHS_coeff] at hExpCoeff
  have hbell_rat : (PaperLib.Nat.Partition.bellWeight β : ℚ) =
      (s ! : ℚ) * ∏ k ∈ Finset.Icc 1 s, c k (m k) := by
    rw [PaperLib.Nat.Partition.bellWeight_cast_rat β, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp only [c]
    rw [hm_eval, mul_inv, one_div, one_div, inv_pow]
  exact Nat.cast_injective (R := ℚ) (hExpCoeff.symm.trans hbell_rat.symm)

end PaperLib.Finpartition

end BellInversion

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section BellEGF

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Complete Bell exponential generating function**: for any commutative $\mathbb{Q}$-algebra
$R$ and any sequence $J : \mathbb{N} \to R$ with $J(0) = 0$,
$s! \cdot [X^s] \exp\bigl(\widehat{\mathcal{E}}(J)(X)\bigr) = B_s(J)$
for every $s \in \mathbb{N}$. -/
theorem factorial_smul_coeff_exp_subst_egf_eq_completeBell {J : ℕ → R} (hJ0 : J 0 = 0) (s : ℕ) :
    (s ! : R) * coeff s ((exp R).subst (egf J)) = PaperLib.Nat.Partition.completeBell s J := by
  classical
  have hExp := factorial_smul_coeff_exp_subst_egf (R := R) hJ0 s
  rw [nsmul_eq_mul] at hExp
  rw [hExp, PaperLib.Nat.Partition.completeBell_def, PaperLib.Nat.Partition.partitionTrace_def]
  have hmap : ∀ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin s)))),
      PaperLib.Finpartition.univFinBlockSizePartition P ∈
        (Finset.univ : Finset (Nat.Partition s)) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hconst : ∀ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin s)) ↦
      PaperLib.Finpartition.univFinBlockSizePartition P = β),
      (∏ B ∈ P.parts, J #B) = PaperLib.Nat.Partition.monomial J β := fun P hP ↦ by
    have hPeq := (Finset.mem_filter.mp hP).2
    rw [← hPeq, PaperLib.Nat.Partition.monomial_def,
      PaperLib.Finpartition.univFinBlockSizePartition_parts,
      Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const,
    PaperLib.Finpartition.card_filter_blockSizePartition_eq β, nsmul_eq_mul]

/-- If $F, J : \mathbb{N} \to R$ satisfy $F(0) = J(0) = 0$ and
$1 + \widehat{\mathcal{E}}(F)(t) = \exp(\widehat{\mathcal{E}}(J)(t))$ over a commutative
$\mathbb{Q}$-algebra $R$, then $F(s) = B_s(J)$ for every $s \ge 1$. -/
theorem coeff_egf_eq_completeBell {F J : ℕ → R} (hJ0 : J 0 = 0)
    (h : 1 + egf F = (exp R).subst (egf J)) {s : ℕ} (hs : 1 ≤ s) :
    F s = PaperLib.Nat.Partition.completeBell s J := by
  have hc := congrArg (fun G ↦ (s ! : R) * coeff s G) h
  have hsne : (s ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hfac : (s ! : R) * algebraMap ℚ R (1 / (s ! : ℚ)) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) s !, ← map_mul, mul_one_div_cancel hsne, map_one]
  rw [map_add, coeff_one, ite_eq_right (Nat.ne_of_gt hs), zero_add, coeff_egf, ← mul_assoc,
    hfac, one_mul, factorial_smul_coeff_exp_subst_egf_eq_completeBell hJ0 s] at hc
  exact hc

/-- **Bell Möbius inversion formula (combinatorial weight form)**: if $F, J : \mathbb{N} \to R$
satisfy $F(0) = J(0) = 0$ and $1 + \widehat{\mathcal{E}}(F)(t) = \exp(\widehat{\mathcal{E}}(J)(t))$
over a commutative $\mathbb{Q}$-algebra $R$, then for every $s \ge 1$,
$J(s) = \sum_{\beta \vdash s} \mu(\beta) \Psi_B(\beta) F_\beta$. -/
theorem bell_mobius_inversion {F J : ℕ → R} (hF0 : F 0 = 0) (hJ0 : J 0 = 0)
    (h : 1 + egf F = (exp R).subst (egf J)) {s : ℕ} (hs : 1 ≤ s) :
    J s = PaperLib.Nat.Partition.partitionTrace s
      (fun β ↦ (PaperLib.Nat.Partition.mobiusWeight β : R) *
        (PaperLib.Nat.Partition.bellWeight β : R)) F := by
  classical
  have hlog : egf J = logOf (1 + egf F) := by
    rw [h, logOf_subst_exp (by simp [hJ0])]
  have hcf := congrArg (fun G ↦ (s ! : R) * coeff s G) hlog
  have hsne : (s ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hfac : (s ! : R) * algebraMap ℚ R (1 / (s ! : ℚ)) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) s !, ← map_mul, mul_one_div_cancel hsne, map_one]
  rw [coeff_egf, ← mul_assoc, hfac, one_mul, logOf_eq, add_sub_cancel_left,
    factorial_mul_coeff_subst_egf (log R) hF0 s] at hcf
  rw [hcf, PaperLib.Nat.Partition.partitionTrace_def]
  have hmap : ∀ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin s)))),
      PaperLib.Finpartition.univFinBlockSizePartition P ∈
        (Finset.univ : Finset (Nat.Partition s)) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hconst : ∀ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin s)) ↦
      PaperLib.Finpartition.univFinBlockSizePartition P = β),
      (P.parts.card ! : R) * coeff P.parts.card (log R) * (∏ B ∈ P.parts, F #B) =
        ((PaperLib.Nat.Partition.mobiusWeight β : R) *
          PaperLib.Nat.Partition.monomial F β) := fun P hP ↦ by
    have hPeq := (Finset.mem_filter.mp hP).2
    have hcards : P.parts.card = β.parts.card := by
      rw [← hPeq, PaperLib.Finpartition.card_parts_univFinBlockSizePartition]
    have hpos_card : 1 ≤ P.parts.card := by
      have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
      exact Finset.card_pos.mpr (P.parts_nonempty Finset.univ_nonempty.ne_empty)
    have hlogc : (P.parts.card ! : R) * coeff P.parts.card (log R) =
        (PaperLib.Nat.Partition.mobiusWeight β : R) := by
      rw [coeff_log, ite_eq_right (Nat.ne_of_gt hpos_card), hcards,
        PaperLib.Nat.Partition.mobiusWeight_def]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (hcards ▸ hpos_card)
      rw [hk, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
      have hq_eq : (((k + 1 : ℕ) : ℚ) * (k ! : ℚ)) *
          ((-1 : ℚ) ^ (k + 1 + 1) / ((k + 1 : ℕ) : ℚ)) = (-1 : ℚ) ^ k * (k ! : ℚ) := by
        have hpow : (-1 : ℚ) ^ (k + 1 + 1) = (-1 : ℚ) ^ k := by
          rw [show k + 1 + 1 = k + 2 by ring, pow_add]
          norm_num
        rw [hpow]
        field_simp
      have hrat := congrArg (algebraMap ℚ R) hq_eq
      simpa only [map_mul, map_add, map_pow, map_neg, map_one, map_natCast, Nat.cast_add_one,
        Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] using hrat
    have hprod : (∏ B ∈ P.parts, F #B) = PaperLib.Nat.Partition.monomial F β := by
      rw [← hPeq, PaperLib.Nat.Partition.monomial_def,
        PaperLib.Finpartition.univFinBlockSizePartition_parts,
        Multiset.map_map, Finset.prod_eq_multiset_prod]
      rfl
    rw [hlogc, hprod]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const,
    PaperLib.Finpartition.card_filter_blockSizePartition_eq β, nsmul_eq_mul]
  ring

private lemma cast_bellWeight_eq_factorial_mul_prod {s : ℕ} (β : Nat.Partition s) :
    (PaperLib.Nat.Partition.bellWeight β : R) = (s ! : R) * ∏ k ∈ Finset.Icc 1 s,
      algebraMap ℚ R (1 / (((β.parts.count k)! : ℚ) * (k ! : ℚ) ^ (β.parts.count k))) := by
  have hrq : (PaperLib.Nat.Partition.bellWeight β : ℚ) = (s ! : ℚ) * ∏ k ∈ Finset.Icc 1 s,
      (1 / (((β.parts.count k)! : ℚ) * (k ! : ℚ) ^ (β.parts.count k))) := by
    rw [PaperLib.Nat.Partition.bellWeight_cast_rat β, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    simp only [one_div]
  have hr := congrArg (algebraMap ℚ R) hrq
  simpa only [map_natCast, map_mul, map_prod] using hr

/-- **Bell Möbius inversion formula (product form)**:
$J(s) = s! \sum_{\beta \vdash s} \mu(\beta)
\prod_{k=1}^{s} \frac{F(k)^{m_k(\beta)}}{m_k(\beta)! (k!)^{m_k(\beta)}}$
for $s \ge 1$. -/
theorem bell_mobius_inversion_prod {F J : ℕ → R} (hF0 : F 0 = 0) (hJ0 : J 0 = 0)
    (h : 1 + egf F = (exp R).subst (egf J)) {s : ℕ} (hs : 1 ≤ s) :
    J s = (s ! : R) * ∑ β : Nat.Partition s, (PaperLib.Nat.Partition.mobiusWeight β : R) *
      ∏ k ∈ Finset.Icc 1 s, algebraMap ℚ R (1 / (((β.parts.count k)! : ℚ) *
        (k ! : ℚ) ^ (β.parts.count k))) * F k ^ (β.parts.count k) := by
  rw [bell_mobius_inversion hF0 hJ0 h hs, PaperLib.Nat.Partition.partitionTrace_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [PaperLib.Nat.Partition.monomial_eq_prod_Icc F β, Finset.prod_mul_distrib,
    cast_bellWeight_eq_factorial_mul_prod β]
  ring

end BellEGF

/-! ### Ordinary Generating Function Specialization -/

section OGFBellInversion

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- If $G \in R\llbracket X \rrbracket$ has $G(0) = 1$ and satisfies the logarithmic-derivative ODE
$X G'(X) = \bigl(\sum_{n \ge 1} a_n X^n\bigr) G(X)$, then
$G(X) = \exp\bigl(\sum_{n \ge 1} \frac{a_n}{n} X^n\bigr)$. -/
theorem exp_subst_logOf_eq_of_X_mul_derivative {G : R⟦X⟧} (hG0 : constantCoeff G = 1)
    {a : ℕ → R} (hODE : X * d⁄dX G = (mk fun n ↦ if n = 0 then 0 else a n) * G) :
    G = (exp R).subst (egf fun n ↦ if n = 0 then 0 else ((n - 1)! : R) * a n) := by
  have hlog_eq : logOf G = egf fun n ↦ if n = 0 then 0 else ((n - 1)! : R) * a n := by
    have hXmk : (mk fun n ↦ if n = 0 then 0 else a n) = X * mk fun n ↦ a (n + 1) := by
      ext (_ | n) <;> simp
    have hdG : (mk fun n ↦ a (n + 1)) * G = d⁄dX G := by
      refine X_mul_cancel ?_
      rw [← mul_assoc, ← hXmk, hODE]
    have hlog := (logOf_eq_mk_iff hG0 a).mpr hdG
    rw [hlog]
    ext (_ | n)
    · simp
    · simp only [coeff_mk, coeff_egf, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Algebra.smul_def]
      have hfac : algebraMap ℚ R (1 / ((n + 1 : ℕ)! : ℚ)) * ((n ! : ℕ) : R) =
          algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹) := by
        rw [← map_natCast (algebraMap ℚ R) (n !), ← map_mul]
        congr 1
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
        have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
        have hnf : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp
      calc
        algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹) * a (n + 1)
          = (algebraMap ℚ R (1 / ((n + 1 : ℕ)! : ℚ)) * (n ! : R)) * a (n + 1) := by rw [hfac]
        _ = algebraMap ℚ R (1 / ((n + 1 : ℕ)! : ℚ)) * ((n ! : R) * a (n + 1)) := by ring
  rw [← subst_exp_logOf hG0, hlog_eq]

/-- **OGF direct complete Bell formula**: under $G(0) = 1$ and
$X G'(X) = \bigl(\sum_{n \ge 1} a_n X^n\bigr) G(X)$,
$[X^s] G = \frac{1}{s!} B_s\bigl(0!\, a_1, \dots, (s-1)!\, a_s\bigr)$ for $s \in \mathbb{N}$. -/
theorem coeff_eq_completeBell_of_X_mul_derivative {G : R⟦X⟧} (hG0 : constantCoeff G = 1)
    {a : ℕ → R} (hODE : X * d⁄dX G = (mk fun n ↦ if n = 0 then 0 else a n) * G) (s : ℕ) :
    coeff s G = algebraMap ℚ R (1 / (s ! : ℚ)) *
      PaperLib.Nat.Partition.completeBell s
        (fun k ↦ if k = 0 then 0 else ((k - 1)! : R) * a k) := by
  rw [exp_subst_logOf_eq_of_X_mul_derivative hG0 hODE,
    ← factorial_smul_coeff_exp_subst_egf_eq_completeBell (by simp) s, ← mul_assoc]
  have hsne : (s ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hfac : algebraMap ℚ R (1 / (s ! : ℚ)) * (s ! : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) s !, ← map_mul, one_div_mul_cancel hsne, map_one]
  rw [hfac, one_mul]

/-- **OGF direct partition-sum formula**:
$[X^s] G = \sum_{\beta \vdash s} \prod_{k=1}^{s} \frac{1}{m_k(\beta)!}
\left(\frac{a_k}{k}\right)^{m_k(\beta)}$. -/
theorem coeff_eq_sum_partition_of_X_mul_derivative {G : R⟦X⟧} (hG0 : constantCoeff G = 1)
    {a : ℕ → R} (hODE : X * d⁄dX G = (mk fun n ↦ if n = 0 then 0 else a n) * G) (s : ℕ) :
    coeff s G = ∑ β : Nat.Partition s, ∏ k ∈ Finset.Icc 1 s,
      algebraMap ℚ R (1 / ((β.parts.count k)! : ℚ)) *
        (algebraMap ℚ R (1 / (k : ℚ)) * a k) ^ (β.parts.count k) := by
  rw [coeff_eq_completeBell_of_X_mul_derivative hG0 hODE s,
    PaperLib.Nat.Partition.completeBell_def, PaperLib.Nat.Partition.partitionTrace_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hsne : (s ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hfac : algebraMap ℚ R (1 / (s ! : ℚ)) * (s ! : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) s !, ← map_mul, one_div_mul_cancel hsne, map_one]
  rw [cast_bellWeight_eq_factorial_mul_prod β, mul_assoc,
    ← mul_assoc (algebraMap ℚ R (1 / (s ! : ℚ))) (s ! : R), hfac, one_mul,
    PaperLib.Nat.Partition.monomial_eq_prod_Icc _ β, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkne : k ≠ 0 := Nat.ne_of_gt hk1
  rw [ite_eq_right hkne, mul_pow]
  have hk_rat : ((k - 1)! : ℚ) / (k ! : ℚ) = 1 / (k : ℚ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hmf : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  have hcoeff_eq :
      algebraMap ℚ R (1 / (((β.parts.count k)! : ℚ) * (k ! : ℚ) ^ (β.parts.count k))) *
          ((k - 1)! : R) ^ (β.parts.count k) =
        algebraMap ℚ R (1 / ((β.parts.count k)! : ℚ)) *
          (algebraMap ℚ R (1 / (k : ℚ))) ^ (β.parts.count k) := by
    have hrat_eq :
        (1 / (((β.parts.count k)! : ℚ) * (k ! : ℚ) ^ (β.parts.count k))) *
            ((k - 1)! : ℚ) ^ (β.parts.count k) =
          (1 / ((β.parts.count k)! : ℚ)) * (1 / (k : ℚ)) ^ (β.parts.count k) := by
      have hcntf : ((β.parts.count k)! : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (β.parts.count k))
      rw [← hk_rat, div_pow]
      field_simp
    simpa only [map_mul, map_pow, map_natCast] using congrArg (algebraMap ℚ R) hrat_eq
  calc
    algebraMap ℚ R (1 / (((β.parts.count k)! : ℚ) * (k ! : ℚ) ^ (β.parts.count k))) *
        (((k - 1)! : R) ^ (β.parts.count k) * a k ^ (β.parts.count k))
      = (algebraMap ℚ R (1 / (((β.parts.count k)! : ℚ) * (k ! : ℚ) ^ (β.parts.count k))) *
          ((k - 1)! : R) ^ (β.parts.count k)) * a k ^ (β.parts.count k) := by ring
    _ = _ := by rw [hcoeff_eq, mul_assoc, mul_pow]

/-- **OGF Bell Möbius inversion**: under $G(0) = 1$ and
$X G'(X) = \bigl(\sum_{n \ge 1} a_n X^n\bigr) G(X)$, for every $s \ge 1$,
$a_s = s \sum_{\beta \vdash s} \mu(\beta)
\prod_{k=1}^{s} \frac{([X^k] G)^{m_k(\beta)}}{m_k(\beta)!}$. -/
theorem coeff_logDeriv_eq_sum_partition_mobius {G : R⟦X⟧} (hG0 : constantCoeff G = 1)
    {a : ℕ → R} (hODE : X * d⁄dX G = (mk fun n ↦ if n = 0 then 0 else a n) * G)
    {s : ℕ} (hs : 1 ≤ s) :
    a s = (s : R) * ∑ β : Nat.Partition s, (PaperLib.Nat.Partition.mobiusWeight β : R) *
      ∏ k ∈ Finset.Icc 1 s,
        algebraMap ℚ R (1 / ((β.parts.count k)! : ℚ)) * (coeff k G) ^ (β.parts.count k) := by
  let F : ℕ → R := fun k ↦ if k = 0 then 0 else (k ! : R) * coeff k G
  let J : ℕ → R := fun k ↦ if k = 0 then 0 else ((k - 1)! : R) * a k
  have hF0 : F 0 = 0 := by simp [F]
  have hJ0 : J 0 = 0 := by simp [J]
  have hGeq : 1 + egf F = G := by
    ext (_ | n)
    · simp [F, coeff_zero_eq_constantCoeff, hG0]
    · simp only [map_add, coeff_one, Nat.add_one_ne_zero, ↓reduceIte, coeff_egf, F, zero_add,
        ← mul_assoc]
      have hne : ((n + 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac : algebraMap ℚ R (1 / ((n + 1)! : ℚ)) * ((n + 1)! : R) = 1 := by
        rw [← map_natCast (algebraMap ℚ R) (n + 1)!, ← map_mul, one_div_mul_cancel hne, map_one]
      rw [hfac, one_mul]
  have hFJ : 1 + egf F = (exp R).subst (egf J) := by
    rw [hGeq]
    exact exp_subst_logOf_eq_of_X_mul_derivative hG0 hODE
  have hinv := bell_mobius_inversion_prod hF0 hJ0 hFJ hs
  have hsne : s ≠ 0 := Nat.ne_of_gt hs
  have hJs : J s = ((s - 1)! : R) * a s := by simp [J, hsne]
  rw [hJs] at hinv
  have hmul := congrArg (algebraMap ℚ R (1 / ((s - 1)! : ℚ)) * ·) hinv
  have hs1ne : ((s - 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - 1))
  have hfac1 : algebraMap ℚ R (1 / ((s - 1)! : ℚ)) * ((s - 1)! : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) (s - 1)!, ← map_mul, one_div_mul_cancel hs1ne, map_one]
  have hfac2 : algebraMap ℚ R (1 / ((s - 1)! : ℚ)) * (s ! : R) = (s : R) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
    rw [Nat.add_sub_cancel, ← map_natCast (algebraMap ℚ R) ((m + 1)!), ← map_mul]
    have hq : (1 / (m ! : ℚ)) * ((m + 1)! : ℚ) = ((m + 1 : ℕ) : ℚ) := by
      have hmne : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp
    rw [hq, map_natCast]
  rw [← mul_assoc, hfac1, one_mul, ← mul_assoc, hfac2] at hmul
  rw [hmul]
  congr 1
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkne : k ≠ 0 := Nat.ne_of_gt hk1
  have hkne' : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [show F k = (k ! : R) * coeff k G from by simp [F, hkne], mul_pow, ← mul_assoc]
  congr 1
  rw [← map_natCast (algebraMap ℚ R) (k !), ← map_pow, ← map_mul]
  congr 1
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (β.parts.count k)),
    pow_ne_zero (β.parts.count k) hkne']

end OGFBellInversion

end PaperLib.PowerSeries

/-! ### Low-Degree Evaluations and Concrete Non-Vacuity Witnesses -/

namespace PaperLib.Nat.Partition

open _root_.Nat.Partition

section LowDegree

variable {R : Type*} [CommRing R]

/-- Complete Bell polynomial at degree $1$: $B_1(Y) = Y_1$. -/
theorem completeBell_one (Y : ℕ → R) : completeBell 1 Y = Y 1 := by
  have huniv : (Finset.univ : Finset (Nat.Partition 1)) = {indiscrete 1} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim p (indiscrete 1)
  rw [completeBell_def, partitionTrace_def, huniv, Finset.sum_singleton, bellWeight_indiscrete,
    Nat.cast_one, one_mul, monomial_indiscrete le_rfl]

/-- Complete Bell polynomial at degree $2$: $B_2(Y) = Y_2 + Y_1^2$. -/
theorem completeBell_two (Y : ℕ → R) : completeBell 2 Y = Y 2 + Y 1 ^ 2 := by
  have huniv : (Finset.univ : Finset (Nat.Partition 2)) =
      {indiscrete 2, TauCeti.Nat.Partition.ones 2} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_contra h
    push Not at h
    have hne0 : p.parts ≠ 0 := fun h0 ↦ by
      have := p.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne0
    have ha_le : a ≤ 2 := p.le_of_mem_parts ha
    have ha_ge : 1 ≤ a := p.parts_pos ha
    have hcase : a = 1 ∨ a = 2 := by omega
    rcases hcase with rfl | rfl
    · obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
      have htsum : t.sum = 1 := by
        have := p.parts_sum; rw [ht, Multiset.sum_cons] at this; omega
      have htne : t ≠ 0 := fun h0 ↦ by rw [h0, Multiset.sum_zero] at htsum; omega
      obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero htne
      have hb_pos : 0 < b := p.parts_pos (ht ▸ Multiset.mem_cons_of_mem hb)
      have hb_le : b ≤ 1 := by simpa [htsum] using Multiset.le_sum_of_mem hb
      have hb1 : b = 1 := by omega
      subst hb1
      obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hb
      have husum : u.sum = 0 := by rw [hu, Multiset.sum_cons] at htsum; omega
      have hu0 : u = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦
        (p.parts_pos (ht ▸ Multiset.mem_cons_of_mem (hu ▸ Multiset.mem_cons_of_mem hx))).ne'
          (Multiset.sum_eq_zero_iff.mp husum x hx)
      apply h.2
      exact Nat.Partition.ext (by rw [ht, hu, hu0, TauCeti.Nat.Partition.ones_parts]; rfl)
    · obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
      have htsum : t.sum = 0 := by
        have := p.parts_sum; rw [ht, Multiset.sum_cons] at this; omega
      have ht0 : t = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦
        (p.parts_pos (ht ▸ Multiset.mem_cons_of_mem hx)).ne'
          (Multiset.sum_eq_zero_iff.mp htsum x hx)
      apply h.1
      exact Nat.Partition.ext (by rw [ht, ht0, indiscrete_parts (by decide)]; rfl)
  have hne : indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := fun heq ↦ by
    have := congrArg (fun p : Nat.Partition 2 ↦ p.parts.card) heq
    simp [indiscrete_parts, TauCeti.Nat.Partition.ones_parts] at this
  have hones_bell : bellWeight (TauCeti.Nat.Partition.ones 2) = 1 := by
    rw [bellWeight_def, Multiset.bell_eq, TauCeti.Nat.Partition.ones_parts]
    decide
  rw [completeBell_def, partitionTrace_def, huniv, Finset.sum_pair hne, bellWeight_indiscrete,
    hones_bell, Nat.cast_one, one_mul, one_mul, monomial_indiscrete (by decide)]
  simp only [monomial_def, TauCeti.Nat.Partition.ones_parts, Multiset.replicate_succ,
    Multiset.replicate_zero, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
    Multiset.prod_zero, mul_one]
  ring

end LowDegree

end PaperLib.Nat.Partition

namespace PaperLib.PowerSeries

open _root_.PowerSeries

/-- Concrete non-vacuity witness for `coeff_egf_eq_completeBell` and `bell_mobius_inversion`
on $1 + \widehat{\mathcal{E}}(F) = \exp(X) = \exp(\widehat{\mathcal{E}}(J))$ over $\mathbb{Q}$ at
$s = 2$, where $F(k) = 1$ ($k \ge 1$) and $J(1) = 1$, $J(k) = 0$ ($k \neq 1$). -/
private theorem bell_mobius_inversion_witness :
    let F : ℕ → ℚ := fun k ↦ if k = 0 then 0 else 1
    let J : ℕ → ℚ := fun k ↦ if k = 1 then 1 else 0
    1 + egf F = (exp ℚ).subst (egf J) ∧
      F 2 = PaperLib.Nat.Partition.completeBell 2 J ∧
      J 2 = PaperLib.Nat.Partition.partitionTrace 2
        (fun β ↦ (PaperLib.Nat.Partition.mobiusWeight β : ℚ) *
          (PaperLib.Nat.Partition.bellWeight β : ℚ)) F := by
  let F : ℕ → ℚ := fun k ↦ if k = 0 then 0 else 1
  let J : ℕ → ℚ := fun k ↦ if k = 1 then 1 else 0
  have hF : 1 + egf F = exp ℚ := by
    ext (_ | n) <;> simp [F]
  have hJ : egf J = X := by
    ext n
    rcases n with _ | _ | n <;> simp [J, coeff_X]
  have heq : 1 + egf F = (exp ℚ).subst (egf J) := by
    rw [hF, hJ, X_subst]
  exact ⟨heq, coeff_egf_eq_completeBell rfl heq (by decide),
    bell_mobius_inversion rfl rfl heq (by decide)⟩

end PaperLib.PowerSeries
