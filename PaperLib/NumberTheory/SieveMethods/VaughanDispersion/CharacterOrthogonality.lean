module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Dirichlet Character Orthogonality, Plancherel Dispersion, and Conductor Reduction

For $f : \mathbb{N} \to \mathbb{C}$ on a finite set $S \subseteq \mathbb{N}$ and modulus $q \ge 1$,
the distribution of $f$ across $u \in (\mathbb{Z}/q\mathbb{Z})^\times$ relative to
$\varphi(q)^{-1} \sum_{n \in S,\, (n, q) = 1} f(n)$ is governed by Dirichlet characters modulo $q$
(H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chs. 4, 24, 28;
R. C. Vaughan, *C. R. Acad. Sci. Paris Sér. A* 285 (1977), A981–A983):

1. **Discrepancy and dispersion**: `classSum`, `coprimeTotal`, `classDiscrepancy`, `dispersionL2`,
   `maxClassDiscrepancy`, `natModMaxDiscrepancy`, and real wrappers `realClassSum` through
   `realMaxClassDiscrepancy`.
2. **Fourier inversion and Plancherel**: dual orthogonality on $(\mathbb{Z}/q\mathbb{Z})^\times$,
   inversion for `classSum` and `classDiscrepancy`, the $L^1$ bound on `maxClassDiscrepancy`, the
   Plancherel identity for `dispersionL2`, and the uncentered second-moment decomposition.
3. **Conductor reduction and outer-$r$ bilinear factorization**: pointwise identity
   $\chi(n) = \mathbf{1}_{(n, q/d) = 1}\,\chi^*(n)$, `coprimeRestrict`, the divisor-primitive
   bijection, outer-$r$ modulus rearrangement over $2 \le q \le Q$, and multiplicative separation
   of $(m k, r) = 1$ for `bilinearTwistedSum` and `bilinearSeq`.
4. **Sanity checks and sharpness witnesses**: explicit evaluations at $q = 3, 4$, sharpness of
   subtracting $\chi = 1$ at $q = 3$, upper-bound equality at $q = 4$, and an imprimitive character
   modulo $6$ witnessing $\chi(2) = 0 \ne \chi^*(2)$.

## Main declarations

- **Section 1**: `classSum`, `coprimeTotal`, `isUnit_natCast_zmod_iff_coprime`,
  `classDiscrepancy`, `dispersionL2`,
  `maxClassDiscrepancy`, `sq_maxClassDiscrepancy_le_dispersionL2`,
  `dispersionL2_le_totient_mul_sq_maxClassDiscrepancy`, `natModMaxDiscrepancy`, `realDispersionL2`.
- **Section 2**: `twistedSum`, `twistedSum_one`, `apply_unit_inv_eq_star`,
  `classSum_eq_inv_totient_mul_sum_twistedSum`,
  `classDiscrepancy_eq_inv_totient_mul_sum_nonprincipal`,
  `maxClassDiscrepancy_le_inv_totient_mul_sum_nonprincipal`,
  `dispersionL2_eq_inv_totient_mul_sum_nonprincipal`.
- **Section 3**: `conductor_pos`, `ne_one_iff_one_lt_conductor`, `conductor_mul_quotient`,
  `coprimeRestrict`,
  `apply_natCast_eq_coprimeIndicator_mul_primitiveCharacter`,
  `sum_nonprincipal_eq_sum_divisors_primitive`, `sum_Icc_divisors_erase_one_eq_sum_outer_quotient`,
  `bilinearTwistedSum`, `sum_Icc_inv_totient_nonprincipal_bilinearTwistedSum_le`.
- **Section 4**: `dispersionL2_indicatorOneSeq_mod_three`,
  `uncentered_ne_dispersionL2_const_one_mod_three`, `dispersionL2_altModFourSeq`,
  `exists_imprimitive_mod_six_apply_two_ne_primitive`.
-/

@[expose] public section

open Finset

namespace NumberTheory.SieveMethods.VaughanDispersion.CharacterOrthogonality

/-- Local classical decidability of `DirichletCharacter.IsPrimitive` modulo `q`. -/
noncomputable local instance instDecidablePredIsPrimitive (q : ℕ) :
    DecidablePred (DirichletCharacter.IsPrimitive (R := ℂ) (n := q)) := Classical.decPred _

/-- Local classical decidability of `IsUnit` in `ZMod q`. -/
noncomputable local instance instDecidableIsUnitZMod (q : ℕ) (x : ZMod q) :
    Decidable (IsUnit x) := Classical.propDecidable _

/-- Local classical decidable equality on `DirichletCharacter ℂ q`. -/
noncomputable local instance instDecidableEqDirichletCharacter (q : ℕ) :
    DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _

/-! ### 1. Coprime Progression Discrepancy, Maximum Error, and $L^2$ Dispersion -/

/-- Sum of $f : \mathbb{N} \to \mathbb{C}$ over $n \in S$ in residue class $a \bmod q$. -/
noncomputable def classSum (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) (a : ZMod q) : ℂ :=
  ∑ n ∈ S.filter (fun n : ℕ ↦ (n : ZMod q) = a), f n

/-- Definitional expansion of `classSum`. -/
theorem classSum_def (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) (a : ZMod q) :
    classSum f S q a = ∑ n ∈ S.filter (fun n : ℕ ↦ (n : ZMod q) = a), f n := rfl

/-- Partitioning $S$ across $\mathbb{Z}/q\mathbb{Z}$ recovers $\sum_{n \in S} f(n)$. -/
theorem sum_univ_classSum (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    (∑ a : ZMod q, classSum f S q a) = ∑ n ∈ S, f n := by
  simp_rw [classSum_def]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f

/-- Total sum of $f$ over $n \in S$ projecting to $(\mathbb{Z}/q\mathbb{Z})^\times$. -/
noncomputable def coprimeTotal (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) : ℂ :=
  ∑ n ∈ S.filter (fun n : ℕ ↦ IsUnit (n : ZMod q)), f n

/-- Definitional expansion of `coprimeTotal`. -/
theorem coprimeTotal_def (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) :
    coprimeTotal f S q = ∑ n ∈ S.filter (fun n : ℕ ↦ IsUnit (n : ZMod q)), f n := rfl

/-- A natural number $n$ projects to a unit in $\mathbb{Z}/q\mathbb{Z}$ iff $\gcd(n, q) = 1$. -/
theorem isUnit_natCast_zmod_iff_coprime (n q : ℕ) :
    IsUnit (n : ZMod q) ↔ n.Coprime q :=
  ZMod.isUnit_iff_coprime n q

/-- Equivalence of `coprimeTotal` with summing over $n \in S$ satisfying `n.Coprime q`. -/
theorem coprimeTotal_eq_sum_filter_coprime (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) :
    coprimeTotal f S q = ∑ n ∈ S.filter (fun n : ℕ ↦ n.Coprime q), f n := by
  rw [coprimeTotal_def]
  refine Finset.sum_congr (Finset.ext fun n ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, ZMod.isUnit_iff_coprime]

/-- Decomposition of $\sum_{n \in S} f(n)$ into coprime and non-coprime terms modulo $q$. -/
theorem sum_eq_coprimeTotal_add_not_coprime (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) :
    (∑ n ∈ S, f n) = coprimeTotal f S q + ∑ n ∈ S.filter (fun n : ℕ ↦ ¬ n.Coprime q), f n := by
  rw [coprimeTotal_eq_sum_filter_coprime, Finset.sum_filter_add_sum_filter_not]

/-- Norm bound for the difference between `coprimeTotal` and the full sum over $S$. -/
theorem norm_coprimeTotal_sub_sum_le (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) :
    ‖coprimeTotal f S q - ∑ n ∈ S, f n‖ ≤ ∑ n ∈ S.filter (fun n : ℕ ↦ ¬ n.Coprime q), ‖f n‖ := by
  rw [sum_eq_coprimeTotal_add_not_coprime f S q, sub_add_cancel_left, norm_neg]
  exact norm_sum_le _ _

/-- Summing `classSum` over all $u \in (\mathbb{Z}/q\mathbb{Z})^\times$ recovers `coprimeTotal`. -/
theorem sum_units_classSum_eq_coprimeTotal (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    (∑ u : (ZMod q)ˣ, classSum f S q (u : ZMod q)) = coprimeTotal f S q := by
  rw [coprimeTotal_def]
  simp_rw [classSum_def]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr (Finset.ext fun n ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨u, hn, hu⟩ ↦ ⟨hn, hu ▸ u.isUnit⟩, fun ⟨hn, hu⟩ ↦ ⟨hu.unit, hn, hu.unit_spec.symm⟩⟩
  · intro u _ v _ huv
    refine Finset.disjoint_left.mpr fun n hnu hnv ↦ huv ?_
    rw [Finset.mem_filter] at hnu hnv
    exact Units.ext (hnu.2.symm.trans hnv.2)

/-- Centered progression discrepancy on $u \in (\mathbb{Z}/q\mathbb{Z})^\times$. -/
noncomputable def classDiscrepancy (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) (u : (ZMod q)ˣ) : ℂ :=
  classSum f S q (u : ZMod q) - coprimeTotal f S q / (q.totient : ℂ)

/-- Definitional expansion of `classDiscrepancy`. -/
theorem classDiscrepancy_def (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) (u : (ZMod q)ˣ) :
    classDiscrepancy f S q u =
      classSum f S q (u : ZMod q) - coprimeTotal f S q / (q.totient : ℂ) := rfl

/-- Zero-mean identity: `classDiscrepancy` sums to zero across $(\mathbb{Z}/q\mathbb{Z})^\times$. -/
theorem sum_units_classDiscrepancy_eq_zero (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    (∑ u : (ZMod q)ˣ, classDiscrepancy f S q u) = 0 := by
  have htot_ne : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp_rw [classDiscrepancy_def]
  rw [Finset.sum_sub_distrib, sum_units_classSum_eq_coprimeTotal, Finset.sum_const,
    Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_div_cancel₀ _ htot_ne, sub_self]

/-- Triangle inequality comparing deviation from $M / \varphi(q)$ against `classDiscrepancy`. -/
theorem norm_classSum_sub_div_totient_le (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) (u : (ZMod q)ˣ)
    (M : ℂ) :
    ‖classSum f S q (u : ZMod q) - M / (q.totient : ℂ)‖ ≤
      ‖classDiscrepancy f S q u‖ + ‖coprimeTotal f S q - M‖ / (q.totient : ℝ) := by
  have hsplit : classSum f S q (u : ZMod q) - M / (q.totient : ℂ) =
      classDiscrepancy f S q u + (coprimeTotal f S q - M) / (q.totient : ℂ) := by
    rw [classDiscrepancy_def]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, Complex.norm_natCast]

/-- Mean-square $L^2$ progression dispersion across $(\mathbb{Z}/q\mathbb{Z})^\times$. -/
noncomputable def dispersionL2 (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] : ℝ :=
  ∑ u : (ZMod q)ˣ, ‖classDiscrepancy f S q u‖ ^ 2

/-- Definitional expansion of `dispersionL2`. -/
theorem dispersionL2_def (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    dispersionL2 f S q = ∑ u : (ZMod q)ˣ, ‖classDiscrepancy f S q u‖ ^ 2 := rfl

/-- Nonnegativity of `dispersionL2`. -/
theorem dispersionL2_nonneg (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    0 ≤ dispersionL2 f S q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Maximum progression discrepancy across $(\mathbb{Z}/q\mathbb{Z})^\times$, defined via
`Finset.univ.sup` in `NNReal` and coerced to `ℝ`. -/
noncomputable def maxClassDiscrepancy (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] : ℝ :=
  ((Finset.univ.sup fun u : (ZMod q)ˣ ↦ Real.toNNReal ‖classDiscrepancy f S q u‖ : NNReal) : ℝ)

/-- Definitional expansion of `maxClassDiscrepancy`. -/
theorem maxClassDiscrepancy_def (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    maxClassDiscrepancy f S q =
      ((Finset.univ.sup fun u : (ZMod q)ˣ ↦
        Real.toNNReal ‖classDiscrepancy f S q u‖ : NNReal) : ℝ) := rfl

/-- Nonnegativity of `maxClassDiscrepancy`. -/
theorem maxClassDiscrepancy_nonneg (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    0 ≤ maxClassDiscrepancy f S q :=
  NNReal.coe_nonneg _

/-- Every unit class $u \in (\mathbb{Z}/q\mathbb{Z})^\times$ has discrepancy norm at most
`maxClassDiscrepancy`. -/
theorem norm_classDiscrepancy_le_maxClassDiscrepancy (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q]
    (u : (ZMod q)ˣ) :
    ‖classDiscrepancy f S q u‖ ≤ maxClassDiscrepancy f S q := by
  rw [maxClassDiscrepancy_def]
  have hle := Finset.le_sup (f := fun v : (ZMod q)ˣ ↦ Real.toNNReal ‖classDiscrepancy f S q v‖)
    (Finset.mem_univ u)
  have hcoe := NNReal.coe_le_coe.mpr hle
  rwa [Real.coe_toNNReal _ (norm_nonneg _)] at hcoe

/-- Upper-bound criterion for `maxClassDiscrepancy`. -/
theorem maxClassDiscrepancy_le (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u : (ZMod q)ˣ, ‖classDiscrepancy f S q u‖ ≤ B) :
    maxClassDiscrepancy f S q ≤ B := by
  rw [maxClassDiscrepancy_def, ← Real.coe_toNNReal B hB, NNReal.coe_le_coe]
  exact Finset.sup_le fun u _ ↦ Real.toNNReal_le_toNNReal (h u)

/-- Some unit residue class in $(\mathbb{Z}/q\mathbb{Z})^\times$ attains `maxClassDiscrepancy`. -/
theorem exists_unit_norm_eq_maxClassDiscrepancy (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    ∃ u : (ZMod q)ˣ, ‖classDiscrepancy f S q u‖ = maxClassDiscrepancy f S q := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (ZMod q)ˣ)
    Finset.univ_nonempty (fun v : (ZMod q)ˣ ↦ Real.toNNReal ‖classDiscrepancy f S q v‖)
  exact ⟨u, by rw [maxClassDiscrepancy_def, hu, Real.coe_toNNReal _ (norm_nonneg _)]⟩

/-- Lower bound $\mathrm{maxClassDiscrepancy}(f, S, q)^2 \le \mathrm{dispersionL2}(f, S, q)$. -/
theorem sq_maxClassDiscrepancy_le_dispersionL2 (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    maxClassDiscrepancy f S q ^ 2 ≤ dispersionL2 f S q := by
  obtain ⟨u₀, hu₀⟩ := exists_unit_norm_eq_maxClassDiscrepancy f S q
  rw [← hu₀, dispersionL2_def]
  exact Finset.single_le_sum (f := fun u : (ZMod q)ˣ ↦ ‖classDiscrepancy f S q u‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ u₀)

/-- Upper bound $\mathrm{dispersionL2}(f, S, q) \le \varphi(q)\,\mathrm{maxClassDiscrepancy}^2$. -/
theorem dispersionL2_le_totient_mul_sq_maxClassDiscrepancy (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ)
    [NeZero q] :
    dispersionL2 f S q ≤ (q.totient : ℝ) * maxClassDiscrepancy f S q ^ 2 := by
  rw [dispersionL2_def]
  refine (Finset.sum_le_sum fun u _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (norm_classDiscrepancy_le_maxClassDiscrepancy f S q u) 2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]

/-- Totalized natural-representative maximum progression discrepancy over
$\{a < q \mid \gcd(a, q) = 1\}$. -/
noncomputable def natModMaxDiscrepancy (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) : ℝ :=
  ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
    Real.toNNReal ‖classSum f S q (a : ZMod q) -
      coprimeTotal f S q / (q.totient : ℂ)‖ : NNReal) : ℝ)

/-- Definitional expansion of `natModMaxDiscrepancy`. -/
theorem natModMaxDiscrepancy_def (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) :
    natModMaxDiscrepancy f S q =
      ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
        Real.toNNReal ‖classSum f S q (a : ZMod q) -
          coprimeTotal f S q / (q.totient : ℂ)‖ : NNReal) : ℝ) := rfl

/-- For every nonzero modulus $q$, `natModMaxDiscrepancy` coincides with `maxClassDiscrepancy`. -/
@[simp]
theorem natModMaxDiscrepancy_eq_maxClassDiscrepancy (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    natModMaxDiscrepancy f S q = maxClassDiscrepancy f S q := by
  apply le_antisymm
  · rw [natModMaxDiscrepancy_def, ← Real.coe_toNNReal (maxClassDiscrepancy f S q)
      (maxClassDiscrepancy_nonneg f S q), NNReal.coe_le_coe]
    refine Finset.sup_le fun a ha ↦ Real.toNNReal_le_toNNReal ?_
    have hu := norm_classDiscrepancy_le_maxClassDiscrepancy f S q
      (ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).2)
    rwa [classDiscrepancy_def, ZMod.coe_unitOfCoprime] at hu
  · refine maxClassDiscrepancy_le f S q (NNReal.coe_nonneg _) fun u ↦ ?_
    have hmem : (u : ZMod q).val ∈ (Finset.range q).filter (·.Coprime q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
    have hle := NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun a : ℕ ↦ Real.toNNReal ‖classSum f S q (a : ZMod q) -
        coprimeTotal f S q / (q.totient : ℂ)‖) hmem)
    rwa [Real.coe_toNNReal _ (norm_nonneg _), ZMod.natCast_zmod_val, ← classDiscrepancy_def] at hle

/-- At $q = 1$, `natModMaxDiscrepancy` vanishes. -/
theorem natModMaxDiscrepancy_one (f : ℕ → ℂ) (S : Finset ℕ) : natModMaxDiscrepancy f S 1 = 0 := by
  rw [natModMaxDiscrepancy_def, show (Finset.range 1).filter (·.Coprime 1) = {0} by decide,
    Finset.sup_singleton, Nat.totient_one, Nat.cast_one, div_one,
    coprimeTotal_eq_sum_filter_coprime, classSum_def]
  have hf1 : S.filter (fun n : ℕ ↦ (n : ZMod 1) = ((0 : ℕ) : ZMod 1)) = S := by
    ext n
    simp [Subsingleton.elim (n : ZMod 1) 0]
  rw [hf1, show S.filter (fun n : ℕ ↦ n.Coprime 1) = S by simp, sub_self, norm_zero,
    Real.toNNReal_zero, NNReal.coe_zero]

/-- Real-valued residue-class sum for $f : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def realClassSum (f : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) (a : ZMod q) : ℝ :=
  ∑ n ∈ S.filter (fun n : ℕ ↦ (n : ZMod q) = a), f n

/-- Definitional expansion of `realClassSum`. -/
theorem realClassSum_def (f : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) (a : ZMod q) :
    realClassSum f S q a = ∑ n ∈ S.filter (fun n : ℕ ↦ (n : ZMod q) = a), f n := rfl

/-- Complex cast of `realClassSum` agrees with `classSum`. -/
@[simp]
theorem ofReal_realClassSum (f : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) (a : ZMod q) :
    (realClassSum f S q a : ℂ) = classSum (fun n ↦ (f n : ℂ)) S q a := by
  rw [realClassSum_def, classSum_def, Complex.ofReal_sum]

/-- Real-valued coprime total for $f : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def realCoprimeTotal (f : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) : ℝ :=
  ∑ n ∈ S.filter (fun n : ℕ ↦ IsUnit (n : ZMod q)), f n

/-- Definitional expansion of `realCoprimeTotal`. -/
theorem realCoprimeTotal_def (f : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) :
    realCoprimeTotal f S q = ∑ n ∈ S.filter (fun n : ℕ ↦ IsUnit (n : ZMod q)), f n := rfl

/-- Complex cast of `realCoprimeTotal` agrees with `coprimeTotal`. -/
@[simp]
theorem ofReal_realCoprimeTotal (f : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) :
    (realCoprimeTotal f S q : ℂ) = coprimeTotal (fun n ↦ (f n : ℂ)) S q := by
  rw [realCoprimeTotal_def, coprimeTotal_def, Complex.ofReal_sum]

/-- Real-valued centered progression discrepancy on $(\mathbb{Z}/q\mathbb{Z})^\times$. -/
noncomputable def realClassDiscrepancy (f : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) (u : (ZMod q)ˣ) : ℝ :=
  realClassSum f S q (u : ZMod q) - realCoprimeTotal f S q / (q.totient : ℝ)

/-- Definitional expansion of `realClassDiscrepancy`. -/
theorem realClassDiscrepancy_def (f : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) (u : (ZMod q)ˣ) :
    realClassDiscrepancy f S q u =
      realClassSum f S q (u : ZMod q) - realCoprimeTotal f S q / (q.totient : ℝ) := rfl

/-- Complex cast of `realClassDiscrepancy` agrees with `classDiscrepancy`. -/
@[simp]
theorem ofReal_realClassDiscrepancy (f : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) (u : (ZMod q)ˣ) :
    (realClassDiscrepancy f S q u : ℂ) = classDiscrepancy (fun n ↦ (f n : ℂ)) S q u := by
  rw [realClassDiscrepancy_def, classDiscrepancy_def]
  push_cast
  rw [ofReal_realClassSum, ofReal_realCoprimeTotal]

/-- Real-valued $L^2$ progression dispersion across $(\mathbb{Z}/q\mathbb{Z})^\times$. -/
noncomputable def realDispersionL2 (f : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) [NeZero q] : ℝ :=
  ∑ u : (ZMod q)ˣ, realClassDiscrepancy f S q u ^ 2

/-- Definitional expansion of `realDispersionL2`. -/
theorem realDispersionL2_def (f : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    realDispersionL2 f S q = ∑ u : (ZMod q)ˣ, realClassDiscrepancy f S q u ^ 2 := rfl

/-- `realDispersionL2` coincides with complex `dispersionL2` of the cast sequence. -/
@[simp]
theorem realDispersionL2_eq_dispersionL2 (f : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    realDispersionL2 f S q = dispersionL2 (fun n ↦ (f n : ℂ)) S q := by
  rw [realDispersionL2_def, dispersionL2_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← ofReal_realClassDiscrepancy, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Real-valued maximum progression discrepancy across $(\mathbb{Z}/q\mathbb{Z})^\times$. -/
noncomputable def realMaxClassDiscrepancy (f : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) [NeZero q] : ℝ :=
  ((Finset.univ.sup fun u : (ZMod q)ˣ ↦ Real.toNNReal |realClassDiscrepancy f S q u| : NNReal) : ℝ)

/-- Definitional expansion of `realMaxClassDiscrepancy`. -/
theorem realMaxClassDiscrepancy_def (f : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    realMaxClassDiscrepancy f S q =
      ((Finset.univ.sup fun u : (ZMod q)ˣ ↦
        Real.toNNReal |realClassDiscrepancy f S q u| : NNReal) : ℝ) := rfl

/-- `realMaxClassDiscrepancy` coincides with complex `maxClassDiscrepancy` of the cast sequence. -/
@[simp]
theorem realMaxClassDiscrepancy_eq_maxClassDiscrepancy (f : ℕ → ℝ) (S : Finset ℕ) (q : ℕ)
    [NeZero q] :
    realMaxClassDiscrepancy f S q = maxClassDiscrepancy (fun n ↦ (f n : ℂ)) S q := by
  rw [realMaxClassDiscrepancy_def, maxClassDiscrepancy_def]
  congr 1
  refine Finset.sup_congr rfl fun u _ ↦ ?_
  rw [← ofReal_realClassDiscrepancy, Complex.norm_real, Real.norm_eq_abs]

/-! ### 2. Exact Dirichlet-Character Fourier Expansion and Plancherel Dispersion Identity -/

/-- Character-twisted finite sum $\sum_{n \in S} f(n)\,\chi(n)$ modulo $q$. -/
noncomputable def twistedSum (f : ℕ → ℂ) (S : Finset ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ S, f n * χ (n : ZMod q)

/-- Definitional expansion of `twistedSum`. -/
theorem twistedSum_def (f : ℕ → ℂ) (S : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    twistedSum f S χ = ∑ n ∈ S, f n * χ (n : ZMod q) := rfl

/-- Subtractivity of `twistedSum` in $f$. -/
theorem twistedSum_sub (f g : ℕ → ℂ) (S : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    twistedSum (fun n ↦ f n - g n) S χ = twistedSum f S χ - twistedSum g S χ := by
  simp_rw [twistedSum_def, sub_mul, Finset.sum_sub_distrib]

/-- Non-coprime terms vanish in `twistedSum`, restricting the sum to $\gcd(n, q) = 1$. -/
theorem twistedSum_eq_sum_filter_coprime (f : ℕ → ℂ) (S : Finset ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    twistedSum f S χ = ∑ n ∈ S.filter (fun n : ℕ ↦ n.Coprime q), f n * χ (n : ZMod q) := by
  rw [twistedSum_def]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ S) fun n hn hnot ↦ ?_
  have hncop : ¬ n.Coprime q := fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hn, hc⟩)
  have hnu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
  rw [MulChar.map_nonunit χ hnu, mul_zero]

/-- Twisting by the principal character $1 \bmod q$ recovers `coprimeTotal`. -/
@[simp]
theorem twistedSum_one (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) :
    twistedSum f S (1 : DirichletCharacter ℂ q) = coprimeTotal f S q := by
  rw [twistedSum_eq_sum_filter_coprime, coprimeTotal_eq_sum_filter_coprime]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr (Finset.mem_filter.mp hn).2
  rw [MulChar.one_apply hu, mul_one]

/-- Grouping $n \in S$ by reduced residue classes expresses `twistedSum` via `classSum`. -/
theorem twistedSum_eq_sum_units_classSum (f : ℕ → ℂ) (S : Finset ℕ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    twistedSum f S χ = ∑ u : (ZMod q)ˣ, classSum f S q (u : ZMod q) * χ (u : ZMod q) := by
  rw [twistedSum_def, ← sum_univ_classSum (fun n ↦ f n * χ (n : ZMod q)) S q]
  have hsplit : (∑ a : ZMod q, classSum (fun n ↦ f n * χ (n : ZMod q)) S q a) =
      ∑ a ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
        classSum (fun n ↦ f n * χ (n : ZMod q)) S q a := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ hnot ↦ ?_
    have hnu : ¬ IsUnit a := fun ha ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
    rw [classSum_def]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [(Finset.mem_filter.mp hn).2, MulChar.map_nonunit χ hnu, mul_zero]
  rw [hsplit]
  refine Finset.sum_bij (fun a ha ↦ (Finset.mem_filter.mp ha).2.unit)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ heq
    have hval := congrArg (fun u : (ZMod q)ˣ ↦ (u : ZMod q)) heq
    simpa [(Finset.mem_filter.mp ha₁).2.unit_spec, (Finset.mem_filter.mp ha₂).2.unit_spec]
      using hval
  · intro u _
    exact ⟨(u : ZMod q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, Units.ext rfl⟩
  · intro a ha
    rw [(Finset.mem_filter.mp ha).2.unit_spec, classSum_def, classSum_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]

/-- At any unit $u \in (\mathbb{Z}/q\mathbb{Z})^\times$, $\chi(u^{-1}) = \overline{\chi(u)}$. -/
theorem apply_unit_inv_eq_star {q : ℕ} (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = star (χ (u : ZMod q)) := by
  rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit]

/-- At any unit $u \in (\mathbb{Z}/q\mathbb{Z})^\times$, $\overline{\chi(u)}$ equals $\chi$
evaluated at `(u : ZMod q)⁻¹`. -/
theorem star_apply_unit_eq_inv {q : ℕ} (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    star (χ (u : ZMod q)) = χ ((u : ZMod q)⁻¹) := by
  have hnorm : ‖χ (u : ZMod q)‖ = 1 := χ.unit_norm_eq_one u
  have hne : χ (u : ZMod q) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  apply mul_right_cancel₀ hne
  have h1 : star (χ (u : ZMod q)) * χ (u : ZMod q) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hnorm]
    norm_num
  have h2 : χ ((u : ZMod q)⁻¹) * χ (u : ZMod q) = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit _ u.isUnit, map_one]
  exact h1.trans h2.symm

/-- First orthogonality relation on $(\mathbb{Z}/q\mathbb{Z})^\times$ across $\chi \bmod q$. -/
theorem sum_char_star_mul_char_eq {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (b : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, star (χ (u : ZMod q)) * χ b) =
      if (u : ZMod q) = b then (q.totient : ℂ) else 0 := by
  simp_rw [star_apply_unit_eq_inv]
  exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit b

/-- Second orthogonality relation for a single character over $(\mathbb{Z}/q\mathbb{Z})^\times$. -/
theorem sum_units_char_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑ u : (ZMod q)ˣ, χ (u : ZMod q)) = if χ = 1 then (q.totient : ℂ) else 0 := by
  split_ifs with hχ
  · subst hχ
    simp [ZMod.card_units_eq_totient]
  · have hex : ∃ u₀ : (ZMod q)ˣ, χ (u₀ : ZMod q) ≠ 1 := by
      by_contra! hall
      apply hχ
      ext u
      rw [hall u, MulChar.one_apply_coe]
    obtain ⟨u₀, hu₀⟩ := hex
    refine eq_zero_of_mul_eq_self_left hu₀ ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_bijective (fun u ↦ u₀ * u) (Group.mulLeft_bijective u₀) _ _ fun u ↦ ?_
    rw [Units.val_mul, map_mul]

/-- Second orthogonality relation for character pairs over $(\mathbb{Z}/q\mathbb{Z})^\times$. -/
theorem sum_units_char_mul_star_eq {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q) :
    (∑ u : (ZMod q)ˣ, χ (u : ZMod q) * star (ψ (u : ZMod q))) =
      if χ = ψ then (q.totient : ℂ) else 0 := by
  have hterm : ∀ u : (ZMod q)ˣ, χ (u : ZMod q) * star (ψ (u : ZMod q)) =
      (χ * ψ⁻¹) (u : ZMod q) := fun u ↦ by rw [MulChar.star_apply', MulChar.mul_apply]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, sum_units_char_eq]
  simp only [mul_inv_eq_one]

/-- **Exact Character Inversion for `classSum`**. -/
theorem classSum_eq_inv_totient_mul_sum_twistedSum (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q]
    (u : (ZMod q)ˣ) :
    classSum f S q (u : ZMod q) =
      (1 / (q.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ q, star (χ (u : ZMod q)) * twistedSum f S χ := by
  have htot_ne : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hsum : (∑ χ : DirichletCharacter ℂ q, star (χ (u : ZMod q)) * twistedSum f S χ) =
      (q.totient : ℂ) * classSum f S q (u : ZMod q) := by
    simp_rw [twistedSum_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ n : ℕ,
        (∑ χ : DirichletCharacter ℂ q, star (χ (u : ZMod q)) * (f n * χ (n : ZMod q))) =
          if (n : ZMod q) = (u : ZMod q) then (q.totient : ℂ) * f n else 0 := fun n ↦ by
      calc
        (∑ χ : DirichletCharacter ℂ q, star (χ (u : ZMod q)) * (f n * χ (n : ZMod q)))
          = f n * ∑ χ : DirichletCharacter ℂ q, star (χ (u : ZMod q)) * χ (n : ZMod q) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = f n * (if (u : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0) := by
            rw [sum_char_star_mul_char_eq]
        _ = if (n : ZMod q) = (u : ZMod q) then (q.totient : ℂ) * f n else 0 := by
            by_cases hnu : (n : ZMod q) = (u : ZMod q)
            · simp [hnu, mul_comm]
            · simp [hnu, Ne.symm hnu]
    simp_rw [hinner]
    rw [← Finset.sum_filter, ← Finset.mul_sum, classSum_def]
  rw [hsum, one_div, inv_mul_cancel_left₀ htot_ne]

/-- Character inversion for `classSum` written with $\chi(u^{-1})$. -/
theorem classSum_eq_inv_totient_mul_sum_unit_inv (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q]
    (u : (ZMod q)ˣ) :
    classSum f S q (u : ZMod q) =
      (1 / (q.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ q, χ ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * twistedSum f S χ := by
  simp_rw [apply_unit_inv_eq_star]
  exact classSum_eq_inv_totient_mul_sum_twistedSum f S q u

/-- **Non-Principal Character Formula for `classDiscrepancy`**. -/
theorem classDiscrepancy_eq_inv_totient_mul_sum_nonprincipal (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ)
    [NeZero q] (u : (ZMod q)ˣ) :
    classDiscrepancy f S q u =
      (1 / (q.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          star (χ (u : ZMod q)) * twistedSum f S χ := by
  rw [classDiscrepancy_def, classSum_eq_inv_totient_mul_sum_twistedSum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
    MulChar.one_apply_coe, star_one, one_mul, twistedSum_one, mul_add, one_div_mul_eq_div,
    add_sub_cancel_left]

/-- Pointwise $L^1$ character upper bound on `‖classDiscrepancy f S q u‖`. -/
theorem norm_classDiscrepancy_le_inv_totient_mul_sum_nonprincipal (f : ℕ → ℂ) (S : Finset ℕ)
    (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) :
    ‖classDiscrepancy f S q u‖ ≤
      (1 / (q.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ‖twistedSum f S χ‖ := by
  rw [classDiscrepancy_eq_inv_totient_mul_sum_nonprincipal, norm_mul, norm_div, norm_one,
    Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  refine Finset.sum_le_sum fun χ _ ↦ ?_
  rw [norm_mul, norm_star, χ.unit_norm_eq_one u, one_mul]

/-- **$L^1$ Character Bound on Maximum Error**. -/
theorem maxClassDiscrepancy_le_inv_totient_mul_sum_nonprincipal (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ)
    [NeZero q] :
    maxClassDiscrepancy f S q ≤
      (1 / (q.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ‖twistedSum f S χ‖ :=
  maxClassDiscrepancy_le f S q
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    (norm_classDiscrepancy_le_inv_totient_mul_sum_nonprincipal f S q)

/-- **Uncentered Plancherel Identity on $(\mathbb{Z}/q\mathbb{Z})^\times$**. -/
theorem sum_units_norm_classSum_sq_eq (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    (∑ u : (ZMod q)ˣ, ‖classSum f S q (u : ZMod q)‖ ^ 2) =
      (1 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q, ‖twistedSum f S χ‖ ^ 2 := by
  have htot_ne : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply Complex.ofReal_injective
  push_cast
  have hconj : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * star z := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj']
  simp_rw [hconj]
  have hrhs :
      (∑ χ : DirichletCharacter ℂ q, twistedSum f S χ * star (twistedSum f S χ)) =
        (q.totient : ℂ) *
          ∑ u : (ZMod q)ˣ, classSum f S q (u : ZMod q) * star (classSum f S q (u : ZMod q)) := by
    simp_rw [twistedSum_eq_sum_units_classSum f S, star_sum, star_mul', Finset.sum_mul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpair : ∀ v : (ZMod q)ˣ,
        (∑ x : DirichletCharacter ℂ q,
            classSum f S q (u : ZMod q) * x (u : ZMod q) *
              (star (classSum f S q (v : ZMod q)) * star (x (v : ZMod q)))) =
          if v = u then
            (q.totient : ℂ) *
              (classSum f S q (u : ZMod q) * star (classSum f S q (u : ZMod q)))
          else 0 := fun v ↦ by
      calc
        (∑ x : DirichletCharacter ℂ q,
            classSum f S q (u : ZMod q) * x (u : ZMod q) *
              (star (classSum f S q (v : ZMod q)) * star (x (v : ZMod q))))
          = classSum f S q (u : ZMod q) * star (classSum f S q (v : ZMod q)) *
              ∑ x : DirichletCharacter ℂ q, star (x (v : ZMod q)) * x (u : ZMod q) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = classSum f S q (u : ZMod q) * star (classSum f S q (v : ZMod q)) *
              (if (v : ZMod q) = (u : ZMod q) then (q.totient : ℂ) else 0) := by
            rw [sum_char_star_mul_char_eq v (u : ZMod q)]
        _ = if v = u then
              (q.totient : ℂ) *
                (classSum f S q (u : ZMod q) * star (classSum f S q (u : ZMod q)))
            else 0 := by
            by_cases hvu : v = u
            · subst hvu
              simp [mul_comm]
            · have hvuc : (v : ZMod q) ≠ (u : ZMod q) := fun hc ↦ hvu (Units.ext hc)
              simp [hvu, hvuc]
    simp_rw [hpair]
    simp [Finset.sum_ite_eq']
  rw [hrhs]
  field_simp

/-- **Uncentered Second-Moment Decomposition** across $(\mathbb{Z}/q\mathbb{Z})^\times$. -/
theorem sum_units_norm_classSum_sq_eq_add_dispersionL2 (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ)
    [NeZero q] :
    (∑ u : (ZMod q)ˣ, ‖classSum f S q (u : ZMod q)‖ ^ 2) =
      ‖coprimeTotal f S q‖ ^ 2 / (q.totient : ℝ) + dispersionL2 f S q := by
  have htot_ne : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply Complex.ofReal_injective
  rw [dispersionL2_def]
  push_cast
  have hconj : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * star z := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj']
  simp_rw [hconj, classDiscrepancy_def]
  set C : ℂ := coprimeTotal f S q
  set φ : ℂ := (q.totient : ℂ)
  have hstar_div : star (C / φ) = star C / φ := by
    rw [Complex.star_def, map_div₀, Complex.conj_natCast, ← Complex.star_def]
  have hexp : ∀ u : (ZMod q)ˣ,
      (classSum f S q (u : ZMod q) - C / φ) * star (classSum f S q (u : ZMod q) - C / φ) =
        (classSum f S q (u : ZMod q) * star (classSum f S q (u : ZMod q)) +
          C * star C / (φ * φ)) -
        (star C / φ * classSum f S q (u : ZMod q) +
          C / φ * star (classSum f S q (u : ZMod q))) := fun u ↦ by
    rw [star_sub, hstar_div]
    ring
  simp_rw [hexp]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, ← star_sum, sum_units_classSum_eq_coprimeTotal]
  change (∑ u : (ZMod q)ˣ, classSum f S q (u : ZMod q) * star (classSum f S q (u : ZMod q))) =
    C * star C / φ +
      ((∑ u : (ZMod q)ˣ, classSum f S q (u : ZMod q) * star (classSum f S q (u : ZMod q)) +
        φ * (C * star C / (φ * φ))) - (star C / φ * C + C / φ * star C))
  field_simp
  ring

/-- **Exact Plancherel $L^2$ Dispersion Identity**: `dispersionL2` equals $\varphi(q)^{-1}$ times
the sum of squared norms of `twistedSum` over non-principal characters $\chi \ne 1 \bmod q$. -/
theorem dispersionL2_eq_inv_totient_mul_sum_nonprincipal (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ)
    [NeZero q] :
    dispersionL2 f S q =
      (1 / (q.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ‖twistedSum f S χ‖ ^ 2 := by
  have h1 := sum_units_norm_classSum_sq_eq f S q
  have h2 := sum_units_norm_classSum_sq_eq_add_dispersionL2 f S q
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
    twistedSum_one, mul_add, one_div_mul_eq_div] at h1
  linarith

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, g i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrow : ∀ i ∈ s, (∑ j ∈ s, (g i - g j) ^ 2) =
      ((s.card : ℝ) * g i ^ 2 + ∑ j ∈ s, g j ^ 2) - 2 * g i * ∑ j ∈ s, g j := fun i _ ↦ by
    have hexp : ∀ j : ι, (g i - g j) ^ 2 = (g i ^ 2 + g j ^ 2) - 2 * g i * g j := fun _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum] at hnn
  nlinarith

/-- Cauchy–Schwarz bound on the squared $L^1$ sum of non-principal `twistedSum` norms. -/
theorem sq_sum_nonprincipal_norm_twistedSum_le (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ‖twistedSum f S χ‖) ^ 2 ≤
      ((q.totient - 1 : ℕ) : ℝ) * (q.totient : ℝ) * dispersionL2 f S q := by
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ.erase (1 : DirichletCharacter ℂ q))
    (fun χ ↦ ‖twistedSum f S χ‖)
  have hcard : (Finset.univ.erase (1 : DirichletCharacter ℂ q)).card = q.totient - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  rw [hcard] at hcs
  rw [dispersionL2_eq_inv_totient_mul_sum_nonprincipal]
  exact hcs.trans_eq (by field_simp)

/-! ### 3. Conductor Reduction to Primitive Characters and Outer-$r$ Bilinear Factorization -/

/-- Every Dirichlet character modulo $q \ne 0$ has positive conductor dividing $q$. -/
theorem conductor_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : 0 < χ.conductor :=
  Nat.pos_of_ne_zero χ.conductor_ne_zero

/-- A Dirichlet character modulo $q \ne 0$ is non-principal iff its conductor exceeds $1$. -/
theorem ne_one_iff_one_lt_conductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ ≠ 1 ↔ 1 < χ.conductor := by
  rw [Ne, DirichletCharacter.eq_one_iff_conductor_eq_one]
  have hpos : 0 < χ.conductor := conductor_pos χ
  omega

/-- Exact factorization $d \cdot (q / d) = q$ of $q$ by the conductor $d = \mathrm{cond}(\chi)$. -/
theorem conductor_mul_quotient {q : ℕ} (χ : DirichletCharacter ℂ q) :
    χ.conductor * (q / χ.conductor) = q :=
  Nat.mul_div_cancel' χ.conductor_dvd_level

/-- Coprimality to $q$ splits into $\mathrm{cond}(\chi)$ and $q / \mathrm{cond}(\chi)$. -/
theorem coprime_iff_coprime_conductor_and_quotient {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    Nat.Coprime n q ↔ Nat.Coprime n χ.conductor ∧ Nat.Coprime n (q / χ.conductor) := by
  conv_lhs => rw [← conductor_mul_quotient χ]
  exact Nat.coprime_mul_iff_right

/-- Pointwise conductor evaluation: $\chi(n) = \chi^*(n)$ when $\gcd(n, q) = 1$, else $0$. -/
theorem apply_natCast_eq_ite_coprime_primitiveCharacter {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) :
    χ (n : ZMod q) =
      if Nat.Coprime n q then χ.primitiveCharacter (n : ZMod χ.conductor) else 0 := by
  split_ifs with hcop
  · simpa only [Int.cast_natCast] using
      (χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hcop)).symm
  · exact MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime n q).mp hcop)

/-- Lifting $\psi \bmod d$ along $d \mid q$ multiplies pointwise evaluation on $\mathbb{N}$ by
$\mathbf{1}_{(n, q / d) = 1}$. -/
theorem changeLevel_dvd_natCast_apply {d q : ℕ} (hd : d ∣ q) (ψ : DirichletCharacter ℂ d) (n : ℕ) :
    DirichletCharacter.changeLevel hd ψ (n : ZMod q) =
      (if Nat.Coprime n (q / d) then (1 : ℂ) else 0) * ψ (n : ZMod d) := by
  have hdq : d * (q / d) = q := Nat.mul_div_cancel' hd
  by_cases hnr : Nat.Coprime n (q / d)
  · rw [ite_eq_left hnr, one_mul]
    by_cases hnd : Nat.Coprime n d
    · have hic : IsCoprime (n : ℤ) q := Nat.isCoprime_iff_coprime.mpr (hdq ▸ hnd.mul_right hnr)
      simpa only [Int.cast_natCast] using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd hic
    · have hnu_q : ¬ IsUnit (n : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime, ← hdq, Nat.coprime_mul_iff_right]
        exact fun h ↦ hnd h.1
      have hnu_d : ¬ IsUnit (n : ZMod d) := mt (ZMod.isUnit_iff_coprime n d).mp hnd
      rw [MulChar.map_nonunit _ hnu_q, MulChar.map_nonunit _ hnu_d]
  · rw [ite_eq_right hnr, zero_mul]
    have hnu_q : ¬ IsUnit (n : ZMod q) := by
      rw [ZMod.isUnit_iff_coprime, ← hdq, Nat.coprime_mul_iff_right]
      exact fun h ↦ hnr h.2
    exact MulChar.map_nonunit _ hnu_q

/-- **Sharp Conductor-Quotient Factorization Formula**:
$\chi(n) = \mathbf{1}_{(n, q / \mathrm{cond}(\chi)) = 1}\,\chi^*(n)$ for all $q, \chi, n$. -/
theorem apply_natCast_eq_coprimeIndicator_mul_primitiveCharacter {q : ℕ}
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ (n : ZMod q) =
      (if Nat.Coprime n (q / χ.conductor) then (1 : ℂ) else 0) *
        χ.primitiveCharacter (n : ZMod χ.conductor) := by
  conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
  exact changeLevel_dvd_natCast_apply χ.conductor_dvd_level χ.primitiveCharacter n

/-- Coprime-restricted sequence $f^{(r)}(n) = \mathbf{1}_{(n, r) = 1}\,f(n)$. -/
def coprimeRestrict (f : ℕ → ℂ) (r n : ℕ) : ℂ :=
  if Nat.Coprime n r then f n else 0

/-- Definitional expansion of `coprimeRestrict`. -/
theorem coprimeRestrict_def (f : ℕ → ℂ) (r n : ℕ) :
    coprimeRestrict f r n = if Nat.Coprime n r then f n else 0 := rfl

/-- At $r = 1$, `coprimeRestrict` leaves $f$ unchanged. -/
@[simp]
theorem coprimeRestrict_one (f : ℕ → ℂ) : coprimeRestrict f 1 = f := by
  ext n
  simp [coprimeRestrict_def]

/-- Pointwise norm contraction $\lVert f^{(r)}(n) \rVert \le \lVert f(n) \rVert$. -/
theorem norm_coprimeRestrict_le (f : ℕ → ℂ) (r n : ℕ) : ‖coprimeRestrict f r n‖ ≤ ‖f n‖ := by
  rw [coprimeRestrict_def]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

/-- $L^2$ norm contraction of `coprimeRestrict` on any finite index set $T$. -/
theorem sum_norm_coprimeRestrict_sq_le (f : ℕ → ℂ) (T : Finset ℕ) (r : ℕ) :
    (∑ n ∈ T, ‖coprimeRestrict f r n‖ ^ 2) ≤ ∑ n ∈ T, ‖f n‖ ^ 2 :=
  Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_coprimeRestrict_le f r n) 2

/-- Twisting $f$ by `changeLevel hd ψ` equals twisting `coprimeRestrict f (q / d)` by $\psi$. -/
theorem twistedSum_changeLevel_dvd (f : ℕ → ℂ) (S : Finset ℕ) {d q : ℕ} (hd : d ∣ q)
    (ψ : DirichletCharacter ℂ d) :
    twistedSum f S (DirichletCharacter.changeLevel hd ψ) =
      twistedSum (coprimeRestrict f (q / d)) S ψ := by
  rw [twistedSum_def, twistedSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [changeLevel_dvd_natCast_apply hd ψ n, coprimeRestrict_def]
  split_ifs
  · ring
  · ring

/-- Twisting $f$ by $\chi \bmod q$ equals twisting `coprimeRestrict f (q / χ.conductor)` by
`χ.primitiveCharacter`. -/
theorem twistedSum_eq_primitive_coprimeRestrict (f : ℕ → ℂ) (S : Finset ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    twistedSum f S χ =
      twistedSum (coprimeRestrict f (q / χ.conductor)) S χ.primitiveCharacter := by
  conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
  exact twistedSum_changeLevel_dvd f S χ.conductor_dvd_level χ.primitiveCharacter

/-- Modulus-level support-difference bound between `twistedSum` at $\chi$ and at $\chi^*$. -/
theorem norm_twistedSum_sub_primitiveCharacter_le (f : ℕ → ℂ) (S : Finset ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    ‖twistedSum f S χ - twistedSum f S χ.primitiveCharacter‖ ≤
      ∑ n ∈ S.filter (fun n : ℕ ↦ ¬ Nat.Coprime n q), ‖f n‖ := by
  rw [twistedSum_eq_primitive_coprimeRestrict, ← twistedSum_sub]
  have heq : twistedSum (fun n ↦ coprimeRestrict f (q / χ.conductor) n - f n) S
      χ.primitiveCharacter =
        ∑ n ∈ S.filter (fun n : ℕ ↦ ¬ Nat.Coprime n (q / χ.conductor)),
          (-f n) * χ.primitiveCharacter (n : ZMod χ.conductor) := by
    rw [twistedSum_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [coprimeRestrict_def]
    split_ifs
    · simp
    · ring
  rw [heq]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun _ _ _ ↦ norm_nonneg _)
  · rw [norm_mul, norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.primitiveCharacter.norm_le_one _)
  · rcases Finset.mem_filter.mp hn with ⟨hnS, hnr⟩
    exact Finset.mem_filter.mpr
      ⟨hnS, fun hnq ↦ hnr ((coprime_iff_coprime_conductor_and_quotient χ n).mp hnq).2⟩

/-- **General Divisor-Primitive Bijection for Non-Principal Characters**. -/
theorem sum_nonprincipal_eq_sum_divisors_primitive {M : Type*} [AddCommMonoid M] (q : ℕ) [NeZero q]
    (F : DirichletCharacter ℂ q → M) (H : ∀ d : ℕ, DirichletCharacter ℂ d → M)
    (hFH : ∀ {d : ℕ} (hd : d ∣ q) (ψ : DirichletCharacter ℂ d),
      ψ.IsPrimitive → F (DirichletCharacter.changeLevel hd ψ) = H d ψ) :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), F χ) =
      ∑ d ∈ q.divisors.erase 1,
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
          H d ψ := by
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun dp hdp ↦ DirichletCharacter.changeLevel
      (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase (Finset.mem_sigma.mp hdp).1)) dp.2)
    ?_ ?_ ?_ ?_
  · rintro ⟨d, ψ⟩ hdp
    rcases Finset.mem_sigma.mp hdp with ⟨hd_er, hψ_pr⟩
    have hprim : ψ.IsPrimitive := (Finset.mem_filter.mp hψ_pr).2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rw [Ne, DirichletCharacter.eq_one_iff_conductor_eq_one,
      DirichletCharacter.conductor_changeLevel, (DirichletCharacter.isPrimitive_def ψ).mp hprim]
    exact Finset.ne_of_mem_erase hd_er
  · rintro ⟨d₁, ψ₁⟩ hdp₁ ⟨d₂, ψ₂⟩ hdp₂ heq
    dsimp at heq
    have hd₁_dvd : d₁ ∣ q :=
      Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase (Finset.mem_sigma.mp hdp₁).1)
    have hprim₁ : ψ₁.IsPrimitive := (Finset.mem_filter.mp (Finset.mem_sigma.mp hdp₁).2).2
    have hprim₂ : ψ₂.IsPrimitive := (Finset.mem_filter.mp (Finset.mem_sigma.mp hdp₂).2).2
    have hd_eq : d₁ = d₂ := by
      have hc := congrArg DirichletCharacter.conductor heq
      rwa [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
        (DirichletCharacter.isPrimitive_def ψ₁).mp hprim₁,
        (DirichletCharacter.isPrimitive_def ψ₂).mp hprim₂] at hc
    subst hd_eq
    have hψ_eq : ψ₁ = ψ₂ := DirichletCharacter.changeLevel_injective hd₁_dvd heq
    subst hψ_eq
    rfl
  · intro χ hχ
    have hc_ne1 : χ.conductor ≠ 1 :=
      mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr (Finset.ne_of_mem_erase hχ)
    have hc_div : χ.conductor ∈ q.divisors.erase 1 :=
      Finset.mem_erase.mpr ⟨hc_ne1, Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩⟩
    have hp_mem : χ.primitiveCharacter ∈
        (Finset.univ : Finset (DirichletCharacter ℂ χ.conductor)).filter
          DirichletCharacter.IsPrimitive :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩
    exact ⟨⟨χ.conductor, χ.primitiveCharacter⟩, Finset.mem_sigma.mpr ⟨hc_div, hp_mem⟩,
      χ.changeLevel_primitiveCharacter⟩
  · rintro ⟨d, ψ⟩ hdp
    exact (hFH (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase (Finset.mem_sigma.mp hdp).1)) ψ
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hdp).2).2).symm

/-- **Exact Divisor-Primitive Decomposition of Non-Principal `twistedSum`s**. -/
theorem sum_nonprincipal_twistedSum_eq_sum_divisors_primitive {M : Type*} [AddCommMonoid M]
    (G : ℂ → M) (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), G (twistedSum f S χ)) =
      ∑ d ∈ q.divisors.erase 1,
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
          G (twistedSum (coprimeRestrict f (q / d)) S ψ) :=
  sum_nonprincipal_eq_sum_divisors_primitive q (fun χ ↦ G (twistedSum f S χ))
    (fun d ψ ↦ G (twistedSum (coprimeRestrict f (q / d)) S ψ))
    (fun hd ψ _ ↦ congrArg G (twistedSum_changeLevel_dvd f S hd ψ))

/-- Norm specialization of the divisor-primitive decomposition for non-principal character sums. -/
theorem sum_nonprincipal_norm_twistedSum_eq (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ‖twistedSum f S χ‖) =
      ∑ d ∈ q.divisors.erase 1,
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
          ‖twistedSum (coprimeRestrict f (q / d)) S ψ‖ :=
  sum_nonprincipal_twistedSum_eq_sum_divisors_primitive (fun z ↦ ‖z‖) f S q

/-- Upper bound on `maxClassDiscrepancy` via primitive characters of divisors $d \mid q$. -/
theorem maxClassDiscrepancy_le_inv_totient_mul_sum_divisors_primitive (f : ℕ → ℂ) (S : Finset ℕ)
    (q : ℕ) [NeZero q] :
    maxClassDiscrepancy f S q ≤
      (1 / (q.totient : ℝ)) *
        ∑ d ∈ q.divisors.erase 1,
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ‖twistedSum (coprimeRestrict f (q / d)) S ψ‖ := by
  rw [← sum_nonprincipal_norm_twistedSum_eq]
  exact maxClassDiscrepancy_le_inv_totient_mul_sum_nonprincipal f S q

/-- Exact primitive-conductor decomposition of `dispersionL2` over divisors $d \mid q$ ($d > 1$). -/
theorem dispersionL2_eq_inv_totient_mul_sum_divisors_primitive (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ)
    [NeZero q] :
    dispersionL2 f S q =
      (1 / (q.totient : ℝ)) *
        ∑ d ∈ q.divisors.erase 1,
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ‖twistedSum (coprimeRestrict f (q / d)) S ψ‖ ^ 2 := by
  rw [dispersionL2_eq_inv_totient_mul_sum_nonprincipal,
    sum_nonprincipal_twistedSum_eq_sum_divisors_primitive (fun z ↦ ‖z‖ ^ 2) f S q]

/-- **Outer-Quotient Modulus Rearrangement Identity**: summing $W(q / d, d)$ over $2 \le q \le Q$
and $d \mid q$ ($d > 1$) matches $1 \le r \le Q$ and $2 \le d \le \lfloor Q / r \rfloor$. -/
theorem sum_Icc_divisors_erase_one_eq_sum_outer_quotient {M : Type*} [AddCommMonoid M]
    (W : ℕ → ℕ → M) (Q : ℕ) :
    (∑ q ∈ Finset.Icc 2 Q, ∑ d ∈ q.divisors.erase 1, W (q / d) d) =
      ∑ r ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 2 (Q / r), W r d := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun qd _ ↦ ⟨qd.1 / qd.2, qd.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨q, d⟩ hqd
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hqd ⊢
    rcases hqd with ⟨⟨hq2, hqQ⟩, hd_er⟩
    have hd_ne1 : d ≠ 1 := Finset.ne_of_mem_erase hd_er
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd_er)
    have hq_pos : 0 < q := lt_of_lt_of_le Nat.zero_lt_two hq2
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hq_pos
    have hr_pos : 1 ≤ q / d := Nat.div_pos (Nat.le_of_dvd hq_pos hd_dvd) hd_pos
    exact ⟨⟨hr_pos, (Nat.div_le_self q d).trans hqQ⟩,
      ⟨by omega, (Nat.le_div_iff_mul_le hr_pos).mpr ((Nat.mul_div_cancel' hd_dvd).le.trans hqQ)⟩⟩
  · rintro ⟨q₁, d₁⟩ h₁ ⟨q₂, d₂⟩ h₂ heq
    simp only [Sigma.mk.injEq] at heq
    rcases heq with ⟨hr_eq, rfl⟩
    have hd₁_dvd : d₁ ∣ q₁ :=
      Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase (Finset.mem_sigma.mp h₁).2)
    have hd₂_dvd : d₁ ∣ q₂ :=
      Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase (Finset.mem_sigma.mp h₂).2)
    have hq_eq : q₁ = q₂ := by
      rw [← Nat.mul_div_cancel' hd₁_dvd, ← Nat.mul_div_cancel' hd₂_dvd, hr_eq]
    subst hq_eq
    rfl
  · rintro ⟨r, d⟩ hrd
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hrd ⊢
    rcases hrd with ⟨⟨hr1, _⟩, ⟨hd2, hd_div⟩⟩
    have hdr_le : d * r ≤ Q := (Nat.le_div_iff_mul_le hr1).mp hd_div
    have hdr_ge : 2 ≤ d * r := by nlinarith
    have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_two hd2
    have hd_mem : d ∈ (d * r).divisors.erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨Nat.dvd_mul_right d r, by omega⟩⟩
    exact ⟨⟨d * r, d⟩, ⟨⟨hdr_ge, hdr_le⟩, hd_mem⟩, by simp [Nat.mul_div_right r hd_pos]⟩
  · rintro ⟨_, _⟩ _
    rfl

/-- Supermultiplicativity $\varphi(d)\,\varphi(r) \le \varphi(d r)$ gives
$\varphi(d r)^{-1} \le \varphi(r)^{-1}\,\varphi(d)^{-1}$. -/
theorem inv_totient_mul_le {d r : ℕ} (hd : 0 < d) (hr : 0 < r) :
    (1 / ((d * r).totient : ℝ)) ≤ (1 / (r.totient : ℝ)) * (1 / (d.totient : ℝ)) := by
  have hd_tot : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  have hr_tot : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  have hsuper : (d.totient : ℝ) * (r.totient : ℝ) ≤ ((d * r).totient : ℝ) := by
    exact_mod_cast Nat.totient_super_multiplicative d r
  rw [one_div_mul_one_div, mul_comm (r.totient : ℝ)]
  exact one_div_le_one_div_of_le (mul_pos hd_tot hr_tot) hsuper

/-- Master outer-$r$ totient-weighted inequality over $2 \le q \le Q$ and $d \mid q$ ($d > 1$). -/
theorem sum_Icc_divisors_inv_totient_le_outer_quotient (P : ℕ → ℕ → ℝ)
    (hP : ∀ r d, 0 ≤ P r d) (Q : ℕ) :
    (∑ q ∈ Finset.Icc 2 Q, (1 / (q.totient : ℝ)) * ∑ d ∈ q.divisors.erase 1, P (q / d) d) ≤
      ∑ r ∈ Finset.Icc 1 Q, (1 / (r.totient : ℝ)) *
        ∑ d ∈ Finset.Icc 2 (Q / r), (1 / (d.totient : ℝ)) * P r d := by
  calc
    (∑ q ∈ Finset.Icc 2 Q, (1 / (q.totient : ℝ)) * ∑ d ∈ q.divisors.erase 1, P (q / d) d)
      = ∑ q ∈ Finset.Icc 2 Q, ∑ d ∈ q.divisors.erase 1,
          (1 / ((d * (q / d)).totient : ℝ)) * P (q / d) d := by
        refine Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).trans ?_
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd))]
    _ = ∑ r ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 2 (Q / r),
          (1 / ((d * r).totient : ℝ)) * P r d :=
        sum_Icc_divisors_erase_one_eq_sum_outer_quotient
          (fun r d ↦ (1 / ((d * r).totient : ℝ)) * P r d) Q
    _ ≤ ∑ r ∈ Finset.Icc 1 Q, (1 / (r.totient : ℝ)) *
          ∑ d ∈ Finset.Icc 2 (Q / r), (1 / (d.totient : ℝ)) * P r d := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd ↦ ?_
        exact (mul_le_mul_of_nonneg_right
          (inv_totient_mul_le (lt_of_lt_of_le Nat.zero_lt_two (Finset.mem_Icc.mp hd).1)
            (Finset.mem_Icc.mp hr).1) (hP r d)).trans_eq (mul_assoc _ _ _)

private lemma sum_Icc_one_eq_sum_Icc_two_of_apply_one {g : ℕ → ℝ} (hg1 : g 1 = 0) (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, g q) = ∑ q ∈ Finset.Icc 2 Q, g q := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hQ0⟩), hg1,
      zero_add]
    refine Finset.sum_congr (Finset.ext fun q ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega

/-- **Outer-$r$ Primitive Reduction for Modulus-Averaged Maximum Discrepancy**. -/
theorem sum_Icc_natModMaxDiscrepancy_le_outer_quotient (f : ℕ → ℂ) (S : Finset ℕ) (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, natModMaxDiscrepancy f S q) ≤
      ∑ r ∈ Finset.Icc 1 Q, (1 / (r.totient : ℝ)) *
        ∑ d ∈ Finset.Icc 2 (Q / r), (1 / (d.totient : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ‖twistedSum (coprimeRestrict f r) S ψ‖ := by
  rw [sum_Icc_one_eq_sum_Icc_two_of_apply_one (natModMaxDiscrepancy_one f S)]
  refine (Finset.sum_le_sum fun q hq ↦ ?_).trans
    (sum_Icc_divisors_inv_totient_le_outer_quotient _
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) Q)
  have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
  have : NeZero q := ⟨by omega⟩
  rw [natModMaxDiscrepancy_eq_maxClassDiscrepancy]
  exact maxClassDiscrepancy_le_inv_totient_mul_sum_divisors_primitive f S q

/-- Bilinear character sum $\sum_{(m, k) \in P} \alpha_m\,\beta_k\,\chi(m k)$. -/
noncomputable def bilinearTwistedSum (α β : ℕ → ℂ) (P : Finset (ℕ × ℕ)) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ mk ∈ P, α mk.1 * β mk.2 * χ ((mk.1 * mk.2 : ℕ) : ZMod q)

/-- Definitional expansion of `bilinearTwistedSum`. -/
theorem bilinearTwistedSum_def (α β : ℕ → ℂ) (P : Finset (ℕ × ℕ)) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    bilinearTwistedSum α β P χ =
      ∑ mk ∈ P, α mk.1 * β mk.2 * χ ((mk.1 * mk.2 : ℕ) : ZMod q) := rfl

/-- Arithmetic convolution sequence $n \mapsto \sum_{(m, k) \in P,\, m k = n} \alpha_m\,\beta_k$. -/
def bilinearSeq (α β : ℕ → ℂ) (P : Finset (ℕ × ℕ)) (n : ℕ) : ℂ :=
  ∑ mk ∈ P.filter (fun mk : ℕ × ℕ ↦ mk.1 * mk.2 = n), α mk.1 * β mk.2

/-- Definitional expansion of `bilinearSeq`. -/
theorem bilinearSeq_def (α β : ℕ → ℂ) (P : Finset (ℕ × ℕ)) (n : ℕ) :
    bilinearSeq α β P n =
      ∑ mk ∈ P.filter (fun mk : ℕ × ℕ ↦ mk.1 * mk.2 = n), α mk.1 * β mk.2 := rfl

/-- Fiberwise identity identifying `twistedSum (bilinearSeq α β P) S χ` with `bilinearTwistedSum`
whenever $m k \in S$ for all $(m, k) \in P$. -/
theorem twistedSum_bilinearSeq_eq (α β : ℕ → ℂ) (P : Finset (ℕ × ℕ)) (S : Finset ℕ)
    (hPS : ∀ mk ∈ P, mk.1 * mk.2 ∈ S) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    twistedSum (bilinearSeq α β P) S χ = bilinearTwistedSum α β P χ := by
  rw [twistedSum_def, bilinearTwistedSum_def]
  simp_rw [bilinearSeq_def, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans
    (Finset.sum_fiberwise_of_maps_to hPS
      (fun mk : ℕ × ℕ ↦ α mk.1 * β mk.2 * χ ((mk.1 * mk.2 : ℕ) : ZMod q)))
  exact Finset.sum_congr rfl fun mk hmk ↦ by rw [(Finset.mem_filter.mp hmk).2]

/-- Coprime restriction distributes multiplicatively across `bilinearSeq` because
$\gcd(m k, r) = 1 \iff \gcd(m, r) = 1 \wedge \gcd(k, r) = 1$. -/
theorem coprimeRestrict_bilinearSeq (α β : ℕ → ℂ) (P : Finset (ℕ × ℕ)) (r : ℕ) :
    coprimeRestrict (bilinearSeq α β P) r =
      bilinearSeq (coprimeRestrict α r) (coprimeRestrict β r) P := by
  ext n
  rw [coprimeRestrict_def, bilinearSeq_def, bilinearSeq_def]
  by_cases hnr : Nat.Coprime n r
  · rw [ite_eq_left hnr]
    refine Finset.sum_congr rfl fun mk hmk ↦ ?_
    have hmk_r : Nat.Coprime mk.1 r ∧ Nat.Coprime mk.2 r :=
      Nat.coprime_mul_iff_left.mp ((Finset.mem_filter.mp hmk).2 ▸ hnr)
    rw [coprimeRestrict_def, coprimeRestrict_def, ite_eq_left hmk_r.1, ite_eq_left hmk_r.2]
  · rw [ite_eq_right hnr]
    symm
    refine Finset.sum_eq_zero fun mk hmk ↦ ?_
    have hnot : ¬ (Nat.Coprime mk.1 r ∧ Nat.Coprime mk.2 r) :=
      fun h ↦ hnr ((Finset.mem_filter.mp hmk).2 ▸ Nat.coprime_mul_iff_left.mpr h)
    rw [coprimeRestrict_def, coprimeRestrict_def]
    by_cases hm : Nat.Coprime mk.1 r
    · rw [ite_eq_right (fun hk ↦ hnot ⟨hm, hk⟩), mul_zero]
    · rw [ite_eq_right hm, zero_mul]

/-- **Multiplicative Bilinear Conductor-Quotient Factorization**. -/
theorem bilinearTwistedSum_eq_primitive_coprimeRestrict (α β : ℕ → ℂ) (P : Finset (ℕ × ℕ))
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    bilinearTwistedSum α β P χ =
      bilinearTwistedSum (coprimeRestrict α (q / χ.conductor))
        (coprimeRestrict β (q / χ.conductor)) P χ.primitiveCharacter := by
  let S₀ : Finset ℕ := P.image (fun mk : ℕ × ℕ ↦ mk.1 * mk.2)
  have hPS₀ : ∀ mk ∈ P, mk.1 * mk.2 ∈ S₀ := fun mk hmk ↦ Finset.mem_image_of_mem _ hmk
  rw [← twistedSum_bilinearSeq_eq α β P S₀ hPS₀, twistedSum_eq_primitive_coprimeRestrict,
    coprimeRestrict_bilinearSeq, twistedSum_bilinearSeq_eq _ _ P S₀ hPS₀]

private lemma bilinearTwistedSum_changeLevel_dvd (α β : ℕ → ℂ) (P : Finset (ℕ × ℕ))
    {d q : ℕ} (hd : d ∣ q) (ψ : DirichletCharacter ℂ d) :
    bilinearTwistedSum α β P (DirichletCharacter.changeLevel hd ψ) =
      bilinearTwistedSum (coprimeRestrict α (q / d)) (coprimeRestrict β (q / d)) P ψ := by
  let S₀ : Finset ℕ := P.image (fun mk : ℕ × ℕ ↦ mk.1 * mk.2)
  have hPS₀ : ∀ mk ∈ P, mk.1 * mk.2 ∈ S₀ := fun mk hmk ↦ Finset.mem_image_of_mem _ hmk
  rw [← twistedSum_bilinearSeq_eq α β P S₀ hPS₀, twistedSum_changeLevel_dvd,
    coprimeRestrict_bilinearSeq, twistedSum_bilinearSeq_eq _ _ P S₀ hPS₀]

/-- **Davenport Ch. 28 Outer-$r$ Bilinear Conductor Reduction**: summing $\varphi(q)^{-1}$ times
non-principal bilinear character sums over $2 \le q \le Q$ places $r = q / d$ on the outside so
`coprimeRestrict α r` and `coprimeRestrict β r` are independent of the inner conductor $d$. -/
theorem sum_Icc_inv_totient_nonprincipal_bilinearTwistedSum_le (α β : ℕ → ℂ) (P : Finset (ℕ × ℕ))
    (Q : ℕ) :
    (∑ q ∈ Finset.Icc 2 Q, (1 / (q.totient : ℝ)) *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          ‖bilinearTwistedSum α β P χ‖) ≤
      ∑ r ∈ Finset.Icc 1 Q, (1 / (r.totient : ℝ)) *
        ∑ d ∈ Finset.Icc 2 (Q / r), (1 / (d.totient : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ‖bilinearTwistedSum (coprimeRestrict α r) (coprimeRestrict β r) P ψ‖ := by
  refine (Finset.sum_le_sum fun q hq ↦ ?_).trans
    (sum_Icc_divisors_inv_totient_le_outer_quotient _
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) Q)
  have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
  have : NeZero q := ⟨by omega⟩
  refine le_of_eq (congrArg ((1 / (q.totient : ℝ)) * ·) ?_)
  exact sum_nonprincipal_eq_sum_divisors_primitive q
    (fun χ ↦ ‖bilinearTwistedSum α β P χ‖)
    (fun d ψ ↦ ‖bilinearTwistedSum (coprimeRestrict α (q / d)) (coprimeRestrict β (q / d)) P ψ‖)
    (fun hd ψ _ ↦ congrArg norm (bilinearTwistedSum_changeLevel_dvd α β P hd ψ))

/-- **Modulus-Averaged Maximum Discrepancy Bound for Bilinear Sequences** over $1 \le q \le Q$. -/
theorem sum_Icc_natModMaxDiscrepancy_bilinearSeq_le (α β : ℕ → ℂ) (P : Finset (ℕ × ℕ))
    (S : Finset ℕ) (hPS : ∀ mk ∈ P, mk.1 * mk.2 ∈ S) (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, natModMaxDiscrepancy (bilinearSeq α β P) S q) ≤
      ∑ r ∈ Finset.Icc 1 Q, (1 / (r.totient : ℝ)) *
        ∑ d ∈ Finset.Icc 2 (Q / r), (1 / (d.totient : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ‖bilinearTwistedSum (coprimeRestrict α r) (coprimeRestrict β r) P ψ‖ := by
  refine (sum_Icc_natModMaxDiscrepancy_le_outer_quotient (bilinearSeq α β P) S Q).trans_eq ?_
  refine Finset.sum_congr rfl fun r _ ↦ congrArg ((1 / (r.totient : ℝ)) * ·) ?_
  refine Finset.sum_congr rfl fun d _ ↦ congrArg ((1 / (d.totient : ℝ)) * ·) ?_
  refine Finset.sum_congr rfl fun ψ _ ↦ congrArg norm ?_
  rw [coprimeRestrict_bilinearSeq, twistedSum_bilinearSeq_eq _ _ P S hPS]

/-! ### 4. Small-Parameter Sanity Checks, Non-Vacuity Witnesses, and Sharpness Counterexamples -/

private lemma dispersionL2_eq_sum_range_coprime (f : ℕ → ℂ) (S : Finset ℕ) (q : ℕ) [NeZero q] :
    dispersionL2 f S q =
      ∑ a ∈ (Finset.range q).filter (·.Coprime q),
        ‖classSum f S q (a : ZMod q) - coprimeTotal f S q / (q.totient : ℂ)‖ ^ 2 := by
  symm
  rw [dispersionL2_def]
  refine Finset.sum_bij (fun a ha ↦ ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).2)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ heq
    have hval := congrArg (fun u : (ZMod q)ˣ ↦ (u : ZMod q).val) heq
    rwa [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1)] at hval
  · intro u _
    refine ⟨(u : ZMod q).val,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩,
      Units.ext ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  · intro a _
    rw [classDiscrepancy_def, ZMod.coe_unitOfCoprime]

/-- Indicator arithmetic sequence $\mathbf{1}_{n = 1}$ used for sanity checks at $q = 3$. -/
def indicatorOneSeq (n : ℕ) : ℂ :=
  if n = 1 then 1 else 0

/-- Definitional expansion of `indicatorOneSeq`. -/
theorem indicatorOneSeq_def (n : ℕ) : indicatorOneSeq n = if n = 1 then 1 else 0 := rfl

/-- Explicit evaluation of `dispersionL2` for `indicatorOneSeq` on $\{1, 2\}$ modulo $3$. -/
theorem dispersionL2_indicatorOneSeq_mod_three :
    dispersionL2 indicatorOneSeq ({1, 2} : Finset ℕ) 3 = 1 / 2 := by
  rw [dispersionL2_eq_sum_range_coprime]
  have hfilt : (Finset.range 3).filter (·.Coprime 3) = {1, 2} := by decide
  have htot : (3 : ℕ).totient = 2 := by decide
  have hcop : coprimeTotal indicatorOneSeq ({1, 2} : Finset ℕ) 3 = 1 := by
    rw [coprimeTotal_eq_sum_filter_coprime,
      show (({1, 2} : Finset ℕ).filter (fun n : ℕ ↦ n.Coprime 3)) = {1, 2} by decide,
      Finset.sum_pair (by decide), indicatorOneSeq_def, indicatorOneSeq_def]
    norm_num
  have hc1 : classSum indicatorOneSeq ({1, 2} : Finset ℕ) 3 (1 : ZMod 3) = 1 := by
    rw [classSum_def,
      show (({1, 2} : Finset ℕ).filter (fun n : ℕ ↦ (n : ZMod 3) = 1)) = {1} by decide,
      Finset.sum_singleton, indicatorOneSeq_def]
    norm_num
  have hc2 : classSum indicatorOneSeq ({1, 2} : Finset ℕ) 3 (2 : ZMod 3) = 0 := by
    rw [classSum_def,
      show (({1, 2} : Finset ℕ).filter (fun n : ℕ ↦ (n : ZMod 3) = 2)) = {2} by decide,
      Finset.sum_singleton, indicatorOneSeq_def]
    norm_num
  rw [hfilt, Finset.sum_pair (by decide), htot, hcop]
  push_cast
  rw [hc1, hc2, show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (0 : ℂ) - 1 / 2 = ((-1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  norm_num

/-- Explicit Plancherel verification at $q = 3$: the non-principal moment equals $1 / 2 > 0$. -/
theorem plancherel_indicatorOneSeq_mod_three :
    (1 / ((3 : ℕ).totient : ℝ)) *
      (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ 3),
        ‖twistedSum indicatorOneSeq ({1, 2} : Finset ℕ) χ‖ ^ 2) = 1 / 2 := by
  rw [← dispersionL2_eq_inv_totient_mul_sum_nonprincipal, dispersionL2_indicatorOneSeq_mod_three]

private lemma coprimeTotal_const_one_mod_three :
    coprimeTotal (fun _ ↦ 1) ({1, 2} : Finset ℕ) 3 = 2 := by
  rw [coprimeTotal_eq_sum_filter_coprime,
    show (({1, 2} : Finset ℕ).filter (fun n : ℕ ↦ n.Coprime 3)) = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  norm_num

/-- For the uniform sequence $f \equiv 1$ on $\{1, 2\}$ modulo $3$, `dispersionL2` vanishes. -/
theorem dispersionL2_const_one_mod_three :
    dispersionL2 (fun _ ↦ 1) ({1, 2} : Finset ℕ) 3 = 0 := by
  rw [dispersionL2_eq_sum_range_coprime,
    show (Finset.range 3).filter (·.Coprime 3) = {1, 2} by decide, Finset.sum_pair (by decide),
    show (3 : ℕ).totient = 2 by decide, coprimeTotal_const_one_mod_three]
  have hc1 : classSum (fun _ ↦ 1) ({1, 2} : Finset ℕ) 3 (1 : ZMod 3) = 1 := by
    rw [classSum_def,
      show (({1, 2} : Finset ℕ).filter (fun n : ℕ ↦ (n : ZMod 3) = 1)) = {1} by decide,
      Finset.sum_singleton]
  have hc2 : classSum (fun _ ↦ 1) ({1, 2} : Finset ℕ) 3 (2 : ZMod 3) = 1 := by
    rw [classSum_def,
      show (({1, 2} : Finset ℕ).filter (fun n : ℕ ↦ (n : ZMod 3) = 2)) = {2} by decide,
      Finset.sum_singleton]
  push_cast
  rw [hc1, hc2]
  norm_num

/-- Uncentered residue-class second moment for $f \equiv 1$ on $\{1, 2\}$ modulo $3$ equals $2$. -/
theorem sum_units_norm_classSum_sq_const_one_mod_three :
    (∑ u : (ZMod 3)ˣ, ‖classSum (fun _ ↦ (1 : ℂ)) ({1, 2} : Finset ℕ) 3 (u : ZMod 3)‖ ^ 2) =
      2 := by
  rw [sum_units_norm_classSum_sq_eq_add_dispersionL2, dispersionL2_const_one_mod_three, add_zero,
    show (3 : ℕ).totient = 2 by decide, coprimeTotal_const_one_mod_three]
  push_cast
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  norm_num

/-- **Principal-Character Subtraction Sharpness Counterexample**: at $q = 3$, $S = \{1, 2\}$, and
$f \equiv 1$, omitting subtraction of $\chi = 1$ yields $2 \ne 0$. -/
theorem uncentered_ne_dispersionL2_const_one_mod_three :
    (∑ u : (ZMod 3)ˣ, ‖classSum (fun _ ↦ (1 : ℂ)) ({1, 2} : Finset ℕ) 3 (u : ZMod 3)‖ ^ 2) ≠
      dispersionL2 (fun _ ↦ 1) ({1, 2} : Finset ℕ) 3 := by
  rw [sum_units_norm_classSum_sq_const_one_mod_three, dispersionL2_const_one_mod_three]
  norm_num

/-- Alternating coprime witness sequence modulo $4$ with nonzero values on even integers. -/
def altModFourSeq (n : ℕ) : ℂ :=
  if n = 1 then 2 else if n = 3 then -2 else 5

/-- Definitional expansion of `altModFourSeq`. -/
theorem altModFourSeq_def (n : ℕ) :
    altModFourSeq n = if n = 1 then 2 else if n = 3 then -2 else 5 := rfl

private lemma coprimeTotal_altModFourSeq : coprimeTotal altModFourSeq (Finset.Icc 1 4) 4 = 0 := by
  rw [coprimeTotal_eq_sum_filter_coprime,
    show (Finset.Icc 1 4).filter (fun n : ℕ ↦ n.Coprime 4) = {1, 3} by decide,
    Finset.sum_pair (by decide), altModFourSeq_def, altModFourSeq_def]
  norm_num

private lemma classSum_altModFourSeq_one :
    classSum altModFourSeq (Finset.Icc 1 4) 4 (1 : ZMod 4) = 2 := by
  rw [classSum_def,
    show (Finset.Icc 1 4).filter (fun n : ℕ ↦ (n : ZMod 4) = 1) = {1} by decide,
    Finset.sum_singleton, altModFourSeq_def]
  norm_num

private lemma classSum_altModFourSeq_three :
    classSum altModFourSeq (Finset.Icc 1 4) 4 (3 : ZMod 4) = -2 := by
  rw [classSum_def,
    show (Finset.Icc 1 4).filter (fun n : ℕ ↦ (n : ZMod 4) = 3) = {3} by decide,
    Finset.sum_singleton, altModFourSeq_def]
  norm_num

/-- Explicit evaluation of `maxClassDiscrepancy` at $q = 4$ for `altModFourSeq` on $[1, 4]$. -/
theorem maxClassDiscrepancy_altModFourSeq :
    maxClassDiscrepancy altModFourSeq (Finset.Icc 1 4) 4 = 2 := by
  rw [← natModMaxDiscrepancy_eq_maxClassDiscrepancy, natModMaxDiscrepancy_def,
    show (Finset.range 4).filter (·.Coprime 4) = {1, 3} by decide,
    Finset.sup_insert, Finset.sup_singleton, coprimeTotal_altModFourSeq, zero_div, sub_zero,
    sub_zero]
  push_cast
  rw [classSum_altModFourSeq_one, classSum_altModFourSeq_three, show ‖(2 : ℂ)‖ = 2 by norm_num,
    show ‖(-2 : ℂ)‖ = 2 by norm_num, sup_idem, Real.coe_toNNReal _ (by norm_num)]

/-- Explicit evaluation of `dispersionL2` at $q = 4$ for `altModFourSeq`, attaining the upper bound
$\varphi(4)\,\mathrm{maxClassDiscrepancy}^2 = 2 \cdot 2^2 = 8$. -/
theorem dispersionL2_altModFourSeq :
    dispersionL2 altModFourSeq (Finset.Icc 1 4) 4 = 8 := by
  rw [dispersionL2_eq_sum_range_coprime,
    show (Finset.range 4).filter (·.Coprime 4) = {1, 3} by decide, Finset.sum_pair (by decide),
    coprimeTotal_altModFourSeq, zero_div, sub_zero, sub_zero]
  push_cast
  rw [classSum_altModFourSeq_one, classSum_altModFourSeq_three, show ‖(2 : ℂ)‖ = 2 by norm_num,
    show ‖(-2 : ℂ)‖ = 2 by norm_num]
  norm_num

/-- Explicit Plancherel verification at composite modulus $q = 4$: the non-principal character
second moment equals $8$. -/
theorem plancherel_altModFourSeq :
    (1 / ((4 : ℕ).totient : ℝ)) *
      (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ 4),
        ‖twistedSum altModFourSeq (Finset.Icc 1 4) χ‖ ^ 2) = 8 := by
  rw [← dispersionL2_eq_inv_totient_mul_sum_nonprincipal, dispersionL2_altModFourSeq]

/-- **Quotient-Coprimality Sharpness Witness at $q = 6$**: there exists an imprimitive non-principal
Dirichlet character $\chi \bmod 6$ of conductor $3$ such that $\chi(2) = 0 \ne \chi^*(2)$, proving
the factor $\mathbf{1}_{(n, q / \mathrm{cond}(\chi)) = 1}$ cannot be omitted. -/
theorem exists_imprimitive_mod_six_apply_two_ne_primitive :
    ∃ χ : DirichletCharacter ℂ 6,
      χ ≠ 1 ∧ χ.conductor = 3 ∧ χ (2 : ZMod 6) = 0 ∧
        χ.primitiveCharacter (2 : ZMod χ.conductor) ≠ 0 := by
  obtain ⟨χ₃, hχ₃_two⟩ :=
    DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ (by decide : (2 : ZMod 3) ≠ 1)
  have hχ₃_ne1 : χ₃ ≠ 1 := by
    intro h1
    have hu23 : IsUnit (2 : ZMod 3) := (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)
    rw [h1, MulChar.one_apply hu23] at hχ₃_two
    exact hχ₃_two rfl
  have hcond3 : χ₃.conductor = 3 := by
    have hgt1 : 1 < χ₃.conductor := (ne_one_iff_one_lt_conductor χ₃).mp hχ₃_ne1
    rcases Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 3) _ χ₃.conductor_dvd_level with
      h1 | h3
    · omega
    · exact h3
  let χ₆ : DirichletCharacter ℂ 6 := DirichletCharacter.changeLevel (by decide : 3 ∣ 6) χ₃
  refine ⟨χ₆, ?_, ?_, ?_, ?_⟩
  · rwa [Ne, DirichletCharacter.changeLevel_eq_one_iff]
  · dsimp [χ₆]
    rw [DirichletCharacter.conductor_changeLevel, hcond3]
  · exact MulChar.map_nonunit χ₆ (mt (ZMod.isUnit_iff_coprime 2 6).mp (by decide))
  · have hprim_eq : χ₆.primitiveCharacter (2 : ℤ) = χ₃.primitiveCharacter (2 : ℤ) :=
      DirichletCharacter.primitiveCharacter_changeLevel_apply (by decide : 3 ∣ 6) χ₃ 2
    have hcop23 : IsCoprime (2 : ℤ) 3 := by decide
    rw [χ₃.primitiveCharacter_apply_of_isCoprime hcop23] at hprim_eq
    have hcast : (2 : ZMod χ₆.conductor) = ((2 : ℤ) : ZMod χ₆.conductor) := by norm_cast
    rw [hcast, hprim_eq]
    exact (DirichletCharacter.apply_ne_zero_iff χ₃ 2).mpr hcop23

end NumberTheory.SieveMethods.VaughanDispersion.CharacterOrthogonality
