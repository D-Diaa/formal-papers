module

public import PaperLib.Combinatorics.SimpleGraph.CliquePolynomial.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Clique Roots, Monotonicity, Triangle-Free Real-Rootedness, and Root Benchmarks

Real and complex zero theory of the clique polynomial $C(G, x) \in \mathbb{Z}[x]$ of a finite
simple graph $G$: reusable real-splitting polynomial criteria, real clique roots and join
multiplicativity, the Hajiabolhassan–Mehrabadi interval and induced-subgraph monotonicity theorem
on $[-1, 0)$ with sharp root bounds, Mantel's inequality and real-rootedness for triangle-free
graphs, Newton's ultra-log-concavity obstructions, and positive and negative benchmarks, proved
under standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.IsCliqueRoot`: predicate that `r : ℝ` is a real clique root of `G`.
- `PaperLib.SimpleGraph.HasOnlyCliqueRoots`: predicate that `C(G, x)` splits into linear factors
  over `ℝ`.
- `PaperLib.SimpleGraph.maxCliqueRoot`: the largest clique root `ρ(G) ∈ [-1, 0)` of a nonempty
  finite simple graph `G`.
- `PaperLib.SimpleGraph.k3SumK1Graph`: the $4$-vertex disconnected graph $K_3 \sqcup K_1$, the
  smallest simple graph whose clique polynomial fails to split over `ℝ`.

## Main results

- **Polynomial real-splitting helpers**: `PaperLib.Polynomial.splits_X_add_one`,
  `PaperLib.Polynomial.splits_X_add_one_pow`, `PaperLib.Polynomial.splits_C_mul_X_add_C`,
  `PaperLib.Polynomial.splits_C_add_C_mul_X`, `PaperLib.Polynomial.splits_comp_X_add_one_iff`,
  `PaperLib.Polynomial.splits_map_comp_X_add_one_iff`,
  `PaperLib.Polynomial.Splits.map_comp_X_add_one`,
  `PaperLib.Polynomial.C_add_C_mul_X_add_C_mul_X_sq_eq_mul`,
  `PaperLib.Polynomial.splits_C_add_C_mul_X_add_C_mul_X_sq`,
  `PaperLib.Polynomial.splits_C_add_C_mul_X_add_C_mul_X_sq_iff`,
  `PaperLib.Polynomial.splits_map_int_C_add_C_mul_X_add_C_mul_X_sq`,
  `PaperLib.Polynomial.Splits.newton_ultra_log_concave`.
- **Clique roots, interval bounds, triangle-free splitting, and benchmarks**:
  `PaperLib.SimpleGraph.cliquePolynomial_join`,
  `PaperLib.SimpleGraph.exists_isCliqueRoot_mem_Ico`,
  `PaperLib.SimpleGraph.maxCliqueRoot_induce_le`,
  `PaperLib.SimpleGraph.neg_inv_indepNum_le_maxCliqueRoot`,
  `PaperLib.SimpleGraph.maxCliqueRoot_le_neg_inv_card`,
  `PaperLib.SimpleGraph.CliqueFree.four_mul_cliqueCount_two_le_sq`,
  `PaperLib.SimpleGraph.CliqueFree.hasOnlyCliqueRoots_of_three`,
  `PaperLib.SimpleGraph.HasOnlyCliqueRoots.ultra_log_concave_cliqueCount`,
  `PaperLib.SimpleGraph.not_hasOnlyCliqueRoots_k3SumK1Graph`.

## References

- H. Hajiabolhassan and M. L. Mehrabadi, *On clique polynomials*, Australas. J. Combin. (1998).
- M. Goldwurm and M. Santini, *Clique polynomials have a unique root of smallest modulus*,
  Inform. Process. Lett. (2000), doi:10.1016/s0020-0190(00)00086-7.
- M. Chudnovsky and P. Seymour, *The roots of the independence polynomial of a clawfree graph*,
  J. Combin. Theory Ser. B (2006), doi:10.1016/j.jctb.2006.06.001.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer (1998),
  doi:10.1007/978-1-4612-0619-4.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- The linear polynomial `X + 1` splits over any semiring. -/
theorem splits_X_add_one {R : Type*} [Semiring R] : (X + 1 : Polynomial R).Splits := by
  simpa using Splits.X_add_C (1 : R)

/-- Every power `(X + 1) ^ k` splits over any semiring. -/
theorem splits_X_add_one_pow {R : Type*} [Semiring R] (k : ℕ) :
    ((X + 1 : Polynomial R) ^ k).Splits := splits_X_add_one.pow k

/-- Every degree-at-most-one polynomial `C a * X + C b` over a division semiring splits. -/
theorem splits_C_mul_X_add_C {K : Type*} [DivisionSemiring K] (a b : K) :
    (C a * X + C b).Splits := Splits.of_natDegree_le_one <| by
  grw [natDegree_add_le, natDegree_C_mul_le, natDegree_X, natDegree_C]; simp

/-- Every degree-at-most-one polynomial `C a + C b * X` over a division semiring splits. -/
theorem splits_C_add_C_mul_X {K : Type*} [DivisionSemiring K] (a b : K) :
    (C a + C b * X).Splits := add_comm (C a) (C b * X) ▸ splits_C_mul_X_add_C b a

/-- Over a field, `p.comp (X + 1)` splits if and only if `p` splits. -/
theorem splits_comp_X_add_one_iff {K : Type*} [Field K] {p : Polynomial K} :
    (p.comp (X + 1)).Splits ↔ p.Splits :=
  (splits_iff_comp_splits_of_natDegree_eq_one <| by
    rw [show (X + 1 : Polynomial K) = X + C 1 by simp, natDegree_X_add_C]).symm

/-- `(p.comp (X + 1)).map (algebraMap ℤ ℝ)` splits iff `p.map (algebraMap ℤ ℝ)` splits. -/
theorem splits_map_comp_X_add_one_iff {p : Polynomial ℤ} :
    ((p.comp (X + 1)).map (algebraMap ℤ ℝ)).Splits ↔ (p.map (algebraMap ℤ ℝ)).Splits := by
  rw [_root_.Polynomial.map_comp, _root_.Polynomial.map_add, _root_.Polynomial.map_X,
    _root_.Polynomial.map_one, splits_comp_X_add_one_iff]

/-- Real splitting of an integer polynomial is preserved under composition with `X + 1`. -/
theorem Splits.map_comp_X_add_one {p : Polynomial ℤ} (hp : (p.map (algebraMap ℤ ℝ)).Splits) :
    ((p.comp (X + 1)).map (algebraMap ℤ ℝ)).Splits := splits_map_comp_X_add_one_iff.mpr hp

/-- Explicit linear factorization of `C a + C b * X + C c * X ^ 2` over `ℝ` when `c ≠ 0` and
`0 ≤ b ^ 2 - 4 * a * c`. -/
theorem C_add_C_mul_X_add_C_mul_X_sq_eq_mul {a b c : ℝ} (hc : c ≠ 0)
    (hd : 0 ≤ b ^ 2 - 4 * a * c) :
    C a + C b * X + C c * X ^ 2 = C c *
      (X - C ((-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * c))) *
      (X - C ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * c))) := by
  set s := Real.sqrt (b ^ 2 - 4 * a * c); have hs : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hd
  set r₁ := (-b - s) / (2 * c); set r₂ := (-b + s) / (2 * c)
  have hsum : -c * (r₁ + r₂) = b := by simp only [r₁, r₂]; field_simp; ring
  have hprod : c * (r₁ * r₂) = a := by simp only [r₁, r₂]; field_simp; linear_combination -hs
  rw [← hprod, ← hsum]; simp only [map_mul, map_neg, map_add]; ring

/-- Any `C a + C b * X + C c * X ^ 2 : Polynomial ℝ` with `0 ≤ b ^ 2 - 4 * a * c` splits. -/
theorem splits_C_add_C_mul_X_add_C_mul_X_sq {a b c : ℝ} (hd : 0 ≤ b ^ 2 - 4 * a * c) :
    (C a + C b * X + C c * X ^ 2).Splits := by
  rcases eq_or_ne c 0 with rfl | hc; · simpa using splits_C_add_C_mul_X a b
  rw [C_add_C_mul_X_add_C_mul_X_sq_eq_mul hc hd]
  exact ((Splits.C c).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)

/-- For `c ≠ 0`, `C a + C b * X + C c * X ^ 2` splits over `ℝ` iff `0 ≤ b ^ 2 - 4 * a * c`. -/
theorem splits_C_add_C_mul_X_add_C_mul_X_sq_iff {a b c : ℝ} (hc : c ≠ 0) :
    (C a + C b * X + C c * X ^ 2).Splits ↔ 0 ≤ b ^ 2 - 4 * a * c := by
  refine ⟨fun hs ↦ ?_, splits_C_add_C_mul_X_add_C_mul_X_sq⟩
  have hdeg : (C a + C b * X + C c * X ^ 2).natDegree = 2 :=
    (show C a + C b * X + C c * X ^ 2 = C c * X ^ 2 + C b * X + C a by ring) ▸
      natDegree_quadratic hc
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by rw [hdeg]; decide))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
  exact (show b ^ 2 - 4 * a * c = (2 * c * x + b) ^ 2 by linear_combination -4 * c * hx) ▸
    sq_nonneg _

/-- Any `C a + C b * X + C c * X ^ 2 : Polynomial ℤ` with `4 * a * c ≤ b ^ 2` splits over `ℝ`. -/
theorem splits_map_int_C_add_C_mul_X_add_C_mul_X_sq {a b c : ℤ} (hd : 4 * a * c ≤ b ^ 2) :
    ((C a + C b * X + C c * X ^ 2).map (algebraMap ℤ ℝ)).Splits := by
  have heq : (C a + C b * X + C c * X ^ 2).map (algebraMap ℤ ℝ) =
      C (a : ℝ) + C (b : ℝ) * X + C (c : ℝ) * X ^ 2 := by simp
  have hd' : 4 * (a : ℝ) * (c : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast hd
  exact heq ▸ splits_C_add_C_mul_X_add_C_mul_X_sq (by linarith)

private lemma splits_reflect {K : Type*} [Field K] {f : Polynomial K} (hf : f.Splits)
    {N : ℕ} (hN : f.natDegree ≤ N) : (f.reflect N).Splits := by
  have hprod : ∀ m : Multiset K, ((m.map (X - C ·)).prod.reflect m.card).Splits := fun m ↦ by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have h1 : (X - C a).natDegree ≤ 1 := (natDegree_X_sub_C a).le
      rw [Multiset.card_cons, add_comm s.card 1, Multiset.map_cons, Multiset.prod_cons,
        reflect_mul _ _ h1 (natDegree_multiset_prod_X_sub_C_eq_card s).le]
      exact (Splits.of_natDegree_le_one (natDegree_reflect_le.trans (max_le le_rfl h1))).mul ih
  rcases eq_or_ne f 0 with rfl | _; · simp
  let P := C f.leadingCoeff * (f.roots.map (X - C ·)).prod
  have hfP : f = P := hf.eq_prod_roots
  have hEq : f.reflect N = (1 * P).reflect ((N - f.natDegree) + f.natDegree) := by
    rw [one_mul, ← hfP, Nat.sub_add_cancel hN]
  rw [hEq, reflect_mul 1 P (by simp) (hfP ▸ le_rfl), reflect_one, reflect_C_mul,
    hf.natDegree_eq_card_roots]
  exact (Splits.X_pow _).mul ((Splits.C _).mul (hprod f.roots))

private lemma splits_derivative {p : Polynomial ℝ} (hp : p.Splits) : p.derivative.Splits := by
  classical
  rcases le_or_gt p.natDegree 1 with hle | hgt
  · exact Splits.of_natDegree_eq_zero (by rw [natDegree_derivative]; omega)
  have hdp_deg : p.derivative.natDegree = p.natDegree - 1 := natDegree_derivative p
  have hdp0 : p.derivative ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  set S := p.roots.toFinset; set s := S.card
  have hsumS : ∑ r ∈ S, p.rootMultiplicity r = p.natDegree := by
    rw [hp.natDegree_eq_card_roots, ← Multiset.toFinset_sum_count_eq p.roots]
    exact Finset.sum_congr rfl fun r _ ↦ (count_roots p).symm
  have hs_pos : 0 < s := Finset.card_pos.mpr <| by by_contra! h; simp [h] at hsumS; omega
  let α : Fin s ↪o ℝ := S.orderEmbOfFin rfl
  have hα : ∀ j : Fin s, p.eval (α j) = 0 := fun j ↦
    isRoot_of_mem_roots (Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem S rfl j))
  choose γ hγ_mem hγ_eval using fun i : Fin (s - 1) ↦ exists_hasDerivAt_eq_zero
    (α.strictMono (show (⟨i.1, by have := i.2; omega⟩ : Fin s) < ⟨i.1 + 1, by have := i.2; omega⟩
      from Fin.mk_lt_mk.mpr i.1.lt_succ_self))
    p.continuous.continuousOn ((hα _).trans (hα _).symm) fun x _ ↦ p.hasDerivAt x
  have hγ_inj : Function.Injective γ := fun i j hij ↦ by
    by_contra hne; rcases lt_trichotomy i j with hlt | rfl | hlt
    · linarith [α.monotone (show (⟨i.1 + 1, by have := i.2; omega⟩ : Fin s) ≤
        ⟨j.1, by have := j.2; omega⟩ from Fin.mk_le_mk.mpr (Fin.lt_def.mp hlt)),
        (hγ_mem i).2, (hγ_mem j).1]
    · exact hne rfl
    · linarith [α.monotone (show (⟨j.1 + 1, by have := j.2; omega⟩ : Fin s) ≤
        ⟨i.1, by have := i.2; omega⟩ from Fin.mk_le_mk.mpr (Fin.lt_def.mp hlt)),
        (hγ_mem j).2, (hγ_mem i).1]
  let Gset : Finset ℝ := Finset.univ.image γ
  have hdisj : Disjoint S Gset := Finset.disjoint_right.mpr fun c hc hS ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j, hj⟩ : γ i ∈ Set.range α := by rwa [Finset.range_orderEmbOfFin]
    have hj1 := Fin.lt_def.mp (α.strictMono.lt_iff_lt.mp (hj.symm ▸ (hγ_mem i).1))
    have hj2 := Fin.lt_def.mp (α.strictMono.lt_iff_lt.mp (hj.symm ▸ (hγ_mem i).2))
    dsimp at hj1 hj2; omega
  have hS_sum : ∑ r ∈ S, p.derivative.roots.count r = p.natDegree - s := by
    have hadd : (∑ r ∈ S, (p.rootMultiplicity r - 1)) + s = p.natDegree := by
      rw [show s = ∑ _ ∈ S, 1 by simp [s], ← Finset.sum_add_distrib, ← hsumS]
      exact Finset.sum_congr rfl fun r hr ↦ Nat.sub_add_cancel
        (count_roots p ▸ Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr))
    have hcongr : ∑ r ∈ S, p.derivative.roots.count r = ∑ r ∈ S, (p.rootMultiplicity r - 1) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [count_roots, derivative_rootMultiplicity_of_root
          (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr))]
    omega
  have hG_sum : s - 1 ≤ ∑ c ∈ Gset, p.derivative.roots.count c := by
    have hcard : Gset.card = s - 1 :=
      (Finset.card_image_of_injective _ hγ_inj).trans (Finset.card_fin _)
    simpa [hcard] using Finset.card_nsmul_le_sum Gset (fun c ↦ p.derivative.roots.count c) 1
      fun c hc ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
        exact Nat.succ_le_of_lt (Multiset.count_pos.mpr ((mem_roots hdp0).mpr (hγ_eval i)))
  have hub : ∑ x ∈ S ∪ Gset, p.derivative.roots.count x ≤ p.derivative.roots.card := by
    rw [← Multiset.toFinset_sum_count_eq p.derivative.roots]
    exact Finset.sum_le_sum_of_ne_zero fun x _ hx0 ↦
      Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hx0))
  rw [Finset.sum_union hdisj, hS_sum] at hub
  have := card_roots' p.derivative; exact splits_iff_card_roots.mpr (by omega)

private lemma splits_iterate_derivative {p : Polynomial ℝ} (hp : p.Splits) (k : ℕ) :
    ((_root_.Polynomial.derivative)^[k] p).Splits := by
  induction k generalizing p with
  | zero => exact hp
  | succ k ih => simpa only [Function.iterate_succ_apply] using ih (splits_derivative hp)

private lemma natDegree_iterate_derivative_le (p : Polynomial ℝ) (k : ℕ) :
    ((_root_.Polynomial.derivative)^[k] p).natDegree ≤ p.natDegree - k := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => exact Function.iterate_succ_apply _ k p ▸
      (ih p.derivative).trans (by rw [natDegree_derivative]; omega)

private lemma descFactorial_sub_mul_factorial {n r : ℕ} (hr : r ≤ n) :
    n.descFactorial (n - r) * r.factorial = n.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hr]
  exact (show (n - r).factorial * n.choose r * r.factorial =
    n.choose r * r.factorial * (n - r).factorial by ring).trans
      (Nat.choose_mul_factorial_mul_factorial hr)

/-- **Newton's Ultra-Log-Concavity Inequality**: if `p : Polynomial ℝ` splits over `ℝ` with
`1 ≤ k`, `k + 1 ≤ p.natDegree`, and `p.coeff (k - 1) ≠ 0`, then `β_{k - 1} * β_{k + 1} ≤ β_k ^ 2`
for `β_j = p.coeff j / p.natDegree.choose j`. -/
theorem Splits.newton_ultra_log_concave {p : Polynomial ℝ} (hp : p.Splits) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k + 1 ≤ p.natDegree) (hc : p.coeff (k - 1) ≠ 0) :
    (p.coeff (k - 1) / (p.natDegree.choose (k - 1) : ℝ)) *
        (p.coeff (k + 1) / (p.natDegree.choose (k + 1) : ℝ)) ≤
      (p.coeff k / (p.natDegree.choose k : ℝ)) ^ 2 := by
  set d := p.natDegree; set N := d - (k - 1)
  set f₁ := (_root_.Polynomial.derivative)^[k - 1] p; set f₂ := f₁.reflect N
  set Q := (_root_.Polynomial.derivative)^[d - 1 - k] f₂
  have hf₁_deg : f₁.natDegree ≤ N := natDegree_iterate_derivative_le p (k - 1)
  have hf₂_sp : f₂.Splits := splits_reflect (splits_iterate_derivative hp (k - 1)) hf₁_deg
  have hf₂_deg : f₂.natDegree ≤ N := natDegree_reflect_le.trans (max_le le_rfl hf₁_deg)
  have hQ_sp : Q.Splits := splits_iterate_derivative hf₂_sp (d - 1 - k)
  have hQ_deg : Q.natDegree ≤ 2 := (natDegree_iterate_derivative_le f₂ (d - 1 - k)).trans (by omega)
  have hQ_eq : Q = C (Q.coeff 0) + C (Q.coeff 1) * X + C (Q.coeff 2) * X ^ 2 := by
    ext (_ | _ | _ | j)
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
    · simp only [coeff_add, coeff_C_succ, coeff_mul_X, add_zero, coeff_mul_X_pow]
      simpa using coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j + 3)
  have hcoeff : ∀ j ≤ 2, Q.coeff j * (j.factorial * (2 - j).factorial : ℝ) =
      (d.factorial : ℝ) * (p.coeff (2 - j + (k - 1)) / (d.choose (2 - j + (k - 1)) : ℝ)) := by
    intro j hj; set m := 2 - j + (k - 1)
    have hraw : Q.coeff j = ((d - m).descFactorial (d - 1 - k) : ℝ) *
        ((m.descFactorial (k - 1) : ℝ) * p.coeff m) := by
      simp only [Q, f₂, f₁, coeff_iterate_derivative, coeff_reflect, nsmul_eq_mul]
      rw [revAt_le (by omega), show N - (j + (d - 1 - k)) = 2 - j by omega,
        show j + (d - 1 - k) = d - m by omega]
    have hnat : (d - m).descFactorial (d - 1 - k) * m.descFactorial (k - 1) * d.choose m *
        (j.factorial * (2 - j).factorial) = d.factorial := by
      calc (d - m).descFactorial (d - 1 - k) * m.descFactorial (k - 1) * d.choose m *
            (j.factorial * (2 - j).factorial)
        _ = d.choose m * (m.descFactorial (m - (2 - j)) * (2 - j).factorial) *
            ((d - m).descFactorial ((d - m) - j) * j.factorial) := by
            rw [show d - 1 - k = (d - m) - j by omega, show k - 1 = m - (2 - j) by omega]; ring
        _ = d.choose m * m.factorial * (d - m).factorial := by
            rw [descFactorial_sub_mul_factorial (by omega),
              descFactorial_sub_mul_factorial (by omega)]
        _ = d.factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
    have hch : (0 : ℝ) < d.choose m := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hreal : ((d - m).descFactorial (d - 1 - k) : ℝ) * (m.descFactorial (k - 1) : ℝ) *
        (d.choose m : ℝ) * (j.factorial * (2 - j).factorial : ℝ) = d.factorial := by
      exact_mod_cast hnat
    apply mul_right_cancel₀ hch.ne'
    rw [mul_assoc (d.factorial : ℝ), div_mul_cancel₀ _ hch.ne', hraw]
    linear_combination p.coeff m * hreal
  have hc0 := hcoeff 0 (by omega); have hc1 := hcoeff 1 (by omega); have hc2 := hcoeff 2 (by omega)
  rw [show 2 - 0 + (k - 1) = k + 1 by omega] at hc0; norm_num [Nat.factorial] at hc0
  rw [show 2 - 1 + (k - 1) = k by omega] at hc1; norm_num [Nat.factorial] at hc1
  rw [show 2 - 2 + (k - 1) = k - 1 by omega] at hc2; norm_num [Nat.factorial] at hc2
  have hdf : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr d.factorial_pos
  have hQ2_ne : Q.coeff 2 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hc2
    exact mul_ne_zero hdf.ne'
      (div_ne_zero hc (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne') hc2.symm
  rw [hQ_eq] at hQ_sp
  have hdisc := (splits_C_add_C_mul_X_add_C_mul_X_sq_iff hQ2_ne).mp hQ_sp
  set B₀ := p.coeff (k - 1) / (d.choose (k - 1) : ℝ)
  set B₁ := p.coeff k / (d.choose k : ℝ); set B₂ := p.coeff (k + 1) / (d.choose (k + 1) : ℝ)
  rw [show Q.coeff 0 = d.factorial * B₂ / 2 by linarith, hc1,
    show Q.coeff 2 = d.factorial * B₀ / 2 by linarith] at hdisc
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (by linarith : 0 ≤ (d.factorial : ℝ) ^ 2 * (B₁ ^ 2 - B₀ * B₂)) (sq_pos_of_pos hdf))

end PaperLib.Polynomial

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.Polynomial

section CongrFintype

variable {V : Type*}

/-- A real number `r` is a **clique root** of a finite simple graph `G` if `C(G, r) = 0`. -/
@[expose] def IsCliqueRoot [Fintype V] (G : SimpleGraph V) (r : ℝ) : Prop :=
  Polynomial.aeval r (cliquePolynomial G) = 0

/-- A finite simple graph `G` **has only clique roots** if `cliquePolynomial G` splits over `ℝ`.
-/
@[expose] def HasOnlyCliqueRoots [Fintype V] (G : SimpleGraph V) : Prop :=
  ((cliquePolynomial G).map (algebraMap ℤ ℝ)).Splits

theorem isCliqueRoot_congr_fintype (G : SimpleGraph V) (r : ℝ) (inst₁ inst₂ : Fintype V) :
    @IsCliqueRoot V inst₁ G r ↔ @IsCliqueRoot V inst₂ G r := by
  cases Subsingleton.elim inst₁ inst₂; rfl

theorem hasOnlyCliqueRoots_congr_fintype (G : SimpleGraph V) (inst₁ inst₂ : Fintype V) :
    @HasOnlyCliqueRoots V inst₁ G ↔ @HasOnlyCliqueRoots V inst₂ G := by
  cases Subsingleton.elim inst₁ inst₂; rfl

end CongrFintype

section CliqueRoots

variable {V W : Type*} [Fintype V]

lemma isCliqueRoot_def (G : SimpleGraph V) (r : ℝ) :
    IsCliqueRoot G r = (Polynomial.aeval r (cliquePolynomial G) = 0) := rfl

@[simp, grind =]
lemma isCliqueRoot_iff (G : SimpleGraph V) (r : ℝ) :
    IsCliqueRoot G r ↔ Polynomial.aeval r (cliquePolynomial G) = 0 := Iff.rfl

/-- `r` is a clique root of `G` iff `r` is a root of `(cliquePolynomial G).map (algebraMap ℤ ℝ)`.
-/
theorem isCliqueRoot_iff_isRoot_map (G : SimpleGraph V) (r : ℝ) :
    IsCliqueRoot G r ↔ ((cliquePolynomial G).map (algebraMap ℤ ℝ)).IsRoot r := by
  rw [isCliqueRoot_iff, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]

/-- `r` is a clique root of `G` iff `r ∈ ((cliquePolynomial G).map (algebraMap ℤ ℝ)).roots`. -/
theorem isCliqueRoot_iff_mem_roots (G : SimpleGraph V) (r : ℝ) :
    IsCliqueRoot G r ↔ r ∈ ((cliquePolynomial G).map (algebraMap ℤ ℝ)).roots := by
  rw [isCliqueRoot_iff_isRoot_map, Polynomial.mem_roots (map_cliquePolynomial_ne_zero G _)]

/-- An integer `m : ℤ` cast to `ℝ` is a clique root of `G` iff `(cliquePolynomial G).eval m = 0`.
-/
theorem isCliqueRoot_cast_int_iff (G : SimpleGraph V) (m : ℤ) :
    IsCliqueRoot G (m : ℝ) ↔ (cliquePolynomial G).eval m = 0 := by
  rw [isCliqueRoot_iff_isRoot_map, Polynomial.IsRoot.def,
    show ((cliquePolynomial G).map (algebraMap ℤ ℝ)).eval (m : ℝ) =
      (((cliquePolynomial G).eval m : ℤ) : ℝ) by
        simp [Polynomial.eval_map, Polynomial.eval₂_at_intCast], Int.cast_eq_zero]

/-- Every real clique root of `G` is strictly negative. -/
theorem IsCliqueRoot.lt_zero {G : SimpleGraph V} {r : ℝ} (hr : IsCliqueRoot G r) : r < 0 := by
  by_contra! hge
  linarith [one_le_aeval_cliquePolynomial G hge, (isCliqueRoot_iff G r).mp hr]

/-- A graph on an empty vertex type has no clique roots. -/
theorem not_isCliqueRoot_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (r : ℝ) :
    ¬ IsCliqueRoot G r := by
  rw [isCliqueRoot_iff, cliquePolynomial_of_isEmpty G, map_one]; exact one_ne_zero

private lemma natDegree_map_cliquePolynomial {R : Type*} [Ring R] [CharZero R]
    (G : SimpleGraph V) :
    ((cliquePolynomial G).map (algebraMap ℤ R)).natDegree = G.cliqueNum := by
  rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, natDegree_cliquePolynomial G]

/-- The set of real clique roots of `G` is finite. -/
theorem finite_setOf_isCliqueRoot (G : SimpleGraph V) :
    {r : ℝ | IsCliqueRoot G r}.Finite := by
  classical
  refine ((cliquePolynomial G).map (algebraMap ℤ ℝ)).roots.toFinset.finite_toSet.subset
    fun r hr ↦ ?_
  simpa only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
    ← isCliqueRoot_iff_mem_roots] using hr

/-- The number of distinct real clique roots of `G` is at most `G.cliqueNum`. -/
theorem ncard_setOf_isCliqueRoot_le_cliqueNum (G : SimpleGraph V) :
    {r : ℝ | IsCliqueRoot G r}.ncard ≤ G.cliqueNum := by
  classical
  have heq : {r : ℝ | IsCliqueRoot G r} =
      (((cliquePolynomial G).map (algebraMap ℤ ℝ)).roots.toFinset : Set ℝ) := by
    ext r; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
      isCliqueRoot_iff_mem_roots]
  rw [heq, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (natDegree_map_cliquePolynomial G).le)

/-- Graph isomorphism preserves clique roots. -/
theorem Iso.isCliqueRoot_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r : ℝ) : IsCliqueRoot G r ↔ IsCliqueRoot H r := by
  rw [PaperLib.SimpleGraph.isCliqueRoot_iff, PaperLib.SimpleGraph.isCliqueRoot_iff,
    Iso.cliquePolynomial_eq e]

/-- Graph isomorphism preserves the algebraic multiplicity of every real clique root. -/
theorem Iso.rootMultiplicity_cliquePolynomial_eq [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (r : ℝ) :
    ((cliquePolynomial G).map (algebraMap ℤ ℝ)).rootMultiplicity r =
      ((cliquePolynomial H).map (algebraMap ℤ ℝ)).rootMultiplicity r := by
  rw [Iso.cliquePolynomial_eq e]

lemma hasOnlyCliqueRoots_def (G : SimpleGraph V) :
    HasOnlyCliqueRoots G = ((cliquePolynomial G).map (algebraMap ℤ ℝ)).Splits := rfl

@[simp, grind =]
lemma hasOnlyCliqueRoots_iff (G : SimpleGraph V) :
    HasOnlyCliqueRoots G ↔ ((cliquePolynomial G).map (algebraMap ℤ ℝ)).Splits := Iff.rfl

/-- Graph isomorphism preserves `HasOnlyCliqueRoots`. -/
theorem Iso.hasOnlyCliqueRoots_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : HasOnlyCliqueRoots G ↔ HasOnlyCliqueRoots H := by
  rw [PaperLib.SimpleGraph.hasOnlyCliqueRoots_iff, PaperLib.SimpleGraph.hasOnlyCliqueRoots_iff,
    Iso.cliquePolynomial_eq e]

/-- **Complex-Root Characterization**: `G` has only real clique roots iff every complex zero
`z : ℂ` of `cliquePolynomial G` satisfies `z.im = 0`. -/
theorem hasOnlyCliqueRoots_iff_forall_complex_im_eq_zero (G : SimpleGraph V) :
    HasOnlyCliqueRoots G ↔
      ∀ z : ℂ, Polynomial.aeval z (cliquePolynomial G) = 0 → z.im = 0 := by
  set fℝ : Polynomial ℝ := (cliquePolynomial G).map (algebraMap ℤ ℝ)
  have hfℝ0 : fℝ ≠ 0 := map_cliquePolynomial_ne_zero G _
  have hmap : fℝ.map (algebraMap ℝ ℂ) = (cliquePolynomial G).map (algebraMap ℤ ℂ) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℝ ℂ]
  rw [hasOnlyCliqueRoots_iff]
  refine ⟨fun hs z hz ↦ ?_, fun him ↦ _root_.Polynomial.Splits.of_splits_map (algebraMap ℝ ℂ)
    (IsAlgClosed.splits (fℝ.map (algebraMap ℝ ℂ))) fun z hz ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hs.mem_range_of_isRoot hfℝ0
      (by rw [hmap, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]; exact hz)
    exact Complex.ofReal_im x
  · exact ⟨z.re, Complex.ext rfl (him z <| by
      rw [← Polynomial.eval_map_algebraMap, ← hmap]; exact Polynomial.isRoot_of_mem_roots hz).symm⟩

/-- **Multiplicity-Sum Characterization**: `G` has only clique roots iff the real root multiset of
`cliquePolynomial G` has cardinality `G.cliqueNum`. -/
theorem hasOnlyCliqueRoots_iff_card_roots (G : SimpleGraph V) :
    HasOnlyCliqueRoots G ↔
      ((cliquePolynomial G).map (algebraMap ℤ ℝ)).roots.card = G.cliqueNum := by
  rw [hasOnlyCliqueRoots_iff, Polynomial.splits_iff_card_roots, natDegree_map_cliquePolynomial G]

/-- Sum-of-multiplicities form over distinct real clique roots. -/
theorem hasOnlyCliqueRoots_iff_sum_rootMultiplicity (G : SimpleGraph V) [DecidableEq ℝ] :
    HasOnlyCliqueRoots G ↔
      ∑ r ∈ ((cliquePolynomial G).map (algebraMap ℤ ℝ)).roots.toFinset,
        ((cliquePolynomial G).map (algebraMap ℤ ℝ)).rootMultiplicity r = G.cliqueNum := by
  rw [hasOnlyCliqueRoots_iff_card_roots G,
    ← Multiset.toFinset_sum_count_eq ((cliquePolynomial G).map (algebraMap ℤ ℝ)).roots,
    Finset.sum_congr rfl fun r _ ↦ Polynomial.count_roots _]

/-- Every graph on an empty vertex type has only clique roots. -/
theorem hasOnlyCliqueRoots_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : HasOnlyCliqueRoots G := by
  rw [hasOnlyCliqueRoots_iff, cliquePolynomial_of_isEmpty G, Polynomial.map_one]
  exact _root_.Polynomial.Splits.one

/-- The edgeless graph `⊥` on any finite vertex type has only clique roots. -/
theorem hasOnlyCliqueRoots_bot : HasOnlyCliqueRoots (⊥ : SimpleGraph V) := by
  have heq : (cliquePolynomial (⊥ : SimpleGraph V)).map (algebraMap ℤ ℝ) =
      Polynomial.C 1 + Polynomial.C (Fintype.card V : ℝ) * Polynomial.X := by
    rw [cliquePolynomial_bot]; simp
  exact (hasOnlyCliqueRoots_iff _).mpr (heq ▸ splits_C_add_C_mul_X _ _)

/-- The complete graph `⊤` on any finite vertex type has only clique roots. -/
theorem hasOnlyCliqueRoots_top : HasOnlyCliqueRoots (⊤ : SimpleGraph V) := by
  rw [hasOnlyCliqueRoots_iff, cliquePolynomial_top, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one]
  exact splits_X_add_one_pow _

/-- **Multiplicativity under Graph Joins**:
`cliquePolynomial (G.join H) = cliquePolynomial G * cliquePolynomial H`. -/
theorem cliquePolynomial_join [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    cliquePolynomial (G.join H) = cliquePolynomial G * cliquePolynomial H := by
  classical
  have hbij : cliqueFinsets (G.join H) =
      (cliqueFinsets G ×ˢ cliqueFinsets H).image (fun p ↦ p.1.disjSum p.2) := by
    ext U; simp only [mem_cliqueFinsets, Finset.mem_image, Finset.mem_product, Prod.exists]
    refine ⟨fun hU ↦ ⟨U.toLeft, U.toRight, ⟨?_, ?_⟩, Finset.toLeft_disjSum_toRight⟩, ?_⟩
    · exact fun _ ha₁ _ ha₂ hne ↦ join_adj_inl.mp <| hU (Finset.mem_toLeft.mp ha₁)
        (Finset.mem_toLeft.mp ha₂) (Sum.inl_injective.ne hne)
    · exact fun _ hb₁ _ hb₂ hne ↦ join_adj_inr.mp <| hU (Finset.mem_toRight.mp hb₁)
        (Finset.mem_toRight.mp hb₂) (Sum.inr_injective.ne hne)
    · rintro ⟨U₁, U₂, ⟨hU₁, hU₂⟩, rfl⟩ (u₁ | w₁) hx (u₂ | w₂) hy hne
      · exact join_adj_inl.mpr <| hU₁ (Finset.inl_mem_disjSum.mp hx)
          (Finset.inl_mem_disjSum.mp hy) (fun h ↦ hne (congrArg Sum.inl h))
      · exact join_adj_inl_inr u₁ w₂
      · exact join_adj_inr_inl w₁ u₂
      · exact join_adj_inr.mpr <| hU₂ (Finset.inr_mem_disjSum.mp hx)
          (Finset.inr_mem_disjSum.mp hy) (fun h ↦ hne (congrArg Sum.inr h))
  rw [cliquePolynomial_def, cliquePolynomial_def, cliquePolynomial_def, hbij,
    Finset.sum_image (fun p _ q _ hpq ↦ Prod.ext
      (by simpa using congrArg Finset.toLeft hpq) (by simpa using congrArg Finset.toRight hpq)),
    Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_disjSum, pow_add]

/-- The clique roots of `G.join H` are the union of those of `G` and `H`. -/
theorem isCliqueRoot_join_iff [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (r : ℝ) :
    IsCliqueRoot (G.join H) r ↔ IsCliqueRoot G r ∨ IsCliqueRoot H r := by
  rw [isCliqueRoot_iff, isCliqueRoot_iff, isCliqueRoot_iff, cliquePolynomial_join, map_mul,
    mul_eq_zero]

/-- `G.join H` has only clique roots iff both `G` and `H` have only clique roots. -/
theorem hasOnlyCliqueRoots_join_iff [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    HasOnlyCliqueRoots (G.join H) ↔ HasOnlyCliqueRoots G ∧ HasOnlyCliqueRoots H := by
  rw [hasOnlyCliqueRoots_iff, hasOnlyCliqueRoots_iff, hasOnlyCliqueRoots_iff,
    cliquePolynomial_join, Polynomial.map_mul]
  exact Polynomial.splits_mul (map_cliquePolynomial_ne_zero G _) (map_cliquePolynomial_ne_zero H _)

end CliqueRoots

section IntervalHelpers

universe u

private lemma card_neighborSet_le_pred {α : Type*} [Fintype α] (H : SimpleGraph α) (v : α)
    [Fintype ↑(H.neighborSet v)] : Fintype.card ↑(H.neighborSet v) ≤ Fintype.card α - 1 := by
  classical
  have hle := Set.ncard_le_ncard (show H.neighborSet v ⊆ ({v}ᶜ : Set α) from
    fun w hw hvw ↦ H.loopless.irrefl v (hvw ▸ hw)) (Set.toFinite _)
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, Set.ncard_eq_toFinset_card',
    Set.toFinset_card] at hle
  exact hle.trans (by rw [Fintype.card_compl_set]; simp)

private def induceSubsetComplIso {α : Type*} (H : SimpleGraph α) (v : α) (S : Set α)
    (hvS : v ∉ S) :
    H.induce S ≃g (H.induce ({v}ᶜ : Set α)).induce {u : ↑({v}ᶜ : Set α) | (u : α) ∈ S} :=
  ⟨⟨fun w ↦ ⟨⟨w.1, fun hvw : w.1 = v ↦ hvS (hvw ▸ w.2)⟩, w.2⟩,
    fun u ↦ ⟨u.1.1, u.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

private lemma exists_isCliqueRoot_ge_of_aeval_le_zero {α : Type*} [Fintype α] (G : SimpleGraph α)
    {x : ℝ} (hx0 : x ≤ 0) (hval : Polynomial.aeval x (cliquePolynomial G) ≤ 0) :
    ∃ r ∈ Set.Icc x 0, IsCliqueRoot G r :=
  let ⟨r, hr_m, hr_e⟩ := intermediate_value_Icc hx0
    (Polynomial.continuous_aeval (cliquePolynomial G)).continuousOn
    (by rw [aeval_zero_cliquePolynomial G]; exact ⟨hval, zero_le_one⟩)
  ⟨r, hr_m, hr_e⟩

private def IsLargestCliqueRoot {α : Type*} [Fintype α] (H : SimpleGraph α) (ρ : ℝ) : Prop :=
  ρ ∈ Set.Ico (-1 : ℝ) 0 ∧ IsCliqueRoot H ρ ∧
    ∀ x, ρ < x → 0 < Polynomial.aeval x (cliquePolynomial H)

private lemma exists_isLargestCliqueRoot_of_root {α : Type*} [Fintype α] (H : SimpleGraph α)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ico (-1 : ℝ) 0) (hroot : IsCliqueRoot H r₀) :
    ∃ ρ, r₀ ≤ ρ ∧ IsLargestCliqueRoot H ρ := by
  classical
  let R := ((cliquePolynomial H).map (algebraMap ℤ ℝ)).roots.toFinset
  have hne : R.Nonempty :=
    ⟨r₀, Multiset.mem_toFinset.mpr ((isCliqueRoot_iff_mem_roots H r₀).mp hroot)⟩
  let ρ := R.max' hne
  have hρ_r : IsCliqueRoot H ρ :=
    (isCliqueRoot_iff_mem_roots H ρ).mpr (Multiset.mem_toFinset.mp (R.max'_mem hne))
  have hr₀_le : r₀ ≤ ρ := R.le_max' r₀ (Multiset.mem_toFinset.mpr
    ((isCliqueRoot_iff_mem_roots H r₀).mp hroot))
  refine ⟨ρ, hr₀_le, ⟨hr₀.1.trans hr₀_le, hρ_r.lt_zero⟩, hρ_r, fun x hx ↦ ?_⟩
  rcases le_or_gt 0 x with hx0 | hx0; · linarith [one_le_aeval_cliquePolynomial H hx0]
  by_contra! hle; obtain ⟨r, hr_m, hr_r⟩ := exists_isCliqueRoot_ge_of_aeval_le_zero H hx0.le hle
  have hr_le := R.le_max' r (Multiset.mem_toFinset.mpr ((isCliqueRoot_iff_mem_roots H r).mp hr_r))
  linarith [hr_m.1]

private theorem interval_and_induce_aux :
    ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [Nonempty W] (H : SimpleGraph W), Fintype.card W ≤ n →
      ∃ ρ, IsLargestCliqueRoot H ρ ∧ ∀ (S : Set W) [Fintype S] [Nonempty S] {rS : ℝ},
        IsCliqueRoot (H.induce S) rS → rS ≤ ρ := by
  intro n; induction n with
  | zero => intro W _ _ _ hc; exact False.elim (Nat.not_lt_zero _ (Fintype.card_pos.trans_le hc))
  | succ m ih =>
    intro W _ _ H hcard; classical
    rcases le_or_gt (Fintype.card W) m with hm | hm; · exact ih H hm
    have hcard_eq : Fintype.card W = m + 1 := by omega
    rcases eq_or_ne m 0 with rfl | hm0
    · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hroot : IsCliqueRoot H (-1) := by
        rw [Subsingleton.elim H ⊥, isCliqueRoot_iff, cliquePolynomial_bot, hcard_eq]; simp
      obtain ⟨ρ, hle, hρ⟩ := exists_isLargestCliqueRoot_of_root H ⟨le_rfl, by norm_num⟩ hroot
      refine ⟨ρ, hρ, fun S _ _ rS hrS ↦ ?_⟩
      have hS_card : Fintype.card S = 1 := le_antisymm
        ((Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hcard_eq.le)
        Fintype.card_pos
      have : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hS_card.le
      rw [Subsingleton.elim (H.induce S) ⊥, isCliqueRoot_iff, cliquePolynomial_bot, hS_card]
        at hrS
      simp only [Nat.cast_one, map_one, one_mul, map_add, Polynomial.aeval_X] at hrS; linarith
    · have hcompl : ∀ v : W, Fintype.card ↑({v}ᶜ : Set W) = m := fun v ↦ by
        rw [Fintype.card_compl_set]; simp [hcard_eq]
      have hv_step : ∀ v : W, ∃ r_v ∈ Set.Ico (-1 : ℝ) 0, IsCliqueRoot H r_v ∧
          ∀ r', IsCliqueRoot (H.induce ({v}ᶜ : Set W)) r' → r' ≤ r_v := fun v ↦ by
        have : Nonempty ↑({v}ᶜ : Set W) := Fintype.card_pos_iff.mp (by have := hcompl v; omega)
        obtain ⟨ρv, hρv, hGv_ind⟩ := ih (H.induce ({v}ᶜ : Set W)) (hcompl v).le
        let Lv := H.induce (H.neighborSet v)
        have hLv_nn : 0 ≤ Polynomial.aeval ρv (cliquePolynomial Lv) := by
          cases isEmpty_or_nonempty ↑(H.neighborSet v) with
          | inl _ => simp [Lv]
          | inr hneL =>
            let eLT := induceSubsetComplIso H v (H.neighborSet v) (H.loopless.irrefl v)
            have : Nonempty {u : ↑({v}ᶜ : Set W) | (u : W) ∈ H.neighborSet v} :=
              ⟨eLT hneL.some⟩
            obtain ⟨ρL, hρL, -⟩ := ih Lv (by have := card_neighborSet_le_pred H v; omega)
            rcases eq_or_lt_of_le (hGv_ind _ ((Iso.isCliqueRoot_iff eLT ρL).mp hρL.2.1)) with
              rfl | hlt
            · exact ((isCliqueRoot_iff Lv ρL).mp hρL.2.1).symm.le
            · exact (hρL.2.2 ρv hlt).le
        have hH_le : Polynomial.aeval ρv (cliquePolynomial H) ≤ 0 := by
          rw [cliquePolynomial_eq_induce_compl_add_X_mul_neighborSet H v, map_add, map_mul,
            Polynomial.aeval_X, (isCliqueRoot_iff _ ρv).mp hρv.2.1, zero_add]
          exact mul_nonpos_of_nonpos_of_nonneg hρv.1.2.le hLv_nn
        obtain ⟨rv, hrv_mem, hrv_r⟩ := exists_isCliqueRoot_ge_of_aeval_le_zero H hρv.1.2.le hH_le
        refine ⟨rv, ⟨hρv.1.1.trans hrv_mem.1, hrv_r.lt_zero⟩, hrv_r, fun r' hr' ↦ ?_⟩
        by_contra! hgt
        linarith [hρv.2.2 r' (hrv_mem.1.trans_lt hgt), (isCliqueRoot_iff _ r').mp hr']
      obtain ⟨v₀⟩ := ‹Nonempty W›; obtain ⟨r₀, hr₀_mem, hr₀_r, _⟩ := hv_step v₀
      obtain ⟨ρ, _, hρ⟩ := exists_isLargestCliqueRoot_of_root H hr₀_mem hr₀_r
      have hle_ρ : ∀ r, IsCliqueRoot H r → r ≤ ρ := fun r hr ↦ by
        by_contra! hgt; linarith [hρ.2.2 r hgt, (isCliqueRoot_iff H r).mp hr]
      refine ⟨ρ, hρ, fun S _ hneS rS hrS ↦ ?_⟩
      by_cases hSu : S = Set.univ
      · let eSu : H.induce S ≃g H :=
          ⟨⟨Subtype.val, fun w ↦ ⟨w, hSu.symm ▸ Set.mem_univ w⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
            Iff.rfl⟩
        exact hle_ρ rS ((Iso.isCliqueRoot_iff eSu rS).mp hrS)
      · obtain ⟨v, -, hvS⟩ := Set.exists_of_ssubset (ssubset_iff_subset_ne.mpr
          ⟨Set.subset_univ S, hSu⟩)
        have : Nonempty ↑({v}ᶜ : Set W) := Fintype.card_pos_iff.mp (by have := hcompl v; omega)
        let eST := induceSubsetComplIso H v S hvS
        have : Nonempty {u : ↑({v}ᶜ : Set W) | (u : W) ∈ S} := ⟨eST hneS.some⟩
        obtain ⟨ρv, hρv, hGv_ind⟩ := ih (H.induce ({v}ᶜ : Set W)) (hcompl v).le
        obtain ⟨rv, _, hrv_r, hrv_ge⟩ := hv_step v
        exact (hGv_ind _ ((Iso.isCliqueRoot_iff eST rS).mp hrS)).trans
          ((hrv_ge ρv hρv.2.1).trans (hle_ρ rv hrv_r))

private theorem aeval_bounds_on_neg_inv_card :
    ∀ n : ℕ, ∀ {U : Type*} [Fintype U] (H : SimpleGraph U), Fintype.card U ≤ n →
      ∀ {x : ℝ}, x ≤ 0 → -1 ≤ (Fintype.card U : ℝ) * x →
        1 + (Fintype.card U : ℝ) * x ≤ Polynomial.aeval x (cliquePolynomial H) ∧
          Polynomial.aeval x (cliquePolynomial H) ≤ 1 := by
  intro n; induction n with
  | zero =>
    intro U _ H hcard x _ _; have h0 : Fintype.card U = 0 := Nat.eq_zero_of_le_zero hcard
    have : IsEmpty U := Fintype.card_eq_zero_iff.mp h0; rw [h0]; simp
  | succ m ih =>
    intro U _ H hcard x hx0 hxn; classical
    rcases le_or_gt (Fintype.card U) m with hm | hm; · exact ih H hm hx0 hxn
    have hcard_eq : Fintype.card U = m + 1 := by omega
    obtain ⟨v⟩ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    have hc : Fintype.card ↑({v}ᶜ : Set U) = m := by rw [Fintype.card_compl_set]; simp [hcard_eq]
    have hnb : Fintype.card ↑(H.neighborSet v) ≤ m := by
      have := card_neighborSet_le_pred H v; omega
    have hxm : -1 ≤ (Fintype.card ↑({v}ᶜ : Set U) : ℝ) * x := by
      have : (Fintype.card ↑({v}ᶜ : Set U) : ℝ) ≤ Fintype.card U := by exact_mod_cast (by omega)
      nlinarith
    have hxk : -1 ≤ (Fintype.card ↑(H.neighborSet v) : ℝ) * x := by
      have : (Fintype.card ↑(H.neighborSet v) : ℝ) ≤ Fintype.card U := by exact_mod_cast (by omega)
      nlinarith
    obtain ⟨hGv_lo, hGv_hi⟩ := ih (H.induce ({v}ᶜ : Set U)) hc.le hx0 hxm
    obtain ⟨hLv_lo, hLv_hi⟩ := ih (H.induce (H.neighborSet v)) hnb hx0 hxk
    rw [cliquePolynomial_eq_induce_compl_add_X_mul_neighborSet H v, map_add, map_mul,
      Polynomial.aeval_X,
      show (Fintype.card U : ℝ) = (Fintype.card ↑({v}ᶜ : Set U) : ℝ) + 1 by
        exact_mod_cast (by omega : Fintype.card U = Fintype.card ↑({v}ᶜ : Set U) + 1)]
    exact ⟨by nlinarith, by nlinarith⟩

/-- For every `x ≤ 0` with `-1 ≤ |W| * x`, `1 + |W| * x ≤ C(G, x)`. -/
theorem one_add_card_mul_le_aeval_cliquePolynomial {W : Type*} [Fintype W] (G : SimpleGraph W)
    {x : ℝ} (hx0 : x ≤ 0) (hxn : -1 ≤ (Fintype.card W : ℝ) * x) :
    1 + (Fintype.card W : ℝ) * x ≤ Polynomial.aeval x (cliquePolynomial G) :=
  (aeval_bounds_on_neg_inv_card (Fintype.card W) G le_rfl hx0 hxn).1

private lemma aeval_cliquePolynomial_lt_one_of_nonempty {U : Type*} [Fintype U] [Nonempty U]
    (H : SimpleGraph U) {x : ℝ} (hx0 : x < 0) (hxn : -1 < (Fintype.card U : ℝ) * x) :
    Polynomial.aeval x (cliquePolynomial H) < 1 := by
  classical
  obtain ⟨u⟩ := ‹Nonempty U›
  have h1 : Polynomial.aeval x (cliquePolynomial (H.induce ({u}ᶜ : Set U))) ≤ 1 :=
    (aeval_bounds_on_neg_inv_card _ _ le_rfl hx0.le <| by
      have hc : (Fintype.card ↑({u}ᶜ : Set U) : ℝ) ≤ Fintype.card U := by
        exact_mod_cast Fintype.card_le_of_injective
          (Subtype.val : ↑({u}ᶜ : Set U) → U) Subtype.val_injective
      nlinarith).2
  have h2 : 0 < Polynomial.aeval x (cliquePolynomial (H.induce (H.neighborSet u))) := by
    have hk : (Fintype.card ↑(H.neighborSet u) : ℝ) ≤ Fintype.card U := by
      exact_mod_cast (card_neighborSet_le_pred H u).trans (Nat.sub_le _ _)
    have hgt : -1 < (Fintype.card ↑(H.neighborSet u) : ℝ) * x := by nlinarith
    linarith [one_add_card_mul_le_aeval_cliquePolynomial (H.induce (H.neighborSet u)) hx0.le hgt.le]
  rw [cliquePolynomial_eq_induce_compl_add_X_mul_neighborSet H u, map_add, map_mul,
    Polynomial.aeval_X]
  nlinarith

end IntervalHelpers

section IntervalAndBounds

universe u
variable {V : Type u} [Fintype V] [Nonempty V]

/-- **Hajiabolhassan–Mehrabadi Interval Root Theorem (1998)**: every nonempty finite simple graph
has at least one real clique root in `[-1, 0)`. -/
theorem exists_isCliqueRoot_mem_Ico (G : SimpleGraph V) :
    ∃ r ∈ Set.Ico (-1 : ℝ) 0, IsCliqueRoot G r :=
  let ⟨ρ, hρ, _⟩ := interval_and_induce_aux (Fintype.card V) G le_rfl; ⟨ρ, hρ.1, hρ.2.1⟩

/-- The **largest clique root** `ρ(G) ∈ [-1, 0)` of a nonempty finite simple graph `G`. -/
noncomputable def maxCliqueRoot (G : SimpleGraph V) : ℝ := by
  classical
  exact ((cliquePolynomial G).map (algebraMap ℤ ℝ)).roots.toFinset.max' <| by
    obtain ⟨r, _, hr⟩ := exists_isCliqueRoot_mem_Ico G
    exact ⟨r, Multiset.mem_toFinset.mpr ((isCliqueRoot_iff_mem_roots G r).mp hr)⟩

lemma maxCliqueRoot_def (G : SimpleGraph V) [DecidableEq ℝ] :
    maxCliqueRoot G = ((cliquePolynomial G).map (algebraMap ℤ ℝ)).roots.toFinset.max'
      (let ⟨r, _, hr⟩ := exists_isCliqueRoot_mem_Ico G
       ⟨r, Multiset.mem_toFinset.mpr ((isCliqueRoot_iff_mem_roots G r).mp hr)⟩) := by
  unfold maxCliqueRoot; congr!

/-- `maxCliqueRoot G` is a clique root of `G`. -/
theorem isCliqueRoot_maxCliqueRoot (G : SimpleGraph V) : IsCliqueRoot G (maxCliqueRoot G) := by
  classical
  rw [maxCliqueRoot_def, isCliqueRoot_iff_mem_roots, ← Multiset.mem_toFinset]
  exact Finset.max'_mem _ _

/-- Every clique root of `G` is at most `maxCliqueRoot G`. -/
theorem IsCliqueRoot.le_maxCliqueRoot {G : SimpleGraph V} {r : ℝ} (hr : IsCliqueRoot G r) :
    r ≤ maxCliqueRoot G := by
  classical
  rw [maxCliqueRoot_def]
  exact Finset.le_max' _ r (Multiset.mem_toFinset.mpr ((isCliqueRoot_iff_mem_roots G r).mp hr))

/-- The largest clique root `maxCliqueRoot G` lies in `[-1, 0)`. -/
theorem maxCliqueRoot_mem_Ico (G : SimpleGraph V) : maxCliqueRoot G ∈ Set.Ico (-1 : ℝ) 0 :=
  let ⟨_, hr_mem, hr_root⟩ := exists_isCliqueRoot_mem_Ico G
  ⟨hr_mem.1.trans hr_root.le_maxCliqueRoot, (isCliqueRoot_maxCliqueRoot G).lt_zero⟩

/-- On `(maxCliqueRoot G, ∞)`, `cliquePolynomial G` is strictly positive. -/
theorem aeval_cliquePolynomial_pos_of_maxCliqueRoot_lt (G : SimpleGraph V) {x : ℝ}
    (hx : maxCliqueRoot G < x) : 0 < Polynomial.aeval x (cliquePolynomial G) := by
  rcases le_or_gt 0 x with hx0 | hx0; · linarith [one_le_aeval_cliquePolynomial G hx0]
  by_contra! hle; obtain ⟨r, hr_m, hr_r⟩ := exists_isCliqueRoot_ge_of_aeval_le_zero G hx0.le hle
  linarith [hr_m.1, hr_r.le_maxCliqueRoot]

/-- **Induced-Subgraph Monotonicity**: `maxCliqueRoot (G.induce S) ≤ maxCliqueRoot G`. -/
theorem maxCliqueRoot_induce_le (G : SimpleGraph V) {S : Set V} [Fintype S] [Nonempty S] :
    maxCliqueRoot (G.induce S) ≤ maxCliqueRoot G :=
  let ⟨_, hρ, hind⟩ := interval_and_induce_aux (Fintype.card V) G le_rfl
  (hind S (isCliqueRoot_maxCliqueRoot (G.induce S))).trans hρ.2.1.le_maxCliqueRoot

/-- Graph isomorphism preserves `maxCliqueRoot`. -/
theorem Iso.maxCliqueRoot_eq {W : Type*} [Fintype W] [Nonempty W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : maxCliqueRoot G = maxCliqueRoot H :=
  le_antisymm ((Iso.isCliqueRoot_iff e _).mp (isCliqueRoot_maxCliqueRoot G)).le_maxCliqueRoot
    ((Iso.isCliqueRoot_iff e.symm _).mp (isCliqueRoot_maxCliqueRoot H)).le_maxCliqueRoot

/-- On `(-1/|V|, ∞)`, the clique polynomial of any nonempty finite simple graph is positive. -/
theorem aeval_cliquePolynomial_pos_of_neg_inv_card_lt (G : SimpleGraph V) {x : ℝ}
    (hx : -(1 / (Fintype.card V : ℝ)) < x) : 0 < Polynomial.aeval x (cliquePolynomial G) := by
  rcases le_or_gt 0 x with hx0 | hx0; · linarith [one_le_aeval_cliquePolynomial G hx0]
  have hgt : -1 < (Fintype.card V : ℝ) * x := by
    have := mul_lt_mul_of_pos_left hx (Nat.cast_pos.mpr (Fintype.card_pos (α := V)))
    field_simp at this; linarith
  linarith [one_add_card_mul_le_aeval_cliquePolynomial G hx0.le hgt.le]

/-- If `G ≠ ⊥` on a nonempty finite vertex type `V`, then `C(G, -1/|V|) > 0`. -/
theorem aeval_neg_inv_card_cliquePolynomial_pos_of_ne_bot {G : SimpleGraph V} (hG : G ≠ ⊥) :
    0 < Polynomial.aeval (-(1 / (Fintype.card V : ℝ))) (cliquePolynomial G) := by
  classical
  obtain ⟨v, u, huv⟩ : ∃ v u : V, G.Adj v u := by
    by_contra! hno
    exact hG (_root_.SimpleGraph.ext <| funext₂ fun u v ↦
      propext ⟨fun h ↦ (hno u v h).elim, False.elim⟩)
  set n := Fintype.card V; have hn : 2 ≤ n := Fintype.one_lt_card_iff.mpr ⟨v, u, G.ne_of_adj huv⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set x : ℝ := -(1 / (n : ℝ)); have hx_neg : x < 0 := neg_neg_of_pos (by positivity)
  have hnx : (n : ℝ) * x = -1 := by simp only [x]; field_simp
  have hc : Fintype.card ↑({v}ᶜ : Set V) = n - 1 := by rw [Fintype.card_compl_set]; simp [n]
  have hGv_lo : 1 + ((n - 1 : ℕ) : ℝ) * x ≤
      Polynomial.aeval x (cliquePolynomial (G.induce ({v}ᶜ : Set V))) := by
    rw [← hc]
    refine one_add_card_mul_le_aeval_cliquePolynomial (G.induce ({v}ᶜ : Set V)) hx_neg.le ?_
    have : (Fintype.card ↑({v}ᶜ : Set V) : ℝ) ≤ n := by exact_mod_cast (by omega)
    nlinarith
  have : Nonempty ↑(G.neighborSet v) := ⟨⟨u, huv⟩⟩
  have hk_lt : (Fintype.card ↑(G.neighborSet v) : ℝ) < n :=
    by exact_mod_cast (by have := card_neighborSet_le_pred G v; omega : _ < n)
  have hLv_lt := aeval_cliquePolynomial_lt_one_of_nonempty (G.induce (G.neighborSet v)) hx_neg
    (by nlinarith)
  rw [cliquePolynomial_eq_induce_compl_add_X_mul_neighborSet G v, map_add, map_mul,
    Polynomial.aeval_X]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hGv_lo; nlinarith

/-- **Upper Root Bound**: `maxCliqueRoot G ≤ -1 / |V|` for every nonempty finite simple graph. -/
theorem maxCliqueRoot_le_neg_inv_card (G : SimpleGraph V) :
    maxCliqueRoot G ≤ -(1 / (Fintype.card V : ℝ)) := by
  by_contra! hlt
  linarith [aeval_cliquePolynomial_pos_of_neg_inv_card_lt G hlt,
    (isCliqueRoot_iff G _).mp (isCliqueRoot_maxCliqueRoot G)]

/-- **Lower Root Bound**: `-1 / G.indepNum ≤ maxCliqueRoot G` for every nonempty finite simple
graph `G`. -/
theorem neg_inv_indepNum_le_maxCliqueRoot (G : SimpleGraph V) :
    -(1 / (G.indepNum : ℝ)) ≤ maxCliqueRoot G := by
  classical
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum; obtain ⟨v₀⟩ := ‹Nonempty V›
  have hα_pos : 1 ≤ G.indepNum := by
    simpa using (show G.IsIndepSet (({v₀} : Finset V) : Set V) by simp).card_le_indepNum
  have hI_card : Fintype.card (I : Set V) = G.indepNum := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hI.card_eq]
  have : Nonempty (I : Set V) := Fintype.card_pos_iff.mp (by omega)
  have hI_bot : G.induce (I : Set V) = ⊥ := _root_.SimpleGraph.ext <| funext₂ fun ⟨u, hu⟩ ⟨v, hv⟩ ↦
    propext ⟨fun hadj ↦ hI.isIndepSet hu hv (G.ne_of_adj hadj) hadj, False.elim⟩
  have hroot : IsCliqueRoot (G.induce (I : Set V)) (-(1 / (G.indepNum : ℝ))) := by
    rw [hI_bot, isCliqueRoot_iff, cliquePolynomial_bot, hI_card, map_add, map_one, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, Int.cast_natCast]
    have : (G.indepNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; ring
  exact hroot.le_maxCliqueRoot.trans (maxCliqueRoot_induce_le G)

/-- If `G ≠ ⊤` on a nonempty finite vertex type, then `-1 / 2 ≤ maxCliqueRoot G`. -/
theorem neg_half_le_maxCliqueRoot_of_ne_top {G : SimpleGraph V} (hG : G ≠ ⊤) :
    (-1 / 2 : ℝ) ≤ maxCliqueRoot G := by
  classical
  obtain ⟨u, v, hne, hnadj⟩ : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall
    exact hG (_root_.SimpleGraph.ext <| funext₂ fun u v ↦ propext ⟨G.ne_of_adj, hall u v⟩)
  have hind : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
    rw [← isClique_compl, Finset.coe_pair, isClique_pair]; exact fun h ↦ ⟨h, hnadj⟩
  have h2' : (2 : ℝ) ≤ G.indepNum := by
    exact_mod_cast (Finset.card_pair hne ▸ hind.card_le_indepNum)
  exact (neg_div (2 : ℝ) 1 ▸ neg_le_neg (one_div_le_one_div_of_le (by norm_num) h2')).trans
    (neg_inv_indepNum_le_maxCliqueRoot G)

/-- **Complete-Graph Endpoint Characterization**: `maxCliqueRoot G = -1` iff `G = ⊤`. -/
theorem maxCliqueRoot_eq_neg_one_iff (G : SimpleGraph V) : maxCliqueRoot G = -1 ↔ G = ⊤ := by
  refine ⟨fun heq ↦ by by_contra hne; linarith [neg_half_le_maxCliqueRoot_of_ne_top hne], ?_⟩
  rintro rfl; have hr := (isCliqueRoot_iff (⊤ : SimpleGraph V) _).mp
    (isCliqueRoot_maxCliqueRoot (⊤ : SimpleGraph V))
  rw [cliquePolynomial_top, map_pow, map_add, Polynomial.aeval_X, map_one,
    pow_eq_zero_iff Fintype.card_ne_zero] at hr
  exact le_antisymm (by linarith) (maxCliqueRoot_mem_Ico (⊤ : SimpleGraph V)).1

/-- **Edgeless-Graph Endpoint Characterization**: `maxCliqueRoot G = -1 / |V|` iff `G = ⊥`. -/
theorem maxCliqueRoot_eq_neg_inv_card_iff (G : SimpleGraph V) :
    maxCliqueRoot G = -(1 / (Fintype.card V : ℝ)) ↔ G = ⊥ := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hne; have hpos := aeval_neg_inv_card_cliquePolynomial_pos_of_ne_bot hne
    rw [← heq, (isCliqueRoot_iff G _).mp (isCliqueRoot_maxCliqueRoot G)] at hpos
    exact lt_irrefl 0 hpos
  · rintro rfl; have hroot : IsCliqueRoot (⊥ : SimpleGraph V) (-(1 / (Fintype.card V : ℝ))) := by
      rw [isCliqueRoot_iff, cliquePolynomial_bot, map_add, map_one, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, eq_intCast, Int.cast_natCast]
      have : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp; ring
    exact le_antisymm (maxCliqueRoot_le_neg_inv_card (⊥ : SimpleGraph V)) hroot.le_maxCliqueRoot

end IntervalAndBounds

theorem maxCliqueRoot_congr_fintype {V : Type*} [Nonempty V] (G : SimpleGraph V)
    (inst₁ inst₂ : Fintype V) : @maxCliqueRoot V inst₁ _ G = @maxCliqueRoot V inst₂ _ G := by
  cases Subsingleton.elim inst₁ inst₂; rfl

section TriangleFreeAndNewton

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- **Mantel's Inequality** (edge-finset form): `4 * G.edgeFinset.card ≤ Fintype.card V ^ 2`. -/
theorem CliqueFree.four_mul_edgeFinset_card_le_sq [DecidableRel G.Adj] (h : G.CliqueFree 3) :
    4 * G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
  have hle := h.card_edgeFinset_le; rw [turanNumber_two] at hle
  exact (Nat.mul_le_mul_left 4 hle).trans (Nat.mul_div_le _ 4)

/-- **Mantel's Inequality** (`cliqueCount` form): `4 * cliqueCount G 2 ≤ Fintype.card V ^ 2`. -/
theorem CliqueFree.four_mul_cliqueCount_two_le_sq (h : G.CliqueFree 3) :
    4 * cliqueCount G 2 ≤ Fintype.card V ^ 2 := by
  classical
  rw [cliqueCount_two G]; exact CliqueFree.four_mul_edgeFinset_card_le_sq h

/-- **Mantel's Equality Characterization**: `4 * cliqueCount G 2 = Fintype.card V ^ 2` iff
`Fintype.card V` is even and `G` is isomorphic to `turanGraph (Fintype.card V) 2`. -/
theorem CliqueFree.four_mul_cliqueCount_two_eq_sq_iff (h : G.CliqueFree 3) :
    4 * cliqueCount G 2 = Fintype.card V ^ 2 ↔
      Even (Fintype.card V) ∧ Nonempty (G ≃g turanGraph (Fintype.card V) 2) := by
  classical
  rw [cliqueCount_two G]; refine ⟨fun heq ↦ ?_, fun ⟨⟨k, hk⟩, ⟨e⟩⟩ ↦ ?_⟩
  · have hev : Even (Fintype.card V ^ 2) := ⟨2 * G.edgeFinset.card, by omega⟩
    have hedge : G.edgeFinset.card = turanNumber (Fintype.card V) 2 := by
      rw [turanNumber_two]; omega
    exact ⟨(Nat.even_pow.mp hev).1,
      (isTuranMaximal_iff_nonempty_iso_turanGraph (by positivity : 0 < 2)).mp
        ⟨h, fun H _ hH ↦ hedge ▸ hH.card_edgeFinset_le⟩⟩
  · rw [e.card_edgeFinset_eq]; change 4 * turanNumber (Fintype.card V) 2 = Fintype.card V ^ 2
    rw [turanNumber_two, show Fintype.card V ^ 2 = 4 * k ^ 2 by
      rw [show Fintype.card V = 2 * k by omega]; ring, Nat.mul_div_cancel_left _ (by positivity)]

/-- **Hajiabolhassan–Mehrabadi Triangle-Free Real-Roots Theorem (1998)**: every finite
triangle-free (`CliqueFree 3`) simple graph has only real clique roots. -/
theorem CliqueFree.hasOnlyCliqueRoots_of_three (h : G.CliqueFree 3) : HasOnlyCliqueRoots G := by
  rw [hasOnlyCliqueRoots_iff, CliqueFree.cliquePolynomial_of_three h, ← Polynomial.C_1]
  refine splits_map_int_C_add_C_mul_X_add_C_mul_X_sq ?_
  have hm : 4 * (cliqueCount G 2 : ℤ) ≤ (Fintype.card V : ℤ) ^ 2 := by
    exact_mod_cast CliqueFree.four_mul_cliqueCount_two_le_sq h
  linarith

/-- Explicit quadratic root factorization of `cliquePolynomial G` over `ℝ` for a triangle-free
graph `G` with `0 < cliqueCount G 2`. -/
theorem CliqueFree.map_cliquePolynomial_of_three_eq_mul (h : G.CliqueFree 3)
    (hm : 0 < cliqueCount G 2) :
    (cliquePolynomial G).map (algebraMap ℤ ℝ) = Polynomial.C (cliqueCount G 2 : ℝ) *
      (Polynomial.X - Polynomial.C ((-(Fintype.card V : ℝ) -
        Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 4 * (cliqueCount G 2 : ℝ))) /
          (2 * (cliqueCount G 2 : ℝ)))) *
      (Polynomial.X - Polynomial.C ((-(Fintype.card V : ℝ) +
        Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 4 * (cliqueCount G 2 : ℝ))) /
          (2 * (cliqueCount G 2 : ℝ)))) := by
  have heq : (cliquePolynomial G).map (algebraMap ℤ ℝ) =
      Polynomial.C 1 + Polynomial.C (Fintype.card V : ℝ) * Polynomial.X +
        Polynomial.C (cliqueCount G 2 : ℝ) * Polynomial.X ^ 2 := by
    rw [CliqueFree.cliquePolynomial_of_three h]; simp
  have hd : 0 ≤ (Fintype.card V : ℝ) ^ 2 - 4 * 1 * (cliqueCount G 2 : ℝ) := by
    have : 4 * (cliqueCount G 2 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      exact_mod_cast CliqueFree.four_mul_cliqueCount_two_le_sq h
    linarith
  rw [heq]; simpa only [mul_one] using
    C_add_C_mul_X_add_C_mul_X_sq_eq_mul (Nat.cast_ne_zero.mpr hm.ne') hd

/-- Closed form for `maxCliqueRoot G` on a nonempty triangle-free graph with
`0 < cliqueCount G 2`. -/
theorem CliqueFree.maxCliqueRoot_of_three [Nonempty V] (h : G.CliqueFree 3)
    (hm : 0 < cliqueCount G 2) :
    maxCliqueRoot G = (-(Fintype.card V : ℝ) +
      Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 4 * (cliqueCount G 2 : ℝ))) /
        (2 * (cliqueCount G 2 : ℝ)) := by
  set n : ℝ := (Fintype.card V : ℝ); set m : ℝ := (cliqueCount G 2 : ℝ)
  set s := Real.sqrt (n ^ 2 - 4 * m); set r₁ := (-n - s) / (2 * m); set r₂ := (-n + s) / (2 * m)
  have hm_pos : 0 < m := Nat.cast_pos.mpr hm
  have hr₁_le : r₁ ≤ r₂ :=
    div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (n ^ 2 - 4 * m)]) (by positivity)
  have hfac := CliqueFree.map_cliquePolynomial_of_three_eq_mul h hm
  have hr₂_r : IsCliqueRoot G r₂ := by
    rw [isCliqueRoot_iff_isRoot_map, Polynomial.IsRoot.def, hfac]; simp [r₂, n, m, s]
  refine le_antisymm ?_ hr₂_r.le_maxCliqueRoot
  have hmax := isCliqueRoot_maxCliqueRoot G
  rw [isCliqueRoot_iff_isRoot_map, Polynomial.IsRoot.def, hfac] at hmax
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero] at hmax
  rcases hmax with (hm0 | h1) | h2
  · exact absurd hm0 hm_pos.ne'
  · exact h1 ▸ hr₁_le
  · exact h2.le

/-- **Newton Ultra-Log-Concavity for Clique Counts**: if `G` has only clique roots and
`1 ≤ k`, `k + 1 ≤ G.cliqueNum`, then `β_{k - 1}(G) * β_{k + 1}(G) ≤ β_k(G) ^ 2`. -/
theorem HasOnlyCliqueRoots.ultra_log_concave_cliqueCount (hG : HasOnlyCliqueRoots G) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k + 1 ≤ G.cliqueNum) :
    ((cliqueCount G (k - 1) : ℝ) / (G.cliqueNum.choose (k - 1) : ℝ)) *
        ((cliqueCount G (k + 1) : ℝ) / (G.cliqueNum.choose (k + 1) : ℝ)) ≤
      ((cliqueCount G k : ℝ) / (G.cliqueNum.choose k : ℝ)) ^ 2 := by
  set p := (cliquePolynomial G).map (algebraMap ℤ ℝ)
  have hdeg : p.natDegree = G.cliqueNum := natDegree_map_cliquePolynomial G
  have hcoeff : ∀ j, p.coeff j = (cliqueCount G j : ℝ) := fun j ↦ by
    simp [p, coeff_cliquePolynomial]
  obtain ⟨U, hU⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨T, hTU, hTc⟩ := Finset.exists_subset_card_eq (hU.card_eq ▸ by omega : k - 1 ≤ U.card)
  have hc_pos : 0 < cliqueCount G (k - 1) := by
    rw [cliqueCount_def]
    exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr
      ⟨(mem_cliqueFinsets G T).mpr (hU.isClique.subset (Finset.coe_subset.mpr hTU)), hTc⟩⟩
  have hn := Splits.newton_ultra_log_concave ((hasOnlyCliqueRoots_iff G).mp hG) hk₁ (hdeg ▸ hk₂)
    (by rw [hcoeff]; exact Nat.cast_ne_zero.mpr hc_pos.ne')
  rwa [hdeg, hcoeff, hcoeff, hcoeff] at hn

/-- Turán-type edge inequality for graphs having only real clique roots (`2 ≤ G.cliqueNum`). -/
theorem HasOnlyCliqueRoots.two_mul_cliqueNum_mul_cliqueCount_two_le (hG : HasOnlyCliqueRoots G)
    (hd : 2 ≤ G.cliqueNum) :
    2 * G.cliqueNum * cliqueCount G 2 ≤ (G.cliqueNum - 1) * Fintype.card V ^ 2 := by
  have h := hG.ultra_log_concave_cliqueCount (k := 1) le_rfl hd
  simp only [Nat.sub_self, cliqueCount_zero, Nat.cast_one, Nat.choose_zero_right, div_one, one_mul,
    cliqueCount_one, Nat.choose_one_right, show 1 + 1 = 2 from rfl] at h
  set d := G.cliqueNum
  rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self d).two_dvd (by norm_num),
    Nat.cast_mul, Nat.cast_two] at h
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 * (d - 1 : ℕ))
  field_simp at hmul
  exact_mod_cast (by linarith :
    2 * (d : ℝ) * (cliqueCount G 2 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ 2)

/-- Triangle obstruction for real-rooted graphs of clique number `3`. -/
theorem HasOnlyCliqueRoots.three_mul_card_mul_cliqueCount_three_le_sq (hG : HasOnlyCliqueRoots G)
    (hd : G.cliqueNum = 3) : 3 * Fintype.card V * cliqueCount G 3 ≤ cliqueCount G 2 ^ 2 := by
  have h := hG.ultra_log_concave_cliqueCount (k := 2) (by omega) (by omega)
  rw [hd] at h; simp only [show 2 - 1 = 1 from rfl, cliqueCount_one] at h
  norm_num [Nat.choose] at h
  exact_mod_cast (by nlinarith :
    3 * (Fintype.card V : ℝ) * (cliqueCount G 3 : ℝ) ≤ (cliqueCount G 2 : ℝ) ^ 2)

end TriangleFreeAndNewton

section Benchmarks

/-- For a nonempty finite vertex type `V`, `-1` is the unique real clique root of `⊤`. -/
theorem isCliqueRoot_top_iff {V : Type*} [Fintype V] [Nonempty V] (r : ℝ) :
    IsCliqueRoot (⊤ : SimpleGraph V) r ↔ r = -1 := by
  rw [isCliqueRoot_iff, cliquePolynomial_top, map_pow, map_add, Polynomial.aeval_X, map_one,
    pow_eq_zero_iff Fintype.card_ne_zero]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Multiplicity of `-1` in `(cliquePolynomial (⊤ : SimpleGraph V))` over `ℝ` equals `|V|`. -/
theorem rootMultiplicity_cliquePolynomial_top (V : Type*) [Fintype V] :
    ((cliquePolynomial (⊤ : SimpleGraph V)).map (algebraMap ℤ ℝ)).rootMultiplicity (-1) =
      Fintype.card V := by
  rw [cliquePolynomial_top, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_one, show (Polynomial.X + 1 : Polynomial ℝ) =
      Polynomial.X - Polynomial.C (-1 : ℝ) by simp [sub_eq_add_neg],
    Polynomial.rootMultiplicity_X_sub_C_pow]

/-- The $4$-vertex disconnected graph $K_3 \sqcup K_1$, the smallest simple graph whose clique
polynomial fails to split over $\mathbb{R}$. -/
def k3SumK1Graph : SimpleGraph (Fin 3 ⊕ Unit) :=
  (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph Unit)

lemma k3SumK1Graph_def :
    k3SumK1Graph = ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph Unit)) := by rfl

/-- The clique polynomial of $K_3 \sqcup K_1$ is $1 + 4 X + 3 X^2 + X^3$. -/
theorem cliquePolynomial_k3SumK1Graph :
    cliquePolynomial k3SumK1Graph =
      1 + 4 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [k3SumK1Graph_def, cliquePolynomial_sum, cliquePolynomial_top_fin_three,
    cliquePolynomial_bot, Fintype.card_unique]
  simp only [Nat.cast_one, map_one, one_mul]; ring

/-- Over `ℝ`, `((cliquePolynomial k3SumK1Graph).map (algebraMap ℤ ℝ)).derivative = 3 (X + 1)^2 + 1`.
-/
theorem derivative_map_cliquePolynomial_k3SumK1Graph :
    ((cliquePolynomial k3SumK1Graph).map (algebraMap ℤ ℝ)).derivative =
      3 * (Polynomial.X + 1) ^ 2 + 1 := by
  rw [cliquePolynomial_k3SumK1Graph]
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_ofNat, Polynomial.map_X, Polynomial.derivative_add, Polynomial.derivative_one,
    Polynomial.derivative_mul, Polynomial.derivative_ofNat, Polynomial.derivative_X,
    Polynomial.derivative_X_pow, Nat.cast_ofNat, map_ofNat]; ring

/-- The derivative of `cliquePolynomial k3SumK1Graph` is strictly positive everywhere on `ℝ`. -/
theorem eval_derivative_cliquePolynomial_k3SumK1Graph_pos (x : ℝ) :
    0 < (((cliquePolynomial k3SumK1Graph).map (algebraMap ℤ ℝ)).derivative).eval x := by
  rw [derivative_map_cliquePolynomial_k3SumK1Graph]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one]
  nlinarith [sq_nonneg (x + 1)]

/-- `x ↦ C(K_3 ⊔ K_1, x)` is strictly increasing on `ℝ`. -/
theorem strictMono_aeval_cliquePolynomial_k3SumK1Graph :
    StrictMono fun x : ℝ ↦ Polynomial.aeval x (cliquePolynomial k3SumK1Graph) := by
  intro x₁ x₂ hlt; dsimp only; rw [cliquePolynomial_k3SumK1Graph]
  simp only [map_add, map_one, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
  have hid : (1 + 4 * x₂ + 3 * x₂ ^ 2 + x₂ ^ 3) - (1 + 4 * x₁ + 3 * x₁ ^ 2 + x₁ ^ 3) =
      (x₂ - x₁) * ((x₁ + 1 + (x₂ + 1) / 2) ^ 2 + 3 / 4 * (x₂ + 1) ^ 2 + 1) := by ring
  nlinarith [hid, sq_nonneg (x₁ + 1 + (x₂ + 1) / 2), sq_nonneg (x₂ + 1)]

/-- The unique real clique root of $K_3 \sqcup K_1$ lies strictly in `(-1/2, -1/4)`. -/
theorem maxCliqueRoot_k3SumK1Graph_mem_Ioo :
    maxCliqueRoot k3SumK1Graph ∈ Set.Ioo (-1 / 2 : ℝ) (-1 / 4) := by
  have hroot := (isCliqueRoot_iff k3SumK1Graph _).mp (isCliqueRoot_maxCliqueRoot k3SumK1Graph)
  have hlo : Polynomial.aeval (-1 / 2 : ℝ) (cliquePolynomial k3SumK1Graph) = -3 / 8 := by
    rw [cliquePolynomial_k3SumK1Graph]
    simp only [map_add, map_one, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]; norm_num
  have hhi : Polynomial.aeval (-1 / 4 : ℝ) (cliquePolynomial k3SumK1Graph) = 11 / 64 := by
    rw [cliquePolynomial_k3SumK1Graph]
    simp only [map_add, map_one, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]; norm_num
  exact ⟨by by_contra! h; linarith [strictMono_aeval_cliquePolynomial_k3SumK1Graph.monotone h],
    by by_contra! h; linarith [strictMono_aeval_cliquePolynomial_k3SumK1Graph.monotone h]⟩

/-- **Negative Sharpness Witness**: `k3SumK1Graph` ($K_3 \sqcup K_1$) does not have only real
clique roots, showing that `CliqueFree 3` cannot be dropped from
`CliqueFree.hasOnlyCliqueRoots_of_three`. -/
theorem not_hasOnlyCliqueRoots_k3SumK1Graph : ¬ HasOnlyCliqueRoots k3SumK1Graph := fun hs ↦ by
  have hdeg : ((cliquePolynomial k3SumK1Graph).map (algebraMap ℤ ℝ)).derivative.natDegree = 2 := by
    rw [derivative_map_cliquePolynomial_k3SumK1Graph,
      show (3 * (Polynomial.X + 1) ^ 2 + 1 : Polynomial ℝ) = 4 + 6 * Polynomial.X +
        3 * Polynomial.X ^ 2 by ring]; compute_degree!
  obtain ⟨x, hx⟩ :=
    (splits_derivative ((hasOnlyCliqueRoots_iff _).mp hs)).exists_eval_eq_zero
    (Polynomial.degree_ne_of_natDegree_ne (by rw [hdeg]; decide))
  exact (eval_derivative_cliquePolynomial_k3SumK1Graph_pos x).ne' hx

/-- The $5$-vertex join `(⊤ : SimpleGraph Unit).join k3SumK1Graph` is connected. -/
theorem connected_top_unit_join_k3SumK1Graph :
    ((⊤ : SimpleGraph Unit).join k3SumK1Graph).Connected where
  preconnected x y := by
    have hreach : ∀ z : Unit ⊕ (Fin 3 ⊕ Unit),
        ((⊤ : SimpleGraph Unit).join k3SumK1Graph).Reachable (Sum.inl ()) z
      | Sum.inl () => Reachable.rfl
      | Sum.inr w =>
        (join_adj_inl_inr (G := (⊤ : SimpleGraph Unit)) (H := k3SumK1Graph) () w).reachable
    exact (hreach x).symm.trans (hreach y)

/-- The connected $5$-vertex graph `(⊤ : SimpleGraph Unit).join k3SumK1Graph` does not have only
real clique roots. -/
theorem not_hasOnlyCliqueRoots_top_unit_join_k3SumK1Graph :
    ¬ HasOnlyCliqueRoots ((⊤ : SimpleGraph Unit).join k3SumK1Graph) :=
  fun h ↦ not_hasOnlyCliqueRoots_k3SumK1Graph ((hasOnlyCliqueRoots_join_iff _ _).mp h).2

/-- Every finite simple graph on at most `3` vertices has only real clique roots. -/
theorem hasOnlyCliqueRoots_of_card_le_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 3) : HasOnlyCliqueRoots G := by
  classical
  by_cases hcf3 : G.CliqueFree 3; · exact CliqueFree.hasOnlyCliqueRoots_of_three hcf3
  simp only [CliqueFree, not_forall, not_not] at hcf3; obtain ⟨T, hT⟩ := hcf3
  have hT_univ : T = Finset.univ := Finset.eq_univ_of_card T
    (by have := T.card_le_univ; have := hT.card_eq; omega)
  have htop : G = ⊤ := _root_.SimpleGraph.ext <| funext₂ fun u v ↦ propext
    ⟨G.ne_of_adj, fun hne ↦ hT.isClique (by simp [hT_univ]) (by simp [hT_univ]) hne⟩
  exact htop ▸ hasOnlyCliqueRoots_top

end Benchmarks

end PaperLib.SimpleGraph
