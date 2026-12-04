module

public import PaperLib.RepresentationTheory.ClassicalGroups.MatrixDoublingPositivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Unramified Spherical Doubling Zeta Integrals on Unitary Groups

Formalizes J.-S. Li's Gindikin-Karpelevich and spherical coweight evaluation of the unramified
doubling zeta integral on quasi-split unitary groups $U(n)(F_v)$ of arbitrary rank $n \ge 2$ over
a non-archimedean local field $F_v$ of residue cardinality $q > 1$, covering split ($\varepsilon=1$)
and inert unramified quadratic ($\varepsilon=-1$) places, and unifies good-place unramified Euler
factors with ramified and archimedean local test-vector factors from
`RepresentationTheory.MatrixDoublingPositivity` at the critical point $s_0 = (m - n)/2$ under
standard Lean axioms.

## References

* J.-S. Li, *Nonexistence of singular cusp forms*, Compos. Math. 83 (1992), 43-51.
* S. Yamana, *L-functions and theta correspondence for classical groups*, Invent. Math. 196
  (2014), 651-732, Sections 5-7.
-/

@[expose] public section

namespace RepresentationTheory.UnramifiedDoublingRatio

noncomputable section

open Finset

/-! ### 1. Local Prime Orders, Quadratic Place Signs, and Unitary Satake Predicates -/
/-- Predicate asserting that $q > 1$ is a valid local residue-field cardinality order. -/
def IsLocalPrimeOrder (q : ℝ) : Prop := 1 < q
/-- Predicate asserting that $\varepsilon \in \{1, -1\}$ is the local quadratic place sign. -/
def IsPlaceSign (ε : ℤ) : Prop := ε = 1 ∨ ε = -1
/-- Predicate asserting that $\chi \in \mathbb{C}$ lies on the unit circle $\|\chi\| = 1$. -/
def IsUnitaryCharParam (χ : ℂ) : Prop := ‖χ‖ = 1
/-- Tempered unitary Satake tuple $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$ of rank $n \ge 2$. -/
def IsTemperedUnitarySatake (n : ℕ) (α : Fin n → ℂ) : Prop := 2 ≤ n ∧ ∀ i : Fin n, ‖α i‖ = 1
/-- Conjugate-self-dual Satake tuple of rank $n \ge 2$ under the Weyl involution `Fin.rev`. -/
def IsConjugateSelfDualSatake (n : ℕ) (α : Fin n → ℂ) : Prop :=
  2 ≤ n ∧ ∀ i : Fin n, α (Fin.rev i) = star (α i)
/-- Every place sign $\varepsilon \in \{1, -1\}$ satisfies $\varepsilon^2 = 1$ and period $2$. -/
theorem placeSign_sq_and_period {ε : ℤ} (hε : IsPlaceSign ε) (k : ℕ) :
    ε ^ 2 = 1 ∧ (ε : ℂ) ^ (k + 2) = (ε : ℂ) ^ k := by
  rcases hε with rfl | rfl
  · simp
  · norm_num [pow_add]
/-- Every local residue cardinality $q > 1$ is strictly positive and nonzero in $\mathbb{C}$. -/
theorem localPrimeOrder_pos_and_ne_zero {q : ℝ} (hq : IsLocalPrimeOrder q) :
    0 < q ∧ (q : ℂ) ≠ 0 :=
  ⟨lt_trans zero_lt_one hq, Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one hq))⟩
/-- A unitary character parameter $\chi$ satisfies $\chi \overline{\chi} = 1$ and $\chi \ne 0$. -/
theorem unitaryCharParam_mul_star {χ : ℂ} (hχ : IsUnitaryCharParam χ) :
    χ * star χ = 1 ∧ χ ≠ 0 := by
  have hnorm : ‖χ‖ = 1 := hχ
  have hmul : χ * star χ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
      Complex.ofReal_one]
  exact ⟨hmul, fun h0 => by norm_num [h0] at hnorm⟩
/-- Tempered unitary Satake parameters are stable under Weyl permutations and conjugation. -/
theorem isTemperedUnitarySatake_perm_and_star {n : ℕ} {α : Fin n → ℂ}
    (hα : IsTemperedUnitarySatake n α) (σ : Equiv.Perm (Fin n)) :
    IsTemperedUnitarySatake n (fun i => α (σ i)) ∧
      IsTemperedUnitarySatake n (fun i => star (α i)) :=
  ⟨⟨hα.1, fun i => hα.2 (σ i)⟩, ⟨hα.1, fun i => (norm_star (α i)).trans (hα.2 i)⟩⟩

/-! ### 2. Local Euler Factors, Base-Change Numerators, and Siegel Normalizing Products -/
/-- Shifted local Frobenius scale $q^{-(s + 1/2)} \in \mathbb{C}$. -/
def localHalfShiftScale (q : ℝ) (s : ℂ) : ℂ := (q : ℂ) ^ (-(s + 1 / 2))
/-- Siegel mode scale $q^{-(2s + n - j)} \in \mathbb{C}$ at index $j \in \mathrm{Fin}\,n$. -/
def siegelModeScale (n : ℕ) (q : ℝ) (s : ℂ) (j : Fin n) : ℂ :=
  (q : ℂ) ^ (-(2 * s + (n : ℂ) - (j.1 : ℂ)))
/-- Degree-one local Euler factor $(1 - z)^{-1}$. -/
def eulerFactor (z : ℂ) : ℂ := (1 - z)⁻¹
/-- Conjugate-paired unitary local Euler factor $((1 - a \chi t)(1 - \overline{a \chi} t))^{-1}$. -/
def pairedEulerFactor (a χ t : ℂ) : ℂ := ((1 - a * χ * t) * (1 - star (a * χ) * t))⁻¹
/-- Quadratic-place Euler factor $((1 - a \chi t)(1 - \varepsilon \overline{a \chi} t))^{-1}$. -/
def quadraticEulerFactor (a χ : ℂ) (ε : ℤ) (t : ℂ) : ℂ :=
  ((1 - a * χ * t) * (1 - (ε : ℂ) * star (a * χ) * t))⁻¹
/-- Conjugate-paired unramified base-change local $L$-factor of rank $n$. -/
def baseChangeLFactor (n : ℕ) (α : Fin n → ℂ) (χ : ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  ∏ i : Fin n, pairedEulerFactor (α i) χ (localHalfShiftScale q s)
/-- Place-indexed quadratic base-change local $L$-factor unifying split and inert places. -/
def quadraticBaseChangeLFactor (n : ℕ) (α : Fin n → ℂ) (χ : ℂ) (ε : ℤ) (q : ℝ) (s : ℂ) : ℂ :=
  ∏ i : Fin n, quadraticEulerFactor (α i) χ ε (localHalfShiftScale q s)
/-- Siegel normalizing product $\prod_{j=0}^{n-1} L_v(2s + n - j, \chi_0 \eta_{E_v/F_v}^j)$. -/
def siegelNormalizingProduct (n : ℕ) (χ₀ : ℂ) (ε : ℤ) (q : ℝ) (s : ℂ) : ℂ :=
  ∏ j : Fin n, eulerFactor ((ε : ℂ) ^ j.1 * χ₀ * siegelModeScale n q s j)
/-- At $z = 0$, the degree-one local Euler factor evaluates to $1$. -/
@[scoped simp] theorem eulerFactor_zero : eulerFactor 0 = 1 := by simp [eulerFactor]
/-- At scale $t = 0$, the conjugate-paired local Euler factor evaluates to $1$. -/
@[scoped simp] theorem pairedEulerFactor_zero (a χ : ℂ) : pairedEulerFactor a χ 0 = 1 := by
  simp [pairedEulerFactor]
/-- Complex conjugation commutes with `pairedEulerFactor`. -/
@[scoped simp] theorem pairedEulerFactor_star (a χ t : ℂ) :
    pairedEulerFactor (star a) (star χ) (star t) = star (pairedEulerFactor a χ t) := by
  unfold pairedEulerFactor
  simp only [star_inv₀, star_mul, star_sub, star_one, star_star]
  ring_nf
/-- At a split place $\varepsilon = 1$, `quadraticEulerFactor` reduces to `pairedEulerFactor`. -/
@[scoped simp] theorem quadraticEulerFactor_split (a χ t : ℂ) :
    quadraticEulerFactor a χ 1 t = pairedEulerFactor a χ t := by
  simp [quadraticEulerFactor, pairedEulerFactor]
/-- At scale $t = 0$, `quadraticEulerFactor` evaluates to $1$ for every integer $\varepsilon$. -/
@[scoped simp] theorem quadraticEulerFactor_zero (a χ : ℂ) (ε : ℤ) :
    quadraticEulerFactor a χ ε 0 = 1 := by simp [quadraticEulerFactor]
/-- At a split place $\varepsilon = 1$, `quadraticBaseChangeLFactor` equals `baseChangeLFactor`. -/
@[scoped simp] theorem quadraticBaseChangeLFactor_split (n : ℕ) (α : Fin n → ℂ) (χ : ℂ) (q : ℝ)
    (s : ℂ) : quadraticBaseChangeLFactor n α χ 1 q s = baseChangeLFactor n α χ q s := by
  simp [quadraticBaseChangeLFactor, baseChangeLFactor]
/-- At rank $n = 0$, `baseChangeLFactor` evaluates to $1$. -/
@[scoped simp] theorem baseChangeLFactor_zero_rank (α : Fin 0 → ℂ) (χ : ℂ) (q : ℝ) (s : ℂ) :
    baseChangeLFactor 0 α χ q s = 1 := by simp [baseChangeLFactor]
/-- At rank $n = 0$, `siegelNormalizingProduct` evaluates to $1$. -/
@[scoped simp] theorem siegelNormalizingProduct_zero_rank (χ₀ : ℂ) (ε : ℤ) (q : ℝ) (s : ℂ) :
    siegelNormalizingProduct 0 χ₀ ε q s = 1 := by simp [siegelNormalizingProduct]
private lemma localHalfShiftScale_real {q : ℝ} (hq : 0 < q) (s₀ : ℝ) :
    localHalfShiftScale q (s₀ : ℂ) = ((q ^ (-(s₀ + 1 / 2)) : ℝ) : ℂ) := by
  rw [localHalfShiftScale, show (-((s₀ : ℂ) + 1 / 2)) = ((-(s₀ + 1 / 2) : ℝ) : ℂ) by
    push_cast
    ring, ← Complex.ofReal_cpow (le_of_lt hq)]
private lemma siegelModeScale_real {n : ℕ} {q : ℝ} (hq : 0 < q) (s₀ : ℝ) (j : Fin n) :
    siegelModeScale n q (s₀ : ℂ) j = ((q ^ (-(2 * s₀ + (n : ℝ) - (j.1 : ℝ))) : ℝ) : ℂ) := by
  rw [siegelModeScale, show (-(2 * (s₀ : ℂ) + (n : ℂ) - (j.1 : ℂ))) =
      ((-(2 * s₀ + (n : ℝ) - (j.1 : ℝ)) : ℝ) : ℂ) by
    push_cast
    ring, ← Complex.ofReal_cpow (le_of_lt hq)]
/-- Both base-change $L$-factors are invariant under Weyl permutations $\sigma$ of $\alpha$. -/
theorem baseChangeLFactor_perm (n : ℕ) (α : Fin n → ℂ) (χ : ℂ) (ε : ℤ) (q : ℝ) (s : ℂ)
    (σ : Equiv.Perm (Fin n)) :
    baseChangeLFactor n (fun i => α (σ i)) χ q s = baseChangeLFactor n α χ q s ∧
      quadraticBaseChangeLFactor n (fun i => α (σ i)) χ ε q s =
        quadraticBaseChangeLFactor n α χ ε q s :=
  ⟨Equiv.prod_comp σ (fun i => pairedEulerFactor (α i) χ (localHalfShiftScale q s)),
    Equiv.prod_comp σ (fun i => quadraticEulerFactor (α i) χ ε (localHalfShiftScale q s))⟩
/-- Contragredient self-duality of `baseChangeLFactor` at real spectral parameters $s_0$. -/
theorem baseChangeLFactor_contragredient_self_dual (n : ℕ) (α : Fin n → ℂ) (χ : ℂ)
    {q : ℝ} (hq : IsLocalPrimeOrder q) (s₀ : ℝ) :
    baseChangeLFactor n (fun i => star (α i)) (star χ) q (s₀ : ℂ) =
      baseChangeLFactor n α χ q (s₀ : ℂ) := by
  unfold baseChangeLFactor pairedEulerFactor
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [localHalfShiftScale_real (localPrimeOrder_pos_and_ne_zero hq).1 s₀]
  simp only [star_mul, star_star]
  rw [mul_comm (star (α i)) (star χ), mul_comm (α i) χ]
  ring_nf
/-- Rank-induction step ($n \to n + 1$) for `baseChangeLFactor` along `Fin.cons`. -/
theorem baseChangeLFactor_succ (n : ℕ) (a₀ : ℂ) (α : Fin n → ℂ) (χ : ℂ) (q : ℝ) (s : ℂ) :
    baseChangeLFactor (n + 1) (Fin.cons a₀ α) χ q s =
      pairedEulerFactor a₀ χ (localHalfShiftScale q s) * baseChangeLFactor n α χ q s := by
  unfold baseChangeLFactor
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
/-- Rank-induction step ($n \to n + 1$) for `siegelNormalizingProduct`. -/
theorem siegelNormalizingProduct_succ (n : ℕ) (χ₀ : ℂ) (ε : ℤ) (q : ℝ) (s : ℂ) :
    siegelNormalizingProduct (n + 1) χ₀ ε q s =
      siegelNormalizingProduct n χ₀ ε q (s + 1 / 2) *
        eulerFactor ((ε : ℂ) ^ n * χ₀ * (q : ℂ) ^ (-(2 * s + 1))) := by
  unfold siegelNormalizingProduct siegelModeScale
  rw [Fin.prod_univ_castSucc]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj => ?_) ?_
  · congr 3
    simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  · congr 3
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring
/-- At an inert quadratic place ($\varepsilon = -1$), for conjugate-self-dual $\alpha$ and real
$\chi$, `quadraticBaseChangeLFactor` collapses to the degree-two $\mathrm{GL}_n(E_v)$ product. -/
theorem quadraticBaseChangeLFactor_inert_eq_sq_prod {n : ℕ} {α : Fin n → ℂ} {χ : ℂ} {q : ℝ}
    (hα : IsConjugateSelfDualSatake n α) (hχ : star χ = χ) (hq : IsLocalPrimeOrder q) (s : ℂ) :
    quadraticBaseChangeLFactor n α χ (-1) q s =
      ∏ i : Fin n, eulerFactor ((α i * χ) ^ 2 * (q : ℂ) ^ (-(2 * s + 1))) := by
  set t : ℂ := localHalfShiftScale q s with htdef
  have htsq : t ^ 2 = (q : ℂ) ^ (-(2 * s + 1)) := by
    rw [htdef, localHalfShiftScale, sq,
      ← Complex.cpow_add _ _ (localPrimeOrder_pos_and_ne_zero hq).2]
    congr 1
    ring
  unfold quadraticBaseChangeLFactor quadraticEulerFactor eulerFactor
  rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, ← htdef]
  congr 1
  have hstep : (∏ i : Fin n, (1 - α i * χ * t) * (1 - ((-1 : ℤ) : ℂ) * star (α i * χ) * t)) =
      (∏ i : Fin n, (1 - α i * χ * t)) * (∏ i : Fin n, (1 + α (Fin.rev i) * χ * t)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [star_mul, hχ, ← hα.2 i]
    push_cast
    ring
  rw [hstep, show (∏ i : Fin n, (1 + α (Fin.rev i) * χ * t)) = ∏ i : Fin n, (1 + α i * χ * t) from
    Equiv.prod_comp Fin.revPerm (fun i => 1 + α i * χ * t), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [← htsq]
  ring

/-! ### 3. Gindikin-Karpelevich Intertwining Product and Coweight Doubling Evaluation -/
/-- Dual Siegel product $\prod_{j=0}^{n-1} (1 - \varepsilon^j \chi_0 q^{-(2s-n+1+j)})^{-1}$. -/
def siegelDualProduct (n : ℕ) (χ₀ : ℂ) (ε : ℤ) (q : ℝ) (s : ℂ) : ℂ :=
  ∏ j : Fin n, eulerFactor ((ε : ℂ) ^ j.1 * χ₀ * (q : ℂ) ^ (-(2 * s - (n : ℂ) + 1 + (j.1 : ℂ))))
/-- Rank-one Gindikin-Karpelevich factor of the $i$-th long root $2 e_i$ of $N \subset U(n, n)$. -/
def gkLongRootFactor (n : ℕ) (χ₀ : ℂ) (q : ℝ) (s : ℂ) (i : Fin n) : ℂ :=
  (1 - χ₀ * (q : ℂ) ^ (-(2 * s + (n : ℂ) - 2 * (i.1 : ℂ)))) /
    (1 - χ₀ * (q : ℂ) ^ (-(2 * s + (n : ℂ) - 1 - 2 * (i.1 : ℂ))))
/-- Rank-one Gindikin-Karpelevich factor of an off-diagonal root $e_i + e_k$ ($i < k$) of $N$. -/
def gkShortRootFactor (n : ℕ) (χ₀ : ℂ) (ε : ℤ) (q : ℝ) (s : ℂ) (i k : Fin n) : ℂ :=
  ((1 - χ₀ * (q : ℂ) ^ (-(2 * s + (n : ℂ) - (i.1 : ℂ) - (k.1 : ℂ)))) *
      (1 - (ε : ℂ) * χ₀ * (q : ℂ) ^ (-(2 * s + (n : ℂ) - (i.1 : ℂ) - (k.1 : ℂ))))) /
    ((1 - χ₀ * (q : ℂ) ^ (-(2 * s + (n : ℂ) - 1 - (i.1 : ℂ) - (k.1 : ℂ)))) *
      (1 - (ε : ℂ) * χ₀ * (q : ℂ) ^ (-(2 * s + (n : ℂ) - 1 - (i.1 : ℂ) - (k.1 : ℂ)))))
/-- Full Gindikin-Karpelevich spherical intertwining product over all positive roots in $N$. -/
def gkSiegelIntertwiningScalar (n : ℕ) (χ₀ : ℂ) (ε : ℤ) (q : ℝ) (s : ℂ) : ℂ :=
  (∏ i : Fin n, gkLongRootFactor n χ₀ q s i) *
    (∏ i : Fin n, ∏ k ∈ Finset.univ.filter (fun k : Fin n => i < k),
      gkShortRootFactor n χ₀ ε q s i k)
private def gkLongSeq (w : ℤ → ℂ) (n : ℕ) (i : Fin n) : ℂ :=
  (1 - w ((n : ℤ) - 2 * (i.1 : ℤ))) / (1 - w ((n : ℤ) - 1 - 2 * (i.1 : ℤ)))
private def gkShortSeq (e : ℂ) (w : ℤ → ℂ) (n : ℕ) (i k : Fin n) : ℂ :=
  ((1 - w ((n : ℤ) - (i.1 : ℤ) - (k.1 : ℤ))) * (1 - e * w ((n : ℤ) - (i.1 : ℤ) - (k.1 : ℤ)))) /
    ((1 - w ((n : ℤ) - 1 - (i.1 : ℤ) - (k.1 : ℤ))) *
      (1 - e * w ((n : ℤ) - 1 - (i.1 : ℤ) - (k.1 : ℤ))))
private lemma sign_pow_eq_one_or_self {e : ℂ} (he : e = 1 ∨ e = -1) (k : ℕ) :
    e ^ k = 1 ∨ e ^ k = e := by
  rcases he with rfl | rfl
  · exact Or.inl (one_pow k)
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine Or.inl ?_
      rw [← two_mul, pow_mul]
      norm_num
    · refine Or.inr ?_
      rw [pow_add, pow_mul]
      norm_num
private lemma sign_pow_pair_mul {e : ℂ} (he : e = 1 ∨ e = -1) (r : ℕ) (z : ℂ) :
    (1 - z) * (1 - e * z) = (1 - e ^ r * z) * (1 - e ^ (r + 1) * z) := by
  rcases he with rfl | rfl
  · simp
  · rcases sign_pow_eq_one_or_self (Or.inr rfl : (-1 : ℂ) = 1 ∨ (-1 : ℂ) = -1) r with hp | hp
    · rw [pow_add, hp, pow_one]
      ring
    · rw [pow_add, hp, pow_one]
      ring
private lemma one_sub_sign_pow_ne_zero {e : ℂ} (he : e = 1 ∨ e = -1) {z : ℂ}
    (hz1 : 1 - z ≠ 0) (hze : 1 - e * z ≠ 0) (k : ℕ) : 1 - e ^ k * z ≠ 0 := by
  rcases sign_pow_eq_one_or_self he k with hp | hp
  · simpa [hp] using hz1
  · simpa [hp] using hze
private lemma prod_fin_div_telescope (n : ℕ) (g : ℤ → ℂ) (hg1 : g 1 ≠ 0)
    (hg : ∀ i : Fin n, g (-((i.1 : ℤ))) ≠ 0) :
    (∏ i : Fin n, g (1 - (i.1 : ℤ)) / g (-((i.1 : ℤ)))) = g 1 / g (-((n : ℤ)) + 1) := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, Nat.cast_zero, neg_zero, zero_add]
    exact (div_self hg1).symm
  | succ m ih =>
    have hm0 : ∀ i : Fin m, g (-((i.1 : ℤ))) ≠ 0 := fun i => hg (Fin.castSucc i)
    have hlast_ne : g (-((m : ℤ))) ≠ 0 := by simpa using hg (Fin.last m)
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih hm0]
    have hprev_ne : g (-((m : ℤ)) + 1) ≠ 0 := by
      cases m with
      | zero => simpa using hg1
      | succ k =>
        have hkne : g (-(((Fin.last k).1 : ℤ))) ≠ 0 := hm0 (Fin.last k)
        rw [Fin.val_last] at hkne
        convert hkne using 2
        push_cast
        ring
    have heq2 : -(((m + 1 : ℕ) : ℤ)) + 1 = -((m : ℤ)) := by
      push_cast
      ring
    rw [show (1 - (m : ℤ)) = -((m : ℤ)) + 1 by ring, heq2]
    field_simp [hprev_ne, hlast_ne]
private lemma upper_tri_fin_succ_prod {m : ℕ} (F : Fin (m + 1) → Fin (m + 1) → ℂ) :
    (∏ i : Fin (m + 1), ∏ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => i < k), F i k) =
      (∏ i : Fin m, ∏ k ∈ Finset.univ.filter (fun k : Fin m => i < k),
          F (Fin.castSucc i) (Fin.castSucc k)) *
        (∏ i : Fin m, F (Fin.castSucc i) (Fin.last m)) := by
  simp only [Finset.prod_filter]
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ k : Fin (m + 1), if Fin.last m < k then F (Fin.last m) k else 1) = 1 :=
    Finset.prod_eq_one (fun k hk => by simp [not_lt_of_ge (Fin.le_last k)])
  rw [hlast, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_lt_last i, ↓reduceIte, Fin.castSucc_lt_castSucc_iff]
private lemma sub_mul_cast_congr (c : ℂ) (w : ℤ → ℂ) {a b : ℤ} (h : a = b) :
    1 - c * w a = 1 - c * w b := by rw [h]
private lemma gkRootProduct_seq_aux (n : ℕ) (e : ℂ) (he : e = 1 ∨ e = -1) (w : ℤ → ℂ)
    (hw : ∀ m : ℤ, -((n : ℤ)) < m → 1 - w m ≠ 0 ∧ 1 - e * w m ≠ 0) :
    (∏ i : Fin n, gkLongSeq w n i) *
      (∏ i : Fin n, ∏ k ∈ Finset.univ.filter (fun k : Fin n => i < k), gkShortSeq e w n i k) =
      (∏ j : Fin n, (1 - e ^ j.1 * w ((n : ℤ) - (j.1 : ℤ)))) /
        (∏ j : Fin n, (1 - e ^ j.1 * w (-((n : ℤ)) + 1 + (j.1 : ℤ)))) := by
  induction n generalizing w with
  | zero => simp
  | succ m ih =>
    have hw_shift : ∀ k : ℤ, -((m : ℤ)) < k → 1 - w (k + 1) ≠ 0 ∧ 1 - e * w (k + 1) ≠ 0 :=
      fun k hk => hw (k + 1) (by omega)
    have hlong : (∏ i : Fin (m + 1), gkLongSeq w (m + 1) i) =
        (∏ i : Fin m, gkLongSeq (fun k => w (k + 1)) m i) *
          ((1 - w (-((m : ℤ)) + 1)) / (1 - w (-((m : ℤ))))) := by
      rw [Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_) ?_
      · simp only [gkLongSeq, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        rw [show (m : ℤ) + 1 - 2 * (i.1 : ℤ) = (m : ℤ) - 2 * (i.1 : ℤ) + 1 by ring,
          show (m : ℤ) + 1 - 1 - 2 * (i.1 : ℤ) = (m : ℤ) - 1 - 2 * (i.1 : ℤ) + 1 by ring]
      · simp only [gkLongSeq, Fin.val_last, Nat.cast_add, Nat.cast_one]
        rw [show (m : ℤ) + 1 - 2 * (m : ℤ) = -((m : ℤ)) + 1 by ring,
          show (m : ℤ) + 1 - 1 - 2 * (m : ℤ) = -((m : ℤ)) by ring]
    rw [hlong, upper_tri_fin_succ_prod (gkShortSeq e w (m + 1))]
    have hshort_prev :
        (∏ i : Fin m, ∏ k ∈ Finset.univ.filter (fun k : Fin m => i < k),
          gkShortSeq e w (m + 1) (Fin.castSucc i) (Fin.castSucc k)) =
        (∏ i : Fin m, ∏ k ∈ Finset.univ.filter (fun k : Fin m => i < k),
          gkShortSeq e (fun r => w (r + 1)) m i k) := by
      refine Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun k hk => ?_
      simp only [gkShortSeq, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      rw [show (m : ℤ) + 1 - (i.1 : ℤ) - (k.1 : ℤ) =
          (m : ℤ) - (i.1 : ℤ) - (k.1 : ℤ) + 1 by ring,
        show (m : ℤ) + 1 - 1 - (i.1 : ℤ) - (k.1 : ℤ) =
          (m : ℤ) - 1 - (i.1 : ℤ) - (k.1 : ℤ) + 1 by ring]
    let g : ℤ → ℂ := fun r => (1 - w r) * (1 - e * w r)
    have h1_gt : -(((m + 1 : ℕ) : ℤ)) < 1 := by omega
    have hshort_last : (∏ i : Fin m, gkShortSeq e w (m + 1) (Fin.castSucc i) (Fin.last m)) =
        g 1 / g (-((m : ℤ)) + 1) := by
      have hrew : (∏ i : Fin m, gkShortSeq e w (m + 1) (Fin.castSucc i) (Fin.last m)) =
          ∏ i : Fin m, g (1 - (i.1 : ℤ)) / g (-((i.1 : ℤ))) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [gkShortSeq, g, Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
        rw [show (m : ℤ) + 1 - (i.1 : ℤ) - (m : ℤ) = 1 - (i.1 : ℤ) by ring,
          show (m : ℤ) + 1 - 1 - (i.1 : ℤ) - (m : ℤ) = -((i.1 : ℤ)) by ring]
      rw [hrew]
      refine prod_fin_div_telescope m g (mul_ne_zero (hw 1 h1_gt).1 (hw 1 h1_gt).2) (fun i => ?_)
      have hi_lt : -(((m + 1 : ℕ) : ℤ)) < -((i.1 : ℤ)) := by omega
      exact mul_ne_zero (hw (-((i.1 : ℤ))) hi_lt).1 (hw (-((i.1 : ℤ))) hi_lt).2
    rw [hshort_prev, hshort_last, mul_mul_mul_comm, ih (fun k => w (k + 1)) hw_shift]
    cases m with
    | zero =>
      have hw0 : 1 - w 0 ≠ 0 := (hw 0 (by omega)).1
      have hw1 : 1 - w 1 ≠ 0 := (hw 1 (by omega)).1
      have hew1 : 1 - w 1 * e ≠ 0 := by
        rw [mul_comm]
        exact (hw 1 (by omega)).2
      rw [Fin.prod_univ_zero, Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_one]
      simp only [Fin.val_zero, pow_zero, one_mul, Nat.cast_zero, Nat.cast_one, zero_add,
        neg_zero, sub_zero, div_one, g]
      rw [show -((1 : ℤ)) + 1 + 0 = 0 by ring, mul_comm e (w 1)]
      field_simp [hw0, hw1, hew1]
    | succ r =>
      have hesq : e ^ 2 = 1 := by
        rcases he with rfl | rfl
        · norm_num
        · norm_num
      have hnum_split : (∏ j : Fin (r + 2), (1 - e ^ j.1 * w (((r + 2 : ℕ) : ℤ) - (j.1 : ℤ)))) =
          (∏ j : Fin (r + 1), (1 - e ^ j.1 * w ((((r + 1 : ℕ) : ℤ) - (j.1 : ℤ)) + 1))) *
            (1 - e ^ (r + 1) * w 1) := by
        rw [Fin.prod_univ_castSucc]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj => ?_) ?_
        · simp only [Fin.val_castSucc]
          exact sub_mul_cast_congr _ w (by omega)
        · simp only [Fin.val_last]
          exact sub_mul_cast_congr _ w (by omega)
      have hden_prev_split :
          (∏ j : Fin (r + 1), (1 - e ^ j.1 * w ((-(((r + 1 : ℕ) : ℤ)) + 1 + (j.1 : ℤ)) + 1))) =
            (∏ j : Fin r, (1 - e ^ j.1 * w (-(((r + 1 : ℕ) : ℤ)) + 2 + (j.1 : ℤ)))) *
              (1 - e ^ r * w 1) := by
        rw [Fin.prod_univ_castSucc]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj => ?_) ?_
        · simp only [Fin.val_castSucc]
          exact sub_mul_cast_congr _ w (by omega)
        · simp only [Fin.val_last]
          exact sub_mul_cast_congr _ w (by omega)
      have hden_new_split :
          (∏ j : Fin (r + 2), (1 - e ^ j.1 * w (-(((r + 2 : ℕ) : ℤ)) + 1 + (j.1 : ℤ)))) =
            (1 - w (-(((r + 1 : ℕ) : ℤ)))) * (1 - e * w (-(((r + 1 : ℕ) : ℤ)) + 1)) *
              (∏ j : Fin r, (1 - e ^ j.1 * w (-(((r + 1 : ℕ) : ℤ)) + 2 + (j.1 : ℤ)))) := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one]
        have htail :
            (∏ j : Fin r,
                (1 - e ^ (j.1 + 1 + 1) * w (-(((r + 2 : ℕ) : ℤ)) + 1 + ((j.1 + 1 + 1 : ℕ) : ℤ)))) =
              ∏ j : Fin r, (1 - e ^ j.1 * w (-(((r + 1 : ℕ) : ℤ)) + 2 + (j.1 : ℤ))) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [show j.1 + 1 + 1 = j.1 + 2 by omega, pow_add, hesq, mul_one]
          exact sub_mul_cast_congr _ w (by omega)
        rw [htail, show -(((r + 2 : ℕ) : ℤ)) + 1 + ((0 : ℕ) : ℤ) = -(((r + 1 : ℕ) : ℤ)) by omega,
          show -(((r + 2 : ℕ) : ℤ)) + 1 + ((1 : ℕ) : ℤ) = -(((r + 1 : ℕ) : ℤ)) + 1 by omega,
          mul_assoc]
      rw [hnum_split, hden_prev_split, hden_new_split]
      simp only [g]
      rw [sign_pow_pair_mul he r (w 1)]
      have hne_a : 1 - w (-(((r + 1 : ℕ) : ℤ))) ≠ 0 := (hw _ (by omega)).1
      have hne_b : 1 - w (-(((r + 1 : ℕ) : ℤ)) + 1) ≠ 0 := (hw _ (by omega)).1
      have hne_c : 1 - e * w (-(((r + 1 : ℕ) : ℤ)) + 1) ≠ 0 := (hw _ (by omega)).2
      have hne_d : 1 - e ^ r * w 1 ≠ 0 :=
        one_sub_sign_pow_ne_zero he (hw 1 h1_gt).1 (hw 1 h1_gt).2 r
      have hne_P :
          (∏ j : Fin r, (1 - e ^ j.1 * w (-(((r + 1 : ℕ) : ℤ)) + 2 + (j.1 : ℤ)))) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        exact fun j hj => one_sub_sign_pow_ne_zero he (hw _ (by omega)).1 (hw _ (by omega)).2 j.1
      field_simp [hne_a, hne_b, hne_c, hne_d, hne_P]
private lemma norm_cpow_lt_one_of_pos_re {q : ℝ} (hq : IsLocalPrimeOrder q) {z : ℂ}
    (hz : 0 < z.re) : ‖(q : ℂ) ^ (-z)‖ < 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (localPrimeOrder_pos_and_ne_zero hq).1, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hz)
private lemma norm_localHalfShiftScale_lt_one {q : ℝ} (hq : IsLocalPrimeOrder q) {s : ℂ}
    (hs : -(1 / 2 : ℝ) < s.re) : ‖localHalfShiftScale q s‖ < 1 := by
  unfold localHalfShiftScale
  apply norm_cpow_lt_one_of_pos_re hq
  have hhalf : (s + 1 / 2).re = s.re + 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.add_re, Complex.ofReal_re]
  linarith
private lemma eulerFactor_cpow_ne_zero {χ₀ : ℂ} {ε : ℤ} {q : ℝ} {z : ℂ}
    (hχ₀ : IsUnitaryCharParam χ₀) (hε : IsPlaceSign ε) (hq : IsLocalPrimeOrder q)
    (hz : 0 < z.re) (k : ℕ) : eulerFactor ((ε : ℂ) ^ k * χ₀ * (q : ℂ) ^ (-z)) ≠ 0 := by
  have hχ₀_norm : ‖χ₀‖ = 1 := hχ₀
  have henorm : ‖(ε : ℂ) ^ k‖ = 1 := by
    rw [norm_pow]
    rcases hε with rfl | rfl
    · simp
    · simp
  apply inv_ne_zero
  intro hzero
  have h1 : ‖(ε : ℂ) ^ k * χ₀ * (q : ℂ) ^ (-z)‖ = 1 := by
    rw [(sub_eq_zero.mp hzero).symm, norm_one]
  rw [norm_mul, norm_mul, henorm, hχ₀_norm, one_mul, one_mul] at h1
  exact lt_irrefl 1 (h1 ▸ norm_cpow_lt_one_of_pos_re hq hz)
/-- **Exact Gindikin-Karpelevich Telescoping Theorem on $U(n, n)(F_v)$**:
for $\mathrm{Re}(s) > (n - 1) / 2$, `gkSiegelIntertwiningScalar` telescopes to
`siegelDualProduct n χ₀ ε q s / siegelNormalizingProduct n χ₀ ε q s`. -/
theorem gkSiegelIntertwiningScalar_eq_siegel_ratio {n : ℕ} {χ₀ : ℂ} {ε : ℤ} {q : ℝ} {s : ℂ}
    (hχ₀ : IsUnitaryCharParam χ₀) (hε : IsPlaceSign ε) (hq : IsLocalPrimeOrder q)
    (hs : ((n : ℝ) - 1) / 2 < s.re) :
    gkSiegelIntertwiningScalar n χ₀ ε q s =
      siegelDualProduct n χ₀ ε q s / siegelNormalizingProduct n χ₀ ε q s := by
  have hχ₀_norm : ‖χ₀‖ = 1 := hχ₀
  have he : (ε : ℂ) = 1 ∨ (ε : ℂ) = -1 := by
    rcases hε with rfl | rfl
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)
  let w : ℤ → ℂ := fun m => χ₀ * (q : ℂ) ^ (-(2 * s + (m : ℂ)))
  have hw_ne : ∀ m : ℤ, -((n : ℤ)) < m → 1 - w m ≠ 0 ∧ 1 - (ε : ℂ) * w m ≠ 0 := by
    intro m hm
    have hm_real : -((n : ℝ)) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : -((n : ℤ)) + 1 ≤ m)
    have hre_pos : 0 < (2 * s + (m : ℂ)).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero, Complex.intCast_re]
      linarith
    have hlt : ‖w m‖ < 1 := by
      simp only [w, norm_mul, hχ₀_norm, one_mul]
      exact norm_cpow_lt_one_of_pos_re hq hre_pos
    have h1 : 1 - w m ≠ 0 := fun hzero =>
      lt_irrefl 1 ((by rw [(sub_eq_zero.mp hzero).symm, norm_one] : ‖w m‖ = 1) ▸ hlt)
    refine ⟨h1, ?_⟩
    rcases he with he1 | he2
    · simpa [he1] using h1
    · intro hzero
      rw [he2, neg_one_mul] at hzero
      have hnorm1 : ‖-w m‖ = 1 := by rw [(sub_eq_zero.mp hzero).symm, norm_one]
      rw [norm_neg] at hnorm1
      exact lt_irrefl 1 (hnorm1 ▸ hlt)
  have hgk_eq : gkSiegelIntertwiningScalar n χ₀ ε q s =
      (∏ i : Fin n, gkLongSeq w n i) *
        (∏ i : Fin n, ∏ k ∈ Finset.univ.filter (fun k : Fin n => i < k),
          gkShortSeq (ε : ℂ) w n i k) := by
    unfold gkSiegelIntertwiningScalar gkLongRootFactor gkShortRootFactor gkLongSeq gkShortSeq
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ?_)
      (Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun k hk => ?_)
    · simp only [w]
      push_cast
      simp only [sub_eq_add_neg, add_assoc]
    · simp only [w]
      push_cast
      simp only [sub_eq_add_neg, add_assoc]
      exact congrArg₂ (· / ·) (by ring) (by ring)
  rw [hgk_eq, gkRootProduct_seq_aux n (ε : ℂ) he w hw_ne]
  unfold siegelDualProduct siegelNormalizingProduct eulerFactor siegelModeScale
  rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, inv_div_inv]
  refine congrArg₂ (· / ·) (Finset.prod_congr rfl fun j hj => ?_)
    (Finset.prod_congr rfl fun j hj => ?_)
  · simp only [w]
    push_cast
    simp only [sub_eq_add_neg, add_assoc]
    ring
  · simp only [w]
    push_cast
    simp only [sub_eq_add_neg, add_assoc]
    ring
/-- **Normalized Siegel Intertwining Cancellation** on $\mathrm{Re}(s) > (n - 1) / 2$. -/
theorem gkSiegelIntertwiningScalar_mul_normalizer_eq_one {n : ℕ} (hn : 2 ≤ n) {χ₀ : ℂ} {ε : ℤ}
    {q : ℝ} {s : ℂ} (hχ₀ : IsUnitaryCharParam χ₀) (hε : IsPlaceSign ε)
    (hq : IsLocalPrimeOrder q) (hs : ((n : ℝ) - 1) / 2 < s.re) :
    gkSiegelIntertwiningScalar n χ₀ ε q s *
      (siegelNormalizingProduct n χ₀ ε q s / siegelDualProduct n χ₀ ε q s) = 1 := by
  rw [gkSiegelIntertwiningScalar_eq_siegel_ratio hχ₀ hε hq hs]
  have hnorm_ne : siegelNormalizingProduct n χ₀ ε q s ≠ 0 := by
    unfold siegelNormalizingProduct siegelModeScale
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    apply eulerFactor_cpow_ne_zero hχ₀ hε hq _ j.1
    have hjlt : (j.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.2
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, Complex.natCast_re]
    linarith
  have hdual_ne : siegelDualProduct n χ₀ ε q s ≠ 0 := by
    unfold siegelDualProduct
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    apply eulerFactor_cpow_ne_zero hχ₀ hε hq _ j.1
    have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, Complex.natCast_re, Complex.one_re]
    linarith
  field_simp [hnorm_ne, hdual_ne]
/-- Degree-$k$ complete homogeneous spherical trace $\sum_{r=0}^k u^r v^{k-r}$. -/
def completeSymPair (u v : ℂ) (k : ℕ) : ℂ := ∑ r ∈ Finset.range (k + 1), u ^ r * v ^ (k - r)
/-- At degree $k = 0$, `completeSymPair` evaluates to $1$. -/
@[scoped simp] theorem completeSymPair_zero (u v : ℂ) : completeSymPair u v 0 = 1 := by
  simp [completeSymPair]
/-- Coordinatewise Siegel-difference spherical coweight shell term at degree $k \in \mathbb{N}$. -/
def localCoweightCoordTerm (u v w t : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => completeSymPair u v 1 * t
  | k + 2 => completeSymPair u v (k + 2) * t ^ (k + 2) - w * (completeSymPair u v k * t ^ k)
/-- Multidimensional coweight shell term on `m : Fin n → ℕ` for the doubling integral. -/
def doublingCoweightTerm (n : ℕ) (α : Fin n → ℂ) (χ χ₀ : ℂ) (ε : ℤ) (q : ℝ) (s : ℂ)
    (m : Fin n → ℕ) : ℂ :=
  ∏ i : Fin n, localCoweightCoordTerm (α i * χ) (star (α i * χ))
    ((ε : ℂ) ^ i.1 * χ₀ * siegelModeScale n q s i) (localHalfShiftScale q s) (m i)
/-- Multidimensional coweight shell term on `m : Fin n → ℕ` unifying split and inert places. -/
def quadraticCoweightTerm (n : ℕ) (α : Fin n → ℂ) (χ χ₀ : ℂ) (ε : ℤ) (q : ℝ) (s : ℂ)
    (m : Fin n → ℕ) : ℂ :=
  ∏ i : Fin n, localCoweightCoordTerm (α i * χ) ((ε : ℂ) * star (α i * χ))
    ((ε : ℂ) ^ i.1 * χ₀ * siegelModeScale n q s i) (localHalfShiftScale q s) (m i)
/-- **Unramified spherical doubling zeta integral** defined as the `tsum` over `Fin n → ℕ`. -/
def unramifiedDoublingZeta (n : ℕ) (α : Fin n → ℂ) (χ χ₀ : ℂ) (ε : ℤ) (q : ℝ) (s : ℂ) : ℂ :=
  ∑' m : Fin n → ℕ, doublingCoweightTerm n α χ χ₀ ε q s m
/-- **Quadratic-place unramified spherical doubling zeta integral** over `Fin n → ℕ`. -/
def quadraticDoublingZeta (n : ℕ) (α : Fin n → ℂ) (χ χ₀ : ℂ) (ε : ℤ) (q : ℝ) (s : ℂ) : ℂ :=
  ∑' m : Fin n → ℕ, quadraticCoweightTerm n α χ χ₀ ε q s m
/-- At a split place $\varepsilon = 1$, `quadraticDoublingZeta` equals `unramifiedDoublingZeta`. -/
@[scoped simp] theorem quadraticDoublingZeta_split (n : ℕ) (α : Fin n → ℂ) (χ χ₀ : ℂ) (q : ℝ)
    (s : ℂ) : quadraticDoublingZeta n α χ χ₀ 1 q s = unramifiedDoublingZeta n α χ χ₀ 1 q s := by
  unfold quadraticDoublingZeta unramifiedDoublingZeta quadraticCoweightTerm doublingCoweightTerm
  simp only [Int.cast_one, one_mul]
/-- Exact Cauchy geometric series evaluation for `completeSymPair` when $\|u t\|, \|v t\| < 1$. -/
theorem hasSum_completeSymPair {u v t : ℂ} (hu : ‖u * t‖ < 1) (hv : ‖v * t‖ < 1) :
    Summable (fun k : ℕ => ‖completeSymPair u v k * t ^ k‖) ∧
      HasSum (fun k : ℕ => completeSymPair u v k * t ^ k) (((1 - u * t) * (1 - v * t))⁻¹) := by
  let f : ℕ → ℂ := fun r => (u * t) ^ r
  let g : ℕ → ℂ := fun l => (v * t) ^ l
  have hf_norm : Summable (fun r : ℕ => ‖f r‖) := by
    simp only [f, norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg (u * t)) hu
  have hg_norm : Summable (fun l : ℕ => ‖g l‖) := by
    simp only [g, norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg (v * t)) hv
  have hconv_eq : ∀ k : ℕ,
      (∑ r ∈ Finset.range (k + 1), f r * g (k - r)) = completeSymPair u v k * t ^ k := by
    intro k
    unfold completeSymPair
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [f, g, mul_pow]
    have htpow : t ^ r * t ^ (k - r) = t ^ k := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    calc
      u ^ r * t ^ r * (v ^ (k - r) * t ^ (k - r)) =
          (u ^ r * v ^ (k - r)) * (t ^ r * t ^ (k - r)) := by ring
      _ = u ^ r * v ^ (k - r) * t ^ k := by rw [htpow]
  have hsum_norm : Summable (fun k : ℕ => ‖completeSymPair u v k * t ^ k‖) := by
    simpa only [hconv_eq] using summable_norm_sum_mul_range_of_summable_norm hf_norm hg_norm
  refine ⟨hsum_norm, ?_⟩
  have hhas := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  simp only [hconv_eq] at hhas
  rw [(hasSum_geometric_of_norm_lt_one hu).tsum_eq, (hasSum_geometric_of_norm_lt_one hv).tsum_eq,
    ← mul_inv] at hhas
  exact hhas
private lemma hasSum_localCoweightCoordTerm {u v w t : ℂ} (hu : ‖u * t‖ < 1) (hv : ‖v * t‖ < 1) :
    Summable (fun k : ℕ => ‖localCoweightCoordTerm u v w t k‖) ∧
      HasSum (localCoweightCoordTerm u v w t) ((1 - w) * ((1 - u * t) * (1 - v * t))⁻¹) := by
  rcases hasSum_completeSymPair hu hv with ⟨hAnorm, hA⟩
  let A : ℕ → ℂ := fun k => completeSymPair u v k * t ^ k
  let S : ℂ := ((1 - u * t) * (1 - v * t))⁻¹
  have hDshift_norm : Summable (fun k : ℕ => ‖localCoweightCoordTerm u v w t (k + 2)‖) := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
      (((summable_nat_add_iff 2).mpr hAnorm).add (hAnorm.mul_left ‖w‖))
    simp only [localCoweightCoordTerm]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_mul w])
  refine ⟨(summable_nat_add_iff 2).mp hDshift_norm, ?_⟩
  have hsub : HasSum (fun k : ℕ => localCoweightCoordTerm u v w t (k + 2))
      ((S - ∑ i ∈ Finset.range 2, A i) - w * S) := by
    simpa only [localCoweightCoordTerm, A] using
      ((hasSum_nat_add_iff' 2).mpr hA).sub (hA.mul_left w)
  have hinit : (∑ i ∈ Finset.range 2, localCoweightCoordTerm u v w t i) =
      ∑ i ∈ Finset.range 2, A i := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [localCoweightCoordTerm, A]
  rw [show (S - ∑ i ∈ Finset.range 2, A i) - w * S =
      (1 - w) * S - ∑ i ∈ Finset.range 2, localCoweightCoordTerm u v w t i by
    rw [hinit]
    ring] at hsub
  exact (hasSum_nat_add_iff' 2).mp hsub
private lemma hasSum_pi_fin_prod (n : ℕ) (f : Fin n → ℕ → ℂ) (S : Fin n → ℂ)
    (hnorm : ∀ i : Fin n, Summable (fun k : ℕ => ‖f i k‖))
    (hsum : ∀ i : Fin n, HasSum (f i) (S i)) :
    Summable (fun m : Fin n → ℕ => ‖∏ i : Fin n, f i (m i)‖) ∧
      HasSum (fun m : Fin n → ℕ => ∏ i : Fin n, f i (m i)) (∏ i : Fin n, S i) := by
  induction n with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    simp only [Fin.prod_univ_zero]
    exact hasSum_unique 1
  | succ r ih =>
    rcases ih (fun i => f i.succ) (fun i => S i.succ) (fun i => hnorm i.succ)
      (fun i => hsum i.succ) with ⟨htail_norm, htail_sum⟩
    let e : (ℕ × (Fin r → ℕ)) ≃ (Fin (r + 1) → ℕ) := Fin.consEquiv (fun idx => ℕ)
    have hprod_eq : ∀ p : ℕ × (Fin r → ℕ),
        (∏ i : Fin (r + 1), f i (e p i)) = f 0 p.1 * (∏ i : Fin r, f i.succ (p.2 i)) := by
      intro p
      rw [Fin.prod_univ_succ]
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    have hm_norm : Summable (fun m : Fin (r + 1) → ℕ => ‖∏ i : Fin (r + 1), f i (m i)‖) := by
      rw [← Equiv.summable_iff e]
      change Summable (fun p : ℕ × (Fin r → ℕ) => ‖∏ i : Fin (r + 1), f i (e p i)‖)
      simpa only [hprod_eq] using (hnorm 0).mul_norm htail_norm
    refine ⟨hm_norm, ?_⟩
    have htsum_fin :
        (∑' m : Fin (r + 1) → ℕ, ∏ i : Fin (r + 1), f i (m i)) = ∏ i : Fin (r + 1), S i := by
      rw [← Equiv.tsum_eq e]
      simp only [hprod_eq]
      rw [← tsum_mul_tsum_of_summable_norm (hnorm 0) htail_norm, (hsum 0).tsum_eq,
        htail_sum.tsum_eq, Fin.prod_univ_succ]
    rw [← htsum_fin]
    exact hm_norm.of_norm.hasSum
private lemma hasSum_coweight_gen {n : ℕ} {α : Fin n → ℂ} {χ χ₀ c : ℂ} {ε : ℤ} {q : ℝ} {s : ℂ}
    (hα : IsTemperedUnitarySatake n α) (hχ : IsUnitaryCharParam χ) (hc : ‖c‖ = 1)
    (hq : IsLocalPrimeOrder q) (hs : -(1 / 2 : ℝ) < s.re) :
    Summable (fun m : Fin n → ℕ =>
      ‖∏ i : Fin n, localCoweightCoordTerm (α i * χ) (c * star (α i * χ))
        ((ε : ℂ) ^ i.1 * χ₀ * siegelModeScale n q s i) (localHalfShiftScale q s) (m i)‖) ∧
      HasSum (fun m : Fin n → ℕ =>
        ∏ i : Fin n, localCoweightCoordTerm (α i * χ) (c * star (α i * χ))
          ((ε : ℂ) ^ i.1 * χ₀ * siegelModeScale n q s i) (localHalfShiftScale q s) (m i))
        ((∏ i : Fin n, ((1 - α i * χ * localHalfShiftScale q s) *
            (1 - c * star (α i * χ) * localHalfShiftScale q s))⁻¹) /
          siegelNormalizingProduct n χ₀ ε q s) := by
  rcases hα with ⟨hn, hnorm_α⟩
  have hχ_norm : ‖χ‖ = 1 := hχ
  have ht_lt : ‖localHalfShiftScale q s‖ < 1 := norm_localHalfShiftScale_lt_one hq hs
  let f : Fin n → ℕ → ℂ := fun i k =>
    localCoweightCoordTerm (α i * χ) (c * star (α i * χ))
      ((ε : ℂ) ^ i.1 * χ₀ * siegelModeScale n q s i) (localHalfShiftScale q s) k
  let S : Fin n → ℂ := fun i =>
    (1 - (ε : ℂ) ^ i.1 * χ₀ * siegelModeScale n q s i) *
      ((1 - α i * χ * localHalfShiftScale q s) *
        (1 - c * star (α i * χ) * localHalfShiftScale q s))⁻¹
  have hcoord : ∀ i : Fin n, Summable (fun k : ℕ => ‖f i k‖) ∧ HasSum (f i) (S i) := by
    intro i
    have hu : ‖(α i * χ) * localHalfShiftScale q s‖ < 1 := by
      rw [norm_mul, norm_mul, hnorm_α i, hχ_norm, one_mul, one_mul]
      exact ht_lt
    have hv : ‖(c * star (α i * χ)) * localHalfShiftScale q s‖ < 1 := by
      rw [norm_mul, norm_mul, hc, norm_star, norm_mul, hnorm_α i, hχ_norm, one_mul, one_mul,
        one_mul]
      exact ht_lt
    exact hasSum_localCoweightCoordTerm hu hv
  rcases hasSum_pi_fin_prod n f S (fun i => (hcoord i).1) (fun i => (hcoord i).2) with
    ⟨hprod_norm, hprod_sum⟩
  have htarget : (∏ i : Fin n, S i) =
      (∏ i : Fin n, ((1 - α i * χ * localHalfShiftScale q s) *
          (1 - c * star (α i * χ) * localHalfShiftScale q s))⁻¹) /
        siegelNormalizingProduct n χ₀ ε q s := by
    simp only [S]
    rw [Finset.prod_mul_distrib, mul_comm]
    unfold siegelNormalizingProduct eulerFactor
    rw [div_eq_mul_inv]
    congr 1
    rw [Finset.prod_inv_distrib, inv_inv]
  rw [htarget] at hprod_sum
  exact ⟨hprod_norm, hprod_sum⟩
/-- **J.-S. Li's Unramified Doubling Coweight Series Theorem (`HasSum`)**. -/
theorem hasSum_doublingCoweightTerm {n : ℕ} {α : Fin n → ℂ} {χ χ₀ : ℂ} {ε : ℤ} {q : ℝ} {s : ℂ}
    (hα : IsTemperedUnitarySatake n α) (hχ : IsUnitaryCharParam χ) (hq : IsLocalPrimeOrder q)
    (hs : -(1 / 2 : ℝ) < s.re) :
    Summable (fun m : Fin n → ℕ => ‖doublingCoweightTerm n α χ χ₀ ε q s m‖) ∧
      HasSum (doublingCoweightTerm n α χ χ₀ ε q s)
        (baseChangeLFactor n α χ q s / siegelNormalizingProduct n χ₀ ε q s) := by
  have hgen := hasSum_coweight_gen (χ₀ := χ₀) (ε := ε) hα hχ norm_one hq hs
  simp only [one_mul] at hgen
  exact hgen
/-- **J.-S. Li's Unramified Spherical Doubling Evaluation**. -/
theorem unramifiedDoublingZeta_eq_ratio {n : ℕ} {α : Fin n → ℂ} {χ χ₀ : ℂ} {ε : ℤ} {q : ℝ}
    {s : ℂ} (hα : IsTemperedUnitarySatake n α) (hχ : IsUnitaryCharParam χ)
    (hq : IsLocalPrimeOrder q) (hs : -(1 / 2 : ℝ) < s.re) :
    unramifiedDoublingZeta n α χ χ₀ ε q s =
      baseChangeLFactor n α χ q s / siegelNormalizingProduct n χ₀ ε q s :=
  (hasSum_doublingCoweightTerm hα hχ hq hs).2.tsum_eq
/-- **Quadratic-Place Unramified Doubling Evaluation** for both $\varepsilon \in \{1, -1\}$. -/
theorem quadraticDoublingZeta_eq_ratio {n : ℕ} {α : Fin n → ℂ} {χ χ₀ : ℂ} {ε : ℤ} {q : ℝ}
    {s : ℂ} (hα : IsTemperedUnitarySatake n α) (hχ : IsUnitaryCharParam χ) (hε : IsPlaceSign ε)
    (hq : IsLocalPrimeOrder q) (hs : -(1 / 2 : ℝ) < s.re) :
    Summable (fun m : Fin n → ℕ => ‖quadraticCoweightTerm n α χ χ₀ ε q s m‖) ∧
      quadraticDoublingZeta n α χ χ₀ ε q s =
        quadraticBaseChangeLFactor n α χ ε q s / siegelNormalizingProduct n χ₀ ε q s := by
  have henorm : ‖(ε : ℂ)‖ = 1 := by
    rcases hε with rfl | rfl
    · simp
    · simp
  rcases hasSum_coweight_gen (χ₀ := χ₀) (ε := ε) hα hχ henorm hq hs with ⟨hnorm, hsum⟩
  exact ⟨hnorm, hsum.tsum_eq⟩
/-- **Exact Doubling-Intertwining Cancellation** on $\mathrm{Re}(s) > (n - 1) / 2$. -/
theorem unramifiedDoublingZeta_div_gk_eq_baseChange {n : ℕ} {α : Fin n → ℂ}
    {χ χ₀ : ℂ} {ε : ℤ} {q : ℝ} {s : ℂ} (hα : IsTemperedUnitarySatake n α)
    (hχ : IsUnitaryCharParam χ) (hχ₀ : IsUnitaryCharParam χ₀) (hε : IsPlaceSign ε)
    (hq : IsLocalPrimeOrder q) (hs : ((n : ℝ) - 1) / 2 < s.re) :
    unramifiedDoublingZeta n α χ χ₀ ε q s *
      (siegelDualProduct n χ₀ ε q s / gkSiegelIntertwiningScalar n χ₀ ε q s) =
        baseChangeLFactor n α χ q s := by
  have hn : 2 ≤ n := hα.1
  have hs_half : -(1 / 2 : ℝ) < s.re := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [unramifiedDoublingZeta_eq_ratio hα hχ hq hs_half,
    gkSiegelIntertwiningScalar_eq_siegel_ratio hχ₀ hε hq hs]
  have hcancel := gkSiegelIntertwiningScalar_mul_normalizer_eq_one hn hχ₀ hε hq hs
  rw [gkSiegelIntertwiningScalar_eq_siegel_ratio hχ₀ hε hq hs] at hcancel
  have hnorm_ne : siegelNormalizingProduct n χ₀ ε q s ≠ 0 := fun hzero => by
    rw [hzero, zero_div, mul_zero] at hcancel
    exact zero_ne_one hcancel
  have hdual_ne : siegelDualProduct n χ₀ ε q s ≠ 0 := fun hzero => by
    rw [hzero, div_zero, mul_zero] at hcancel
    exact zero_ne_one hcancel
  field_simp [hnorm_ne, hdual_ne]

/-! ### 4. Strict Positivity for $s_0 \ge 0$ and Quantitative Ramanujan-Li Bounds -/
/-- Real-valued inverse Siegel Euler factor $1 - \varepsilon^j q^{-(2 s_0 + n - j)}$. -/
def siegelInverseRealFactor (n : ℕ) (ε : ℤ) (q s₀ : ℝ) (j : Fin n) : ℝ :=
  1 - (ε : ℝ) ^ j.1 * q ^ (-(2 * s₀ + (n : ℝ) - (j.1 : ℝ)))
private lemma prod_fin_le_prod_of_nonneg (n : ℕ) (f g : Fin n → ℝ)
    (hf : ∀ i : Fin n, 0 ≤ f i) (hfg : ∀ i : Fin n, f i ≤ g i) :
    (∏ i : Fin n, f i) ≤ ∏ i : Fin n, g i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact mul_le_mul (hfg 0)
      (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hf i.succ) (fun i => hfg i.succ))
      (Finset.prod_nonneg (fun i hi => hf i.succ)) (le_trans (hf 0) (hfg 0))
private lemma conj_quad_real {z : ℂ} (hz : ‖z‖ = 1) (u : ℝ) :
    (1 - z * (u : ℂ)) * (1 - star z * (u : ℂ)) = ((1 - 2 * z.re * u + u ^ 2 : ℝ) : ℂ) := by
  have hnormSq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hnormSq, Complex.ofReal_one]
  have hzadd : z + star z = 2 * (z.re : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]
    push_cast
    ring
  push_cast
  calc
    (1 - z * (u : ℂ)) * (1 - star z * (u : ℂ)) =
        1 - (z + star z) * (u : ℂ) + (z * star z) * (u : ℂ) ^ 2 := by ring
    _ = 1 - 2 * (z.re : ℂ) * (u : ℂ) + (u : ℂ) ^ 2 := by rw [hzadd, hzz, one_mul]
/-- Reality and Ramanujan-Li two-sided bounds for `baseChangeLFactor` when $s_0 \ge 0$. -/
theorem baseChangeLFactor_real_pos_and_bounds {n : ℕ} {α : Fin n → ℂ} {χ : ℂ} {q s₀ : ℝ}
    (hα : IsTemperedUnitarySatake n α) (hχ : IsUnitaryCharParam χ) (hq : IsLocalPrimeOrder q)
    (hs₀ : 0 ≤ s₀) :
    (baseChangeLFactor n α χ q (s₀ : ℂ)).im = 0 ∧
      ((1 + q ^ (-(s₀ + 1 / 2))) ^ (2 * n))⁻¹ ≤ (baseChangeLFactor n α χ q (s₀ : ℂ)).re ∧
        (baseChangeLFactor n α χ q (s₀ : ℂ)).re ≤ ((1 - q ^ (-(s₀ + 1 / 2))) ^ (2 * n))⁻¹ := by
  rcases hα with ⟨hn, hnorm_α⟩
  have hχ_norm : ‖χ‖ = 1 := hχ
  have hqpos : 0 < q := (localPrimeOrder_pos_and_ne_zero hq).1
  set t₀ : ℝ := q ^ (-(s₀ + 1 / 2)) with ht₀def
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hqpos _
  have ht₀_lt : t₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  let Q : Fin n → ℝ := fun i => (1 - 2 * (α i * χ).re * t₀ + t₀ ^ 2)⁻¹
  have hcast : baseChangeLFactor n α χ q (s₀ : ℂ) = ((∏ i : Fin n, Q i : ℝ) : ℂ) := by
    unfold baseChangeLFactor pairedEulerFactor
    rw [localHalfShiftScale_real hqpos s₀, ← ht₀def, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i hi
    have hznorm : ‖α i * χ‖ = 1 := by rw [norm_mul, hnorm_α i, hχ_norm, one_mul]
    rw [conj_quad_real hznorm t₀, ← Complex.ofReal_inv]
  have hQ_bounds : ∀ i : Fin n,
      0 ≤ ((1 + t₀) ^ 2)⁻¹ ∧ ((1 + t₀) ^ 2)⁻¹ ≤ Q i ∧ Q i ≤ ((1 - t₀) ^ 2)⁻¹ := by
    intro i
    have hznorm : ‖α i * χ‖ = 1 := by rw [norm_mul, hnorm_α i, hχ_norm, one_mul]
    rcases abs_le.mp ((Complex.abs_re_le_norm (α i * χ)).trans_eq hznorm) with ⟨hre_ge, hre_le⟩
    have hsub_pos : 0 < (1 - t₀) ^ 2 := sq_pos_of_pos (by linarith)
    have hlow : (1 - t₀) ^ 2 ≤ 1 - 2 * (α i * χ).re * t₀ + t₀ ^ 2 := by nlinarith
    have hhigh : 1 - 2 * (α i * χ).re * t₀ + t₀ ^ 2 ≤ (1 + t₀) ^ 2 := by nlinarith
    exact ⟨inv_nonneg.mpr (sq_nonneg (1 + t₀)), inv_anti₀ (lt_of_lt_of_le hsub_pos hlow) hhigh,
      inv_anti₀ hsub_pos hlow⟩
  rw [hcast, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_, ?_⟩
  · simpa only [Finset.prod_const, Finset.card_fin, inv_pow, ← pow_mul] using
      prod_fin_le_prod_of_nonneg n (fun idx => ((1 + t₀) ^ 2)⁻¹) Q
        (fun i => (hQ_bounds i).1) (fun i => (hQ_bounds i).2.1)
  · simpa only [Finset.prod_const, Finset.card_fin, inv_pow, ← pow_mul] using
      prod_fin_le_prod_of_nonneg n Q (fun idx => ((1 - t₀) ^ 2)⁻¹)
        (fun i => le_trans (hQ_bounds i).1 (hQ_bounds i).2.1) (fun i => (hQ_bounds i).2.2)
/-- Two-sided positivity bounds $0 < 1 - q^{-1} \le 1 - \varepsilon^j q^{-(2 s_0 + n - j)} \le
1 + q^{-1}$ for every Siegel inverse factor when $s_0 \ge 0$. -/
theorem siegelInverseRealFactor_bounds {n : ℕ} {ε : ℤ} {q s₀ : ℝ} (hq : IsLocalPrimeOrder q)
    (hε : IsPlaceSign ε) (hs₀ : 0 ≤ s₀) (j : Fin n) :
    0 < 1 - q⁻¹ ∧
      1 - q⁻¹ ≤ siegelInverseRealFactor n ε q s₀ j ∧
        siegelInverseRealFactor n ε q s₀ j ≤ 1 + q⁻¹ := by
  have hqinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hqpos : 0 < q := (localPrimeOrder_pos_and_ne_zero hq).1
  have hj_le : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
  have hrpow_le : q ^ (-(2 * s₀ + (n : ℝ) - (j.1 : ℝ))) ≤ q⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) (by linarith)).trans_eq (Real.rpow_neg_one q)
  have hrpow_pos : 0 < q ^ (-(2 * s₀ + (n : ℝ) - (j.1 : ℝ))) := Real.rpow_pos_of_pos hqpos _
  have hsign_abs : |(ε : ℝ) ^ j.1| = 1 := by
    rw [abs_pow]
    rcases hε with rfl | rfl
    · simp
    · simp
  have hterm_abs : |(ε : ℝ) ^ j.1 * q ^ (-(2 * s₀ + (n : ℝ) - (j.1 : ℝ)))| ≤ q⁻¹ := by
    rw [abs_mul, hsign_abs, one_mul, abs_of_pos hrpow_pos]
    exact hrpow_le
  rcases abs_le.mp hterm_abs with ⟨hterm_ge, hterm_le⟩
  unfold siegelInverseRealFactor
  exact ⟨by linarith, by linarith, by linarith⟩
private lemma siegelNormalizingProduct_inv_real_bounds {n : ℕ} (hn : 2 ≤ n) {ε : ℤ} {q s₀ : ℝ}
    (hq : IsLocalPrimeOrder q) (hε : IsPlaceSign ε) (hs₀ : 0 ≤ s₀) :
    (siegelNormalizingProduct n 1 ε q (s₀ : ℂ))⁻¹ =
        ((∏ j : Fin n, siegelInverseRealFactor n ε q s₀ j : ℝ) : ℂ) ∧
      0 < (1 - q⁻¹) ^ n ∧
      (1 - q⁻¹) ^ n ≤ ∏ j : Fin n, siegelInverseRealFactor n ε q s₀ j ∧
      (∏ j : Fin n, siegelInverseRealFactor n ε q s₀ j) ≤ (1 + q⁻¹) ^ n := by
  have hqpos : 0 < q := (localPrimeOrder_pos_and_ne_zero hq).1
  have hsiegel_inv : (siegelNormalizingProduct n 1 ε q (s₀ : ℂ))⁻¹ =
      ((∏ j : Fin n, siegelInverseRealFactor n ε q s₀ j : ℝ) : ℂ) := by
    unfold siegelNormalizingProduct eulerFactor siegelInverseRealFactor
    rw [Finset.prod_inv_distrib, inv_inv, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro j hj
    rw [siegelModeScale_real hqpos s₀ j]
    push_cast
    ring
  have hs_low : (1 - q⁻¹) ^ n ≤ ∏ j : Fin n, siegelInverseRealFactor n ε q s₀ j := by
    simpa only [Finset.prod_const, Finset.card_fin] using
      prod_fin_le_prod_of_nonneg n (fun j => 1 - q⁻¹) (siegelInverseRealFactor n ε q s₀)
        (fun j => le_of_lt (siegelInverseRealFactor_bounds hq hε hs₀ j).1)
        (fun j => (siegelInverseRealFactor_bounds hq hε hs₀ j).2.1)
  have hs_high : (∏ j : Fin n, siegelInverseRealFactor n ε q s₀ j) ≤ (1 + q⁻¹) ^ n := by
    simpa only [Finset.prod_const, Finset.card_fin] using
      prod_fin_le_prod_of_nonneg n (siegelInverseRealFactor n ε q s₀) (fun j => 1 + q⁻¹)
        (fun j => le_trans (le_of_lt (siegelInverseRealFactor_bounds hq hε hs₀ j).1)
          (siegelInverseRealFactor_bounds hq hε hs₀ j).2.1)
        (fun j => (siegelInverseRealFactor_bounds hq hε hs₀ j).2.2)
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  exact ⟨hsiegel_inv, pow_pos (siegelInverseRealFactor_bounds hq hε hs₀ ⟨0, hn_pos⟩).1 n,
    hs_low, hs_high⟩
private lemma unramifiedDoublingZeta_eq_ofReal_mul {n : ℕ} {α : Fin n → ℂ} {χ : ℂ} {ε : ℤ}
    {q s₀ : ℝ} (hα : IsTemperedUnitarySatake n α) (hχ : IsUnitaryCharParam χ)
    (hε : IsPlaceSign ε) (hq : IsLocalPrimeOrder q) (hs₀ : 0 ≤ s₀) :
    unramifiedDoublingZeta n α χ 1 ε q (s₀ : ℂ) =
      (((baseChangeLFactor n α χ q (s₀ : ℂ)).re *
        ∏ j : Fin n, siegelInverseRealFactor n ε q s₀ j : ℝ) : ℂ) := by
  have hs_half : -(1 / 2 : ℝ) < (s₀ : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith
  have him := (baseChangeLFactor_real_pos_and_bounds hα hχ hq hs₀).1
  rw [unramifiedDoublingZeta_eq_ratio hα hχ hq hs_half, div_eq_mul_inv,
    (siegelNormalizingProduct_inv_real_bounds hα.1 hq hε hs₀).1]
  conv_lhs =>
    rw [show baseChangeLFactor n α χ q (s₀ : ℂ) =
        (((baseChangeLFactor n α χ q (s₀ : ℂ)).re : ℝ) : ℂ) from
      Complex.ext rfl (by simpa using him)]
  rw [← Complex.ofReal_mul]
/-- **Quantitative Ramanujan-Li Two-Sided Bounds for $s_0 \ge 0$**. -/
theorem unramifiedDoublingZeta_bounds_of_nonneg {n : ℕ} {α : Fin n → ℂ} {χ : ℂ} {ε : ℤ}
    {q s₀ : ℝ} (hα : IsTemperedUnitarySatake n α) (hχ : IsUnitaryCharParam χ)
    (hε : IsPlaceSign ε) (hq : IsLocalPrimeOrder q) (hs₀ : 0 ≤ s₀) :
    (1 - q⁻¹) ^ n / (1 + q ^ (-(s₀ + 1 / 2))) ^ (2 * n) ≤
        (unramifiedDoublingZeta n α χ 1 ε q (s₀ : ℂ)).re ∧
      (unramifiedDoublingZeta n α χ 1 ε q (s₀ : ℂ)).re ≤
        (1 + q⁻¹) ^ n / (1 - q ^ (-(s₀ + 1 / 2))) ^ (2 * n) := by
  rcases baseChangeLFactor_real_pos_and_bounds hα hχ hq hs₀ with ⟨him_num, hlow_num, hhigh_num⟩
  rcases siegelNormalizingProduct_inv_real_bounds hα.1 hq hε hs₀ with
    ⟨hsiegel_inv, hpow_pos, hs_low, hs_high⟩
  rw [unramifiedDoublingZeta_eq_ofReal_mul hα hχ hε hq hs₀, Complex.ofReal_re]
  have h1pos : 0 < 1 + q ^ (-(s₀ + 1 / 2)) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (Real.rpow_nonneg (le_of_lt (localPrimeOrder_pos_and_ne_zero hq).1) _)
  have hr_nonneg : 0 ≤ (baseChangeLFactor n α χ q (s₀ : ℂ)).re :=
    le_trans (inv_nonneg.mpr (le_of_lt (pow_pos h1pos (2 * n)))) hlow_num
  refine ⟨?_, ?_⟩
  · rw [div_eq_inv_mul]
    exact mul_le_mul hlow_num hs_low (le_of_lt hpow_pos) hr_nonneg
  · rw [div_eq_inv_mul]
    exact mul_le_mul hhigh_num hs_high (le_trans (le_of_lt hpow_pos) hs_low)
      (inv_nonneg.mpr (pow_nonneg
        (sub_nonneg.mpr (le_of_lt (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)))) (2 * n)))
/-- **Strict Positivity of the Unramified Doubling Zeta Integral for $s_0 \ge 0$**. -/
theorem unramifiedDoublingZeta_real_pos_of_nonneg {n : ℕ} {α : Fin n → ℂ} {χ : ℂ} {ε : ℤ}
    {q s₀ : ℝ} (hα : IsTemperedUnitarySatake n α) (hχ : IsUnitaryCharParam χ)
    (hε : IsPlaceSign ε) (hq : IsLocalPrimeOrder q) (hs₀ : 0 ≤ s₀) :
    (unramifiedDoublingZeta n α χ 1 ε q (s₀ : ℂ)).im = 0 ∧
      0 < (unramifiedDoublingZeta n α χ 1 ε q (s₀ : ℂ)).re := by
  have him : (unramifiedDoublingZeta n α χ 1 ε q (s₀ : ℂ)).im = 0 := by
    rw [unramifiedDoublingZeta_eq_ofReal_mul hα hχ hε hq hs₀, Complex.ofReal_im]
  have hpow_pos := (siegelNormalizingProduct_inv_real_bounds hα.1 hq hε hs₀).2.1
  have h1pos : 0 < 1 + q ^ (-(s₀ + 1 / 2)) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (Real.rpow_nonneg (le_of_lt (localPrimeOrder_pos_and_ne_zero hq).1) _)
  exact ⟨him, lt_of_lt_of_le (div_pos hpow_pos (pow_pos h1pos (2 * n)))
    (unramifiedDoublingZeta_bounds_of_nonneg hα hχ hε hq hs₀).1⟩
/-- **Critical-Point Positivity at $s_0 = 0$**. -/
theorem unramifiedDoublingZeta_pos_at_zero {n : ℕ} {α : Fin n → ℂ} {χ : ℂ} {ε : ℤ} {q : ℝ}
    (hα : IsTemperedUnitarySatake n α) (hχ : IsUnitaryCharParam χ) (hε : IsPlaceSign ε)
    (hq : IsLocalPrimeOrder q) :
    (unramifiedDoublingZeta n α χ 1 ε q 0).im = 0 ∧
      0 < (unramifiedDoublingZeta n α χ 1 ε q 0).re := by
  simpa using unramifiedDoublingZeta_real_pos_of_nonneg hα hχ hε hq (le_refl (0 : ℝ))
private lemma rev_self_dual_prod_real_bounds :
    ∀ (n : ℕ) (β : Fin n → ℂ) (t₀ : ℝ), 0 < t₀ → t₀ < 1 → (∀ i : Fin n, ‖β i‖ = 1) →
      (∀ i : Fin n, β (Fin.rev i) = star (β i)) →
      ∃ R : ℝ, (∏ i : Fin n, (1 - β i * ((t₀ ^ 2 : ℝ) : ℂ))) = (R : ℂ) ∧
        (1 - t₀) ^ (2 * n) ≤ R ∧ R ≤ (1 + t₀) ^ (2 * n)
  | 0, β, t₀, ht₀_pos, ht₀_lt, hnorm, hrev => ⟨1, by simp, by simp, by simp⟩
  | 1, β, t₀, ht₀_pos, ht₀_lt, hnorm, hrev => by
    let r₀ : ℝ := (β 0).re
    have him : (β 0).im = 0 := by
      have heq := congr_arg Complex.im (show β 0 = star (β 0) by simpa using hrev 0)
      simp only [Complex.star_def, Complex.conj_im] at heq
      linarith
    have hβ_real : β 0 = (r₀ : ℂ) := Complex.ext rfl (by simpa using him)
    rcases abs_le.mp ((Complex.abs_re_le_norm (β 0)).trans_eq (hnorm 0)) with ⟨hre_ge, hre_le⟩
    refine ⟨1 - r₀ * t₀ ^ 2, ?_, ?_, ?_⟩
    · rw [Fin.prod_univ_one, hβ_real]
      push_cast
      ring
    · simp only [mul_one]
      nlinarith
    · simp only [mul_one]
      nlinarith
  | m + 2, β, t₀, ht₀_pos, ht₀_lt, hnorm, hrev => by
    let β_mid : Fin m → ℂ := fun j => β j.succ.castSucc
    have hrev_mid : ∀ j : Fin m, β_mid (Fin.rev j) = star (β_mid j) := by
      intro j
      simp only [β_mid]
      have hidx : (Fin.rev j).succ.castSucc = Fin.rev j.succ.castSucc := by
        ext
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_rev]
        omega
      rw [hidx]
      exact hrev j.succ.castSucc
    rcases rev_self_dual_prod_real_bounds m β_mid t₀ ht₀_pos ht₀_lt
      (fun j => hnorm j.succ.castSucc) hrev_mid with ⟨R_mid, hR_eq, hR_low, hR_high⟩
    have hsplit : (∏ i : Fin (m + 2), (1 - β i * ((t₀ ^ 2 : ℝ) : ℂ))) =
        ((1 - β 0 * ((t₀ ^ 2 : ℝ) : ℂ)) * (1 - β (Fin.last (m + 1)) * ((t₀ ^ 2 : ℝ) : ℂ))) *
          (∏ j : Fin m, (1 - β_mid j * ((t₀ ^ 2 : ℝ) : ℂ))) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
      simp only [β_mid, Fin.succ_last, Fin.succ_castSucc]
      ring
    have hlast : β (Fin.last (m + 1)) = star (β 0) := by simpa only [Fin.rev_zero] using hrev 0
    let P₀ : ℝ := 1 - 2 * (β 0).re * t₀ ^ 2 + (t₀ ^ 2) ^ 2
    have houter :
        (1 - β 0 * ((t₀ ^ 2 : ℝ) : ℂ)) * (1 - β (Fin.last (m + 1)) * ((t₀ ^ 2 : ℝ) : ℂ)) =
          (P₀ : ℂ) := by
      rw [hlast]
      exact conj_quad_real (hnorm 0) (t₀ ^ 2)
    rcases abs_le.mp ((Complex.abs_re_le_norm (β 0)).trans_eq (hnorm 0)) with ⟨hre0_ge, hre0_le⟩
    have hP₀_low : (1 - t₀) ^ 4 ≤ P₀ := by
      have h1 : (1 - t₀ ^ 2) ^ 2 ≤ P₀ := by nlinarith [sq_nonneg t₀]
      have h3 : ((1 - t₀) ^ 2) ^ 2 ≤ (1 - t₀ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg (1 - t₀)) (by nlinarith) 2
      linarith [show ((1 - t₀) ^ 2) ^ 2 = (1 - t₀) ^ 4 by ring]
    have hP₀_high : P₀ ≤ (1 + t₀) ^ 4 := by
      have h1 : P₀ ≤ (1 + t₀ ^ 2) ^ 2 := by nlinarith [sq_nonneg t₀]
      have h3 : (1 + t₀ ^ 2) ^ 2 ≤ ((1 + t₀) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      linarith [show ((1 + t₀) ^ 2) ^ 2 = (1 + t₀) ^ 4 by ring]
    refine ⟨P₀ * R_mid, by rw [hsplit, houter, hR_eq, Complex.ofReal_mul], ?_, ?_⟩
    · simpa only [show 2 * (m + 2) = 4 + 2 * m by omega, pow_add] using
        mul_le_mul hP₀_low hR_low (pow_nonneg (by linarith) (2 * m))
          (le_trans (pow_nonneg (by linarith) 4) hP₀_low)
    · simpa only [show 2 * (m + 2) = 4 + 2 * m by omega, pow_add] using
        mul_le_mul hP₀_high hR_high (le_trans (pow_nonneg (by linarith) (2 * m)) hR_low)
          (by positivity)
/-- **Inert Quadratic Doubling Positivity and Bounds ($\varepsilon = -1$)** for $s_0 \ge 0$. -/
theorem quadraticDoublingZeta_inert_pos_and_bounds {n : ℕ} {α : Fin n → ℂ} {χ : ℂ} {q s₀ : ℝ}
    (hα_temp : IsTemperedUnitarySatake n α) (hα_sd : IsConjugateSelfDualSatake n α)
    (hχ : IsUnitaryCharParam χ) (hχ_real : star χ = χ) (hq : IsLocalPrimeOrder q)
    (hs₀ : 0 ≤ s₀) :
    (quadraticDoublingZeta n α χ 1 (-1) q (s₀ : ℂ)).im = 0 ∧
      0 < (quadraticDoublingZeta n α χ 1 (-1) q (s₀ : ℂ)).re ∧
        (1 - q⁻¹) ^ n / (1 + q ^ (-(s₀ + 1 / 2))) ^ (2 * n) ≤
          (quadraticDoublingZeta n α χ 1 (-1) q (s₀ : ℂ)).re ∧
          (quadraticDoublingZeta n α χ 1 (-1) q (s₀ : ℂ)).re ≤
            (1 + q⁻¹) ^ n / (1 - q ^ (-(s₀ + 1 / 2))) ^ (2 * n) := by
  have hqpos : 0 < q := (localPrimeOrder_pos_and_ne_zero hq).1
  have hs_half : -(1 / 2 : ℝ) < (s₀ : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith
  have hε : IsPlaceSign (-1) := Or.inr rfl
  rw [(quadraticDoublingZeta_eq_ratio hα_temp hχ hε hq hs_half).2,
    quadraticBaseChangeLFactor_inert_eq_sq_prod hα_sd hχ_real hq (s₀ : ℂ)]
  set t₀ : ℝ := q ^ (-(s₀ + 1 / 2)) with ht₀def
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hqpos _
  have ht₀_lt : t₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have ht₀_sq : (q : ℂ) ^ (-(2 * (s₀ : ℂ) + 1)) = ((t₀ ^ 2 : ℝ) : ℂ) := by
    rw [show (-(2 * (s₀ : ℂ) + 1)) = ((-(2 * s₀ + 1) : ℝ) : ℂ) by
      push_cast
      ring, ← Complex.ofReal_cpow (le_of_lt hqpos), ht₀def]
    congr 1
    rw [sq, ← Real.rpow_add hqpos]
    congr 1
    ring
  let β : Fin n → ℂ := fun i => (α i * χ) ^ 2
  have hβ_norm : ∀ i : Fin n, ‖β i‖ = 1 := fun i => by
    have hχ_norm : ‖χ‖ = 1 := hχ
    simp only [β, norm_pow, norm_mul, hα_temp.2 i, hχ_norm, mul_one, one_pow]
  have hβ_rev : ∀ i : Fin n, β (Fin.rev i) = star (β i) := fun i => by
    simp only [β, hα_sd.2 i, star_pow, star_mul, hχ_real]
    ring
  rcases rev_self_dual_prod_real_bounds n β t₀ ht₀_pos ht₀_lt hβ_norm hβ_rev with
    ⟨R, hR_eq, hR_low, hR_high⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (pow_pos (by linarith) (2 * n)) hR_low
  have hnum_eq : (∏ i : Fin n, eulerFactor ((α i * χ) ^ 2 * (q : ℂ) ^ (-(2 * (s₀ : ℂ) + 1)))) =
      ((R⁻¹ : ℝ) : ℂ) := by
    unfold eulerFactor
    rw [Finset.prod_inv_distrib]
    simp only [ht₀_sq]
    change (∏ i : Fin n, (1 - β i * ((t₀ ^ 2 : ℝ) : ℂ)))⁻¹ = ((R⁻¹ : ℝ) : ℂ)
    rw [hR_eq, ← Complex.ofReal_inv]
  rcases siegelNormalizingProduct_inv_real_bounds hα_temp.1 hq hε hs₀ with
    ⟨hsiegel_inv, hpow_pos, hs_low, hs_high⟩
  rw [div_eq_mul_inv, hnum_eq, hsiegel_inv, ← Complex.ofReal_mul, Complex.ofReal_im,
    Complex.ofReal_re]
  have hs_pos : 0 < ∏ j : Fin n, siegelInverseRealFactor n (-1) q s₀ j :=
    lt_of_lt_of_le hpow_pos hs_low
  refine ⟨rfl, mul_pos (inv_pos.mpr hR_pos) hs_pos, ?_, ?_⟩
  · rw [div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hR_pos hR_high) hs_low (le_of_lt hpow_pos)
      (le_of_lt (inv_pos.mpr hR_pos))
  · rw [div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ (pow_pos (by linarith) (2 * n)) hR_low) hs_high
      (le_of_lt hs_pos) (inv_nonneg.mpr (pow_nonneg (by linarith) (2 * n)))

/-! ### 5. Higher-Rank Ground Evaluations ($n = 2, 3, 4$) and Sharpness Counterexamples -/
/-- Residue cardinality $q = 3$ is a valid local prime order. -/
theorem isLocalPrimeOrder_three : IsLocalPrimeOrder 3 := by norm_num [IsLocalPrimeOrder]
/-- Residue cardinality $q = 5$ is a valid local prime order. -/
theorem isLocalPrimeOrder_five : IsLocalPrimeOrder 5 := by norm_num [IsLocalPrimeOrder]
/-- Residue cardinality $q = 7$ is a valid local prime order. -/
theorem isLocalPrimeOrder_seven : IsLocalPrimeOrder 7 := by norm_num [IsLocalPrimeOrder]
/-- Split quadratic place sign $\varepsilon = 1$ satisfies `IsPlaceSign`. -/
theorem isPlaceSign_split : IsPlaceSign 1 := Or.inl rfl
/-- Inert quadratic place sign $\varepsilon = -1$ satisfies `IsPlaceSign`. -/
theorem isPlaceSign_inert : IsPlaceSign (-1) := Or.inr rfl
/-- Trivial character parameter $\chi = 1$ satisfies `IsUnitaryCharParam`. -/
theorem isUnitaryCharParam_one : IsUnitaryCharParam 1 := norm_one
/-- Quadratic sign character parameter $\chi = -1$ satisfies `IsUnitaryCharParam`. -/
theorem isUnitaryCharParam_neg_one : IsUnitaryCharParam (-1) := by simp [IsUnitaryCharParam]
/-- Fourth-root character parameter $\chi = i$ satisfies `IsUnitaryCharParam`. -/
theorem isUnitaryCharParam_I : IsUnitaryCharParam Complex.I := Complex.norm_I
/-- Rank-$2$ fourth-root-of-unity Satake tuple $(i, -i)$. -/
def satakeFourthRootRank2 : Fin 2 → ℂ := ![Complex.I, -Complex.I]
/-- Primitive cube root of unity $\omega = -1/2 + (\sqrt{3}/2)i \in \mathbb{C}$. -/
def primitiveCubeRoot : ℂ := (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
/-- Rank-$3$ cube-root-of-unity Satake tuple $(\omega, 1, \overline{\omega})$. -/
def satakeCubeRootRank3 : Fin 3 → ℂ := ![primitiveCubeRoot, 1, star primitiveCubeRoot]
/-- Rank-$4$ fourth-root-of-unity Satake tuple $(i, i, -i, -i)$. -/
def satakeFourthRootRank4 : Fin 4 → ℂ := ![Complex.I, Complex.I, -Complex.I, -Complex.I]
/-- `satakeFourthRootRank2` is a tempered unitary Satake tuple of rank $2$. -/
theorem isTemperedUnitarySatake_fourthRootRank2 :
    IsTemperedUnitarySatake 2 satakeFourthRootRank2 := by
  simp [IsTemperedUnitarySatake, Fin.forall_fin_succ, satakeFourthRootRank2]
/-- `satakeFourthRootRank2` is a conjugate-self-dual Satake tuple of rank $2$. -/
theorem isConjugateSelfDualSatake_fourthRootRank2 :
    IsConjugateSelfDualSatake 2 satakeFourthRootRank2 := by
  simp [IsConjugateSelfDualSatake, Fin.forall_fin_succ, satakeFourthRootRank2, Fin.rev]
/-- `primitiveCubeRoot` satisfies $\omega^3 = 1$ and $\|\omega\| = 1$. -/
theorem primitiveCubeRoot_cubed_and_norm :
    primitiveCubeRoot ^ 3 = 1 ∧ ‖primitiveCubeRoot‖ = 1 := by
  have hsq3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcsq3 : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by exact_mod_cast hsq3
  refine ⟨?_, ?_⟩
  · unfold primitiveCubeRoot
    push_cast
    linear_combination
      ((1 / 8 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I ^ 3 - (3 / 8 : ℂ) * Complex.I ^ 2) *
        hcsq3 +
      (-(9 / 8 : ℂ) + (3 / 8 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) * Complex.I_sq
  · rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hre : primitiveCubeRoot.re = -1 / 2 := by simp [primitiveCubeRoot]
    have him : primitiveCubeRoot.im = Real.sqrt 3 / 2 := by simp [primitiveCubeRoot]
    rw [hre, him, show (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 by nlinarith [hsq3]]
    exact Real.sqrt_one
/-- `satakeCubeRootRank3` is a tempered unitary Satake tuple of rank $3$. -/
theorem isTemperedUnitarySatake_cubeRootRank3 :
    IsTemperedUnitarySatake 3 satakeCubeRootRank3 := by
  simp [IsTemperedUnitarySatake, Fin.forall_fin_succ, satakeCubeRootRank3,
    primitiveCubeRoot_cubed_and_norm.2]
/-- `satakeCubeRootRank3` is a conjugate-self-dual Satake tuple of rank $3$. -/
theorem isConjugateSelfDualSatake_cubeRootRank3 :
    IsConjugateSelfDualSatake 3 satakeCubeRootRank3 := by
  simp [IsConjugateSelfDualSatake, Fin.forall_fin_succ, satakeCubeRootRank3, Fin.rev]
/-- `satakeFourthRootRank4` is a tempered unitary Satake tuple of rank $4$. -/
theorem isTemperedUnitarySatake_fourthRootRank4 :
    IsTemperedUnitarySatake 4 satakeFourthRootRank4 := by
  simp [IsTemperedUnitarySatake, Fin.forall_fin_succ, satakeFourthRootRank4]
/-- `satakeFourthRootRank4` is a conjugate-self-dual Satake tuple of rank $4$. -/
theorem isConjugateSelfDualSatake_fourthRootRank4 :
    IsConjugateSelfDualSatake 4 satakeFourthRootRank4 := by
  simp [IsConjugateSelfDualSatake, Fin.forall_fin_succ, satakeFourthRootRank4, Fin.rev]
private lemma siegelModeScale_at_zero (n : ℕ) (q : ℝ) (j : Fin n) :
    siegelModeScale n q 0 j = (((q : ℂ) ^ (n - j.1))⁻¹) := by
  rw [siegelModeScale, show -(2 * (0 : ℂ) + (n : ℂ) - (j.1 : ℂ)) = -(((n - j.1 : ℕ) : ℂ)) by
    rw [Nat.cast_sub (le_of_lt j.2)]
    ring, Complex.cpow_neg, Complex.cpow_natCast]
private lemma siegelModeScale_at_half (n : ℕ) (q : ℝ) (j : Fin n) :
    siegelModeScale n q (1 / 2) j = (((q : ℂ) ^ (n + 1 - j.1))⁻¹) := by
  rw [siegelModeScale, show -(2 * (1 / 2 : ℂ) + (n : ℂ) - (j.1 : ℂ)) =
      -(((n + 1 - j.1 : ℕ) : ℂ)) by
    rw [Nat.cast_sub (le_of_lt (Nat.lt_succ_of_lt j.2))]
    push_cast
    ring, Complex.cpow_neg, Complex.cpow_natCast]
private lemma localHalfShiftScale_sq_at_zero {q : ℝ} (hq : (q : ℂ) ≠ 0) :
    localHalfShiftScale q 0 ^ 2 = ((q : ℂ))⁻¹ := by
  rw [localHalfShiftScale, sq, ← Complex.cpow_add _ _ hq,
    show (-((0 : ℂ) + 1 / 2) + -((0 : ℂ) + 1 / 2)) = (-1 : ℂ) by ring, Complex.cpow_neg_one]
private lemma pairedEulerFactor_I_at_t (t : ℂ) :
    pairedEulerFactor Complex.I 1 t = (1 + t ^ 2)⁻¹ ∧
      pairedEulerFactor (-Complex.I) 1 t = (1 + t ^ 2)⁻¹ := by
  have h1 : (1 - Complex.I * t) * (1 - -Complex.I * t) = 1 + t ^ 2 := by
    linear_combination -t ^ 2 * Complex.I_sq
  exact ⟨by rw [pairedEulerFactor, mul_one, Complex.star_def, Complex.conj_I, h1],
    by rw [pairedEulerFactor, mul_one, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      mul_comm, h1]⟩
/-- **Closed Rank-$2$ Ground Evaluation ($q = 3, s_0 = 0$)**: $1/3$ (split) and $2/3$ (inert). -/
theorem groundEval_rank2_split_and_inert_at_zero :
    unramifiedDoublingZeta 2 satakeFourthRootRank2 1 1 1 3 0 = (1 / 3 : ℂ) ∧
      quadraticDoublingZeta 2 satakeFourthRootRank2 1 1 (-1) 3 0 = (2 / 3 : ℂ) := by
  have hα := isTemperedUnitarySatake_fourthRootRank2
  have hα_sd := isConjugateSelfDualSatake_fourthRootRank2
  have hq := isLocalPrimeOrder_three
  have hs : -(1 / 2 : ℝ) < (0 : ℂ).re := by norm_num
  have ht2 : localHalfShiftScale 3 0 ^ 2 = ((3 : ℝ) : ℂ)⁻¹ :=
    localHalfShiftScale_sq_at_zero (localPrimeOrder_pos_and_ne_zero hq).2
  rcases pairedEulerFactor_I_at_t (localHalfShiftScale 3 0) with ⟨hpI, hpnI⟩
  have hv0 : satakeFourthRootRank2 0 = Complex.I := rfl
  have hv1 : satakeFourthRootRank2 1 = -Complex.I := rfl
  refine ⟨?_, ?_⟩
  · rw [unramifiedDoublingZeta_eq_ratio hα isUnitaryCharParam_one hq hs]
    simp only [baseChangeLFactor, siegelNormalizingProduct, eulerFactor, siegelModeScale_at_zero,
      Fin.prod_univ_two, hv0, hv1, hpI, hpnI, ht2, Fin.val_zero, Fin.val_one]
    push_cast
    norm_num
  · rw [(quadraticDoublingZeta_eq_ratio hα isUnitaryCharParam_one isPlaceSign_inert hq hs).2,
      quadraticBaseChangeLFactor_inert_eq_sq_prod hα_sd (@star_one ℂ _ _) hq 0]
    simp only [siegelNormalizingProduct, eulerFactor, siegelModeScale_at_zero, Fin.prod_univ_two,
      hv0, hv1, Fin.val_zero, Fin.val_one, mul_zero, zero_add, Complex.cpow_neg_one, mul_one,
      neg_sq, Complex.I_sq]
    push_cast
    norm_num
/-- **Closed Rank-$3$ Ground Evaluation ($q = 3$, Cube Roots)**: $20/27$ and $320/351$. -/
theorem groundEval_rank3_inert_and_split :
    quadraticDoublingZeta 3 satakeCubeRootRank3 1 1 (-1) 3 0 = (20 / 27 : ℂ) ∧
      unramifiedDoublingZeta 3 satakeCubeRootRank3 1 1 1 3 (1 / 2) = (320 / 351 : ℂ) := by
  have hα := isTemperedUnitarySatake_cubeRootRank3
  have hα_sd := isConjugateSelfDualSatake_cubeRootRank3
  have hq := isLocalPrimeOrder_three
  have hω_sum : primitiveCubeRoot + star primitiveCubeRoot = -1 := by
    rw [Complex.star_def, Complex.add_conj]
    have hre : primitiveCubeRoot.re = -1 / 2 := by simp [primitiveCubeRoot]
    rw [hre]
    push_cast
    norm_num
  have hω_prod : primitiveCubeRoot * star primitiveCubeRoot = 1 :=
    (unitaryCharParam_mul_star primitiveCubeRoot_cubed_and_norm.2).1
  have hω_sq_sum : primitiveCubeRoot ^ 2 + (star primitiveCubeRoot) ^ 2 = -1 := by
    linear_combination (primitiveCubeRoot + star primitiveCubeRoot - 1) * hω_sum - 2 * hω_prod
  have hv0 : satakeCubeRootRank3 0 = primitiveCubeRoot := rfl
  have hv1 : satakeCubeRootRank3 1 = 1 := rfl
  have hv2 : satakeCubeRootRank3 2 = star primitiveCubeRoot := rfl
  refine ⟨?_, ?_⟩
  · have hs0 : -(1 / 2 : ℝ) < (0 : ℂ).re := by norm_num
    rw [(quadraticDoublingZeta_eq_ratio hα isUnitaryCharParam_one isPlaceSign_inert hq hs0).2,
      quadraticBaseChangeLFactor_inert_eq_sq_prod hα_sd (@star_one ℂ _ _) hq 0]
    simp only [siegelNormalizingProduct, eulerFactor, siegelModeScale_at_zero, Fin.prod_univ_three,
      hv0, hv1, hv2, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, zero_add,
      Complex.cpow_neg_one, mul_one]
    push_cast
    have hcubic : (1 - primitiveCubeRoot ^ 2 * (3 : ℂ)⁻¹) * (1 - 1 ^ 2 * (3 : ℂ)⁻¹) *
        (1 - star primitiveCubeRoot ^ 2 * (3 : ℂ)⁻¹) = (26 / 27 : ℂ) := by
      linear_combination -(2 / 9 : ℂ) * hω_sq_sum +
        (2 / 27 : ℂ) * (primitiveCubeRoot * star primitiveCubeRoot + 1) * hω_prod
    rw [← mul_inv, ← mul_inv, hcubic]
    norm_num
  · have hs12 : -(1 / 2 : ℝ) < (1 / 2 : ℂ).re := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_re]
      norm_num
    rw [unramifiedDoublingZeta_eq_ratio hα isUnitaryCharParam_one hq hs12]
    have ht12 : localHalfShiftScale 3 (1 / 2) = (1 / 3 : ℂ) := by
      unfold localHalfShiftScale
      rw [show -((1 / 2 : ℂ) + 1 / 2) = (-1 : ℂ) by ring, Complex.cpow_neg_one]
      push_cast
      norm_num
    simp only [baseChangeLFactor, pairedEulerFactor, siegelNormalizingProduct, eulerFactor,
      siegelModeScale_at_half, Fin.prod_univ_three, hv0, hv1, hv2, ht12, Fin.val_zero,
      Fin.val_one, Fin.val_two, mul_one, one_mul, star_one, star_star]
    have hf0 : (1 - primitiveCubeRoot * (1 / 3 : ℂ)) *
        (1 - star primitiveCubeRoot * (1 / 3 : ℂ)) = (13 / 9 : ℂ) := by
      linear_combination -(1 / 3 : ℂ) * hω_sum + (1 / 9 : ℂ) * hω_prod
    have hf2 : (1 - star primitiveCubeRoot * (1 / 3 : ℂ)) *
        (1 - primitiveCubeRoot * (1 / 3 : ℂ)) = (13 / 9 : ℂ) := by
      rw [mul_comm]
      exact hf0
    rw [hf0, hf2]
    push_cast
    norm_num
/-- **Closed Rank-$4$ Ground Evaluation ($q = 5, s_0 = 0$)**: $51584/140625$ and $8736/15625$. -/
theorem groundEval_rank4_split_and_inert_at_zero :
    unramifiedDoublingZeta 4 satakeFourthRootRank4 1 1 1 5 0 = (51584 / 140625 : ℂ) ∧
      quadraticDoublingZeta 4 satakeFourthRootRank4 1 1 (-1) 5 0 = (8736 / 15625 : ℂ) := by
  have hα := isTemperedUnitarySatake_fourthRootRank4
  have hα_sd := isConjugateSelfDualSatake_fourthRootRank4
  have hq := isLocalPrimeOrder_five
  have hs : -(1 / 2 : ℝ) < (0 : ℂ).re := by norm_num
  have ht2 : localHalfShiftScale 5 0 ^ 2 = ((5 : ℝ) : ℂ)⁻¹ :=
    localHalfShiftScale_sq_at_zero (localPrimeOrder_pos_and_ne_zero hq).2
  rcases pairedEulerFactor_I_at_t (localHalfShiftScale 5 0) with ⟨hpI, hpnI⟩
  have hv0 : satakeFourthRootRank4 0 = Complex.I := rfl
  have hv1 : satakeFourthRootRank4 1 = Complex.I := rfl
  have hv2 : satakeFourthRootRank4 2 = -Complex.I := rfl
  have hv3 : satakeFourthRootRank4 3 = -Complex.I := rfl
  have hval3 : (3 : Fin 4).1 = 3 := rfl
  refine ⟨?_, ?_⟩
  · rw [unramifiedDoublingZeta_eq_ratio hα isUnitaryCharParam_one hq hs]
    simp only [baseChangeLFactor, siegelNormalizingProduct, eulerFactor, siegelModeScale_at_zero,
      Fin.prod_univ_four, hv0, hv1, hv2, hv3, hpI, hpnI, ht2, Fin.val_zero, Fin.val_one,
      Fin.val_two, hval3]
    push_cast
    norm_num
  · rw [(quadraticDoublingZeta_eq_ratio hα isUnitaryCharParam_one isPlaceSign_inert hq hs).2,
      quadraticBaseChangeLFactor_inert_eq_sq_prod hα_sd (@star_one ℂ _ _) hq 0]
    simp only [siegelNormalizingProduct, eulerFactor, siegelModeScale_at_zero, Fin.prod_univ_four,
      hv0, hv1, hv2, hv3, Fin.val_zero, Fin.val_one, Fin.val_two, hval3, mul_zero, zero_add,
      Complex.cpow_neg_one, mul_one, neg_sq, Complex.I_sq]
    push_cast
    norm_num
/-- Non-tempered Arthur-type Satake tuple of rank $n$ with leading eigenvalue $q^{1/2}$. -/
def arthurNonTemperedSatake (n : ℕ) (q : ℝ) : Fin n → ℂ :=
  fun i => if i.1 = 0 then ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) else ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
/-- **Sharpness Obstruction (i) — Non-Tempered Arthur Pole/Vanishing at $s_0 = 0$**. -/
theorem arthurNonTempered_pole_obstruction_at_zero {n : ℕ} (hn : 2 ≤ n) {q : ℝ}
    (hq : IsLocalPrimeOrder q) :
    ¬ IsTemperedUnitarySatake n (arthurNonTemperedSatake n q) ∧
      1 - arthurNonTemperedSatake n q ⟨0, by omega⟩ * localHalfShiftScale q 0 = 0 ∧
        baseChangeLFactor n (arthurNonTemperedSatake n q) 1 q 0 = 0 := by
  have hqpos : 0 < q := (localPrimeOrder_pos_and_ne_zero hq).1
  let i₀ : Fin n := ⟨0, by omega⟩
  have hnorm0 : ‖arthurNonTemperedSatake n q i₀‖ = q ^ (1 / 2 : ℝ) := by
    simp only [arthurNonTemperedSatake, i₀, ↓reduceIte, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hqpos) _)]
  have hgt1 : 1 < q ^ (1 / 2 : ℝ) := Real.one_lt_rpow hq (by norm_num)
  have hnot_temp : ¬ IsTemperedUnitarySatake n (arthurNonTemperedSatake n q) := by
    rintro ⟨hn', hnorm⟩
    linarith [hnorm i₀ ▸ hnorm0]
  have hvanish : 1 - arthurNonTemperedSatake n q i₀ * localHalfShiftScale q 0 = 0 := by
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num, localHalfShiftScale_real hqpos 0]
    simp only [arthurNonTemperedSatake, i₀, ↓reduceIte, zero_add]
    rw [← Complex.ofReal_mul, ← Real.rpow_add hqpos]
    norm_num
  refine ⟨hnot_temp, hvanish, ?_⟩
  unfold baseChangeLFactor
  rw [Finset.prod_eq_zero_iff]
  refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
  unfold pairedEulerFactor
  rw [mul_one, hvanish, zero_mul, inv_zero]
/-- **Sharpness Obstruction (ii) — Siegel Normalizer Degeneracy at $s_0 = -1/2$**. -/
theorem siegelNormalizingProduct_degeneracy_at_neg_half {n : ℕ} (hn : 2 ≤ n) {ε : ℤ} {q : ℝ}
    (hε_top : ε ^ (n - 1) = 1) :
    1 - (ε : ℂ) ^ (n - 1) * siegelModeScale n q (-1 / 2) ⟨n - 1, by omega⟩ = 0 ∧
      siegelNormalizingProduct n 1 ε q (-1 / 2) = 0 := by
  let j_top : Fin n := ⟨n - 1, by omega⟩
  have htop_eps : (ε : ℂ) ^ (n - 1) = 1 := by exact_mod_cast hε_top
  have hscale : siegelModeScale n q (-1 / 2) j_top = 1 := by
    unfold siegelModeScale
    rw [show -(2 * (-1 / 2 : ℂ) + (n : ℂ) - (j_top.1 : ℂ)) = 0 by
      simp only [j_top, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring, Complex.cpow_zero]
  have hvanish : 1 - (ε : ℂ) ^ (n - 1) * siegelModeScale n q (-1 / 2) j_top = 0 := by
    rw [htop_eps, hscale, mul_one, sub_self]
  refine ⟨hvanish, ?_⟩
  unfold siegelNormalizingProduct
  rw [Finset.prod_eq_zero_iff]
  refine ⟨j_top, Finset.mem_univ j_top, ?_⟩
  unfold eulerFactor
  simp only [j_top, mul_one] at hvanish ⊢
  rw [hvanish, inv_zero]

/-! ### 6. Adelic Multi-Place Doubling Synthesis at the Critical Siegel-Weil Point -/

open RepresentationTheory.MatrixDoublingPositivity

/-- Critical-point positivity of `unramifiedDoublingZeta` at $s_0 = (m - n)/2$ for any stable
theta pair $2 \le n \le m$. -/
theorem unramifiedDoublingZeta_pos_at_criticalPoint {n m : ℕ} {α : Fin n → ℂ} {χ : ℂ} {ε : ℤ}
    {q : ℝ} (hnm : IsStableThetaPair n m) (hα : IsTemperedUnitarySatake n α)
    (hχ : IsUnitaryCharParam χ) (hε : IsPlaceSign ε) (hq : IsLocalPrimeOrder q) :
    (unramifiedDoublingZeta n α χ 1 ε q (criticalDoublingPoint n m : ℂ)).im = 0 ∧
      0 < (unramifiedDoublingZeta n α χ 1 ε q (criticalDoublingPoint n m : ℂ)).re :=
  unramifiedDoublingZeta_real_pos_of_nonneg hα hχ hε hq (criticalDoublingPoint_nonneg hnm)
/-- Critical-point positivity of `quadraticDoublingZeta` at an inert place $\varepsilon = -1$ and
$s_0 = (m - n)/2$ for any stable theta pair $2 \le n \le m$. -/
theorem inertDoublingZeta_pos_at_criticalPoint {n m : ℕ} {α : Fin n → ℂ} {χ : ℂ} {q : ℝ}
    (hnm : IsStableThetaPair n m) (hα_temp : IsTemperedUnitarySatake n α)
    (hα_sd : IsConjugateSelfDualSatake n α) (hχ : IsUnitaryCharParam χ)
    (hχ_real : star χ = χ) (hq : IsLocalPrimeOrder q) :
    (quadraticDoublingZeta n α χ 1 (-1) q (criticalDoublingPoint n m : ℂ)).im = 0 ∧
      0 < (quadraticDoublingZeta n α χ 1 (-1) q (criticalDoublingPoint n m : ℂ)).re :=
  let h := quadraticDoublingZeta_inert_pos_and_bounds hα_temp hα_sd hχ hχ_real hq
    (criticalDoublingPoint_nonneg hnm)
  ⟨h.1, h.2.1⟩
/-- Finite-place global-type local doubling product at $s_0 = (m - n)/2$ across a finite set
`Sgood` of unramified places and a finite set `Sbad` of ramified and archimedean places. -/
def adelicDoublingProduct {ι κ : Type*} (n m : ℕ) (Sgood : Finset ι)
    (α : ι → Fin n → ℂ) (χ : ι → ℂ) (ε : ι → ℤ) (q : ι → ℝ)
    (Sbad : Finset κ) (isArch : κ → Bool) (Zram Zarch : κ → ℂ) : ℂ :=
  (∏ v ∈ Sgood, unramifiedDoublingZeta n (α v) (χ v) 1 (ε v) (q v)
      (criticalDoublingPoint n m : ℂ)) *
    (∏ w ∈ Sbad, if isArch w then Zarch w else Zram w)
/-- Over empty good and bad place sets, `adelicDoublingProduct` evaluates to $1$. -/
@[scoped simp] theorem adelicDoublingProduct_empty {ι κ : Type*} (n m : ℕ)
    (α : ι → Fin n → ℂ) (χ : ι → ℂ) (ε : ι → ℤ) (q : ι → ℝ)
    (isArch : κ → Bool) (Zram Zarch : κ → ℂ) :
    adelicDoublingProduct n m ∅ α χ ε q ∅ isArch Zram Zarch = 1 := by
  simp [adelicDoublingProduct]
/-- **J.-S. Li's Multi-Place Doubling Nonvanishing Synthesis**: for $2 \le n \le m$, combining
tempered unramified Euler factors on `Sgood` with real strictly positive ramified and archimedean
test-vector integrals on `Sbad` yields a real strictly positive product at $s_0 = (m - n)/2$. -/
theorem adelicDoublingProduct_re_pos {ι κ : Type*} {n m : ℕ} (hnm : IsStableThetaPair n m)
    (Sgood : Finset ι) (α : ι → Fin n → ℂ) (χ : ι → ℂ) (ε : ι → ℤ) (q : ι → ℝ)
    (hα : ∀ v ∈ Sgood, IsTemperedUnitarySatake n (α v))
    (hχ : ∀ v ∈ Sgood, IsUnitaryCharParam (χ v))
    (hε : ∀ v ∈ Sgood, IsPlaceSign (ε v))
    (hq : ∀ v ∈ Sgood, IsLocalPrimeOrder (q v))
    (Sbad : Finset κ) (isArch : κ → Bool) (Zram Zarch : κ → ℂ)
    (hram : ∀ w ∈ Sbad, isArch w = false → (Zram w).im = 0 ∧ 0 < (Zram w).re)
    (harch : ∀ w ∈ Sbad, isArch w = true → (Zarch w).im = 0 ∧ 0 < (Zarch w).re) :
    (adelicDoublingProduct n m Sgood α χ ε q Sbad isArch Zram Zarch).im = 0 ∧
      0 < (adelicDoublingProduct n m Sgood α χ ε q Sbad isArch Zram Zarch).re := by
  rcases multiPlaceDoublingProduct_re_pos Sgood
    (fun v => unramifiedDoublingZeta n (α v) (χ v) 1 (ε v) (q v) (criticalDoublingPoint n m : ℂ))
    (fun v hv => unramifiedDoublingZeta_pos_at_criticalPoint hnm (hα v hv) (hχ v hv)
      (hε v hv) (hq v hv)) with ⟨hgood_im, hgood_re⟩
  rcases badPlacePartitionProduct_pos Sbad isArch Zram Zarch hram harch with ⟨hbad_im, hbad_re⟩
  unfold adelicDoublingProduct
  refine ⟨?_, ?_⟩
  · rw [Complex.mul_im, hgood_im, hbad_im, mul_zero, zero_mul, add_zero]
  · rw [Complex.mul_re, hgood_im, hbad_im, mul_zero, sub_zero]
    exact mul_pos hgood_re hbad_re
/-- Closed multi-place doubling positivity at $(n, m) = (2, 3)$ over primes $3, 5$ and $\infty$. -/
theorem groundAdelicDoublingPos_2_3 :
    0 < (adelicDoublingProduct 2 3 (Finset.univ : Finset (Fin 2))
      (Function.const (Fin 2) satakeFourthRootRank2) (Function.const (Fin 2) 1) ![1, -1] ![3, 5]
      (Finset.univ : Finset (Fin 1)) (Function.const (Fin 1) true) (Function.const (Fin 1) 1)
      (Function.const (Fin 1) (archGaussianDoublingIntegral (criticalDoublingPoint 2 3)
        (firstBasisVec 2) (partialIdMat 2 3)))).re := by
  refine (adelicDoublingProduct_re_pos isStableThetaPair_2_3 Finset.univ _ _ _ _
    (fun v hv => isTemperedUnitarySatake_fourthRootRank2) (fun v hv => isUnitaryCharParam_one)
    ?_ ?_ Finset.univ _ _ _ (fun w hw h => Bool.noConfusion h) ?_).2
  · simp [Fin.forall_fin_succ, isPlaceSign_split, isPlaceSign_inert]
  · simp [Fin.forall_fin_succ, isLocalPrimeOrder_three, isLocalPrimeOrder_five]
  · intro w hw htrue
    exact archGaussianDoublingIntegral_pos_of_theta isStableThetaPair_2_3
      (criticalDoublingPoint_nonneg isStableThetaPair_2_3) (firstBasisVec 2) (partialIdMat 2 3)
      (fun hz => lt_irrefl 0 ((archGaussianDoublingIntegral_zero_of_orthog
        isStableThetaPair_2_3 _ _ _ hz ▸ groundDoublingPos_2_3)))
/-- Closed multi-place doubling positivity at $(n, m) = (3, 4)$ over primes $3, 5$ and $\infty$. -/
theorem groundAdelicDoublingPos_3_4 :
    0 < (adelicDoublingProduct 3 4 (Finset.univ : Finset (Fin 2))
      (Function.const (Fin 2) satakeCubeRootRank3) (Function.const (Fin 2) 1) ![1, -1] ![3, 5]
      (Finset.univ : Finset (Fin 1)) (Function.const (Fin 1) true) (Function.const (Fin 1) 1)
      (Function.const (Fin 1) (archGaussianDoublingIntegral (criticalDoublingPoint 3 4)
        (firstBasisVec 3) (partialIdMat 3 4)))).re := by
  refine (adelicDoublingProduct_re_pos isStableThetaPair_3_4 Finset.univ _ _ _ _
    (fun v hv => isTemperedUnitarySatake_cubeRootRank3) (fun v hv => isUnitaryCharParam_one)
    ?_ ?_ Finset.univ _ _ _ (fun w hw h => Bool.noConfusion h) ?_).2
  · simp [Fin.forall_fin_succ, isPlaceSign_split, isPlaceSign_inert]
  · simp [Fin.forall_fin_succ, isLocalPrimeOrder_three, isLocalPrimeOrder_five]
  · intro w hw htrue
    exact archGaussianDoublingIntegral_pos_of_theta isStableThetaPair_3_4
      (criticalDoublingPoint_nonneg isStableThetaPair_3_4) (firstBasisVec 3) (partialIdMat 3 4)
      (fun hz => lt_irrefl 0 ((archGaussianDoublingIntegral_zero_of_orthog
        isStableThetaPair_3_4 _ _ _ hz ▸ groundDoublingPos_3_4)))

end

end RepresentationTheory.UnramifiedDoublingRatio

end
