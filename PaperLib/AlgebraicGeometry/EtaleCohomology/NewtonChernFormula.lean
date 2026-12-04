module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# Universal Newton Polynomials and the Higher Étale Chern Character Transition

Let $R$ be a commutative ring and $c = (c_a)_{a \ge 0}$ be a graded sequence of Chern classes.
Following C. Soulé (1979), H. Gillet (1981), and C. A. Weibel (2013), the universal recursive
Newton polynomials $N_i(c)$ convert multiplicative total Chern classes into additive power-sum
Chern character components via Girard's recurrence
$$N_i(c) = (-1)^{i-1} i \, c_i + \sum_{a=1}^{i-1} (-1)^{a-1} c_a \, N_{i-a}(c) \qquad (i \ge 1),$$
with $N_0(c) = 0$. On algebraic $K$-groups in positive homotopy degree $m = 2i - k \ge 2$
($i \ge 2$, $k \in \{1, 2\}$), suspension kills all binary cup products of positive-degree classes,
collapsing $i! \, \mathrm{ch}_{i,k}(x) = N_i(c_{\bullet,k}(x))$ to $(-1)^{i-1} i \, c_{i,k}(x)$ and
yielding $\mathrm{ch}_{i,k}(x) = ((-1)^{i-1} / (i - 1)!) \, c_{i,k}(x)$ whenever $(i!)$ is a unit.

## Main declarations

* `newtonPoly`, `newtonPoly_rec`, `newtonPoly_one`, `newtonPoly_two`, `newtonPoly_three`,
  `newtonPoly_four`, `newtonPoly_five`, `map_newtonPoly`, `newtonPoly_mul_pow`,
  `newtonPoly_alt_sign`: universal recursive Newton polynomials, closed low-weight formulas, ring
  functoriality, and weighted homogeneity.
* `whitneyConv`, `newtonPoly_whitneyConv`, `lineChernSeq`, `elemChern`, `newtonPoly_elemChern`:
  Cauchy Whitney convolution additivity over arbitrary commutative rings and formal-root power sums.
* `homotopyDeg`, `cupNewton`, `EtaleCupSys`, `IsGilletSys`, `matTwoLin`, `asymCupPair`: bidegree
  bounds $2i - k \ge 2$, cup-product Newton operators on modules, primitive/cup-vanishing collapse,
  and multi-component ground instances over $\mathbb{Z} \times \mathbb{Z}$.
* `borelOddRank`, `nat_coprime_prime_pow_of_lt`, `nat_factorial_coprime_prime_pow`,
  `isUnit_cast_zmod_of_lt_prime`, `isUnit_factorial_cast_zmod`, `factorial_prime_cast_zmod_eq_zero`,
  `natCast_zmod_ne_zero_of_lt`, `SouleTorsionSys`, `IsSouleTorsion`: Borel rank invariants and
  torsion higher étale Chern character inversion over $\mathbb{Z}/\ell^r\mathbb{Z}$ ($2 \le i <
  \ell$).
* `factorial_cast_ne_zero`, `pred_factorial_cast_ne_zero`, `weight_cast_ne_zero`, `souleFactor`,
  `ch_eq_signed_inv_factorial_smul`, `chern_eq_signed_factorial_smul_ch`,
  `factorial_smul_ch_iff_soule_formula`, `RationalChernSys`, `IsRationalSoule`: characteristic-zero
  Soulé–Dwyer–Friedlander transition, kernel/image preservation, parity sign alternation, and
  sharpness counterexamples.

## References

* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55** (1979), 251–295, Section II.1, pp. 263–267.
* H. Gillet, *Riemann–Roch theorems for higher algebraic K-theory*, Adv. Math. **40** (1981),
  203–289, Definition 2.22.
* W. G. Dwyer and E. M. Friedlander, *Algebraic and etale K-theory*, Trans. Amer. Math. Soc.
  **292** (1985), 247–280.
* C. A. Weibel, *The K-Book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics **145**, American Mathematical Society, 2013, Ch. V §11 and Ch. VI §8.
-/

@[expose] public section

namespace AlgebraicGeometry.EtaleCohomology.NewtonChernFormula

section UniversalNewtonPolynomials

/-- Universal recursive Newton polynomial sequence $N_i(c)$ for $c : \mathbb{N} \to R$, with
$N_0(c) = 0$ and $N_i(c) = (-1)^{i-1} i \, c_i + \sum_{a=1}^{i-1} (-1)^{a-1} c_a \, N_{i-a}(c)$. -/
def newtonPoly {R : Type*} [CommRing R] (c : ℕ → R) : ℕ → R
  | 0 => 0
  | i + 1 =>
      (-1 : R) ^ i * ((i + 1 : ℕ) : R) * c (i + 1) +
        ∑ a ∈ (Finset.Ico 1 (i + 1)).attach,
          (-1 : R) ^ (a.1 - 1) * c a.1 * newtonPoly c (i + 1 - a.1)
  termination_by i => i
  decreasing_by
    have ha : 1 ≤ a.1 := (Finset.mem_Ico.mp a.2).1
    omega
/-- Weight-zero normalization $N_0(c) = 0$. -/
@[scoped simp]
theorem newtonPoly_zero {R : Type*} [CommRing R] (c : ℕ → R) : newtonPoly c 0 = 0 := by
  rw [newtonPoly]
/-- Successor unfolding formula for `newtonPoly` at weight $i + 1$. -/
theorem newtonPoly_succ {R : Type*} [CommRing R] (c : ℕ → R) (i : ℕ) :
    newtonPoly c (i + 1) = (-1 : R) ^ i * ((i + 1 : ℕ) : R) * c (i + 1) +
      ∑ a ∈ Finset.Ico 1 (i + 1), (-1 : R) ^ (a - 1) * c a * newtonPoly c (i + 1 - a) := by
  rw [newtonPoly]
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 (i + 1))
    (fun a => (-1 : R) ^ (a - 1) * c a * newtonPoly c (i + 1 - a))
/-- Universal Girard–Newton recurrence at positive weight $i \ge 1$. -/
theorem newtonPoly_rec {R : Type*} [CommRing R] (c : ℕ → R) {i : ℕ} (hi : 1 ≤ i) :
    newtonPoly c i = (-1 : R) ^ (i - 1) * (i : R) * c i +
      ∑ a ∈ Finset.Ico 1 i, (-1 : R) ^ (a - 1) * c a * newtonPoly c (i - a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simpa using newtonPoly_succ c m
/-- `newtonPoly c i` depends only on the positive-weight entries $c_1, \dots, c_i$. -/
theorem newtonPoly_congr {R : Type*} [CommRing R] {c d : ℕ → R} {i : ℕ}
    (hcd : ∀ a : ℕ, 1 ≤ a → a ≤ i → c a = d a) : newtonPoly c i = newtonPoly d i := by
  induction i using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [newtonPoly_zero, newtonPoly_zero]
    · rw [newtonPoly_rec c hn, newtonPoly_rec d hn, hcd n hn (le_refl n)]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rcases Finset.mem_Ico.mp ha with ⟨ha1, han⟩
      rw [hcd a ha1 (le_of_lt han), ih (n - a) (by omega) fun b hb1 _ => hcd b hb1 (by omega)]
/-- On the identically zero Chern sequence, `newtonPoly` vanishes in every weight. -/
@[scoped simp]
theorem newtonPoly_zero_seq {R : Type*} [CommRing R] (i : ℕ) : newtonPoly (0 : ℕ → R) i = 0 := by
  induction i using Nat.strongRecOn with
  | ind n _ =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact newtonPoly_zero 0
    · rw [newtonPoly_rec (0 : ℕ → R) hn]
      simp only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
/-- Closed Newton polynomial at weight $1$: $N_1(c) = c_1$. -/
@[scoped simp]
theorem newtonPoly_one {R : Type*} [CommRing R] (c : ℕ → R) : newtonPoly c 1 = c 1 := by
  rw [newtonPoly_succ c 0]
  simp
/-- Closed Newton polynomial at weight $2$: $N_2(c) = c_1^2 - 2 c_2$. -/
theorem newtonPoly_two {R : Type*} [CommRing R] (c : ℕ → R) :
    newtonPoly c 2 = c 1 ^ 2 - 2 * c 2 := by
  rw [newtonPoly_succ c 1, Finset.sum_Ico_succ_top (le_refl 1), Finset.Ico_self,
    Finset.sum_empty, zero_add, show 1 + 1 - 1 = 1 by rfl, newtonPoly_one]
  push_cast
  ring
/-- Closed Newton polynomial at weight $3$: $N_3(c) = c_1^3 - 3 c_1 c_2 + 3 c_3$. -/
theorem newtonPoly_three {R : Type*} [CommRing R] (c : ℕ → R) :
    newtonPoly c 3 = c 1 ^ 3 - 3 * c 1 * c 2 + 3 * c 3 := by
  rw [newtonPoly_succ c 2, Finset.sum_Ico_succ_top (by omega : 1 ≤ 2),
    Finset.sum_Ico_succ_top (le_refl 1), Finset.Ico_self, Finset.sum_empty, zero_add,
    show 2 + 1 - 1 = 2 by rfl, show 2 + 1 - 2 = 1 by rfl, newtonPoly_one, newtonPoly_two]
  push_cast
  ring
/-- Closed Newton polynomial at weight $4$:
$N_4(c) = c_1^4 - 4 c_1^2 c_2 + 2 c_2^2 + 4 c_1 c_3 - 4 c_4$. -/
theorem newtonPoly_four {R : Type*} [CommRing R] (c : ℕ → R) :
    newtonPoly c 4 = c 1 ^ 4 - 4 * c 1 ^ 2 * c 2 + 2 * c 2 ^ 2 + 4 * c 1 * c 3 - 4 * c 4 := by
  rw [newtonPoly_succ c 3, Finset.sum_Ico_succ_top (by omega : 1 ≤ 3),
    Finset.sum_Ico_succ_top (by omega : 1 ≤ 2), Finset.sum_Ico_succ_top (le_refl 1),
    Finset.Ico_self, Finset.sum_empty, zero_add, show 3 + 1 - 1 = 3 by rfl,
    show 3 + 1 - 2 = 2 by rfl, show 3 + 1 - 3 = 1 by rfl,
    newtonPoly_one, newtonPoly_two, newtonPoly_three]
  push_cast
  ring
/-- Closed Newton polynomial at weight $5$:
$N_5(c) = c_1^5 - 5 c_1^3 c_2 + 5 c_1 c_2^2 + 5 c_1^2 c_3 - 5 c_2 c_3 - 5 c_1 c_4 + 5 c_5$. -/
theorem newtonPoly_five {R : Type*} [CommRing R] (c : ℕ → R) :
    newtonPoly c 5 = c 1 ^ 5 - 5 * c 1 ^ 3 * c 2 + 5 * c 1 * c 2 ^ 2 + 5 * c 1 ^ 2 * c 3 -
      5 * c 2 * c 3 - 5 * c 1 * c 4 + 5 * c 5 := by
  rw [newtonPoly_succ c 4, Finset.sum_Ico_succ_top (by omega : 1 ≤ 4),
    Finset.sum_Ico_succ_top (by omega : 1 ≤ 3), Finset.sum_Ico_succ_top (by omega : 1 ≤ 2),
    Finset.sum_Ico_succ_top (le_refl 1), Finset.Ico_self, Finset.sum_empty, zero_add,
    show 4 + 1 - 1 = 4 by rfl, show 4 + 1 - 2 = 3 by rfl, show 4 + 1 - 3 = 2 by rfl,
    show 4 + 1 - 4 = 1 by rfl, newtonPoly_one, newtonPoly_two, newtonPoly_three, newtonPoly_four]
  push_cast
  ring
/-- Ring homomorphism naturality of `newtonPoly`: $f(N_i(c)) = N_i(f \circ c)$. -/
theorem map_newtonPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c : ℕ → R) (i : ℕ) : f (newtonPoly c i) = newtonPoly (f ∘ c) i := by
  induction i using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [newtonPoly_rec c hn, newtonPoly_rec (f ∘ c) hn]
      simp only [map_add, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
        Function.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rcases Finset.mem_Ico.mp ha with ⟨ha1, _⟩
      rw [ih (n - a) (by omega)]
/-- Weighted homogeneity under $c_a \mapsto t^a c_a$: $N_i(a \mapsto t^a c_a) = t^i N_i(c)$. -/
theorem newtonPoly_mul_pow {R : Type*} [CommRing R] (c : ℕ → R) (t : R) {i : ℕ} (hi : 1 ≤ i) :
    newtonPoly (fun a => t ^ a * c a) i = t ^ i * newtonPoly c i := by
  induction i using Nat.strongRecOn with
  | ind n ih =>
    rw [newtonPoly_rec (fun a => t ^ a * c a) hi, newtonPoly_rec c hi, mul_add]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rcases Finset.mem_Ico.mp ha with ⟨ha1, han⟩
      rw [ih (n - a) (by omega) (by omega)]
      have hpow : t ^ a * t ^ (n - a) = t ^ n := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt han)]
      calc (-1 : R) ^ (a - 1) * (t ^ a * c a) * (t ^ (n - a) * newtonPoly c (n - a))
        _ = (t ^ a * t ^ (n - a)) * ((-1 : R) ^ (a - 1) * c a * newtonPoly c (n - a)) := by ring
        _ = t ^ n * ((-1 : R) ^ (a - 1) * c a * newtonPoly c (n - a)) := by rw [hpow]
/-- Dual-bundle alternating sign equivariance: $N_i(a \mapsto (-1)^a c_a) = (-1)^i N_i(c)$. -/
theorem newtonPoly_alt_sign {R : Type*} [CommRing R] (c : ℕ → R) {i : ℕ} (hi : 1 ≤ i) :
    newtonPoly (fun a => (-1 : R) ^ a * c a) i = (-1 : R) ^ i * newtonPoly c i :=
  newtonPoly_mul_pow c (-1 : R) hi
/-- Exact criterion at weight $2$: $N_2(c) = -2 c_2$ holds if and only if $c_1^2 = 0$. -/
theorem newtonPoly_two_eq_neg_two_mul_iff {R : Type*} [CommRing R] (c : ℕ → R) :
    newtonPoly c 2 = (-1 : R) ^ (2 - 1) * (2 : R) * c 2 ↔ c 1 ^ 2 = 0 := by
  rw [newtonPoly_two]
  exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
/-- Concrete non-primitive integral Chern sequence $(1, 3, 2, 0, \dots)$ with $c_1 = 3 \ne 0$. -/
def nonPrimSeqTwo : ℕ → ℤ := fun a =>
  if a = 0 then 1 else if a = 1 then 3 else if a = 2 then 2 else 0
/-- Sharpness witness at weight $i = 2$: `newtonPoly nonPrimSeqTwo 2 = 5 ≠ -4`. -/
theorem newtonPoly_nonPrimSeqTwo_sharp :
    newtonPoly nonPrimSeqTwo 2 = 5 ∧
      newtonPoly nonPrimSeqTwo 2 ≠ (-1 : ℤ) ^ (2 - 1) * (2 : ℤ) * nonPrimSeqTwo 2 := by
  rw [newtonPoly_two]
  norm_num [nonPrimSeqTwo]

end UniversalNewtonPolynomials

section WhitneyConvolutionAndFormalRoots

/-- Whitney-sum Cauchy convolution $(c * d)_n = \sum_{a=0}^n c_a \, d_{n-a}$ of Chern sequences. -/
def whitneyConv {R : Type*} [CommRing R] (c d : ℕ → R) (n : ℕ) : R :=
  ∑ a ∈ Finset.range (n + 1), c a * d (n - a)
/-- Degree-zero component of Whitney convolution: $(c * d)_0 = c_0 d_0$. -/
@[scoped simp]
theorem whitneyConv_zero {R : Type*} [CommRing R] (c d : ℕ → R) :
    whitneyConv c d 0 = c 0 * d 0 := by simp [whitneyConv]
/-- Degree-one component of Whitney convolution: $(c * d)_1 = c_0 d_1 + c_1 d_0$. -/
theorem whitneyConv_one {R : Type*} [CommRing R] (c d : ℕ → R) :
    whitneyConv c d 1 = c 0 * d 1 + c 1 * d 0 := by
  rw [whitneyConv, Finset.sum_range_succ, Finset.sum_range_one]
/-- Commutativity of Whitney convolution over a commutative ring. -/
theorem whitneyConv_comm {R : Type*} [CommRing R] (c d : ℕ → R) (n : ℕ) :
    whitneyConv c d n = whitneyConv d c n := by
  unfold whitneyConv
  rw [← Finset.sum_flip]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)), mul_comm]
/-- Right additivity of Whitney convolution in the second argument. -/
theorem whitneyConv_add_right {R : Type*} [CommRing R] (c d₁ d₂ : ℕ → R) (n : ℕ) :
    whitneyConv c (fun k => d₁ k + d₂ k) n = whitneyConv c d₁ n + whitneyConv c d₂ n := by
  simp only [whitneyConv, mul_add, Finset.sum_add_distrib]
/-- Left additivity of Whitney convolution in the first argument. -/
theorem whitneyConv_add_left {R : Type*} [CommRing R] (c₁ c₂ d : ℕ → R) (n : ℕ) :
    whitneyConv (fun k => c₁ k + c₂ k) d n = whitneyConv c₁ d n + whitneyConv c₂ d n := by
  simp only [whitneyConv, add_mul, Finset.sum_add_distrib]
/-- Associativity of Whitney convolution via triangular index reindexing. -/
theorem whitneyConv_assoc {R : Type*} [CommRing R] (b c d : ℕ → R) (n : ℕ) :
    whitneyConv (whitneyConv b c) d n = whitneyConv b (whitneyConv c d) n := by
  unfold whitneyConv
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 - p.2⟩) (fun q => ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_range] at hp1 hp2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · dsimp
      omega
    · dsimp
      omega
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
    rw [Finset.mem_range] at hq1 hq2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · dsimp
      omega
    · dsimp
      omega
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩
    rw [Finset.mem_range] at hp2
    have hp_eq : p.2 + (p.1 - p.2) = p.1 := by omega
    exact Sigma.ext hp_eq HEq.rfl
  · exact fun q _ => Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left q.1 q.2))
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_range] at hp1 hp2
    dsimp
    rw [show n - p.2 - (p.1 - p.2) = n - p.1 by omega, mul_assoc]
/-- Ring homomorphism naturality of `whitneyConv`. -/
theorem map_whitneyConv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (c d : ℕ → R) (n : ℕ) : f (whitneyConv c d n) = whitneyConv (f ∘ c) (f ∘ d) n := by
  simp [whitneyConv]
/-- Multiplicative identity sequence $(1, 0, 0, \dots)$ for `whitneyConv`. -/
def unitChernSeq {R : Type*} [CommRing R] : ℕ → R
  | 0 => 1
  | _ + 1 => 0
/-- Left identity law `whitneyConv unitChernSeq c = c`. -/
@[scoped simp]
theorem whitneyConv_unitChernSeq_left {R : Type*} [CommRing R] (c : ℕ → R) (n : ℕ) :
    whitneyConv unitChernSeq c n = c n := by
  rw [whitneyConv, Finset.sum_eq_single 0]
  · simp [unitChernSeq]
  · intro a _ ha0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
    simp [unitChernSeq]
  · exact fun h0 => (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim
/-- Right identity law `whitneyConv c unitChernSeq = c`. -/
@[scoped simp]
theorem whitneyConv_unitChernSeq_right {R : Type*} [CommRing R] (c : ℕ → R) (n : ℕ) :
    whitneyConv c unitChernSeq n = c n := by
  rw [whitneyConv_comm, whitneyConv_unitChernSeq_left]
/-- Every Newton polynomial vanishes on the trivial Chern sequence `unitChernSeq`. -/
@[scoped simp]
theorem newtonPoly_unitChernSeq {R : Type*} [CommRing R] (i : ℕ) :
    newtonPoly (unitChernSeq : ℕ → R) i = 0 := by
  rw [← newtonPoly_zero_seq (R := R) i]
  refine newtonPoly_congr fun a ha1 _ => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha1
  rfl
/-- Alternating-sign graded twist $\tilde{c}_n = (-1)^n c_n$ of a Chern sequence. -/
def signedSeq {R : Type*} [CommRing R] (c : ℕ → R) (n : ℕ) : R := (-1 : R) ^ n * c n
/-- Formal logarithmic-derivative weight operator $(\partial c)_n = n \, c_n$. -/
def derivSeq {R : Type*} [CommRing R] (c : ℕ → R) (n : ℕ) : R := (n : R) * c n
/-- Multiplicativity of `signedSeq` with respect to `whitneyConv`. -/
theorem signedSeq_whitneyConv {R : Type*} [CommRing R] (c d : ℕ → R) (n : ℕ) :
    signedSeq (whitneyConv c d) n = whitneyConv (signedSeq c) (signedSeq d) n := by
  simp only [signedSeq, whitneyConv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hpow : (-1 : R) ^ n = (-1 : R) ^ a * (-1 : R) ^ (n - a) := by
    rw [← pow_add, Nat.add_sub_of_le han]
  rw [hpow]
  ring
/-- Discrete Leibniz rule for `derivSeq` across `whitneyConv`. -/
theorem derivSeq_whitneyConv {R : Type*} [CommRing R] (c d : ℕ → R) (n : ℕ) :
    derivSeq (whitneyConv c d) n =
      whitneyConv (derivSeq c) d n + whitneyConv c (derivSeq d) n := by
  simp only [derivSeq, whitneyConv, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [show (n : R) = (a : R) + ((n - a : ℕ) : R) by rw [← Nat.cast_add, Nat.add_sub_of_le han]]
  ring
/-- Girard logarithmic-derivative convolution identity: when $c_0 = 1$,
$(\tilde{c} * N(c))_n = - (\partial \tilde{c})_n$ for every $n \in \mathbb{N}$. -/
theorem whitneyConv_signedSeq_newtonPoly {R : Type*} [CommRing R] {c : ℕ → R}
    (hc0 : c 0 = 1) (n : ℕ) :
    whitneyConv (signedSeq c) (newtonPoly c) n = -derivSeq (signedSeq c) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [whitneyConv, signedSeq, derivSeq]
  · rw [whitneyConv, Finset.sum_range_succ, Nat.sub_self, newtonPoly_zero, mul_zero, add_zero]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [signedSeq, pow_zero, hc0, one_mul, Nat.sub_zero]
    have hneg_sum :
        (∑ a ∈ Finset.Ico 1 (m + 1), (-1 : R) ^ a * c a * newtonPoly c (m + 1 - a)) =
          -∑ a ∈ Finset.Ico 1 (m + 1), (-1 : R) ^ (a - 1) * c a * newtonPoly c (m + 1 - a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp ha).1
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
    rw [hneg_sum, newtonPoly_succ c m]
    simp only [derivSeq, signedSeq, pow_succ]
    ring
/-- Left cancellation for `whitneyConv` by any sequence $u$ with unit leading term $u_0 = 1$. -/
theorem eq_of_whitneyConv_eq_left {R : Type*} [CommRing R] {u f g : ℕ → R}
    (hu0 : u 0 = 1) {n : ℕ} (heq : ∀ k : ℕ, k ≤ n → whitneyConv u f k = whitneyConv u g k) :
    f n = g n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    have hm := heq m (le_refl m)
    have hsplit : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [whitneyConv, whitneyConv, hsplit, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), hu0, one_mul, one_mul, Nat.sub_zero] at hm
    have htail :
        (∑ a ∈ Finset.Ico 1 (m + 1), u a * f (m - a)) =
          ∑ a ∈ Finset.Ico 1 (m + 1), u a * g (m - a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rcases Finset.mem_Ico.mp ha with ⟨ha1, _⟩
      rw [ih (m - a) (by omega) fun k hk => heq k (by omega)]
    rw [htail] at hm
    exact add_right_cancel hm
private lemma whitneyConv_signed_factor {R : Type*} [CommRing R] {c : ℕ → R} (hc0 : c 0 = 1)
    (d : ℕ → R) (k : ℕ) :
    whitneyConv (signedSeq (whitneyConv c d)) (newtonPoly c) k =
      -whitneyConv (derivSeq (signedSeq c)) (signedSeq d) k := by
  calc whitneyConv (signedSeq (whitneyConv c d)) (newtonPoly c) k
    _ = whitneyConv (whitneyConv (signedSeq d) (signedSeq c)) (newtonPoly c) k := by
        congr 1
        ext m
        rw [signedSeq_whitneyConv, whitneyConv_comm]
    _ = whitneyConv (signedSeq d) (whitneyConv (signedSeq c) (newtonPoly c)) k :=
        whitneyConv_assoc (signedSeq d) (signedSeq c) (newtonPoly c) k
    _ = whitneyConv (signedSeq d) (fun m => -derivSeq (signedSeq c) m) k := by
        congr 1
        ext m
        exact whitneyConv_signedSeq_newtonPoly hc0 m
    _ = -whitneyConv (derivSeq (signedSeq c)) (signedSeq d) k := by
        rw [whitneyConv_comm]
        simp [whitneyConv]
/-- **Universal Whitney-Sum Additivity of Newton Polynomials** (Soulé 1979; Weibel 2013, Ch. V,
§11): over any commutative ring $R$, if $c_0 = 1$ and $d_0 = 1$, then
$N_i(c * d) = N_i(c) + N_i(d)$ for every $i \in \mathbb{N}$. -/
theorem newtonPoly_whitneyConv {R : Type*} [CommRing R] {c d : ℕ → R}
    (hc0 : c 0 = 1) (hd0 : d 0 = 1) (i : ℕ) :
    newtonPoly (whitneyConv c d) i = newtonPoly c i + newtonPoly d i := by
  have hcd0 : whitneyConv c d 0 = 1 := by rw [whitneyConv_zero, hc0, hd0, mul_one]
  have hu0 : signedSeq (whitneyConv c d) 0 = 1 := by simp [signedSeq, hcd0]
  refine eq_of_whitneyConv_eq_left (f := newtonPoly (whitneyConv c d))
    (g := fun m => newtonPoly c m + newtonPoly d m) hu0 fun k _ => ?_
  rw [whitneyConv_signedSeq_newtonPoly hcd0 k, whitneyConv_add_right,
    whitneyConv_signed_factor hc0 d k]
  have hcomm : whitneyConv c d = whitneyConv d c := funext (whitneyConv_comm c d)
  have hright : whitneyConv (signedSeq (whitneyConv c d)) (newtonPoly d) k =
      -whitneyConv (signedSeq c) (derivSeq (signedSeq d)) k := by
    rw [hcomm, whitneyConv_signed_factor hd0 c k, whitneyConv_comm]
  have hleib : derivSeq (signedSeq (whitneyConv c d)) k =
      whitneyConv (derivSeq (signedSeq c)) (signedSeq d) k +
        whitneyConv (signedSeq c) (derivSeq (signedSeq d)) k := by
    rw [show signedSeq (whitneyConv c d) = whitneyConv (signedSeq c) (signedSeq d) from
      funext (signedSeq_whitneyConv c d), derivSeq_whitneyConv]
  rw [hright, hleib]
  ring
/-- Rank-one split line-bundle Chern sequence $(1, t, 0, 0, \dots)$ with first Chern root $t$. -/
def lineChernSeq {R : Type*} [CommRing R] (t : R) : ℕ → R
  | 0 => 1
  | 1 => t
  | _ + 2 => 0
/-- Degree-zero normalization of `lineChernSeq`. -/
@[scoped simp]
theorem lineChernSeq_zero {R : Type*} [CommRing R] (t : R) : lineChernSeq t 0 = 1 := rfl
/-- Splitting-principle base case: $N_i(1, t, 0, \dots) = t^i$ for all $i \ge 1$. -/
theorem newtonPoly_lineChernSeq {R : Type*} [CommRing R] (t : R) {i : ℕ} (hi : 1 ≤ i) :
    newtonPoly (lineChernSeq t) i = t ^ i := by
  induction i using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_lt_of_le hi with rfl | hn2
    · rw [newtonPoly_one]
      simp [lineChernSeq]
    · rw [newtonPoly_rec (lineChernSeq t) hi]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hn2)
      have hc_top : lineChernSeq t (m + 2) = 0 := rfl
      rw [hc_top, mul_zero, zero_add, Finset.sum_eq_single 1]
      · rw [ih (m + 2 - 1) (by omega) (by omega)]
        simp only [Nat.sub_self, pow_zero, one_mul, lineChernSeq,
          show m + 2 - 1 = m + 1 by omega, pow_succ']
      · intro a ha _
        rcases Finset.mem_Ico.mp ha with ⟨ha_ge, _⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ a by omega)
        have hck : lineChernSeq t (k + 2) = 0 := rfl
        rw [hck, mul_zero, zero_mul]
      · exact fun h1 => (h1 (Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩)).elim
/-- Elementary symmetric Chern sequence $\sigma_a(x) = \sum_{|S| = a} \prod_{j \in S} x_j$. -/
def elemChern {R : Type*} [CommRing R] {r : ℕ} (x : Fin r → R) (a : ℕ) : R :=
  ∑ s ∈ Finset.powersetCard a Finset.univ, ∏ j ∈ s, x j
/-- Vieta identification of `elemChern x a` with $[X^a] \prod_{j=0}^{r-1} (1 + x_j X)$. -/
theorem coeff_prod_one_add_eq_elemChern {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin r → R) (a : ℕ) :
    (∏ j : Fin r, (1 + Polynomial.C (x j) * Polynomial.X)).coeff a = elemChern x a := by
  rw [Finset.prod_one_add, Polynomial.finsetSum_coeff, elemChern, Finset.powersetCard_eq_filter]
  simp only [Finset.prod_mul_distrib, ← map_prod Polynomial.C, Finset.prod_const,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext s
  simp [eq_comm]
/-- Degree-zero normalization $\sigma_0(x) = 1$. -/
@[scoped simp]
theorem elemChern_zero {R : Type*} [CommRing R] {r : ℕ} (x : Fin r → R) : elemChern x 0 = 1 := by
  simp [elemChern]
/-- Degree-one trace identity $\sigma_1(x) = \sum_{j=0}^{r-1} x_j$. -/
theorem elemChern_one {R : Type*} [CommRing R] {r : ℕ} (x : Fin r → R) :
    elemChern x 1 = ∑ j : Fin r, x j := by simp [elemChern, Finset.powersetCard_one]
/-- Top-degree determinant identity $\sigma_r(x) = \prod_{j=0}^{r-1} x_j$. -/
theorem elemChern_self {R : Type*} [CommRing R] {r : ℕ} (x : Fin r → R) :
    elemChern x r = ∏ j : Fin r, x j := by
  have hp : Finset.powersetCard r (Finset.univ : Finset (Fin r)) = {Finset.univ} := by
    simpa [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin r))
  rw [elemChern, hp, Finset.sum_singleton]
/-- Rank-vanishing above $r$: $\sigma_a(x) = 0$ whenever $r < a$. -/
theorem elemChern_eq_zero_of_lt {R : Type*} [CommRing R] {r a : ℕ} (x : Fin r → R) (ha : r < a) :
    elemChern x a = 0 := by
  rw [elemChern, Finset.powersetCard_eq_empty.mpr (by simpa using ha), Finset.sum_empty]
/-- Splitting off $x_0$ factors `elemChern x` as `whitneyConv (lineChernSeq (x 0))` of the tail. -/
theorem elemChern_succ_eq_whitneyConv {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin (r + 1) → R) (a : ℕ) :
    elemChern x a = whitneyConv (lineChernSeq (x 0)) (elemChern (Fin.tail x)) a := by
  rw [← coeff_prod_one_add_eq_elemChern, Fin.prod_univ_succ, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, whitneyConv]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp
  change (1 + Polynomial.C (x 0) * Polynomial.X).coeff k *
      (∏ i : Fin r, (1 + Polynomial.C (Fin.tail x i) * Polynomial.X)).coeff (a - k) =
    lineChernSeq (x 0) k * elemChern (Fin.tail x) (a - k)
  rw [coeff_prod_one_add_eq_elemChern (Fin.tail x) (a - k)]
  congr 1
  rcases k with _ | _ | m
  · simp [lineChernSeq]
  · simp [lineChernSeq, Polynomial.coeff_one]
  · rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega),
      Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right_iff.mpr (by omega),
      mul_zero, add_zero]
    rfl
/-- **Formal Root Power-Sum Theorem** (Girard–Newton–Soulé–Weibel): for $x : \mathrm{Fin}\,r \to R$
over any commutative ring $R$ and $i \ge 1$, $N_i(\sigma_\bullet(x)) = \sum_{j=0}^{r-1} x_j^i$. -/
theorem newtonPoly_elemChern {R : Type*} [CommRing R] {r : ℕ} (x : Fin r → R)
    {i : ℕ} (hi : 1 ≤ i) : newtonPoly (elemChern x) i = ∑ j : Fin r, x j ^ i := by
  induction r with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [← newtonPoly_unitChernSeq (R := R) i]
    refine newtonPoly_congr fun a ha1 _ => ?_
    rw [elemChern_eq_zero_of_lt x (by omega)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha1
    rfl
  | succ r ih =>
    have hconv : elemChern x = whitneyConv (lineChernSeq (x 0)) (elemChern (Fin.tail x)) :=
      funext (elemChern_succ_eq_whitneyConv x)
    rw [hconv, newtonPoly_whitneyConv (lineChernSeq_zero (x 0)) (elemChern_zero (Fin.tail x)) i,
      newtonPoly_lineChernSeq (x 0) hi, ih (Fin.tail x), Fin.sum_univ_succ]
    rfl
/-- Concrete two-root split family $(2, -3) : \mathrm{Fin}\,2 \to \mathbb{Z}$. -/
def splitRootPair : Fin 2 → ℤ := ![2, -3]
/-- Ground verification of `elemChern` and `newtonPoly_elemChern` on `splitRootPair` ($i \le 4$). -/
theorem newtonPoly_elemChern_splitRootPair :
    newtonPoly (elemChern splitRootPair) 1 = -1 ∧
      newtonPoly (elemChern splitRootPair) 2 = 13 ∧
      newtonPoly (elemChern splitRootPair) 3 = -19 ∧
      newtonPoly (elemChern splitRootPair) 4 = 97 := by
  rw [newtonPoly_elemChern splitRootPair (by omega), newtonPoly_elemChern splitRootPair (by omega),
    newtonPoly_elemChern splitRootPair (by omega), newtonPoly_elemChern splitRootPair (by omega)]
  simp [splitRootPair, Fin.sum_univ_two]

end WhitneyConvolutionAndFormalRoots

section CupProductAndPrimitiveVanishing

/-- Algebraic $K$-theory homotopy degree $m = 2i - k$ at weight $i$ and cohomological degree $k$. -/
def homotopyDeg (i k : ℕ) : ℕ := 2 * i - k
/-- In the Borel–Soulé range $i \ge 2$ and $k \le 2$, one has $m = 2i - k \ge 2$. -/
theorem two_le_homotopyDeg {i k : ℕ} (hi : 2 ≤ i) (hk : k ≤ 2) : 2 ≤ homotopyDeg i k := by
  unfold homotopyDeg
  omega
/-- For $k = 1$ and $i \ge 2$, the odd $K$-group index satisfies $2i - 1 \ge 3$. -/
theorem three_le_homotopyDeg_deg_one {i : ℕ} (hi : 2 ≤ i) : 3 ≤ homotopyDeg i 1 := by
  unfold homotopyDeg
  omega
/-- For $k = 2$ and $i \ge 1$, the even $K$-group index factors as $2i - 2 = 2(i - 1)$. -/
theorem homotopyDeg_deg_two {i : ℕ} (hi : 1 ≤ i) : homotopyDeg i 2 = 2 * (i - 1) := by
  unfold homotopyDeg
  omega
/-- Primitive vanishing collapse over a commutative ring ($i \ge 1$): if $c_a = 0$ for all
$1 \le a < i$, then $N_i(c) = (-1)^{i-1} i \, c_i$. -/
theorem newtonPoly_eq_of_primitive {R : Type*} [CommRing R] (c : ℕ → R) {i : ℕ}
    (hi : 1 ≤ i) (hprim : ∀ a : ℕ, 1 ≤ a → a < i → c a = 0) :
    newtonPoly c i = (-1 : R) ^ (i - 1) * (i : R) * c i := by
  rw [newtonPoly_rec c hi]
  have hsum : (∑ a ∈ Finset.Ico 1 i, (-1 : R) ^ (a - 1) * c a * newtonPoly c (i - a)) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    rcases Finset.mem_Ico.mp ha with ⟨ha1, hai⟩
    rw [hprim a ha1 hai, mul_zero, zero_mul]
  rw [hsum, add_zero]
/-- Square-zero product vanishing collapse ($i \ge 2$): if $c_a c_b = 0$ for all $1 \le a, b < i$,
then $N_i(c) = (-1)^{i-1} i \, c_i$. -/
theorem newtonPoly_eq_of_mul_zero {R : Type*} [CommRing R] (c : ℕ → R) {i : ℕ} (hi : 2 ≤ i)
    (hmul : ∀ a b : ℕ, 1 ≤ a → a < i → 1 ≤ b → b < i → c a * c b = 0) :
    newtonPoly c i = (-1 : R) ^ (i - 1) * (i : R) * c i := by
  suffices h : ∀ j : ℕ, 1 ≤ j → j ≤ i → newtonPoly c j = (-1 : R) ^ (j - 1) * (j : R) * c j from
    h i (by omega) (le_refl i)
  intro j hj1 hji
  induction j using Nat.strongRecOn with
  | ind m ih =>
    rw [newtonPoly_rec c hj1]
    have hsum : (∑ a ∈ Finset.Ico 1 m, (-1 : R) ^ (a - 1) * c a * newtonPoly c (m - a)) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rcases Finset.mem_Ico.mp ha with ⟨ha1, ham⟩
      rw [ih (m - a) (by omega) (by omega) (by omega)]
      have hprod : c a * c (m - a) = 0 := hmul a (m - a) ha1 (by omega) (by omega) (by omega)
      calc (-1 : R) ^ (a - 1) * c a * ((-1 : R) ^ (m - a - 1) * ((m - a : ℕ) : R) * c (m - a))
        _ = (-1 : R) ^ (a - 1) * (-1 : R) ^ (m - a - 1) * ((m - a : ℕ) : R) *
              (c a * c (m - a)) := by ring
        _ = 0 := by rw [hprod, mul_zero]
    rw [hsum, add_zero]
/-- Recursive Newton operator `cupNewton` on an $R$-module `CohMod` with bilinear `cupProd`. -/
def cupNewton {R CohMod : Type*} [CommRing R] [AddCommGroup CohMod] [Module R CohMod]
    (cupProd : CohMod →ₗ[R] CohMod →ₗ[R] CohMod) (c : ℕ → CohMod) : ℕ → CohMod
  | 0 => 0
  | i + 1 =>
      ((-1 : R) ^ i * ((i + 1 : ℕ) : R)) • c (i + 1) +
        ∑ a ∈ (Finset.Ico 1 (i + 1)).attach,
          ((-1 : R) ^ (a.1 - 1)) • cupProd (c a.1) (cupNewton cupProd c (i + 1 - a.1))
  termination_by i => i
  decreasing_by
    have ha : 1 ≤ a.1 := (Finset.mem_Ico.mp a.2).1
    omega
/-- Weight-zero normalization of `cupNewton`. -/
@[scoped simp]
theorem cupNewton_zero {R CohMod : Type*} [CommRing R] [AddCommGroup CohMod] [Module R CohMod]
    (cupProd : CohMod →ₗ[R] CohMod →ₗ[R] CohMod) (c : ℕ → CohMod) :
    cupNewton cupProd c 0 = 0 := by rw [cupNewton]
/-- Positive-weight recurrence for `cupNewton` ($i \ge 1$). -/
theorem cupNewton_rec {R CohMod : Type*} [CommRing R] [AddCommGroup CohMod] [Module R CohMod]
    (cupProd : CohMod →ₗ[R] CohMod →ₗ[R] CohMod) (c : ℕ → CohMod) {i : ℕ} (hi : 1 ≤ i) :
    cupNewton cupProd c i = ((-1 : R) ^ (i - 1) * (i : R)) • c i +
      ∑ a ∈ Finset.Ico 1 i, ((-1 : R) ^ (a - 1)) • cupProd (c a) (cupNewton cupProd c (i - a)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [show m + 1 - 1 = m by omega, cupNewton]
  congr 1
  simpa using Finset.sum_attach (Finset.Ico 1 (m + 1))
    (fun a => ((-1 : R) ^ (a - 1)) • cupProd (c a) (cupNewton cupProd c (m + 1 - a)))
/-- Closed weight-$1$ evaluation of `cupNewton`. -/
@[scoped simp]
theorem cupNewton_one {R CohMod : Type*} [CommRing R] [AddCommGroup CohMod] [Module R CohMod]
    (cupProd : CohMod →ₗ[R] CohMod →ₗ[R] CohMod) (c : ℕ → CohMod) :
    cupNewton cupProd c 1 = c 1 := by
  rw [cupNewton_rec cupProd c (le_refl 1)]
  simp
/-- Closed weight-$2$ evaluation of `cupNewton`: $N_2^{\cup}(c) = c_1 \cup c_1 - 2 c_2$. -/
theorem cupNewton_two {R CohMod : Type*} [CommRing R] [AddCommGroup CohMod] [Module R CohMod]
    (cupProd : CohMod →ₗ[R] CohMod →ₗ[R] CohMod) (c : ℕ → CohMod) :
    cupNewton cupProd c 2 = cupProd (c 1) (c 1) - (2 : R) • c 2 := by
  rw [cupNewton_rec cupProd c (by omega), Finset.sum_Ico_succ_top (le_refl 1), Finset.Ico_self,
    Finset.sum_empty, zero_add, show 2 - 1 = 1 by rfl, Nat.sub_self, pow_zero, one_smul,
    cupNewton_one, pow_one, Nat.cast_ofNat, neg_one_mul, neg_smul, sub_eq_neg_add]
/-- Functoriality of `cupNewton` along a module homomorphism intertwining two cup pairings. -/
theorem map_cupNewton {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (cup₁ : M₁ →ₗ[R] M₁ →ₗ[R] M₁) (cup₂ : M₂ →ₗ[R] M₂ →ₗ[R] M₂)
    (φ : M₁ →ₗ[R] M₂) (hφ : ∀ u v : M₁, φ (cup₁ u v) = cup₂ (φ u) (φ v))
    (c : ℕ → M₁) (i : ℕ) : φ (cupNewton cup₁ c i) = cupNewton cup₂ (φ ∘ c) i := by
  induction i using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [cupNewton_rec cup₁ c hn, cupNewton_rec cup₂ (φ ∘ c) hn, map_add, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rcases Finset.mem_Ico.mp ha with ⟨ha1, _⟩
      rw [map_smul, hφ, Function.comp_apply, ih (n - a) (by omega)]
/-- Over `CohMod = R` with `LinearMap.mul R R`, `cupNewton` equals `newtonPoly`. -/
theorem cupNewton_mul_eq_newtonPoly {R : Type*} [CommRing R] (c : ℕ → R) (i : ℕ) :
    cupNewton (LinearMap.mul R R) c i = newtonPoly c i := by
  induction i using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [cupNewton_zero, newtonPoly_zero]
    · rw [cupNewton_rec (LinearMap.mul R R) c hn, newtonPoly_rec c hn]
      simp only [LinearMap.mul_apply', smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rcases Finset.mem_Ico.mp ha with ⟨ha1, _⟩
      rw [ih (n - a) (by omega), mul_assoc]
/-- Suspension cup-vanishing collapse: if `cupProd = 0`, `cupNewton` equals $(-1)^{i-1} i c_i$. -/
theorem cupNewton_eq_of_cup_zero {R CohMod : Type*} [CommRing R] [AddCommGroup CohMod]
    [Module R CohMod] (cupProd : CohMod →ₗ[R] CohMod →ₗ[R] CohMod) (c : ℕ → CohMod)
    {i : ℕ} (hi : 1 ≤ i) (hcup : ∀ u v : CohMod, cupProd u v = 0) :
    cupNewton cupProd c i = ((-1 : R) ^ (i - 1) * (i : R)) • c i := by
  rw [cupNewton_rec cupProd c hi]
  have hsum : (∑ a ∈ Finset.Ico 1 i,
      ((-1 : R) ^ (a - 1)) • cupProd (c a) (cupNewton cupProd c (i - a))) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hcup, smul_zero]
  rw [hsum, add_zero]
/-- Primitive class collapse for `cupNewton` under $c_a = 0$ ($1 \le a < i$). -/
theorem cupNewton_eq_of_primitive {R CohMod : Type*} [CommRing R] [AddCommGroup CohMod]
    [Module R CohMod] (cupProd : CohMod →ₗ[R] CohMod →ₗ[R] CohMod) (c : ℕ → CohMod)
    {i : ℕ} (hi : 1 ≤ i) (hprim : ∀ a : ℕ, 1 ≤ a → a < i → c a = 0) :
    cupNewton cupProd c i = ((-1 : R) ^ (i - 1) * (i : R)) • c i := by
  rw [cupNewton_rec cupProd c hi]
  have hsum : (∑ a ∈ Finset.Ico 1 i,
      ((-1 : R) ^ (a - 1)) • cupProd (c a) (cupNewton cupProd c (i - a))) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    rcases Finset.mem_Ico.mp ha with ⟨ha1, hai⟩
    rw [hprim a ha1 hai, map_zero, LinearMap.zero_apply, smul_zero]
  rw [hsum, add_zero]
/-- Integral factorial-scaled reduction on primitive classes in a commutative ring ($i \ge 2$). -/
theorem factorial_smul_ch_eq_of_primitive {R KMod : Type*} [CommRing R]
    [AddCommGroup KMod] [Module R KMod] (cMap : ℕ → (KMod →ₗ[R] R)) (chMap : KMod →ₗ[R] R)
    {i : ℕ} (hi : 2 ≤ i) (x : KMod)
    (hnewton : (Nat.factorial i : R) • chMap x = newtonPoly (fun a => cMap a x) i)
    (hprim : ∀ a : ℕ, 1 ≤ a → a < i → cMap a x = 0) :
    (Nat.factorial i : R) • chMap x = (-1 : R) ^ (i - 1) • ((i : R) • cMap i x) := by
  rw [hnewton, newtonPoly_eq_of_primitive (fun a => cMap a x) (by omega) hprim]
  simp only [smul_eq_mul, mul_assoc]
/-- Factorial-scaled reduction on cohomology modules with vanishing cup product ($i \ge 2$). -/
theorem factorial_smul_ch_eq_of_cup_zero {R KMod CohMod : Type*} [CommRing R]
    [AddCommGroup KMod] [Module R KMod] [AddCommGroup CohMod] [Module R CohMod]
    (cupProd : CohMod →ₗ[R] CohMod →ₗ[R] CohMod)
    (cMap : ℕ → (KMod →ₗ[R] CohMod)) (chMap : KMod →ₗ[R] CohMod) {i : ℕ} (hi : 2 ≤ i) (x : KMod)
    (hnewton : (Nat.factorial i : R) • chMap x = cupNewton cupProd (fun a => cMap a x) i)
    (hcup : ∀ u v : CohMod, cupProd u v = 0) :
    (Nat.factorial i : R) • chMap x = (-1 : R) ^ (i - 1) • ((i : R) • cMap i x) := by
  rw [hnewton, cupNewton_eq_of_cup_zero cupProd (fun a => cMap a x) (by omega) hcup, mul_smul]
/-- Data-carrying higher Chern and cup-product system between $R$-modules `KMod` and `CohMod`. -/
structure EtaleCupSys (R KMod CohMod : Type*) [CommRing R]
    [AddCommGroup KMod] [Module R KMod] [AddCommGroup CohMod] [Module R CohMod] where
  /-- Target Borel–Soulé Tate twist weight $i$. -/
  weight : ℕ
  /-- Étale cohomological degree $k$. -/
  cohomDeg : ℕ
  /-- Graded higher Chern homomorphisms $c_{a,k} : \mathrm{KMod} \to \mathrm{CohMod}$. -/
  chernMap : ℕ → (KMod →ₗ[R] CohMod)
  /-- Bilinear positive-degree cup-product pairing on `CohMod`. -/
  cupPair : CohMod →ₗ[R] CohMod →ₗ[R] CohMod
  /-- Integral factorial-scaled Chern character $i! \, \mathrm{ch}_{i,k}$. -/
  scaledChMap : KMod →ₗ[R] CohMod
/-- Gillet–Soulé admissibility predicate on an `EtaleCupSys` ($i \ge 2$, $k \in \{1, 2\}$). -/
def IsGilletSys {R KMod CohMod : Type*} [CommRing R] [AddCommGroup KMod] [Module R KMod]
    [AddCommGroup CohMod] [Module R CohMod] (S : EtaleCupSys R KMod CohMod) : Prop :=
  2 ≤ S.weight ∧ 1 ≤ S.cohomDeg ∧ S.cohomDeg ≤ 2 ∧ S.chernMap 0 = 0 ∧
    (∀ u v : CohMod, S.cupPair u v = 0) ∧
    (∀ x : KMod, S.scaledChMap x = cupNewton S.cupPair (fun a => S.chernMap a x) S.weight)
/-- Every admissible `IsGilletSys` sits in positive homotopy degree $2i - k \ge 2$. -/
theorem IsGilletSys.two_le_homotopyDeg {R KMod CohMod : Type*} [CommRing R]
    [AddCommGroup KMod] [Module R KMod] [AddCommGroup CohMod] [Module R CohMod]
    {S : EtaleCupSys R KMod CohMod} (hS : IsGilletSys S) :
    2 ≤ homotopyDeg S.weight S.cohomDeg :=
  NewtonChernFormula.two_le_homotopyDeg hS.1 hS.2.2.1
/-- On any `IsGilletSys`, `scaledChMap` collapses to $(-1)^{i-1} i \, c_{i,k}$. -/
theorem IsGilletSys.scaledChMap_eq_smul {R KMod CohMod : Type*} [CommRing R]
    [AddCommGroup KMod] [Module R KMod] [AddCommGroup CohMod] [Module R CohMod]
    {S : EtaleCupSys R KMod CohMod} (hS : IsGilletSys S) (x : KMod) :
    S.scaledChMap x = ((-1 : R) ^ (S.weight - 1) * (S.weight : R)) • S.chernMap S.weight x := by
  rcases hS with ⟨hi, _, _, _, hcup, hnewt⟩
  rw [hnewt x, cupNewton_eq_of_cup_zero S.cupPair (fun a => S.chernMap a x) (by omega) hcup]
/-- Explicit $2 \times 2$ $R$-linear operator $(u, v) \mapsto (a u + b v, c u + d v)$ on $R^2$. -/
def matTwoLin {R : Type*} [CommRing R] (a b c d : R) : (R × R) →ₗ[R] (R × R) :=
  LinearMap.prod
    (a • LinearMap.fst R R R + b • LinearMap.snd R R R)
    (c • LinearMap.fst R R R + d • LinearMap.snd R R R)
/-- Coordinate evaluation of `matTwoLin`. -/
@[scoped simp]
theorem matTwoLin_apply {R : Type*} [CommRing R] (a b c d : R) (p : R × R) :
    matTwoLin a b c d p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := rfl
/-- Scalar multiplication of `matTwoLin` scales all four matrix entries. -/
theorem smul_matTwoLin {R : Type*} [CommRing R] (r a b c d : R) :
    r • matTwoLin a b c d = matTwoLin (r * a) (r * b) (r * c) (r * d) := by
  ext
  · simp [matTwoLin_apply]
  · simp [matTwoLin_apply]
  · simp [matTwoLin_apply]
  · simp [matTwoLin_apply]
/-- Whenever an off-diagonal entry $b \ne 0$, `matTwoLin a b c d` is genuinely non-scalar. -/
theorem matTwoLin_nonscalar {R : Type*} [CommRing R] {a b c d : R} (hb : b ≠ 0) (s : R) :
    ∃ v : R × R, matTwoLin a b c d v ≠ s • v := by
  refine ⟨(0, 1), fun h => hb ?_⟩
  have heval := congrArg Prod.fst h
  simpa [matTwoLin_apply] using heval
/-- Asymmetric bilinear pairing $(u, v) \mapsto (u_1 v_1 + u_2 v_2, u_1 v_2)$ on $R \times R$. -/
def asymCupPair {R : Type*} [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  (LinearMap.fst R R R).smulRight (matTwoLin 1 0 0 1) +
    (LinearMap.snd R R R).smulRight (matTwoLin 0 1 0 0)
/-- Evaluation of `asymCupPair` on pairs in $R \times R$. -/
@[scoped simp]
theorem asymCupPair_apply {R : Type*} [CommRing R] (u v : R × R) :
    asymCupPair u v = (u.1 * v.1 + u.2 * v.2, u.1 * v.2) := by
  ext
  · simp [asymCupPair]
  · simp [asymCupPair]
/-- Ground producer 1 for `EtaleCupSys` over $\mathbb{Z}^2$ at bidegree $(i, k) = (2, 1)$. -/
def intGilletSysTwo : EtaleCupSys ℤ (ℤ × ℤ) (ℤ × ℤ) where
  weight := 2
  cohomDeg := 1
  chernMap a := if a = 1 then matTwoLin 1 (-1) 2 1 else if a = 2 then matTwoLin 2 1 1 3 else 0
  cupPair := 0
  scaledChMap := matTwoLin (-4) (-2) (-2) (-6)
/-- Ground producer 2 for `EtaleCupSys` over $\mathbb{Z}^2$ at bidegree $(i, k) = (3, 2)$. -/
def intGilletSysThree : EtaleCupSys ℤ (ℤ × ℤ) (ℤ × ℤ) where
  weight := 3
  cohomDeg := 2
  chernMap a := if a = 1 then matTwoLin 1 2 (-1) 1 else if a = 2 then matTwoLin 0 1 1 2
    else if a = 3 then matTwoLin 3 2 1 4 else 0
  cupPair := 0
  scaledChMap := matTwoLin 9 6 3 12
/-- Closed ground verification of `intGilletSysTwo` on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem isGilletSys_intGilletSysTwo :
    IsGilletSys intGilletSysTwo ∧ intGilletSysTwo.chernMap 1 (1, 1) = (0, 3) ∧
      intGilletSysTwo.scaledChMap (1, 1) = (-6, -8) ∧
      ∀ s : ℤ, ∃ v, intGilletSysTwo.chernMap 2 v ≠ s • v := by
  refine ⟨?_, by norm_num [intGilletSysTwo, matTwoLin_apply],
    by norm_num [intGilletSysTwo, matTwoLin_apply], fun s => matTwoLin_nonscalar one_ne_zero s⟩
  dsimp [IsGilletSys, intGilletSysTwo]
  refine ⟨by omega, by omega, by omega, rfl, fun _ _ => rfl, fun x => ?_⟩
  rw [cupNewton_eq_of_cup_zero 0 _ (by omega) (fun _ _ => rfl)]
  ext
  · dsimp
    ring
  · dsimp
    ring
/-- Closed ground verification of `intGilletSysThree` on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem isGilletSys_intGilletSysThree :
    IsGilletSys intGilletSysThree ∧ intGilletSysThree.scaledChMap (1, 1) = (15, 15) ∧
      ∀ s : ℤ, ∃ v, intGilletSysThree.chernMap 3 v ≠ s • v := by
  refine ⟨?_, by norm_num [intGilletSysThree, matTwoLin_apply],
    fun s => matTwoLin_nonscalar (by omega) s⟩
  dsimp [IsGilletSys, intGilletSysThree]
  refine ⟨by omega, by omega, by omega, rfl, fun _ _ => rfl, fun x => ?_⟩
  rw [cupNewton_eq_of_cup_zero 0 _ (by omega) (fun _ _ => rfl)]
  ext
  · dsimp
    ring
  · dsimp
    ring
/-- Direct Gillet admissibility of `intGilletSysTwo`. -/
theorem isGilletSys_two : IsGilletSys intGilletSysTwo :=
  isGilletSys_intGilletSysTwo.1
/-- Counterexample system on $\mathbb{Z}^2$ with non-vanishing cup product `asymCupPair`. -/
def nonZeroCupSys : EtaleCupSys ℤ (ℤ × ℤ) (ℤ × ℤ) where
  weight := 2
  cohomDeg := 1
  chernMap a := if a = 1 then matTwoLin 2 1 1 3 else if a = 2 then matTwoLin 1 2 2 1 else 0
  cupPair := asymCupPair
  scaledChMap := matTwoLin (-2) (-4) (-4) (-2)
/-- Sharpness of cup-vanishing: `nonZeroCupSys` fails `IsGilletSys` with $(19, 6) \ne (-6, -6)$. -/
theorem not_isGilletSys_nonZeroCupSys :
    ¬ IsGilletSys nonZeroCupSys ∧
      cupNewton nonZeroCupSys.cupPair (fun a => nonZeroCupSys.chernMap a (1, 1)) 2 = (19, 6) ∧
      ((-1 : ℤ) ^ 1 * 2) • nonZeroCupSys.chernMap 2 (1, 1) = (-6, -6) := by
  refine ⟨?_, ?_, by norm_num [nonZeroCupSys, matTwoLin_apply]⟩
  · intro hS
    have hcup := congrArg Prod.fst (hS.2.2.2.2.1 (1, 0) (1, 0))
    norm_num [nonZeroCupSys, asymCupPair_apply] at hcup
  · rw [cupNewton_two]
    norm_num [nonZeroCupSys, asymCupPair_apply, matTwoLin_apply]

end CupProductAndPrimitiveVanishing

section ArithmeticTorsionChernSystems

/-- Scoped `Fact` instance witnessing primality of the odd prime $\ell = 3$. -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by norm_num⟩
/-- Scoped `Fact` instance witnessing primality of the odd prime $\ell = 5$. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩
/-- Scoped `Fact` instance witnessing primality of the odd prime $\ell = 7$. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
/-- Borel's rational rank invariant for $K_{2i-1}(\mathcal{O}_F)$ ($i \ge 2$) of a number field
$F$: equal to $r_1 + r_2$ for odd weights $i$, and equal to $r_2$ for even weights $i$. -/
noncomputable def borelOddRank (F : Type*) [Field F] [NumberField F] (i : ℕ) : ℕ :=
  if i % 2 = 1 then
    NumberField.InfinitePlace.nrRealPlaces F + NumberField.InfinitePlace.nrComplexPlaces F
  else
    NumberField.InfinitePlace.nrComplexPlaces F
/-- Adjacent odd and even Borel ranks sum to $[F : \mathbb{Q}]$. -/
theorem borelOddRank_odd_add_even_eq_finrank (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    borelOddRank F (2 * m + 1) + borelOddRank F (2 * m + 2) = Module.finrank ℚ F ∧
      Module.finrank ℤ (NumberField.RingOfIntegers F) = Module.finrank ℚ F := by
  refine ⟨?_, NumberField.RingOfIntegers.rank F⟩
  unfold borelOddRank
  rw [ite_eq_left_iff.mpr (fun h => absurd (by omega : (2 * m + 1) % 2 = 1) h),
    ite_eq_right_iff.mpr (fun h => absurd h (by omega)), add_assoc, ← two_mul,
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank]
/-- Over $F = \mathbb{Q}$, `borelOddRank` equals $0$ at weight $2$ and $1$ at weight $3$. -/
theorem borelOddRank_rat_two_and_three : borelOddRank ℚ 2 = 0 ∧ borelOddRank ℚ 3 = 1 := by
  have hdeg : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hr1 := NumberField.InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one hdeg
  have hr2 := NumberField.InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one hdeg
  unfold borelOddRank
  rw [hr1, hr2]
  norm_num
/-- Every positive integer $1 \le a < \ell$ is coprime to $\ell^r$ for a prime $\ell$. -/
theorem nat_coprime_prime_pow_of_lt {l : ℕ} [Fact (Nat.Prime l)] {a : ℕ}
    (ha1 : 1 ≤ a) (hal : a < l) (r : ℕ) : Nat.Coprime a (l ^ r) := by
  have hprime : Nat.Prime l := Fact.out
  refine ((hprime.coprime_iff_not_dvd.mpr fun hdiv => ?_).symm).pow_right r
  have hle : l ≤ a := Nat.le_of_dvd (by omega) hdiv
  omega
/-- For any prime $\ell$ and $n < \ell$, $n!$ is coprime to $\ell^r$. -/
theorem nat_factorial_coprime_prime_pow {l : ℕ} [Fact (Nat.Prime l)] {n : ℕ}
    (hnl : n < l) (r : ℕ) : Nat.Coprime (Nat.factorial n) (l ^ r) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ]
    exact (nat_coprime_prime_pow_of_lt (by omega) hnl r).mul_left (ih (by omega))
/-- For a prime $\ell$ and $1 \le a < \ell$, $(a : \mathbb{Z}/\ell^r\mathbb{Z})$ is a unit. -/
theorem isUnit_cast_zmod_of_lt_prime {l : ℕ} [Fact (Nat.Prime l)] {a : ℕ}
    (ha1 : 1 ≤ a) (hal : a < l) (r : ℕ) : IsUnit (a : ZMod (l ^ r)) :=
  (ZMod.isUnit_iff_coprime a (l ^ r)).mpr (nat_coprime_prime_pow_of_lt ha1 hal r)
/-- For a prime $\ell$ and $n < \ell$, $(n! : \mathbb{Z}/\ell^r\mathbb{Z})$ is a unit. -/
theorem isUnit_factorial_cast_zmod {l : ℕ} [Fact (Nat.Prime l)] {n : ℕ}
    (hnl : n < l) (r : ℕ) : IsUnit (Nat.factorial n : ZMod (l ^ r)) :=
  (ZMod.isUnit_iff_coprime (Nat.factorial n) (l ^ r)).mpr (nat_factorial_coprime_prime_pow hnl r)
/-- Prime-threshold sharpness: at $i = \ell$, $(\ell! : \mathbb{Z}/\ell\mathbb{Z}) = 0$. -/
theorem factorial_prime_cast_zmod_eq_zero (l : ℕ) [NeZero l] : (Nat.factorial l : ZMod l) = 0 := by
  rw [← Nat.mul_factorial_pred (NeZero.ne l), Nat.cast_mul, ZMod.natCast_self, zero_mul]
/-- Non-vanishing of small positive natural casts in $\mathbb{Z}/m\mathbb{Z}$ ($1 \le a < m$). -/
theorem natCast_zmod_ne_zero_of_lt {m a : ℕ} (ha1 : 1 ≤ a) (ham : a < m) : (a : ZMod m) ≠ 0 := by
  intro h
  have hle : m ≤ a := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a m).mp h)
  omega
/-- Soulé's arithmetic torsion higher étale Chern system over a field $F$ at level $\ell^r$. -/
structure SouleTorsionSys (F : Type*) [Field F] (l r : ℕ)
    (KMod CohMod : Type*) [AddCommGroup KMod] [Module (ZMod (l ^ r)) KMod]
    [AddCommGroup CohMod] [Module (ZMod (l ^ r)) CohMod] where
  /-- Borel–Soulé Tate twist weight $i$. -/
  weight : ℕ
  /-- Étale cohomological degree $k \in \{1, 2\}$. -/
  cohomDeg : ℕ
  /-- Arithmetic symbol homomorphism from $\mathcal{O}_F$ into `KMod`. -/
  intSymb : NumberField.RingOfIntegers F →+ KMod
  /-- Higher torsion étale Chern homomorphisms $c_{a,k}$ over $\mathbb{Z}/\ell^r\mathbb{Z}$. -/
  chernMap : ℕ → (KMod →ₗ[ZMod (l ^ r)] CohMod)
  /-- Positive-degree étale cup-product pairing over $\mathbb{Z}/\ell^r\mathbb{Z}$. -/
  cupPair : CohMod →ₗ[ZMod (l ^ r)] CohMod →ₗ[ZMod (l ^ r)] CohMod
  /-- Unscaled torsion higher étale Chern character $\mathrm{ch}_{i,k}$. -/
  chMap : KMod →ₗ[ZMod (l ^ r)] CohMod
/-- Underlying `EtaleCupSys` of a `SouleTorsionSys` with `scaledChMap = (i!) • chMap`. -/
def SouleTorsionSys.toEtaleCupSys {F : Type*} [Field F] {l r : ℕ}
    {KMod CohMod : Type*} [AddCommGroup KMod] [Module (ZMod (l ^ r)) KMod]
    [AddCommGroup CohMod] [Module (ZMod (l ^ r)) CohMod]
    (S : SouleTorsionSys F l r KMod CohMod) : EtaleCupSys (ZMod (l ^ r)) KMod CohMod where
  weight := S.weight
  cohomDeg := S.cohomDeg
  chernMap := S.chernMap
  cupPair := S.cupPair
  scaledChMap := (Nat.factorial S.weight : ZMod (l ^ r)) • S.chMap
/-- Soulé torsion admissibility in the sub-prime window $2 \le i < \ell$ ($\ell \ge 3$). -/
def IsSouleTorsion {F : Type*} [Field F] {l r : ℕ}
    {KMod CohMod : Type*} [AddCommGroup KMod] [Module (ZMod (l ^ r)) KMod]
    [AddCommGroup CohMod] [Module (ZMod (l ^ r)) CohMod]
    (S : SouleTorsionSys F l r KMod CohMod) : Prop :=
  3 ≤ l ∧ 1 ≤ r ∧ 2 ≤ S.weight ∧ S.weight < l ∧ 1 ≤ S.cohomDeg ∧ S.cohomDeg ≤ 2 ∧
    S.intSymb 1 ≠ 0 ∧ S.chernMap 0 = 0 ∧ (∀ u v : CohMod, S.cupPair u v = 0) ∧
    (∀ x : KMod, (Nat.factorial S.weight : ZMod (l ^ r)) • S.chMap x =
      cupNewton S.cupPair (fun a => S.chernMap a x) S.weight)
/-- Every `IsSouleTorsion` package induces an admissible `IsGilletSys` via `toEtaleCupSys`. -/
theorem IsSouleTorsion.isGilletSys {F : Type*} [Field F] {l r : ℕ}
    {KMod CohMod : Type*} [AddCommGroup KMod] [Module (ZMod (l ^ r)) KMod]
    [AddCommGroup CohMod] [Module (ZMod (l ^ r)) CohMod]
    {S : SouleTorsionSys F l r KMod CohMod} (hS : IsSouleTorsion S) :
    IsGilletSys S.toEtaleCupSys := by
  rcases hS with ⟨_, _, hi, _, hk1, hk2, _, hc0, hcup, hnewt⟩
  exact ⟨hi, hk1, hk2, hc0, hcup, hnewt⟩
/-- **Soulé's Sub-Prime Torsion Chern Character Formula** (Soulé 1979, Sec. II.1):
for an odd prime $\ell$ and $2 \le i < \ell$, both $i$ and $(i - 1)!$ are units modulo $\ell^r$,
giving $(i - 1)! \, \mathrm{ch}_{i,k} = (-1)^{i-1} c_{i,k}$ and mutual torsion inversion. -/
theorem IsSouleTorsion.torsion_transition {F : Type*} [Field F] {l r : ℕ} [Fact (Nat.Prime l)]
    {KMod CohMod : Type*} [AddCommGroup KMod] [Module (ZMod (l ^ r)) KMod]
    [AddCommGroup CohMod] [Module (ZMod (l ^ r)) CohMod]
    {S : SouleTorsionSys F l r KMod CohMod} (hS : IsSouleTorsion S) (x : KMod) :
    (Nat.factorial (S.weight - 1) : ZMod (l ^ r)) • S.chMap x =
        (-1 : ZMod (l ^ r)) ^ (S.weight - 1) • S.chernMap S.weight x ∧
      S.chernMap S.weight x = ((-1 : ZMod (l ^ r)) ^ (S.weight - 1) *
        (Nat.factorial (S.weight - 1) : ZMod (l ^ r))) • S.chMap x ∧
      S.chMap x = ((-1 : ZMod (l ^ r)) ^ (S.weight - 1) *
        Ring.inverse (Nat.factorial (S.weight - 1) : ZMod (l ^ r))) •
          S.chernMap S.weight x := by
  have hgil := hS.isGilletSys.scaledChMap_eq_smul x
  dsimp [SouleTorsionSys.toEtaleCupSys] at hgil
  rcases hS with ⟨_, _, hi, hil, _, _, _, _, _, _⟩
  have hfact : (Nat.factorial S.weight : ZMod (l ^ r)) =
      (S.weight : ZMod (l ^ r)) * (Nat.factorial (S.weight - 1) : ZMod (l ^ r)) := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
  rcases isUnit_cast_zmod_of_lt_prime (by omega) hil r with ⟨u, hu⟩
  have hpred : (Nat.factorial (S.weight - 1) : ZMod (l ^ r)) • S.chMap x =
      (-1 : ZMod (l ^ r)) ^ (S.weight - 1) • S.chernMap S.weight x := by
    rw [hfact, ← hu, mul_smul] at hgil
    have hrhs : ((-1 : ZMod (l ^ r)) ^ (S.weight - 1) * (u : ZMod (l ^ r))) •
        S.chernMap S.weight x = (u : ZMod (l ^ r)) •
          ((-1 : ZMod (l ^ r)) ^ (S.weight - 1) • S.chernMap S.weight x) := by
      rw [mul_comm, mul_smul]
    rw [hrhs] at hgil
    simpa [← mul_smul] using congrArg ((↑u⁻¹ : ZMod (l ^ r)) • ·) hgil
  have hsign : (-1 : ZMod (l ^ r)) ^ (S.weight - 1) * (-1 : ZMod (l ^ r)) ^ (S.weight - 1) = 1 := by
    rw [← pow_add, ← two_mul]
    exact Even.neg_one_pow ⟨S.weight - 1, two_mul (S.weight - 1)⟩
  have hc_eq : S.chernMap S.weight x = ((-1 : ZMod (l ^ r)) ^ (S.weight - 1) *
      (Nat.factorial (S.weight - 1) : ZMod (l ^ r))) • S.chMap x := by
    have hmul := congrArg ((-1 : ZMod (l ^ r)) ^ (S.weight - 1) • ·) hpred
    rw [← mul_smul, ← mul_smul, hsign, one_smul] at hmul
    exact hmul.symm
  have hinv : Ring.inverse (Nat.factorial (S.weight - 1) : ZMod (l ^ r)) *
      (Nat.factorial (S.weight - 1) : ZMod (l ^ r)) = 1 :=
    Ring.inverse_mul_cancel _ (isUnit_factorial_cast_zmod (by omega) r)
  have hch_eq : S.chMap x = ((-1 : ZMod (l ^ r)) ^ (S.weight - 1) *
      Ring.inverse (Nat.factorial (S.weight - 1) : ZMod (l ^ r))) • S.chernMap S.weight x := by
    have hmul := congrArg (Ring.inverse (Nat.factorial (S.weight - 1) : ZMod (l ^ r)) • ·) hpred
    rw [← mul_smul, hinv, one_smul, ← mul_smul, mul_comm] at hmul
    exact hmul
  exact ⟨hpred, hc_eq, hch_eq⟩
/-- Number-field degree compatibility on $\mathcal{O}_F$ at `S.intSymb 1`. -/
theorem IsSouleTorsion.finrank_smul_one {F : Type*} [Field F] [NumberField F]
    {l r : ℕ} [Fact (Nat.Prime l)] {KMod CohMod : Type*} [AddCommGroup KMod]
    [Module (ZMod (l ^ r)) KMod] [AddCommGroup CohMod] [Module (ZMod (l ^ r)) CohMod]
    {S : SouleTorsionSys F l r KMod CohMod} (hS : IsSouleTorsion S) :
    (Module.finrank ℤ (NumberField.RingOfIntegers F) : ZMod (l ^ r)) •
        S.chernMap S.weight (S.intSymb 1) =
      ((Module.finrank ℚ F : ZMod (l ^ r)) * (-1 : ZMod (l ^ r)) ^ (S.weight - 1) *
        (Nat.factorial (S.weight - 1) : ZMod (l ^ r))) • S.chMap (S.intSymb 1) := by
  rw [NumberField.RingOfIntegers.rank F, (hS.torsion_transition (S.intSymb 1)).2.1,
    ← mul_smul, mul_assoc]
/-- Additive symbol homomorphism $\mathcal{O}_{\mathbb{Q}} \to (\mathbb{Z}/m\mathbb{Z})^2$ sending
$x \mapsto (\bar{x}, 2\bar{x})$. -/
noncomputable def ratIntSymbMod (m : ℕ) :
    NumberField.RingOfIntegers ℚ →+ (ZMod m × ZMod m) where
  toFun x := ((NumberField.RingOfIntegers.equiv ℤ x : ZMod m),
    2 * (NumberField.RingOfIntegers.equiv ℤ x : ZMod m))
  map_zero' := by simp
  map_add' x y := by
    ext
    · simp
    · dsimp
      simp only [map_add, Int.cast_add]
      ring
/-- Evaluation of `ratIntSymbMod` on $1 \in \mathcal{O}_{\mathbb{Q}}$ gives $(1, 2)$. -/
@[scoped simp]
theorem ratIntSymbMod_one (m : ℕ) : ratIntSymbMod m 1 = (1, 2) := by simp [ratIntSymbMod]
/-- Ground `SouleTorsionSys` 1: $F = \mathbb{Q}$, $\ell = 3$, $r = 2$, $(i, k) = (2, 1)$. -/
noncomputable def souleModNineSys :
    SouleTorsionSys ℚ 3 2 (ZMod (3 ^ 2) × ZMod (3 ^ 2)) (ZMod (3 ^ 2) × ZMod (3 ^ 2)) where
  weight := 2
  cohomDeg := 1
  intSymb := ratIntSymbMod (3 ^ 2)
  chernMap a := if a = 1 then matTwoLin 1 3 2 1 else if a = 2 then matTwoLin 2 1 1 4 else 0
  cupPair := 0
  chMap := matTwoLin (-2) (-1) (-1) (-4)
/-- Ground `SouleTorsionSys` 2: $F = \mathbb{Q}$, $\ell = 5$, $r = 2$, $(i, k) = (3, 2)$. -/
noncomputable def souleModTwentyFiveSys :
    SouleTorsionSys ℚ 5 2 (ZMod (5 ^ 2) × ZMod (5 ^ 2)) (ZMod (5 ^ 2) × ZMod (5 ^ 2)) where
  weight := 3
  cohomDeg := 2
  intSymb := ratIntSymbMod (5 ^ 2)
  chernMap a := if a = 1 then matTwoLin 1 1 0 2 else if a = 2 then matTwoLin 3 0 1 1
    else if a = 3 then matTwoLin 4 2 2 6 else 0
  cupPair := 0
  chMap := matTwoLin 2 1 1 3
/-- Ground `SouleTorsionSys` 3: $F = \mathbb{Q}$, $\ell = 7$, $r = 1$, $(i, k) = (4, 1)$. -/
noncomputable def souleModSevenSys :
    SouleTorsionSys ℚ 7 1 (ZMod (7 ^ 1) × ZMod (7 ^ 1)) (ZMod (7 ^ 1) × ZMod (7 ^ 1)) where
  weight := 4
  cohomDeg := 1
  intSymb := ratIntSymbMod (7 ^ 1)
  chernMap a := if a = 4 then matTwoLin 2 3 1 5 else 0
  cupPair := 0
  chMap := matTwoLin 2 3 1 5
/-- Closed ground verification of `souleModNineSys` over $\mathbb{Z}/9\mathbb{Z}$. -/
theorem isSouleTorsion_souleModNineSys :
    IsSouleTorsion souleModNineSys ∧ souleModNineSys.chMap (souleModNineSys.intSymb 1) = (5, 0) ∧
      ∀ s : ZMod (3 ^ 2), ∃ v, souleModNineSys.chernMap 2 v ≠ s • v := by
  have h10 : (1 : ZMod (3 ^ 2)) ≠ 0 := by
    rw [← Nat.cast_one]
    exact natCast_zmod_ne_zero_of_lt (le_refl 1) (by omega)
  refine ⟨?_, ?_, fun s => matTwoLin_nonscalar h10 s⟩
  · dsimp [IsSouleTorsion, souleModNineSys]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, rfl,
      fun _ _ => rfl, fun x => ?_⟩
    · rw [ratIntSymbMod_one]
      exact fun h => h10 (congrArg Prod.fst h)
    · rw [cupNewton_eq_of_cup_zero 0 _ (by omega) (fun _ _ => rfl)]
      ext
      · dsimp [Nat.factorial]
        ring
      · dsimp [Nat.factorial]
        ring
  · have h9 : (9 : ZMod (3 ^ 2)) = 0 := ZMod.natCast_self 9
    dsimp [souleModNineSys]
    rw [ratIntSymbMod_one]
    ext
    · dsimp
      linear_combination -h9
    · dsimp
      linear_combination -h9
/-- Closed ground verification of `souleModTwentyFiveSys` over $\mathbb{Z}/25\mathbb{Z}$. -/
theorem isSouleTorsion_souleModTwentyFiveSys :
    IsSouleTorsion souleModTwentyFiveSys ∧
      souleModTwentyFiveSys.chMap (souleModTwentyFiveSys.intSymb 1) = (4, 7) ∧
      ∀ s : ZMod (5 ^ 2), ∃ v, souleModTwentyFiveSys.chernMap 3 v ≠ s • v := by
  have h10 : (1 : ZMod (5 ^ 2)) ≠ 0 := by
    rw [← Nat.cast_one]
    exact natCast_zmod_ne_zero_of_lt (le_refl 1) (by omega)
  have h20 : (2 : ZMod (5 ^ 2)) ≠ 0 := by
    simpa using natCast_zmod_ne_zero_of_lt (m := 5 ^ 2) (a := 2) (by omega) (by omega)
  refine ⟨?_, ?_, fun s => matTwoLin_nonscalar h20 s⟩
  · dsimp [IsSouleTorsion, souleModTwentyFiveSys]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, rfl,
      fun _ _ => rfl, fun x => ?_⟩
    · rw [ratIntSymbMod_one]
      exact fun h => h10 (congrArg Prod.fst h)
    · rw [cupNewton_eq_of_cup_zero 0 _ (by omega) (fun _ _ => rfl)]
      ext
      · dsimp [Nat.factorial]
        ring
      · dsimp [Nat.factorial]
        ring
  · dsimp [souleModTwentyFiveSys]
    rw [ratIntSymbMod_one]
    ext
    · dsimp
      ring
    · dsimp
      ring
/-- Closed ground verification of `souleModSevenSys` over $\mathbb{Z}/7\mathbb{Z}$ at weight $4$. -/
theorem isSouleTorsion_souleModSevenSys :
    IsSouleTorsion souleModSevenSys ∧
      souleModSevenSys.chMap (souleModSevenSys.intSymb 1) =
        souleModSevenSys.chernMap 4 (souleModSevenSys.intSymb 1) ∧
      ∀ s : ZMod (7 ^ 1), ∃ v, souleModSevenSys.chernMap 4 v ≠ s • v := by
  have h10 : (1 : ZMod (7 ^ 1)) ≠ 0 := by simp
  have h30 : (3 : ZMod (7 ^ 1)) ≠ 0 := by
    simpa using natCast_zmod_ne_zero_of_lt (m := 7 ^ 1) (a := 3) (by omega) (by omega)
  refine ⟨?_, rfl, fun s => matTwoLin_nonscalar h30 s⟩
  dsimp [IsSouleTorsion, souleModSevenSys]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, rfl,
    fun _ _ => rfl, fun x => ?_⟩
  · rw [ratIntSymbMod_one]
    exact fun h => h10 (congrArg Prod.fst h)
  · rw [cupNewton_eq_of_cup_zero 0 _ (by omega) (fun _ _ => rfl)]
    have h7 : (7 : ZMod (7 ^ 1)) = 0 := ZMod.natCast_self 7
    ext
    · dsimp [Nat.factorial]
      linear_combination (8 * x.1 + 12 * x.2) * h7
    · dsimp [Nat.factorial]
      linear_combination (4 * x.1 + 20 * x.2) * h7
/-- Direct Soulé-torsion admissibility of `souleModNineSys`. -/
theorem isSouleTorsion_modNine : IsSouleTorsion souleModNineSys :=
  isSouleTorsion_souleModNineSys.1

end ArithmeticTorsionChernSystems

section RationalizedCharZeroTransition

/-- Non-vanishing of $(i! : Q_\ell)$ in any `[Field Ql] [CharZero Ql]` for $i \ge 2$. -/
theorem factorial_cast_ne_zero (Ql : Type*) [Field Ql] [CharZero Ql] {i : ℕ} (hi : 2 ≤ i) :
    (Nat.factorial i : Ql) ≠ 0 := by
  have hge : 2 ≤ Nat.factorial i := Nat.factorial_le hi
  exact Nat.cast_ne_zero.mpr (by omega)
/-- Non-vanishing of $((i - 1)! : Q_\ell)$ in any `[Field Ql] [CharZero Ql]` for $i \ge 2$. -/
theorem pred_factorial_cast_ne_zero (Ql : Type*) [Field Ql] [CharZero Ql] {i : ℕ} (hi : 2 ≤ i) :
    (Nat.factorial (i - 1) : Ql) ≠ 0 := by
  have hge : 1 ≤ Nat.factorial (i - 1) := Nat.factorial_le (show 1 ≤ i - 1 by omega)
  exact Nat.cast_ne_zero.mpr (by omega)
/-- Non-vanishing of the weight scalar $(i : Q_\ell)$ in `[Field Ql] [CharZero Ql]` ($i \ge 2$). -/
theorem weight_cast_ne_zero (Ql : Type*) [Field Ql] [CharZero Ql] {i : ℕ} (hi : 2 ≤ i) :
    (i : Ql) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by omega)
/-- Soulé's rationalized transition coefficient $\frac{(-1)^{i-1}}{(i - 1)!} \in Q_\ell$. -/
def souleFactor (Ql : Type*) [Field Ql] (i : ℕ) : Ql :=
  (-1 : Ql) ^ (i - 1) * (Nat.factorial (i - 1) : Ql)⁻¹
/-- Over a characteristic-zero field $Q_\ell$ and $i \ge 2$, `souleFactor Ql i` is nonzero. -/
theorem souleFactor_ne_zero (Ql : Type*) [Field Ql] [CharZero Ql] {i : ℕ} (hi : 2 ≤ i) :
    souleFactor Ql i ≠ 0 := by
  unfold souleFactor
  refine mul_ne_zero (pow_ne_zero (i - 1) (neg_ne_zero.mpr one_ne_zero)) ?_
  exact inv_ne_zero (pred_factorial_cast_ne_zero Ql hi)
/-- Explicit values of `souleFactor` at weights $i = 2, 3, 4$: $-1$, $1/2$, and $-1/6$. -/
theorem souleFactor_low_weights (Ql : Type*) [Field Ql] :
    souleFactor Ql 2 = -1 ∧ souleFactor Ql 3 = (2 : Ql)⁻¹ ∧ souleFactor Ql 4 = -(6 : Ql)⁻¹ := by
  unfold souleFactor
  exact ⟨by norm_num [Nat.factorial], by norm_num [Nat.factorial], by norm_num [Nat.factorial]⟩
/-- Strict parity sign alternation over any linearly ordered field $K$ ($m \ge 1$). -/
theorem souleFactor_even_neg_and_odd_pos (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m : ℕ} (hm : 1 ≤ m) :
    souleFactor K (2 * m) < 0 ∧ 0 < souleFactor K (2 * m + 1) := by
  unfold souleFactor
  constructor
  · have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
    rw [hodd.neg_one_pow]
    have hpos : (0 : K) < (Nat.factorial (2 * m - 1) : K)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (2 * m - 1)))
    linarith
  · have heven : Even (2 * m + 1 - 1) := ⟨m, by omega⟩
    rw [heven.neg_one_pow, one_mul]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (2 * m + 1 - 1)))
/-- Concrete rational parity sign-flip witness between weights $i = 2$ and $i = 3$. -/
theorem souleFactor_rat_parity_flip :
    souleFactor ℚ 2 < 0 ∧ 0 < souleFactor ℚ 3 ∧ souleFactor ℚ 2 * souleFactor ℚ 3 = -1 / 2 := by
  rcases souleFactor_low_weights ℚ with ⟨h2, h3, _⟩
  rw [h2, h3]
  norm_num
/-- **Soulé–Dwyer–Friedlander Rationalized Transition Formula (Forward Direction)**:
over `[Field Ql] [CharZero Ql]` ($i \ge 2$), $(i!) \cdot \mathrm{ch}(x) = ((-1)^{i-1} i) \cdot c(x)$
implies $\mathrm{ch}(x) = ((-1)^{i-1} ((i - 1)!)^{-1}) \cdot c(x)$. -/
theorem ch_eq_signed_inv_factorial_smul {Ql KMod CohMod : Type*} [Field Ql] [CharZero Ql]
    [AddCommGroup KMod] [Module Ql KMod] [AddCommGroup CohMod] [Module Ql CohMod]
    (cMap chMap : KMod →ₗ[Ql] CohMod) {i : ℕ} (hi : 2 ≤ i) (x : KMod)
    (hrel : (Nat.factorial i : Ql) • chMap x = ((-1 : Ql) ^ (i - 1) * (i : Ql)) • cMap x) :
    chMap x = ((-1 : Ql) ^ (i - 1) * (Nat.factorial (i - 1) : Ql)⁻¹) • cMap x := by
  have hfi : (Nat.factorial i : Ql) ≠ 0 := factorial_cast_ne_zero Ql hi
  have hfpred : (Nat.factorial (i - 1) : Ql) ≠ 0 := pred_factorial_cast_ne_zero Ql hi
  have hi0 : (i : Ql) ≠ 0 := weight_cast_ne_zero Ql hi
  have hsplit : (Nat.factorial i : Ql) = (i : Ql) * (Nat.factorial (i - 1) : Ql) := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
  have hcan := congrArg ((Nat.factorial i : Ql)⁻¹ • ·) hrel
  rw [← mul_smul, inv_mul_cancel₀ hfi, one_smul, ← mul_smul] at hcan
  rw [hcan]
  congr 1
  rw [hsplit, mul_inv_rev]
  field_simp [hfpred, hi0]
/-- **Soulé–Dwyer–Friedlander Inverse Transition Formula**:
over `[Field Ql] [CharZero Ql]` ($i \ge 2$), $\mathrm{ch}(x) = ((-1)^{i-1} ((i - 1)!)^{-1}) \cdot
c(x)$ implies $c(x) = ((-1)^{i-1} (i - 1)!) \cdot \mathrm{ch}(x)$ and $(i!) \cdot \mathrm{ch}(x) =
((-1)^{i-1} i) \cdot c(x)$. -/
theorem chern_eq_signed_factorial_smul_ch {Ql KMod CohMod : Type*} [Field Ql] [CharZero Ql]
    [AddCommGroup KMod] [Module Ql KMod] [AddCommGroup CohMod] [Module Ql CohMod]
    (cMap chMap : KMod →ₗ[Ql] CohMod) {i : ℕ} (hi : 2 ≤ i) (x : KMod)
    (hch : chMap x = ((-1 : Ql) ^ (i - 1) * (Nat.factorial (i - 1) : Ql)⁻¹) • cMap x) :
    cMap x = ((-1 : Ql) ^ (i - 1) * (Nat.factorial (i - 1) : Ql)) • chMap x ∧
      (Nat.factorial i : Ql) • chMap x = ((-1 : Ql) ^ (i - 1) * (i : Ql)) • cMap x := by
  have hfpred : (Nat.factorial (i - 1) : Ql) ≠ 0 := pred_factorial_cast_ne_zero Ql hi
  have hsign : (-1 : Ql) ^ (i - 1) * (-1 : Ql) ^ (i - 1) = 1 := by
    rw [← pow_add, ← two_mul]
    exact Even.neg_one_pow ⟨i - 1, two_mul (i - 1)⟩
  constructor
  · rw [hch, ← mul_smul]
    have hscalar : ((-1 : Ql) ^ (i - 1) * (Nat.factorial (i - 1) : Ql)) *
        ((-1 : Ql) ^ (i - 1) * (Nat.factorial (i - 1) : Ql)⁻¹) = 1 := by
      calc ((-1 : Ql) ^ (i - 1) * (Nat.factorial (i - 1) : Ql)) *
            ((-1 : Ql) ^ (i - 1) * (Nat.factorial (i - 1) : Ql)⁻¹)
        _ = ((-1 : Ql) ^ (i - 1) * (-1 : Ql) ^ (i - 1)) *
              ((Nat.factorial (i - 1) : Ql) * (Nat.factorial (i - 1) : Ql)⁻¹) := by ring
        _ = 1 := by rw [hsign, mul_inv_cancel₀ hfpred, mul_one]
    rw [hscalar, one_smul]
  · rw [hch, ← mul_smul]
    congr 1
    have hsplit : (Nat.factorial i : Ql) = (i : Ql) * (Nat.factorial (i - 1) : Ql) := by
      rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
    rw [hsplit]
    field_simp [hfpred]
/-- Two-way equivalence between the primitive Newton relation and Soulé's formula ($i \ge 2$). -/
theorem factorial_smul_ch_iff_soule_formula {Ql KMod CohMod : Type*} [Field Ql] [CharZero Ql]
    [AddCommGroup KMod] [Module Ql KMod] [AddCommGroup CohMod] [Module Ql CohMod]
    (cMap chMap : KMod →ₗ[Ql] CohMod) {i : ℕ} (hi : 2 ≤ i) (x : KMod) :
    (Nat.factorial i : Ql) • chMap x = ((-1 : Ql) ^ (i - 1) * (i : Ql)) • cMap x ↔
      chMap x = ((-1 : Ql) ^ (i - 1) * (Nat.factorial (i - 1) : Ql)⁻¹) • cMap x :=
  ⟨ch_eq_signed_inv_factorial_smul cMap chMap hi x,
    fun h => (chern_eq_signed_factorial_smul_ch cMap chMap hi x h).2⟩
/-- End-to-end transition from $(i!) \cdot \mathrm{ch}(x) = N_i^{\cup}(c_\bullet(x))$ under
vanishing binary cup products to Soulé's formula over `[Field Ql] [CharZero Ql]`. -/
theorem ch_eq_soule_of_cupNewton {Ql KMod CohMod : Type*} [Field Ql] [CharZero Ql]
    [AddCommGroup KMod] [Module Ql KMod] [AddCommGroup CohMod] [Module Ql CohMod]
    (cupProd : CohMod →ₗ[Ql] CohMod →ₗ[Ql] CohMod)
    (cMap : ℕ → (KMod →ₗ[Ql] CohMod)) (chMap : KMod →ₗ[Ql] CohMod) {i : ℕ} (hi : 2 ≤ i) (x : KMod)
    (hnewton : (Nat.factorial i : Ql) • chMap x = cupNewton cupProd (fun a => cMap a x) i)
    (hcup : ∀ u v : CohMod, cupProd u v = 0) :
    chMap x = ((-1 : Ql) ^ (i - 1) * (Nat.factorial (i - 1) : Ql)⁻¹) • cMap i x := by
  have hrel := factorial_smul_ch_eq_of_cup_zero cupProd cMap chMap hi x hnewton hcup
  rw [← mul_smul] at hrel
  exact ch_eq_signed_inv_factorial_smul (cMap i) chMap hi x hrel
/-- Kernel and range invariance between $c_{i,k}$ and $\mathrm{ch}_{i,k}$ over `[Field Ql]
[CharZero Ql]` ($i \ge 2$). -/
theorem ker_and_range_ch_eq_chern {Ql KMod CohMod : Type*} [Field Ql] [CharZero Ql]
    [AddCommGroup KMod] [Module Ql KMod] [AddCommGroup CohMod] [Module Ql CohMod]
    (cMap chMap : KMod →ₗ[Ql] CohMod) {i : ℕ} (hi : 2 ≤ i)
    (hrel : ∀ x : KMod,
      (Nat.factorial i : Ql) • chMap x = ((-1 : Ql) ^ (i - 1) * (i : Ql)) • cMap x) :
    LinearMap.ker chMap = LinearMap.ker cMap ∧ LinearMap.range chMap = LinearMap.range cMap := by
  have hsf : souleFactor Ql i ≠ 0 := souleFactor_ne_zero Ql hi
  have hfun : chMap = souleFactor Ql i • cMap := by
    ext x
    exact ch_eq_signed_inv_factorial_smul cMap chMap hi x (hrel x)
  rw [hfun]
  constructor
  · ext x
    simp [LinearMap.mem_ker, hsf]
  · ext y
    simp only [LinearMap.mem_range, LinearMap.smul_apply]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨souleFactor Ql i • x, by rw [map_smul]⟩
    · rintro ⟨x, rfl⟩
      refine ⟨(souleFactor Ql i)⁻¹ • x, ?_⟩
      rw [map_smul, smul_smul, mul_inv_cancel₀ hsf, one_smul]
/-- Rationalized higher étale Chern system over a field `Ql`. -/
structure RationalChernSys (Ql KMod CohMod : Type*) [Field Ql]
    [AddCommGroup KMod] [Module Ql KMod] [AddCommGroup CohMod] [Module Ql CohMod] where
  /-- Borel–Soulé Tate twist weight $i \ge 2$. -/
  weight : ℕ
  /-- Étale cohomological degree $k \in \{1, 2\}$. -/
  cohomDeg : ℕ
  /-- Graded higher Chern homomorphisms $c_{a,k}$ over `Ql`. -/
  chernMap : ℕ → (KMod →ₗ[Ql] CohMod)
  /-- Positive-degree cup-product pairing on `CohMod`. -/
  cupPair : CohMod →ₗ[Ql] CohMod →ₗ[Ql] CohMod
  /-- Unscaled rationalized higher étale Chern character $\mathrm{ch}_{i,k}$. -/
  chMap : KMod →ₗ[Ql] CohMod
/-- Underlying `EtaleCupSys` of a `RationalChernSys` with `scaledChMap = (i! : Ql) • chMap`. -/
def RationalChernSys.toEtaleCupSys {Ql KMod CohMod : Type*} [Field Ql]
    [AddCommGroup KMod] [Module Ql KMod] [AddCommGroup CohMod] [Module Ql CohMod]
    (S : RationalChernSys Ql KMod CohMod) : EtaleCupSys Ql KMod CohMod where
  weight := S.weight
  cohomDeg := S.cohomDeg
  chernMap := S.chernMap
  cupPair := S.cupPair
  scaledChMap := (Nat.factorial S.weight : Ql) • S.chMap
/-- Admissibility predicate for a rationalized Soulé–Gillet Chern system. -/
def IsRationalSoule {Ql KMod CohMod : Type*} [Field Ql]
    [AddCommGroup KMod] [Module Ql KMod] [AddCommGroup CohMod] [Module Ql CohMod]
    (S : RationalChernSys Ql KMod CohMod) : Prop :=
  2 ≤ S.weight ∧ 1 ≤ S.cohomDeg ∧ S.cohomDeg ≤ 2 ∧ S.chernMap 0 = 0 ∧
    (∀ u v : CohMod, S.cupPair u v = 0) ∧
    (∀ x : KMod,
      (Nat.factorial S.weight : Ql) • S.chMap x =
        cupNewton S.cupPair (fun a => S.chernMap a x) S.weight)
/-- Characterization of any `IsRationalSoule` system over `[Field Ql] [CharZero Ql]`. -/
theorem IsRationalSoule.characterization {Ql KMod CohMod : Type*} [Field Ql] [CharZero Ql]
    [AddCommGroup KMod] [Module Ql KMod] [AddCommGroup CohMod] [Module Ql CohMod]
    {S : RationalChernSys Ql KMod CohMod} (hS : IsRationalSoule S) :
    IsGilletSys S.toEtaleCupSys ∧
      S.chMap = souleFactor Ql S.weight • S.chernMap S.weight ∧
      LinearMap.ker S.chMap = LinearMap.ker (S.chernMap S.weight) ∧
      LinearMap.range S.chMap = LinearMap.range (S.chernMap S.weight) := by
  rcases hS with ⟨hi, hk1, hk2, hc0, hcup, hnewt⟩
  have hgil : IsGilletSys S.toEtaleCupSys := ⟨hi, hk1, hk2, hc0, hcup, hnewt⟩
  have hch : S.chMap = souleFactor Ql S.weight • S.chernMap S.weight := by
    ext x
    exact ch_eq_soule_of_cupNewton S.cupPair S.chernMap S.chMap hi x (hnewt x) hcup
  have hrel : ∀ x : KMod, (Nat.factorial S.weight : Ql) • S.chMap x =
      ((-1 : Ql) ^ (S.weight - 1) * (S.weight : Ql)) • S.chernMap S.weight x :=
    fun x => hgil.scaledChMap_eq_smul x
  rcases ker_and_range_ch_eq_chern (S.chernMap S.weight) S.chMap hi hrel with ⟨hker, hran⟩
  exact ⟨hgil, hch, hker, hran⟩
/-- Ground producer 1 for `RationalChernSys` over $\mathbb{Q}^2$ at $(i, k) = (2, 1)$. -/
def ratChernSysTwo : RationalChernSys ℚ (ℚ × ℚ) (ℚ × ℚ) where
  weight := 2
  cohomDeg := 1
  chernMap a := if a = 1 then matTwoLin 3 (-1) 1 2 else if a = 2 then matTwoLin 2 1 1 3 else 0
  cupPair := 0
  chMap := matTwoLin (-2) (-1) (-1) (-3)
/-- Ground producer 2 for `RationalChernSys` over $\mathbb{Q}^2$ at $(i, k) = (3, 2)$. -/
def ratChernSysThree : RationalChernSys ℚ (ℚ × ℚ) (ℚ × ℚ) where
  weight := 3
  cohomDeg := 2
  chernMap a := if a = 1 then matTwoLin 1 1 (-1) 2 else if a = 2 then matTwoLin 2 0 1 1
    else if a = 3 then matTwoLin 4 2 2 6 else 0
  cupPair := 0
  chMap := matTwoLin 2 1 1 3
/-- Ground producer 3 for `RationalChernSys` over $\mathbb{Q}^2$ at $(i, k) = (4, 1)$. -/
def ratChernSysFour : RationalChernSys ℚ (ℚ × ℚ) (ℚ × ℚ) where
  weight := 4
  cohomDeg := 1
  chernMap a := if a = 4 then matTwoLin 12 6 6 18 else 0
  cupPair := 0
  chMap := matTwoLin (-2) (-1) (-1) (-3)
/-- Closed ground verification of `ratChernSysTwo`. -/
theorem isRationalSoule_ratChernSysTwo :
    IsRationalSoule ratChernSysTwo ∧ ratChernSysTwo.chMap (1, 2) = (-4, -7) ∧
      ∀ s : ℚ, ∃ v, ratChernSysTwo.chernMap 2 v ≠ s • v := by
  refine ⟨?_, by norm_num [ratChernSysTwo, matTwoLin_apply],
    fun s => matTwoLin_nonscalar one_ne_zero s⟩
  dsimp [IsRationalSoule, ratChernSysTwo]
  refine ⟨by omega, by omega, by omega, rfl, fun _ _ => rfl, fun x => ?_⟩
  rw [cupNewton_eq_of_cup_zero 0 _ (by omega) (fun _ _ => rfl)]
  ext
  · dsimp [Nat.factorial]
    ring
  · dsimp [Nat.factorial]
    ring
/-- Closed ground verification of `ratChernSysThree`. -/
theorem isRationalSoule_ratChernSysThree :
    IsRationalSoule ratChernSysThree ∧ ratChernSysThree.chMap (1, 2) = (4, 7) ∧
      ∀ s : ℚ, ∃ v, ratChernSysThree.chernMap 3 v ≠ s • v := by
  refine ⟨?_, by norm_num [ratChernSysThree, matTwoLin_apply],
    fun s => matTwoLin_nonscalar two_ne_zero s⟩
  dsimp [IsRationalSoule, ratChernSysThree]
  refine ⟨by omega, by omega, by omega, rfl, fun _ _ => rfl, fun x => ?_⟩
  rw [cupNewton_eq_of_cup_zero 0 _ (by omega) (fun _ _ => rfl)]
  ext
  · dsimp [Nat.factorial]
    ring
  · dsimp [Nat.factorial]
    ring
/-- Closed ground verification of `ratChernSysFour`. -/
theorem isRationalSoule_ratChernSysFour :
    IsRationalSoule ratChernSysFour ∧ ratChernSysFour.chMap (1, 2) = (-4, -7) ∧
      ∀ s : ℚ, ∃ v, ratChernSysFour.chernMap 4 v ≠ s • v := by
  refine ⟨?_, by norm_num [ratChernSysFour, matTwoLin_apply],
    fun s => matTwoLin_nonscalar (by norm_num) s⟩
  dsimp [IsRationalSoule, ratChernSysFour]
  refine ⟨by omega, by omega, by omega, rfl, fun _ _ => rfl, fun x => ?_⟩
  rw [cupNewton_eq_of_cup_zero 0 _ (by omega) (fun _ _ => rfl)]
  ext
  · dsimp [Nat.factorial]
    ring
  · dsimp [Nat.factorial]
    ring
/-- Direct rational-Soulé admissibility of `ratChernSysTwo`. -/
theorem isRationalSoule_two : IsRationalSoule ratChernSysTwo :=
  isRationalSoule_ratChernSysTwo.1
/-- Characteristic-$3$ counterexample system 1 at weight $i = 3$ over $\mathbb{Z}/3\mathbb{Z}$. -/
def charThreeSysZero : RationalChernSys (ZMod 3) (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) where
  weight := 3
  cohomDeg := 2
  chernMap a := if a = 3 then matTwoLin 2 1 1 2 else 0
  cupPair := 0
  chMap := 0
/-- Characteristic-$3$ counterexample system 2 at weight $i = 3$ over $\mathbb{Z}/3\mathbb{Z}$. -/
def charThreeSysNonzero : RationalChernSys (ZMod 3) (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) where
  weight := 3
  cohomDeg := 2
  chernMap a := if a = 3 then matTwoLin 2 1 1 2 else 0
  cupPair := 0
  chMap := matTwoLin 1 2 2 0
/-- Sharpness of `[CharZero Ql]`: over $\mathbb{Z}/3\mathbb{Z}$ at weight $i = 3$, both
`charThreeSysZero` and `charThreeSysNonzero` satisfy `IsRationalSoule` with identical `chernMap`,
yet their Chern character maps are distinct. -/
theorem charZero_guard_sharp_mod_three :
    IsRationalSoule charThreeSysZero ∧ IsRationalSoule charThreeSysNonzero ∧
      charThreeSysZero.chernMap = charThreeSysNonzero.chernMap ∧
      charThreeSysZero.chMap ≠ charThreeSysNonzero.chMap := by
  have h10 : (1 : ZMod 3) ≠ 0 := by simp
  have h6 : (Nat.factorial 3 : ZMod 3) = 0 := factorial_prime_cast_zmod_eq_zero 3
  refine ⟨?_, ?_, rfl, ?_⟩
  · dsimp [IsRationalSoule, charThreeSysZero]
    refine ⟨by omega, by omega, by omega, rfl, fun _ _ => rfl, fun x => ?_⟩
    rw [cupNewton_eq_of_cup_zero 0 _ (by omega) (fun _ _ => rfl), h6, ZMod.natCast_self 3]
    simp
  · dsimp [IsRationalSoule, charThreeSysNonzero]
    refine ⟨by omega, by omega, by omega, rfl, fun _ _ => rfl, fun x => ?_⟩
    rw [cupNewton_eq_of_cup_zero 0 _ (by omega) (fun _ _ => rfl), h6, ZMod.natCast_self 3]
    simp
  · intro heq
    have hev := congrArg (fun f : (ZMod 3 × ZMod 3) →ₗ[ZMod 3] (ZMod 3 × ZMod 3) =>
      (f (1, 0)).1) heq
    dsimp [charThreeSysZero, charThreeSysNonzero] at hev
    exact h10 hev.symm

end RationalizedCharZeroTransition

end AlgebraicGeometry.EtaleCohomology.NewtonChernFormula
