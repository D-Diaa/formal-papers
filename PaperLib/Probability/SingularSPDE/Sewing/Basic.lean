module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sewing Coboundary Calculus, Dyadic Refinements, and Gubinelli's Sewing Map

This module establishes the foundational layer of Gubinelli's Banach-valued sewing lemma: the
one-parameter increment and two-parameter Hochschild coboundary operators, ordered Chasles
additivity and coboundary exactness on intervals, dyadic partitions and midpoint defect
telescoping, the superlinear sewing coboundary bound, dyadic Cauchy convergence, and existence,
superlinear approximation, and linearity of the sewing map.

## Main declarations

- `ProbabilityTheory.twoPointIncrement`, `ProbabilityTheory.sewingCoboundary`,
  `ProbabilityTheory.IsAdditiveOn`, `ProbabilityTheory.dyadicNode`,
  `ProbabilityTheory.dyadicSewingSum`,
  `ProbabilityTheory.isAdditiveOn_and_diag_zero_iff_exists_twoPointIncrement`,
  `ProbabilityTheory.dyadicSewingSum_succ_eq_add_midpoint`,
  `ProbabilityTheory.dyadicSewingSum_sub_succ`: Hochschild coboundary calculus and dyadic
  refinements.
- `ProbabilityTheory.HasSewingBoundOn`, `ProbabilityTheory.sewingMap`,
  `ProbabilityTheory.dist_dyadicSewingSum_succ_le`,
  `ProbabilityTheory.cauchySeq_dyadicSewingSum`, `ProbabilityTheory.tendsto_dyadicSewingSum`,
  `ProbabilityTheory.norm_sewingMap_sub_le`, `ProbabilityTheory.sewingMap_self`,
  `ProbabilityTheory.sewingMap_congr_on`, `ProbabilityTheory.sewingMap_add`,
  `ProbabilityTheory.sewingMap_sub`, `ProbabilityTheory.sewingMap_smul`: sewing coboundary bounds,
  dyadic convergence, superlinear remainder estimate, and linearity of Gubinelli's sewing map.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace ProbabilityTheory

/-! ### Increment operators, Hochschild coboundary, and dyadic refinements -/

section CoboundaryAndDyadic
variable {V : Type*} [AddCommGroup V]

/-- The one-parameter increment $(\delta_1 f)(s, t) = f(t) - f(s)$ of $f : \mathbb{R} \to V$. -/
def twoPointIncrement (f : ℝ → V) (s t : ℝ) : V := f t - f s

/-- Definitional unfolding of `twoPointIncrement`. -/
lemma twoPointIncrement_def (f : ℝ → V) : twoPointIncrement f = fun s t ↦ f t - f s := rfl

/-- Evaluation of `twoPointIncrement f` at `(s, t)`. -/
@[simp, grind =]
theorem twoPointIncrement_apply (f : ℝ → V) (s t : ℝ) : twoPointIncrement f s t = f t - f s := rfl

/-- A two-point increment vanishes on the diagonal. -/
@[grind =]
theorem twoPointIncrement_self (f : ℝ → V) (s : ℝ) : twoPointIncrement f s s = 0 := sub_self (f s)

/-- The two-parameter Hochschild coboundary $(\delta_2 A)(s, u, t) = A(s, t) - A(s, u) - A(u, t)$
of a germ $A : \mathbb{R} \to \mathbb{R} \to V$. -/
def sewingCoboundary (A : ℝ → ℝ → V) (s u t : ℝ) : V := A s t - A s u - A u t

/-- Definitional unfolding of `sewingCoboundary`. -/
lemma sewingCoboundary_def (A : ℝ → ℝ → V) :
    sewingCoboundary A = fun s u t ↦ A s t - A s u - A u t := rfl

/-- Evaluation of `sewingCoboundary A` at `(s, u, t)`. -/
@[simp, grind =]
theorem sewingCoboundary_apply (A : ℝ → ℝ → V) (s u t : ℝ) :
    sewingCoboundary A s u t = A s t - A s u - A u t := rfl

/-- The Hochschild coboundary of the zero germ vanishes identically. -/
@[grind =]
theorem sewingCoboundary_zero (s u t : ℝ) : sewingCoboundary (0 : ℝ → ℝ → V) s u t = 0 := by simp

/-- Additivity of `sewingCoboundary` in the germ argument. -/
@[grind =]
theorem sewingCoboundary_add (A B : ℝ → ℝ → V) (s u t : ℝ) :
    sewingCoboundary (A + B) s u t = sewingCoboundary A s u t + sewingCoboundary B s u t := by
  simp only [Pi.add_apply, sewingCoboundary_apply]; abel

/-- Negation linearity of `sewingCoboundary` in the germ argument. -/
@[grind =]
theorem sewingCoboundary_neg (A : ℝ → ℝ → V) (s u t : ℝ) :
    sewingCoboundary (-A) s u t = -sewingCoboundary A s u t := by
  simp only [Pi.neg_apply, sewingCoboundary_apply]; abel

/-- Subtraction linearity of `sewingCoboundary` in the germ argument. -/
@[grind =]
theorem sewingCoboundary_sub (A B : ℝ → ℝ → V) (s u t : ℝ) :
    sewingCoboundary (A - B) s u t = sewingCoboundary A s u t - sewingCoboundary B s u t := by
  simp only [Pi.sub_apply, sewingCoboundary_apply]; abel

/-- Scalar-multiplication linearity of `sewingCoboundary` in the germ argument. -/
@[grind =]
theorem sewingCoboundary_smul {R : Type*} [Semiring R] [Module R V] (c : R) (A : ℝ → ℝ → V)
    (s u t : ℝ) : sewingCoboundary (c • A) s u t = c • sewingCoboundary A s u t := by
  simp only [Pi.smul_apply, sewingCoboundary_apply, smul_sub]

/-- Every two-point increment $A = \delta_1 f$ has zero Hochschild coboundary
$\delta_2(\delta_1 f) = 0$. -/
@[grind =]
theorem sewingCoboundary_twoPointIncrement (f : ℝ → V) (s u t : ℝ) :
    sewingCoboundary (twoPointIncrement f) s u t = 0 := by
  simp only [sewingCoboundary_apply, twoPointIncrement_apply]; abel

/-- Ordered Chasles additivity of $A : \mathbb{R} \to \mathbb{R} \to V$ across ordered triples
$s \le u \le t$ in $S \subseteq \mathbb{R}$. -/
def IsAdditiveOn (A : ℝ → ℝ → V) (S : Set ℝ) : Prop :=
  ∀ ⦃s u t : ℝ⦄, s ∈ S → u ∈ S → t ∈ S → s ≤ u → u ≤ t → A s t = A s u + A u t

/-- Definitional unfolding of `IsAdditiveOn`. -/
lemma isAdditiveOn_def (A : ℝ → ℝ → V) (S : Set ℝ) :
    IsAdditiveOn A S =
      ∀ ⦃s u t : ℝ⦄, s ∈ S → u ∈ S → t ∈ S → s ≤ u → u ≤ t → A s t = A s u + A u t := rfl

/-- Characterization of `IsAdditiveOn` by ordered Chasles additivity on $S$. -/
@[simp, grind =]
theorem isAdditiveOn_iff {A : ℝ → ℝ → V} {S : Set ℝ} :
    IsAdditiveOn A S ↔
      ∀ ⦃s u t : ℝ⦄, s ∈ S → u ∈ S → t ∈ S → s ≤ u → u ≤ t → A s t = A s u + A u t := Iff.rfl

/-- An additive two-parameter map on $S$ vanishes along the diagonal of $S$. -/
theorem IsAdditiveOn.diag_eq_zero {A : ℝ → ℝ → V} {S : Set ℝ} (hA : IsAdditiveOn A S)
    {s : ℝ} (hs : s ∈ S) : A s s = 0 :=
  left_eq_add.mp (hA hs hs hs le_rfl le_rfl)

/-- Monotonicity of `IsAdditiveOn` under subset inclusion $S \subseteq T$. -/
theorem IsAdditiveOn.mono {A : ℝ → ℝ → V} {S T : Set ℝ} (hA : IsAdditiveOn A T) (hST : S ⊆ T) :
    IsAdditiveOn A S :=
  fun _ _ _ hs hu ht hsu hut ↦ hA (hST hs) (hST hu) (hST ht) hsu hut

/-- Every two-point increment $\delta_1 f$ satisfies `IsAdditiveOn` on any set $S$. -/
theorem isAdditiveOn_twoPointIncrement (f : ℝ → V) (S : Set ℝ) :
    IsAdditiveOn (twoPointIncrement f) S := by
  intro _ _ _ _ _ _ _ _; simp only [twoPointIncrement_apply]; abel

/-- Ordered Chasles additivity on $S$ is equivalent to vanishing of `sewingCoboundary` on ordered
triples in $S$. -/
theorem isAdditiveOn_iff_sewingCoboundary_eq_zero {A : ℝ → ℝ → V} {S : Set ℝ} :
    IsAdditiveOn A S ↔
      ∀ ⦃s u t : ℝ⦄, s ∈ S → u ∈ S → t ∈ S → s ≤ u → u ≤ t → sewingCoboundary A s u t = 0 := by
  refine ⟨fun hA s u t hs hu ht hsu hut ↦ ?_, fun h s u t hs hu ht hsu hut ↦ ?_⟩
  · rw [sewingCoboundary_apply, hA hs hu ht hsu hut]; abel
  · have h0 := h hs hu ht hsu hut
    rw [sewingCoboundary_apply, sub_sub, sub_eq_zero] at h0; exact h0

/-- **Coboundary exactness on intervals**: on $[a, b]$ ($a \le b$), $A$ is additive across ordered
triples with $A(a, a) = 0$ if and only if $A = \delta_1 f$ on ordered pairs for some $f$. -/
theorem isAdditiveOn_and_diag_zero_iff_exists_twoPointIncrement {A : ℝ → ℝ → V} {a b : ℝ} :
    (IsAdditiveOn A (Set.Icc a b) ∧ (a ≤ b → A a a = 0)) ↔
      ∃ f : ℝ → V, ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → A s t = twoPointIncrement f s t := by
  refine ⟨fun ⟨hA, _⟩ ↦ ⟨fun x ↦ A a x, fun s t hs hst ht ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ⟨?_, fun hab ↦ ?_⟩⟩
  · rw [twoPointIncrement_apply]
    exact eq_sub_of_add_eq'
      (hA ⟨le_rfl, hs.trans (hst.trans ht)⟩ ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hs hst).symm
  · intro s u t hs _ ht hsu hut
    rw [hf hs.1 hsu (hut.trans ht.2), hf (hs.1.trans hsu) hut ht.2, hf hs.1 (hsu.trans hut) ht.2]
    simp only [twoPointIncrement_apply]; abel
  · rw [hf le_rfl le_rfl hab, twoPointIncrement_self]

/-- Positive `[Nontrivial]` witness for `IsAdditiveOn` on $[0, 1]$. -/
theorem exists_isAdditiveOn_nontrivial {W : Type*} [AddCommGroup W] [Nontrivial W] :
    ∃ A : ℝ → ℝ → W, IsAdditiveOn A (Set.Icc 0 1) ∧ A 0 1 ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  exact ⟨twoPointIncrement (fun t ↦ if t = 0 then 0 else v),
    isAdditiveOn_twoPointIncrement _ _, by simpa [twoPointIncrement_apply] using hv⟩

/-- Negative `[Nontrivial]` witness for `IsAdditiveOn` on $[0, 1]$. -/
theorem exists_not_isAdditiveOn_nontrivial {W : Type*} [AddCommGroup W] [Nontrivial W] :
    ∃ A : ℝ → ℝ → W, ¬ IsAdditiveOn A (Set.Icc 0 1) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  exact ⟨fun _ _ ↦ v, fun hA ↦ hv (hA.diag_eq_zero ⟨le_rfl, zero_le_one⟩)⟩

/-- The $k$-th node $t_{n, k}(s, t) = s + \frac{k}{2^n}(t - s)$ of the $n$-th dyadic grid of
$[s, t]$. -/
noncomputable def dyadicNode (s t : ℝ) (n k : ℕ) : ℝ := s + (k : ℝ) / (2 : ℝ) ^ n * (t - s)

/-- Definitional unfolding of `dyadicNode`. -/
lemma dyadicNode_def (s t : ℝ) (n k : ℕ) :
    dyadicNode s t n k = s + (k : ℝ) / (2 : ℝ) ^ n * (t - s) := rfl

/-- The initial dyadic node `dyadicNode s t n 0` equals the left endpoint $s$. -/
@[simp, grind =]
theorem dyadicNode_zero_right (s t : ℝ) (n : ℕ) : dyadicNode s t n 0 = s := by simp [dyadicNode]

/-- The final dyadic node `dyadicNode s t n (2 ^ n)` equals the right endpoint $t$. -/
@[simp, grind =]
theorem dyadicNode_two_pow (s t : ℝ) (n : ℕ) : dyadicNode s t n (2 ^ n) = t := by
  rw [dyadicNode_def, Nat.cast_pow, Nat.cast_ofNat, div_self (pow_ne_zero n two_ne_zero),
    one_mul, add_sub_cancel]

/-- Every dyadic node on a degenerate interval $[s, s]$ equals $s$. -/
@[simp, grind =]
theorem dyadicNode_self (s : ℝ) (n k : ℕ) : dyadicNode s s n k = s := by simp [dyadicNode]

/-- Even-indexed dyadic nodes at level $n + 1$ coincide with dyadic nodes at level $n$. -/
theorem dyadicNode_succ_mul_two (s t : ℝ) (n k : ℕ) :
    dyadicNode s t (n + 1) (2 * k) = dyadicNode s t n k := by
  rw [dyadicNode_def, dyadicNode_def, pow_succ', Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_left _ _ two_ne_zero]

/-- Difference formula for two dyadic nodes at level $n$ on $[s, t]$. -/
theorem dyadicNode_sub (s t : ℝ) (n k j : ℕ) :
    dyadicNode s t n k - dyadicNode s t n j = ((k : ℝ) - (j : ℝ)) / (2 : ℝ) ^ n * (t - s) := by
  rw [dyadicNode_def, dyadicNode_def]; ring

/-- Adjacent dyadic nodes at level $n$ have spacing $(t - s) / 2^n$. -/
theorem dyadicNode_succ_sub (s t : ℝ) (n k : ℕ) :
    dyadicNode s t n (k + 1) - dyadicNode s t n k = (t - s) / (2 : ℝ) ^ n := by
  rw [dyadicNode_sub, Nat.cast_add, Nat.cast_one]; ring

/-- Monotonicity of `dyadicNode s t n` in the index when $s \le t$. -/
theorem dyadicNode_mono {s t : ℝ} (hst : s ≤ t) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    dyadicNode s t n j ≤ dyadicNode s t n k := by
  rw [← sub_nonneg, dyadicNode_sub]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hjk)) (by positivity))
    (sub_nonneg.mpr hst)

/-- Strict monotonicity of `dyadicNode s t n` in the index when $s < t$. -/
theorem dyadicNode_strictMono {s t : ℝ} (hst : s < t) (n : ℕ) {j k : ℕ} (hjk : j < k) :
    dyadicNode s t n j < dyadicNode s t n k := by
  rw [← sub_pos, dyadicNode_sub]
  exact mul_pos (div_pos (sub_pos.mpr (Nat.cast_lt.mpr hjk)) (by positivity)) (sub_pos.mpr hst)

/-- Every dyadic node $t_{n, k}(s, t)$ ($k \le 2^n$) lies in $[a, b]$ when $a \le s \le t \le b$. -/
theorem dyadicNode_mem_Icc {a b s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b)
    {n k : ℕ} (hk : k ≤ 2 ^ n) : dyadicNode s t n k ∈ Set.Icc a b := by
  have h1 : s ≤ dyadicNode s t n k := by
    simpa only [dyadicNode_zero_right] using dyadicNode_mono hst n (Nat.zero_le k)
  have h2 : dyadicNode s t n k ≤ t := by
    simpa only [dyadicNode_two_pow] using dyadicNode_mono hst n hk
  exact ⟨hs.trans h1, h2.trans ht⟩

/-- The $n$-th dyadic sewing sum
$S_n(A; s, t) = \sum_{k=0}^{2^n - 1} A\bigl(t_{n, k}(s, t), t_{n, k+1}(s, t)\bigr)$. -/
noncomputable def dyadicSewingSum (A : ℝ → ℝ → V) (n : ℕ) (s t : ℝ) : V :=
  ∑ k ∈ range (2 ^ n), A (dyadicNode s t n k) (dyadicNode s t n (k + 1))

/-- Definitional unfolding of `dyadicSewingSum`. -/
lemma dyadicSewingSum_def (A : ℝ → ℝ → V) (n : ℕ) (s t : ℝ) :
    dyadicSewingSum A n s t =
      ∑ k ∈ range (2 ^ n), A (dyadicNode s t n k) (dyadicNode s t n (k + 1)) := rfl

/-- Zeroth-level dyadic sewing sum recovers $A(s, t)$. -/
@[simp, grind =]
theorem dyadicSewingSum_zero (A : ℝ → ℝ → V) (s t : ℝ) :
    dyadicSewingSum A 0 s t = A s t := by simp [dyadicSewingSum_def, dyadicNode_def]

/-- First-level dyadic sewing sum $S_1(A; s, t) = A(s, \frac{s+t}{2}) + A(\frac{s+t}{2}, t)$. -/
theorem dyadicSewingSum_one (A : ℝ → ℝ → V) (s t : ℝ) :
    dyadicSewingSum A 1 s t = A s ((s + t) / 2) + A ((s + t) / 2) t := by
  rw [dyadicSewingSum_def, show range (2 ^ 1) = {0, 1} by decide, sum_pair zero_ne_one]
  have hmid : dyadicNode s t 1 1 = (s + t) / 2 := by rw [dyadicNode_def]; ring
  have hend : dyadicNode s t 1 (1 + 1) = t := dyadicNode_two_pow s t 1
  rw [dyadicNode_zero_right, hmid, hend]

/-- Every dyadic sewing sum of the zero germ vanishes. -/
@[simp, grind =]
theorem dyadicSewingSum_zero_germ (n : ℕ) (s t : ℝ) :
    dyadicSewingSum (0 : ℝ → ℝ → V) n s t = 0 := by simp [dyadicSewingSum_def]

/-- Additivity of `dyadicSewingSum` in the germ argument. -/
theorem dyadicSewingSum_add (A B : ℝ → ℝ → V) (n : ℕ) (s t : ℝ) :
    dyadicSewingSum (A + B) n s t = dyadicSewingSum A n s t + dyadicSewingSum B n s t := by
  simp only [dyadicSewingSum_def, Pi.add_apply, sum_add_distrib]

/-- Subtraction linearity of `dyadicSewingSum` in the germ argument. -/
theorem dyadicSewingSum_sub (A B : ℝ → ℝ → V) (n : ℕ) (s t : ℝ) :
    dyadicSewingSum (A - B) n s t = dyadicSewingSum A n s t - dyadicSewingSum B n s t := by
  simp only [dyadicSewingSum_def, Pi.sub_apply, sum_sub_distrib]

/-- Scalar-multiplication linearity of `dyadicSewingSum` in the germ argument. -/
theorem dyadicSewingSum_smul {R : Type*} [Semiring R] [Module R V] (c : R) (A : ℝ → ℝ → V)
    (n : ℕ) (s t : ℝ) : dyadicSewingSum (c • A) n s t = c • dyadicSewingSum A n s t := by
  simp only [dyadicSewingSum_def, Pi.smul_apply, smul_sum]

/-- **Midpoint splitting of dyadic sewing sums**: for $m = \frac{s + t}{2}$,
$S_{n+1}(A; s, t) = S_n(A; s, m) + S_n(A; m, t)$. -/
theorem dyadicSewingSum_succ_eq_add_midpoint (A : ℝ → ℝ → V) (n : ℕ) (s t : ℝ) :
    dyadicSewingSum A (n + 1) s t =
      dyadicSewingSum A n s ((s + t) / 2) + dyadicSewingSum A n ((s + t) / 2) t := by
  rw [dyadicSewingSum_def, dyadicSewingSum_def, dyadicSewingSum_def,
    show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by ring, sum_range_add]
  congr 1
  · refine sum_congr rfl fun k _ ↦ ?_
    have hnode (j : ℕ) : dyadicNode s t (n + 1) j = dyadicNode s ((s + t) / 2) n j := by
      rw [dyadicNode_def, dyadicNode_def, pow_succ]; ring
    rw [hnode k, hnode (k + 1)]
  · refine sum_congr rfl fun k _ ↦ ?_
    have hnode (j : ℕ) : dyadicNode s t (n + 1) (2 ^ n + j) = dyadicNode ((s + t) / 2) t n j := by
      rw [dyadicNode_def, dyadicNode_def, pow_succ, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [pow_ne_zero n two_ne_zero]; ring
    rw [hnode k, show 2 ^ n + k + 1 = 2 ^ n + (k + 1) by omega, hnode (k + 1)]

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∑ j ∈ range (2 * m), g j = ∑ k ∈ range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-- **Dyadic defect telescoping**: the difference between consecutive dyadic sewing sums is the sum
of Hochschild coboundaries over the $2^n$ dyadic midpoint triples at level $n + 1$. -/
theorem dyadicSewingSum_sub_succ (A : ℝ → ℝ → V) (n : ℕ) (s t : ℝ) :
    dyadicSewingSum A n s t - dyadicSewingSum A (n + 1) s t =
      ∑ k ∈ range (2 ^ n),
        sewingCoboundary A (dyadicNode s t (n + 1) (2 * k))
          (dyadicNode s t (n + 1) (2 * k + 1)) (dyadicNode s t (n + 1) (2 * k + 2)) := by
  rw [dyadicSewingSum_def, dyadicSewingSum_def, pow_succ', sum_range_two_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  have h2 : dyadicNode s t (n + 1) (2 * k + 2) = dyadicNode s t n (k + 1) := by
    simpa only [Nat.mul_add, Nat.mul_one] using dyadicNode_succ_mul_two s t n (k + 1)
  rw [dyadicNode_succ_mul_two s t n k, h2, sewingCoboundary_apply]; abel

end CoboundaryAndDyadic

/-! ### Gubinelli's Banach-valued sewing lemma -/

section SewingBoundsAndMap
variable {E : Type*} [NormedAddCommGroup E]

/-- Gubinelli's sewing coboundary bound $\|(\delta_2 A)(s, u, t)\|_E \le K (t - s)^\theta$ across
all ordered triples $a \le s \le u \le t \le b$. -/
def HasSewingBoundOn (A : ℝ → ℝ → E) (a b K θ : ℝ) : Prop :=
  ∀ ⦃s u t : ℝ⦄, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
    ‖sewingCoboundary A s u t‖ ≤ K * (t - s) ^ θ

/-- Definitional unfolding of `HasSewingBoundOn`. -/
lemma hasSewingBoundOn_def (A : ℝ → ℝ → E) (a b K θ : ℝ) :
    HasSewingBoundOn A a b K θ =
      ∀ ⦃s u t : ℝ⦄, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
        ‖sewingCoboundary A s u t‖ ≤ K * (t - s) ^ θ := rfl

/-- Characterization of `HasSewingBoundOn` by the coboundary bound on ordered triples. -/
@[simp, grind =]
theorem hasSewingBoundOn_iff {A : ℝ → ℝ → E} {a b K θ : ℝ} :
    HasSewingBoundOn A a b K θ ↔
      ∀ ⦃s u t : ℝ⦄, a ≤ s → s ≤ u → u ≤ t → t ≤ b →
        ‖sewingCoboundary A s u t‖ ≤ K * (t - s) ^ θ := Iff.rfl

/-- The zero germ satisfies `HasSewingBoundOn` for every $K \ge 0$. -/
theorem hasSewingBoundOn_zero {a b K θ : ℝ} (hK : 0 ≤ K) :
    HasSewingBoundOn (0 : ℝ → ℝ → E) a b K θ := by
  intro s _ t _ hsu hut _; simp only [sewingCoboundary_zero, norm_zero]
  exact mul_nonneg hK (Real.rpow_nonneg (sub_nonneg.mpr (hsu.trans hut)) θ)

/-- Closure of `HasSewingBoundOn` under addition of germs. -/
theorem HasSewingBoundOn.add {A B : ℝ → ℝ → E} {a b KA KB θ : ℝ}
    (hA : HasSewingBoundOn A a b KA θ) (hB : HasSewingBoundOn B a b KB θ) :
    HasSewingBoundOn (A + B) a b (KA + KB) θ := by
  intro s u t hs hsu hut ht; rw [sewingCoboundary_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hA hs hsu hut ht) (hB hs hsu hut ht))

/-- Closure of `HasSewingBoundOn` under negation of germs. -/
theorem HasSewingBoundOn.neg {A : ℝ → ℝ → E} {a b K θ : ℝ}
    (hA : HasSewingBoundOn A a b K θ) : HasSewingBoundOn (-A) a b K θ := by
  intro s u t hs hsu hut ht; rw [sewingCoboundary_neg, norm_neg]; exact hA hs hsu hut ht

/-- Closure of `HasSewingBoundOn` under subtraction of germs. -/
theorem HasSewingBoundOn.sub {A B : ℝ → ℝ → E} {a b KA KB θ : ℝ}
    (hA : HasSewingBoundOn A a b KA θ) (hB : HasSewingBoundOn B a b KB θ) :
    HasSewingBoundOn (A - B) a b (KA + KB) θ := by rw [sub_eq_add_neg]; exact hA.add hB.neg

/-- Closure of `HasSewingBoundOn` under real scalar multiplication. -/
theorem HasSewingBoundOn.smul [NormedSpace ℝ E] {A : ℝ → ℝ → E} {a b K θ : ℝ} (c : ℝ)
    (hA : HasSewingBoundOn A a b K θ) : HasSewingBoundOn (c • A) a b (|c| * K) θ := by
  intro s u t hs hsu hut ht; rw [sewingCoboundary_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA hs hsu hut ht) (abs_nonneg c)

/-- Congruence of `HasSewingBoundOn` for germs agreeing on ordered pairs in $[a, b]$. -/
theorem HasSewingBoundOn.congr {A B : ℝ → ℝ → E} {a b K θ : ℝ}
    (hA : HasSewingBoundOn A a b K θ)
    (hAB : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → A s t = B s t) : HasSewingBoundOn B a b K θ := by
  intro s u t hs hsu hut ht
  rw [sewingCoboundary_apply, ← hAB hs (hsu.trans hut) ht, ← hAB hs hsu (hut.trans ht),
    ← hAB (hs.trans hsu) hut ht, ← sewingCoboundary_apply]
  exact hA hs hsu hut ht

/-- Under `HasSewingBoundOn` with $\theta > 0$, $A$ vanishes on the diagonal of $[a, b]$. -/
theorem HasSewingBoundOn.diag_eq_zero {A : ℝ → ℝ → E} {a b K θ : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hθ : 0 < θ) {s : ℝ} (hs : a ≤ s) (hsb : s ≤ b) :
    A s s = 0 := by
  have h := hA hs le_rfl le_rfl hsb
  rwa [sewingCoboundary_apply, sub_self, zero_sub, norm_neg, sub_self, Real.zero_rpow hθ.ne',
    mul_zero, norm_le_zero_iff] at h

/-- On any nondegenerate subinterval $a \le s < t \le b$, `HasSewingBoundOn` forces $K \ge 0$. -/
theorem HasSewingBoundOn.nonneg_const_of_lt {A : ℝ → ℝ → E} {a b K θ s t : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) : 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA hs le_rfl hst.le ht))
    (Real.rpow_pos_of_pos (sub_pos.mpr hst) θ)

/-- Positive `[Nontrivial]` witness for `HasSewingBoundOn` on $[0, 1]$ with $\theta = 2$. -/
theorem exists_hasSewingBoundOn_nontrivial [NormedSpace ℝ E] [Nontrivial E] :
    ∃ A : ℝ → ℝ → E, HasSewingBoundOn A 0 1 2 2 ∧ A 0 1 ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set u := (‖v‖⁻¹) • v
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine ⟨fun s t ↦ ((t - s) ^ 2) • u, fun s w t _ hsw hwt _ ↦ ?_,
    by simp [u, hv, norm_ne_zero_iff.mpr hv]⟩
  have hcob : sewingCoboundary (fun x y ↦ ((y - x) ^ 2) • u) s w t =
      (2 * (w - s) * (t - w)) • u := by
    simp only [sewingCoboundary_apply, ← sub_smul]; congr 1; ring
  rw [hcob, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, Real.rpow_two]
  have hws : 0 ≤ w - s := sub_nonneg.mpr hsw
  have htw : 0 ≤ t - w := sub_nonneg.mpr hwt
  rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg (w - s), sq_nonneg (t - w)]

/-- Negative `[Nontrivial]` witness for `HasSewingBoundOn` on $[0, 1]$ with $\theta = 2$. -/
theorem exists_not_hasSewingBoundOn_nontrivial [Nontrivial E] :
    ∃ A : ℝ → ℝ → E, ¬ HasSewingBoundOn A 0 1 1 2 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun _ _ ↦ v, fun hA ↦ hv (hA.diag_eq_zero two_pos le_rfl zero_le_one)⟩

/-- **Gubinelli's sewing map** $\mathcal{I}(A)(s, t) = \lim_{n \to \infty} S_n(A; s, t)$. -/
noncomputable def sewingMap (A : ℝ → ℝ → E) (s t : ℝ) : E :=
  Filter.atTop.limUnder (fun n ↦ dyadicSewingSum A n s t)

/-- Definitional unfolding of `sewingMap`. -/
lemma sewingMap_def (A : ℝ → ℝ → E) (s t : ℝ) :
    sewingMap A s t = Filter.atTop.limUnder (fun n ↦ dyadicSewingSum A n s t) := rfl

/-- Congruence of `sewingMap` for germs agreeing on ordered pairs in $[a, b]$. -/
theorem sewingMap_congr_on {A B : ℝ → ℝ → E} {a b : ℝ}
    (hAB : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → A s t = B s t)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : sewingMap A s t = sewingMap B s t := by
  rw [sewingMap_def, sewingMap_def]; congr 1 with n; refine sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < 2 ^ n := mem_range.mp hk
  exact hAB (dyadicNode_mem_Icc hs hst ht hk_lt.le).1 (dyadicNode_mono hst n (Nat.le_succ k))
    (dyadicNode_mem_Icc hs hst ht (Nat.succ_le_of_lt hk_lt)).2

/-- The sewing map of the zero germ vanishes identically. -/
@[simp, grind =]
theorem sewingMap_zero (s t : ℝ) : sewingMap (0 : ℝ → ℝ → E) s t = 0 := by
  rw [sewingMap_def]; simp only [dyadicSewingSum_zero_germ]; exact tendsto_const_nhds.limUnder_eq

private lemma dyadic_rpow_sum_identity (C d θ : ℝ) (hd : 0 ≤ d) (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ) * (C * (d / (2 : ℝ) ^ n) ^ θ) = C * d ^ θ * ((2 : ℝ) ^ (1 - θ)) ^ n := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.div_rpow hd (by positivity), div_eq_mul_inv]
  have h1 : (((2 : ℝ) ^ n) ^ θ)⁻¹ = (2 : ℝ) ^ (-(n : ℝ) * θ) := by
    rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul two_pos.le, ← Real.rpow_neg two_pos.le]
    congr 1; ring
  have h2 : ((2 : ℝ) ^ (1 - θ)) ^ n = (2 : ℝ) ^ ((1 - θ) * (n : ℝ)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - θ)) n, ← Real.rpow_mul two_pos.le]
  have h3 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * θ) = (2 : ℝ) ^ ((1 - θ) * (n : ℝ)) := by
    rw [← Real.rpow_natCast 2 n, ← Real.rpow_add two_pos]; congr 1; ring
  rw [h1, h2]
  calc (2 : ℝ) ^ n * (C * (d ^ θ * (2 : ℝ) ^ (-(n : ℝ) * θ)))
      = C * d ^ θ * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * θ)) := by ring
    _ = C * d ^ θ * (2 : ℝ) ^ ((1 - θ) * (n : ℝ)) := by rw [h3]

/-- Geometric decay of consecutive dyadic sewing sums under `HasSewingBoundOn`. -/
theorem dist_dyadicSewingSum_succ_le {A : ℝ → ℝ → E} {a b K θ : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hθ : 0 < θ) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) (n : ℕ) :
    dist (dyadicSewingSum A n s t) (dyadicSewingSum A (n + 1) s t) ≤
      K * (t - s) ^ θ * ((2 : ℝ) ^ (1 - θ)) ^ n := by
  rcases hst.eq_or_lt with rfl | _
  · simp [dyadicSewingSum_def, hA.diag_eq_zero hθ hs ht, Real.zero_rpow hθ.ne']
  · rw [dist_eq_norm, dyadicSewingSum_sub_succ]
    calc ‖∑ k ∈ range (2 ^ n), sewingCoboundary A (dyadicNode s t (n + 1) (2 * k))
            (dyadicNode s t (n + 1) (2 * k + 1)) (dyadicNode s t (n + 1) (2 * k + 2))‖
        ≤ ∑ k ∈ range (2 ^ n), ‖sewingCoboundary A (dyadicNode s t (n + 1) (2 * k))
            (dyadicNode s t (n + 1) (2 * k + 1)) (dyadicNode s t (n + 1) (2 * k + 2))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ range (2 ^ n), K * ((t - s) / (2 : ℝ) ^ n) ^ θ := sum_le_sum fun k hk ↦ by
          have hk_lt : k < 2 ^ n := mem_range.mp hk
          have h2k2 : 2 * k + 2 ≤ 2 ^ (n + 1) := by rw [pow_succ']; omega
          have hspan : dyadicNode s t (n + 1) (2 * k + 2) - dyadicNode s t (n + 1) (2 * k) =
              (t - s) / (2 : ℝ) ^ n := by
            rw [dyadicNode_succ_mul_two,
              show 2 * k + 2 = 2 * (k + 1) by omega, dyadicNode_succ_mul_two, dyadicNode_succ_sub]
          simpa only [hspan] using hA
            (dyadicNode_mem_Icc hs hst ht (by omega : 2 * k ≤ 2 ^ (n + 1))).1
            (dyadicNode_mono hst (n + 1) (Nat.le_succ (2 * k)))
            (dyadicNode_mono hst (n + 1) (Nat.le_succ (2 * k + 1)))
            (dyadicNode_mem_Icc hs hst ht h2k2).2
      _ = K * (t - s) ^ θ * ((2 : ℝ) ^ (1 - θ)) ^ n := by
          rw [sum_const, card_range, nsmul_eq_mul]
          exact dyadic_rpow_sum_identity K (t - s) θ (sub_nonneg.mpr hst) n

/-- Under `HasSewingBoundOn` with $\theta > 1$, dyadic sewing sums form a Cauchy sequence. -/
theorem cauchySeq_dyadicSewingSum {A : ℝ → ℝ → E} {a b K θ : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hθ : 1 < θ) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) : CauchySeq (fun n ↦ dyadicSewingSum A n s t) :=
  cauchySeq_of_le_geometric ((2 : ℝ) ^ (1 - θ)) (K * (t - s) ^ θ)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    (dist_dyadicSewingSum_succ_le hA (zero_lt_one.trans hθ) hs hst ht)

section Complete
variable [CompleteSpace E]

/-- **Dyadic convergence of Gubinelli's sewing sums**: for $\theta > 1$,
$S_n(A; s, t) \to \mathcal{I}(A)(s, t)$ on every ordered pair $a \le s \le t \le b$. -/
theorem tendsto_dyadicSewingSum {A : ℝ → ℝ → E} {a b K θ : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hθ : 1 < θ) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) : Tendsto (fun n ↦ dyadicSewingSum A n s t) atTop (𝓝 (sewingMap A s t)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_dyadicSewingSum hA hθ hs hst ht)
  rwa [sewingMap_def, hL.limUnder_eq]

/-- **Gubinelli's superlinear remainder bound**: for $a \le s \le t \le b$ and $\theta > 1$,
$\|\mathcal{I}(A)(s, t) - A(s, t)\|_E \le \frac{K}{1 - 2^{1 - \theta}} (t - s)^\theta$. -/
theorem norm_sewingMap_sub_le {A : ℝ → ℝ → E} {a b K θ : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hθ : 1 < θ) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) : ‖sewingMap A s t - A s t‖ ≤ K / (1 - (2 : ℝ) ^ (1 - θ)) * (t - s) ^ θ := by
  have hd := dist_le_of_le_geometric_of_tendsto₀ ((2 : ℝ) ^ (1 - θ)) (K * (t - s) ^ θ)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    (dist_dyadicSewingSum_succ_le hA (zero_lt_one.trans hθ) hs hst ht)
    (tendsto_dyadicSewingSum hA hθ hs hst ht)
  rw [dyadicSewingSum_zero, dist_comm, dist_eq_norm] at hd
  simpa only [mul_div_right_comm] using hd

/-- Diagonal vanishing of `sewingMap` on $[a, b]$. -/
theorem sewingMap_self {A : ℝ → ℝ → E} {a b K θ : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hθ : 1 < θ) {s : ℝ} (hs : a ≤ s) (hsb : s ≤ b) :
    sewingMap A s s = 0 := by
  have h := norm_sewingMap_sub_le hA hθ hs le_rfl hsb
  rwa [hA.diag_eq_zero (zero_lt_one.trans hθ) hs hsb, sub_zero, sub_self,
    Real.zero_rpow (by positivity), mul_zero, norm_le_zero_iff] at h

/-- Additivity of `sewingMap` in the germ argument. -/
theorem sewingMap_add {A B : ℝ → ℝ → E} {a b KA KB θA θB : ℝ}
    (hA : HasSewingBoundOn A a b KA θA) (hθA : 1 < θA)
    (hB : HasSewingBoundOn B a b KB θB) (hθB : 1 < θB)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    sewingMap (A + B) s t = sewingMap A s t + sewingMap B s t := by
  have htAB : Tendsto (fun n ↦ dyadicSewingSum (A + B) n s t) atTop
      (𝓝 (sewingMap A s t + sewingMap B s t)) := by
    simpa only [dyadicSewingSum_add] using
      (tendsto_dyadicSewingSum hA hθA hs hst ht).add (tendsto_dyadicSewingSum hB hθB hs hst ht)
  rw [sewingMap_def, htAB.limUnder_eq]

/-- Subtraction linearity of `sewingMap` in the germ argument. -/
theorem sewingMap_sub {A B : ℝ → ℝ → E} {a b KA KB θA θB : ℝ}
    (hA : HasSewingBoundOn A a b KA θA) (hθA : 1 < θA)
    (hB : HasSewingBoundOn B a b KB θB) (hθB : 1 < θB)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    sewingMap (A - B) s t = sewingMap A s t - sewingMap B s t := by
  have htAB : Tendsto (fun n ↦ dyadicSewingSum (A - B) n s t) atTop
      (𝓝 (sewingMap A s t - sewingMap B s t)) := by
    simpa only [dyadicSewingSum_sub] using
      (tendsto_dyadicSewingSum hA hθA hs hst ht).sub (tendsto_dyadicSewingSum hB hθB hs hst ht)
  rw [sewingMap_def, htAB.limUnder_eq]

/-- Real scalar-multiplication linearity of `sewingMap`. -/
theorem sewingMap_smul [NormedSpace ℝ E] (c : ℝ) {A : ℝ → ℝ → E} {a b K θ : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hθ : 1 < θ)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    sewingMap (c • A) s t = c • sewingMap A s t := by
  have htcA : Tendsto (fun n ↦ dyadicSewingSum (c • A) n s t) atTop (𝓝 (c • sewingMap A s t)) := by
    simpa only [dyadicSewingSum_smul] using (tendsto_dyadicSewingSum hA hθ hs hst ht).const_smul c
  rw [sewingMap_def, htcA.limUnder_eq]

end Complete

end SewingBoundsAndMap

end ProbabilityTheory
