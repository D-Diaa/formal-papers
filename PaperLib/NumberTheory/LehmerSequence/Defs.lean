module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Homogeneous Binary Recurrences and Lehmer Sequences

This module develops the algebraic and analytic foundations of homogeneous second-order linear
recurrence sequences with zero initial term and of complex and integer Lehmer and companion Lehmer
sequences: the generalized Binet formula, the root-of-unity characterization of non-vanishing, the
strict dominant-root modulus bound $|\zeta| > 1$, Binet bridges between complex and integer Lehmer
sequences, fourth-order shift recurrences, duplication and norm identities, and Euclidean step
identities.

## Main declarations

* `homBinaryRec`: homogeneous binary recurrence sequence $u_0 = 0$, $u_1 = u_1$,
  $u_{k + 2} = a_1 u_{k + 1} + a_2 u_k$ over a commutative ring.
* `homBinaryRec_binet`: generalized Binet formula
  $u_k = \frac{\alpha^k - \beta^k}{\alpha - \beta} u_1$ over $\mathbb{C}$.
* `forall_homBinaryRec_int_ne_zero_iff`: equivalence between non-vanishing $u_k \ne 0$ for all
  $k \ge 1$ and $\alpha / \beta$ not being a root of unity when $\alpha \ne \beta$.
* `IsLehmerPair`: mixin typeclass asserting that characteristic roots $(\zeta, \eta) \in
  \mathbb{C}^2$ and integer parameters $(c_1, c_2) \in \mathbb{Z}^2$ form a non-degenerate coprime
  ordered Lehmer pair.
* `lehmerSeqComplex`, `lehmerSeqInt`, `lehmerCompanionInt`: complex Lehmer sequence, integer
  Lehmer sequence $\widetilde{u}_k$, and integer companion Lehmer sequence $\widetilde{v}_k$.
* `IsLehmerPair.one_lt_norm_zeta`, `IsLehmerPair.cast_lehmerSeqInt`,
  `IsLehmerPair.lehmerSeqInt_ne_zero`: strict dominant modulus $|\zeta| > 1$, Binet bridge, and
  non-vanishing $\widetilde{u}_k \ne 0$ for $k \ge 1$.
* `IsLehmerPair.lehmerSeqInt_two_mul`, `IsLehmerPair.lehmerCompanionInt_sq_sub_of_even`,
  `IsLehmerPair.lehmerCompanionInt_sq_sub_of_odd`, `IsLehmerPair.lehmerSeqInt_two_mul_add`,
  `IsLehmerPair.lehmerSeqInt_two_mul_sub`: duplication, norm, and Euclidean step identities.
-/

@[expose] public section

section HomogeneousBinaryRecurrenceRing

variable {R : Type*} [CommRing R]

/-- The homogeneous second-order linear recurrence sequence $(u_k)_{k \ge 0}$ over a commutative
ring $R$ with coefficients $(a_1, a_2)$ and first term $u_1$, defined by iterating
$(x, y) \mapsto (y, a_1 y + a_2 x)$ from $(0, u_1)$. -/
def homBinaryRec (a₁ a₂ u₁ : R) (k : ℕ) : R :=
  ((fun p : R × R ↦ (p.2, a₁ * p.2 + a₂ * p.1))^[k] (0, u₁)).1

/-- Definitional unfolding of `homBinaryRec` via companion-pair iteration from $(0, u_1)$. -/
lemma homBinaryRec_def (a₁ a₂ u₁ : R) (k : ℕ) :
    homBinaryRec a₁ a₂ u₁ k =
      ((fun p : R × R ↦ (p.2, a₁ * p.2 + a₂ * p.1))^[k] (0, u₁)).1 := rfl

private lemma homBinaryRec_pair_snd (a₁ a₂ u₁ : R) (k : ℕ) :
    ((fun p : R × R ↦ (p.2, a₁ * p.2 + a₂ * p.1))^[k] (0, u₁)).2 =
      homBinaryRec a₁ a₂ u₁ (k + 1) := by
  rw [homBinaryRec_def, Function.iterate_succ_apply']

/-- Initial value $u_0 = 0$ of `homBinaryRec`. -/
@[simp, grind =]
theorem homBinaryRec_zero (a₁ a₂ u₁ : R) : homBinaryRec a₁ a₂ u₁ 0 = 0 := rfl

/-- Initial value $u_1$ of `homBinaryRec`. -/
@[simp, grind =]
theorem homBinaryRec_one (a₁ a₂ u₁ : R) : homBinaryRec a₁ a₂ u₁ 1 = u₁ := rfl

/-- Two-step recurrence $u_{k + 2} = a_1 u_{k + 1} + a_2 u_k$ for `homBinaryRec`. -/
@[simp, grind =]
theorem homBinaryRec_add_two (a₁ a₂ u₁ : R) (k : ℕ) :
    homBinaryRec a₁ a₂ u₁ (k + 2) =
      a₁ * homBinaryRec a₁ a₂ u₁ (k + 1) + a₂ * homBinaryRec a₁ a₂ u₁ k := by
  rw [homBinaryRec_def, Function.iterate_succ_apply', Function.iterate_succ_apply']
  simp only [homBinaryRec_pair_snd, ← homBinaryRec_def]

/-- Ring homomorphisms commute with `homBinaryRec`. -/
theorem homBinaryRec_map {S : Type*} [CommRing S] (f : R →+* S) (a₁ a₂ u₁ : R) (k : ℕ) :
    f (homBinaryRec a₁ a₂ u₁ k) = homBinaryRec (f a₁) (f a₂) (f u₁) k := by
  suffices h : ∀ n,
      f (homBinaryRec a₁ a₂ u₁ n) = homBinaryRec (f a₁) (f a₂) (f u₁) n ∧
        f (homBinaryRec a₁ a₂ u₁ (n + 1)) = homBinaryRec (f a₁) (f a₂) (f u₁) (n + 1) from
    (h k).1
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    exact ⟨ih.2, by simp only [homBinaryRec_add_two, map_add, map_mul, ih.1, ih.2]⟩

/-- Over any commutative ring $R$, if $\alpha + \beta = a_1$ and $\alpha \beta = -a_2$, then
$(\alpha - \beta) u_k = (\alpha^k - \beta^k) u_1$ for all $k \ge 0$. -/
theorem sub_mul_homBinaryRec_eq {a₁ a₂ u₁ α β : R} (hsum : α + β = a₁) (hprod : α * β = -a₂)
    (k : ℕ) :
    (α - β) * homBinaryRec a₁ a₂ u₁ k = (α ^ k - β ^ k) * u₁ := by
  have ha₂ : a₂ = -(α * β) := neg_eq_iff_eq_neg.mp hprod.symm
  suffices h : ∀ n,
      (α - β) * homBinaryRec a₁ a₂ u₁ n = (α ^ n - β ^ n) * u₁ ∧
        (α - β) * homBinaryRec a₁ a₂ u₁ (n + 1) = (α ^ (n + 1) - β ^ (n + 1)) * u₁ from
    (h k).1
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    calc
      (α - β) * homBinaryRec a₁ a₂ u₁ (n + 2)
        = (α + β) * ((α - β) * homBinaryRec a₁ a₂ u₁ (n + 1)) -
            α * β * ((α - β) * homBinaryRec a₁ a₂ u₁ n) := by
          rw [homBinaryRec_add_two, ← hsum, ha₂]; ring
      _ = (α ^ (n + 2) - β ^ (n + 2)) * u₁ := by rw [ih.2, ih.1]; ring

/-- Repeated-root closed form: if $\alpha + \alpha = a_1$ and $\alpha^2 = -a_2$, then
$u_k = k \alpha^{k - 1} u_1$ for all $k \ge 1$. -/
theorem homBinaryRec_eq_of_charRoots_eq {a₁ a₂ u₁ α : R} (hsum : α + α = a₁)
    (hprod : α * α = -a₂) {k : ℕ} (hk : 1 ≤ k) :
    homBinaryRec a₁ a₂ u₁ k = (k : R) * α ^ (k - 1) * u₁ := by
  have ha₂ : a₂ = -(α * α) := neg_eq_iff_eq_neg.mp hprod.symm
  suffices h : ∀ m,
      homBinaryRec a₁ a₂ u₁ (m + 1) = ((m + 1 : ℕ) : R) * α ^ m * u₁ ∧
        homBinaryRec a₁ a₂ u₁ (m + 2) = ((m + 2 : ℕ) : R) * α ^ (m + 1) * u₁ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (h m).1
  intro m
  induction m with
  | zero =>
    simp only [zero_add, homBinaryRec_one, Nat.cast_one, pow_zero, one_mul, homBinaryRec_add_two,
      homBinaryRec_zero, mul_zero, add_zero, ← hsum, Nat.cast_ofNat, pow_one, true_and]
    ring
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [homBinaryRec_add_two, ih.2, ih.1, ← hsum, ha₂]
    push_cast
    ring

end HomogeneousBinaryRecurrenceRing

section HomogeneousBinaryRecurrenceComplex

/-- For any integers $a_1, a_2 \in \mathbb{Z}$, there exists an ordered pair of complex
characteristic roots $(\alpha, \beta) \in \mathbb{C}^2$ with $\alpha + \beta = a_1$,
$\alpha \beta = -a_2$, and $|\beta| \le |\alpha|$. -/
theorem exists_ordered_charRoots (a₁ a₂ : ℤ) :
    ∃ α β : ℂ, α + β = (a₁ : ℂ) ∧ α * β = -(a₂ : ℂ) ∧ ‖β‖ ≤ ‖α‖ := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq ((a₁ : ℂ) ^ 2 + 4 * (a₂ : ℂ)) zero_lt_two
  let ρ₁ : ℂ := ((a₁ : ℂ) + δ) / 2
  let ρ₂ : ℂ := ((a₁ : ℂ) - δ) / 2
  have hsum : ρ₁ + ρ₂ = (a₁ : ℂ) := by dsimp [ρ₁, ρ₂]; ring
  have hprod : ρ₁ * ρ₂ = -(a₂ : ℂ) := by dsimp [ρ₁, ρ₂]; linear_combination -hδ / 4
  rcases le_total ‖ρ₂‖ ‖ρ₁‖ with hle | hle
  · exact ⟨ρ₁, ρ₂, hsum, hprod, hle⟩
  · exact ⟨ρ₂, ρ₁, by rw [add_comm, hsum], by rw [mul_comm, hprod], hle⟩

/-- If $\alpha \beta = -a_2$ in $\mathbb{C}$ with $a_2 \ne 0$, then $\alpha \ne 0$. -/
theorem charRoot_left_ne_zero {a₂ : ℤ} {α β : ℂ} (hprod : α * β = -(a₂ : ℂ)) (ha₂ : a₂ ≠ 0) :
    α ≠ 0 :=
  left_ne_zero_of_mul <| hprod.symm ▸ neg_ne_zero.mpr (Int.cast_ne_zero.mpr ha₂)

/-- If $\alpha \beta = -a_2$ in $\mathbb{C}$ with $a_2 \ne 0$, then $\beta \ne 0$. -/
theorem charRoot_right_ne_zero {a₂ : ℤ} {α β : ℂ} (hprod : α * β = -(a₂ : ℂ)) (ha₂ : a₂ ≠ 0) :
    β ≠ 0 :=
  right_ne_zero_of_mul <| hprod.symm ▸ neg_ne_zero.mpr (Int.cast_ne_zero.mpr ha₂)

/-- Characteristic roots satisfying $\alpha + \beta = a_1$ and $\alpha \beta = -a_2$ coincide if
and only if $a_1^2 + 4 a_2 = 0$. -/
theorem charRoots_eq_iff_disc_eq_zero {a₁ a₂ : ℤ} {α β : ℂ} (hsum : α + β = (a₁ : ℂ))
    (hprod : α * β = -(a₂ : ℂ)) :
    α = β ↔ a₁ ^ 2 + 4 * a₂ = 0 := by
  have hsq : (α - β) ^ 2 = ((a₁ ^ 2 + 4 * a₂ : ℤ) : ℂ) := by
    push_cast
    linear_combination (α + β + a₁) * hsum - 4 * hprod
  rw [← sub_eq_zero, ← sq_eq_zero_iff, hsq, Int.cast_eq_zero]

/-- If $\alpha \beta \ne 0$ and $(\alpha / \beta)^m \ne 1$ for every $m \ge 1$, then
$\alpha \ne \beta$. -/
theorem charRoots_ne_of_not_pow_eq_one {α β : ℂ} (hprod : α * β ≠ 0)
    (hnotroot : ∀ m : ℕ, 1 ≤ m → (α / β) ^ m ≠ 1) : α ≠ β := by
  rintro rfl
  exact hnotroot 1 le_rfl (by simp [div_self (left_ne_zero_of_mul hprod)])

/-- Generalized Binet formula over $\mathbb{C}$: if $\alpha + \beta = a_1$, $\alpha \beta = -a_2$
is nonzero, and $\alpha / \beta$ is not a root of unity, then
$u_k = \frac{\alpha^k - \beta^k}{\alpha - \beta} u_1$ for every $k \ge 0$. -/
theorem homBinaryRec_binet {a₁ a₂ u₁ α β : ℂ} (hsum : α + β = a₁) (hprod : α * β = -a₂)
    (ha₂ : a₂ ≠ 0) (hnotroot : ∀ m : ℕ, 1 ≤ m → (α / β) ^ m ≠ 1) (k : ℕ) :
    homBinaryRec a₁ a₂ u₁ k = (α ^ k - β ^ k) / (α - β) * u₁ := by
  have hne : α - β ≠ 0 := sub_ne_zero.mpr <|
    charRoots_ne_of_not_pow_eq_one (hprod.symm ▸ neg_ne_zero.mpr ha₂) hnotroot
  rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm]
  exact sub_mul_homBinaryRec_eq (u₁ := u₁) hsum hprod k

/-- For an integer homogeneous binary recurrence with nonzero $a_2, u_1$ whose characteristic
root ratio $\alpha / \beta$ is not a root of unity, $u_k \ne 0$ for every $k \ge 1$. -/
theorem homBinaryRec_int_ne_zero {a₁ a₂ u₁ : ℤ} {α β : ℂ} (ha₂ : a₂ ≠ 0) (hu₁ : u₁ ≠ 0)
    (hsum : α + β = (a₁ : ℂ)) (hprod : α * β = -(a₂ : ℂ))
    (hnotroot : ∀ m : ℕ, 1 ≤ m → (α / β) ^ m ≠ 1) {k : ℕ} (hk : 1 ≤ k) :
    homBinaryRec a₁ a₂ u₁ k ≠ 0 := by
  intro hk0
  have hcast : homBinaryRec (a₁ : ℂ) (a₂ : ℂ) (u₁ : ℂ) k = 0 := by
    simpa using (homBinaryRec_map (Int.castRingHom ℂ) a₁ a₂ u₁ k).symm.trans
      (congrArg (Int.castRingHom ℂ) hk0)
  have hid := sub_mul_homBinaryRec_eq (u₁ := (u₁ : ℂ)) hsum hprod k
  rw [hcast, mul_zero] at hid
  have hpow : α ^ k = β ^ k :=
    sub_eq_zero.mp ((mul_eq_zero.mp hid.symm).resolve_right (Int.cast_ne_zero.mpr hu₁))
  have hdiv : (α / β) ^ k = 1 := by
    rw [div_pow, hpow, div_self (pow_ne_zero k (charRoot_right_ne_zero hprod ha₂))]
  exact hnotroot k hk hdiv

/-- When $\alpha \ne \beta$ and $a_2, u_1 \ne 0$, the integer binary recurrence satisfies
$u_k \ne 0$ for all $k \ge 1$ if and only if $(\alpha / \beta)^m \ne 1$ for all $m \ge 1$. -/
theorem forall_homBinaryRec_int_ne_zero_iff {a₁ a₂ u₁ : ℤ} {α β : ℂ} (ha₂ : a₂ ≠ 0)
    (hu₁ : u₁ ≠ 0) (hsum : α + β = (a₁ : ℂ)) (hprod : α * β = -(a₂ : ℂ)) (hne : α ≠ β) :
    (∀ k : ℕ, 1 ≤ k → homBinaryRec a₁ a₂ u₁ k ≠ 0) ↔
      ∀ m : ℕ, 1 ≤ m → (α / β) ^ m ≠ 1 := by
  refine ⟨fun h m hm hroot ↦ ?_, fun h k hk ↦ homBinaryRec_int_ne_zero ha₂ hu₁ hsum hprod h hk⟩
  have hβ : β ≠ 0 := charRoot_right_ne_zero hprod ha₂
  have hpow : α ^ m = β ^ m := by
    rwa [div_pow, div_eq_iff (pow_ne_zero m hβ), one_mul] at hroot
  have hid := sub_mul_homBinaryRec_eq (u₁ := (u₁ : ℂ)) hsum hprod m
  rw [hpow, sub_self, zero_mul] at hid
  have hcast0 : homBinaryRec (a₁ : ℂ) (a₂ : ℂ) (u₁ : ℂ) m = 0 :=
    (mul_eq_zero.mp hid).resolve_left (sub_ne_zero.mpr hne)
  have hint0 : homBinaryRec a₁ a₂ u₁ m = 0 := by
    have hmap := homBinaryRec_map (Int.castRingHom ℂ) a₁ a₂ u₁ m
    simp only [eq_intCast] at hmap
    exact Int.cast_injective (hmap.trans (by simpa using hcast0))
  exact h m hm hint0

/-- Concrete repeated-root evaluation for $(a_1, a_2, u_1) = (2, -1, 1)$ where $\alpha = \beta = 1$
gives $u_k = k$ for every $k \ge 1$. -/
theorem homBinaryRec_repeated_witness_eq {k : ℕ} (hk : 1 ≤ k) :
    homBinaryRec (2 : ℤ) (-1) 1 k = k := by
  simpa using homBinaryRec_eq_of_charRoots_eq (a₁ := (2 : ℤ)) (a₂ := -1) (u₁ := 1) (α := 1)
    (by norm_num) (by norm_num) hk

/-- Concrete repeated-root witness $(a_1, a_2, u_1) = (2, -1, 1)$ where $\alpha = \beta = 1$ gives
$(\alpha / \beta)^1 = 1$ while $u_k \ne 0$ for every $k \ge 1$. -/
theorem homBinaryRec_repeated_witness_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    homBinaryRec (2 : ℤ) (-1) 1 k ≠ 0 := by
  rw [homBinaryRec_repeated_witness_eq hk]; omega

end HomogeneousBinaryRecurrenceComplex

section LehmerPair

/-- Mixin typeclass asserting that complex characteristic roots $(\zeta, \eta) \in \mathbb{C}^2$
and integer parameters $(c_1, c_2) \in \mathbb{Z}^2$ form a non-degenerate coprime ordered Lehmer
pair: $(\zeta + \eta)^2 = c_1$, $\zeta \eta = c_2$, $c_1 \ne 0$, $c_2 \ne 0$,
$\gcd(|c_1|, |c_2|) = 1$, $|\eta| \le |\zeta|$, and $(\zeta / \eta)^m \ne 1$ for every
$m \ge 1$. -/
class IsLehmerPair (ζ η : ℂ) (c₁ c₂ : ℤ) : Prop where
  /-- Symmetric square-sum identity $(\zeta + \eta)^2 = c_1$. -/
  add_sq_eq : (ζ + η) ^ 2 = (c₁ : ℂ)
  /-- Symmetric product identity $\zeta \eta = c_2$. -/
  mul_eq : ζ * η = (c₂ : ℂ)
  /-- Non-vanishing of the first integer parameter $c_1 \ne 0$. -/
  c1_ne_zero : c₁ ≠ 0
  /-- Non-vanishing of the second integer parameter $c_2 \ne 0$. -/
  c2_ne_zero : c₂ ≠ 0
  /-- Coprimality $\gcd(|c_1|, |c_2|) = 1$ of the integer parameters. -/
  coprime_c1_c2 : Nat.Coprime c₁.natAbs c₂.natAbs
  /-- Dominant-root ordering $|\eta| \le |\zeta|$. -/
  norm_eta_le_norm_zeta : ‖η‖ ≤ ‖ζ‖
  /-- Non-degeneracy: $(\zeta / \eta)^m \ne 1$ for every $m \ge 1$. -/
  div_pow_ne_one : ∀ {m : ℕ}, 1 ≤ m → (ζ / η) ^ m ≠ 1

/-- Unfolding characterization of `IsLehmerPair`. -/
@[grind =]
theorem isLehmerPair_iff {ζ η : ℂ} {c₁ c₂ : ℤ} :
    IsLehmerPair ζ η c₁ c₂ ↔
      (ζ + η) ^ 2 = (c₁ : ℂ) ∧ ζ * η = (c₂ : ℂ) ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
        Nat.Coprime c₁.natAbs c₂.natAbs ∧ ‖η‖ ≤ ‖ζ‖ ∧ ∀ m : ℕ, 1 ≤ m → (ζ / η) ^ m ≠ 1 :=
  ⟨fun h ↦ ⟨h.add_sq_eq, h.mul_eq, h.c1_ne_zero, h.c2_ne_zero, h.coprime_c1_c2,
    h.norm_eta_le_norm_zeta, fun _ hm ↦ h.div_pow_ne_one hm⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, fun hm ↦ h7 _ hm⟩⟩

/-- Dominant complex root $\zeta = (1 + \sqrt{5}) / 2 \in \mathbb{C}$ of the Fibonacci Lehmer
pair. -/
noncomputable def fibLehmerZeta : ℂ := (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)

/-- Definitional unfolding of `fibLehmerZeta`. -/
theorem fibLehmerZeta_def : fibLehmerZeta = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) := rfl

/-- Conjugate complex root $\eta = (1 - \sqrt{5}) / 2 \in \mathbb{C}$ of the Fibonacci Lehmer
pair. -/
noncomputable def fibLehmerEta : ℂ := (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)

/-- Definitional unfolding of `fibLehmerEta`. -/
theorem fibLehmerEta_def : fibLehmerEta = (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) := rfl

/-- Positive witness: the Fibonacci roots $((1 + \sqrt{5}) / 2, (1 - \sqrt{5}) / 2)$ and integer
parameters $(1, -1)$ form a Lehmer pair. -/
instance instIsLehmerPairFib : IsLehmerPair fibLehmerZeta fibLehmerEta 1 (-1) := by
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt2 : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hzeta_norm : ‖fibLehmerZeta‖ = (1 + Real.sqrt 5) / 2 := by
    rw [fibLehmerZeta_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have heta_norm : ‖fibLehmerEta‖ = (Real.sqrt 5 - 1) / 2 := by
    rw [fibLehmerEta_def, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  refine ⟨?_, ?_, by decide, by decide, by decide, by linarith, fun {m} hm hpow ↦ ?_⟩
  · rw [fibLehmerZeta_def, fibLehmerEta_def]; norm_cast; ring
  · rw [fibLehmerZeta_def, fibLehmerEta_def]
    exact_mod_cast (by nlinarith [hs5_sq] :
      (1 + Real.sqrt 5) / 2 * ((1 - Real.sqrt 5) / 2) = (-1 : ℝ))
  · have hnorm_div : 1 < ‖fibLehmerZeta / fibLehmerEta‖ := by
      rw [norm_div, hzeta_norm, heta_norm, one_lt_div (by linarith)]; linarith
    have hnorm_pow : 1 < ‖(fibLehmerZeta / fibLehmerEta) ^ m‖ := by
      rw [norm_pow]; exact one_lt_pow₀ hnorm_div (by omega)
    rw [hpow, norm_one] at hnorm_pow
    exact lt_irrefl 1 hnorm_pow

/-- Negative witness: $(1 + i, 1 - i, 2, 2)$ fails `IsLehmerPair` because $\gcd(2, 2) \ne 1$. -/
theorem not_isLehmerPair_two_two :
    ¬ IsLehmerPair (1 + Complex.I) (1 - Complex.I) 2 2 := fun h ↦
  absurd h.coprime_c1_c2 (by decide)

/-- Non-vacuity witness: there exist $(\zeta, \eta, c_1, c_2)$ satisfying `IsLehmerPair`. -/
theorem exists_isLehmerPair : ∃ (ζ η : ℂ) (c₁ c₂ : ℤ), IsLehmerPair ζ η c₁ c₂ :=
  ⟨fibLehmerZeta, fibLehmerEta, 1, -1, inferInstance⟩

/-- Non-tautology witness: there exist $(\zeta, \eta, c_1, c_2)$ failing `IsLehmerPair`. -/
theorem exists_not_isLehmerPair : ∃ (ζ η : ℂ) (c₁ c₂ : ℤ), ¬ IsLehmerPair ζ η c₁ c₂ :=
  ⟨1 + Complex.I, 1 - Complex.I, 2, 2, not_isLehmerPair_two_two⟩

end LehmerPair

section LehmerSequenceDefinitions

/-- The complex Lehmer sequence $\widetilde{u}_k(\zeta, \eta)$, equal to
$(\zeta^k - \eta^k) / (\zeta - \eta)$ for odd $k$ and
$(\zeta^k - \eta^k) / (\zeta^2 - \eta^2)$ for even $k$. -/
noncomputable def lehmerSeqComplex (ζ η : ℂ) (k : ℕ) : ℂ :=
  if Odd k then (ζ ^ k - η ^ k) / (ζ - η) else (ζ ^ k - η ^ k) / (ζ ^ 2 - η ^ 2)

/-- Definitional unfolding of `lehmerSeqComplex`. -/
lemma lehmerSeqComplex_def (ζ η : ℂ) (k : ℕ) :
    lehmerSeqComplex ζ η k =
      if Odd k then (ζ ^ k - η ^ k) / (ζ - η) else (ζ ^ k - η ^ k) / (ζ ^ 2 - η ^ 2) := rfl

/-- Initial value $\widetilde{u}_0(\zeta, \eta) = 0$ of `lehmerSeqComplex`. -/
@[simp, grind =]
theorem lehmerSeqComplex_zero (ζ η : ℂ) : lehmerSeqComplex ζ η 0 = 0 := by simp [lehmerSeqComplex]

/-- Initial value $\widetilde{u}_1(\zeta, \eta) = 1$ when $\zeta \ne \eta$. -/
theorem lehmerSeqComplex_one {ζ η : ℂ} (hne : ζ ≠ η) : lehmerSeqComplex ζ η 1 = 1 := by
  simp [lehmerSeqComplex, div_self (sub_ne_zero.mpr hne)]

/-- Odd-index formula for `lehmerSeqComplex`. -/
theorem lehmerSeqComplex_of_odd (ζ η : ℂ) {k : ℕ} (hk : Odd k) :
    lehmerSeqComplex ζ η k = (ζ ^ k - η ^ k) / (ζ - η) := by simp [lehmerSeqComplex, hk]

/-- Even-index formula for `lehmerSeqComplex`. -/
theorem lehmerSeqComplex_of_even (ζ η : ℂ) {k : ℕ} (hk : Even k) :
    lehmerSeqComplex ζ η k = (ζ ^ k - η ^ k) / (ζ ^ 2 - η ^ 2) := by
  simp [lehmerSeqComplex, Nat.not_odd_iff_even.mpr hk]

private def lehmerSeqIntStep (c₁ c₂ : ℤ) (s : ℕ × ℤ × ℤ) : ℕ × ℤ × ℤ :=
  (s.1 + 1, s.2.2, (if Even s.1 then 1 else c₁) * s.2.2 - c₂ * s.2.1)

/-- The integer Lehmer sequence $(\widetilde{u}_k)_{k \ge 0}$ with parameters $(c_1, c_2)$,
defined by $\widetilde{u}_0 = 0$, $\widetilde{u}_1 = 1$,
$\widetilde{u}_{n + 2} = \widetilde{u}_{n + 1} - c_2 \widetilde{u}_n$ for even $n$, and
$\widetilde{u}_{n + 2} = c_1 \widetilde{u}_{n + 1} - c_2 \widetilde{u}_n$ for odd $n$. -/
def lehmerSeqInt (c₁ c₂ : ℤ) (k : ℕ) : ℤ :=
  (((fun s : ℕ × ℤ × ℤ ↦
    (s.1 + 1, s.2.2, (if Even s.1 then 1 else c₁) * s.2.2 - c₂ * s.2.1))^[k] (0, 0, 1)).2).1

/-- Definitional unfolding of `lehmerSeqInt`. -/
lemma lehmerSeqInt_def (c₁ c₂ : ℤ) (k : ℕ) :
    lehmerSeqInt c₁ c₂ k =
      (((fun s : ℕ × ℤ × ℤ ↦
        (s.1 + 1, s.2.2, (if Even s.1 then 1 else c₁) * s.2.2 - c₂ * s.2.1))^[k] (0, 0, 1)).2).1 :=
  rfl

private lemma lehmerSeqInt_iter_fst (c₁ c₂ : ℤ) (k : ℕ) :
    ((lehmerSeqIntStep c₁ c₂)^[k] (0, 0, 1)).1 = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', lehmerSeqIntStep, ih]

private lemma lehmerSeqInt_iter_snd (c₁ c₂ : ℤ) (k : ℕ) :
    (((lehmerSeqIntStep c₁ c₂)^[k] (0, 0, 1)).2).2 = lehmerSeqInt c₁ c₂ (k + 1) := by
  rw [lehmerSeqInt_def, Function.iterate_succ_apply']; rfl

/-- Initial value $\widetilde{u}_0 = 0$ of `lehmerSeqInt`. -/
@[simp, grind =]
theorem lehmerSeqInt_zero (c₁ c₂ : ℤ) : lehmerSeqInt c₁ c₂ 0 = 0 := rfl

/-- Initial value $\widetilde{u}_1 = 1$ of `lehmerSeqInt`. -/
@[simp, grind =]
theorem lehmerSeqInt_one (c₁ c₂ : ℤ) : lehmerSeqInt c₁ c₂ 1 = 1 := rfl

/-- Parity-dependent two-step recurrence for `lehmerSeqInt`. -/
theorem lehmerSeqInt_add_two (c₁ c₂ : ℤ) (n : ℕ) :
    lehmerSeqInt c₁ c₂ (n + 2) =
      (if Even n then 1 else c₁) * lehmerSeqInt c₁ c₂ (n + 1) - c₂ * lehmerSeqInt c₁ c₂ n := by
  have hiter : lehmerSeqInt c₁ c₂ (n + 2) =
      (((lehmerSeqIntStep c₁ c₂)^[n + 1 + 1] (0, 0, 1)).2).1 := rfl
  rw [hiter, Function.iterate_succ_apply', Function.iterate_succ_apply']
  simp only [lehmerSeqIntStep, lehmerSeqInt_iter_fst, lehmerSeqInt_iter_snd]; rfl

/-- Even-step recurrence $\widetilde{u}_{n + 2} = \widetilde{u}_{n + 1} - c_2 \widetilde{u}_n$ when
$n$ is even. -/
theorem lehmerSeqInt_add_two_of_even (c₁ c₂ : ℤ) {n : ℕ} (hn : Even n) :
    lehmerSeqInt c₁ c₂ (n + 2) = lehmerSeqInt c₁ c₂ (n + 1) - c₂ * lehmerSeqInt c₁ c₂ n := by
  simp [lehmerSeqInt_add_two, hn]

/-- Odd-step recurrence $\widetilde{u}_{n + 2} = c_1 \widetilde{u}_{n + 1} - c_2 \widetilde{u}_n$
when $n$ is odd. -/
theorem lehmerSeqInt_add_two_of_odd (c₁ c₂ : ℤ) {n : ℕ} (hn : Odd n) :
    lehmerSeqInt c₁ c₂ (n + 2) = c₁ * lehmerSeqInt c₁ c₂ (n + 1) - c₂ * lehmerSeqInt c₁ c₂ n := by
  simp [lehmerSeqInt_add_two, Nat.not_even_iff_odd.mpr hn]

/-- Evaluation $\widetilde{u}_2 = 1$. -/
@[simp, grind =]
theorem lehmerSeqInt_two (c₁ c₂ : ℤ) : lehmerSeqInt c₁ c₂ 2 = 1 := by
  simpa using lehmerSeqInt_add_two_of_even c₁ c₂ (n := 0) Even.zero

/-- Evaluation $\widetilde{u}_3 = c_1 - c_2$. -/
@[simp, grind =]
theorem lehmerSeqInt_three (c₁ c₂ : ℤ) : lehmerSeqInt c₁ c₂ 3 = c₁ - c₂ := by
  simpa using lehmerSeqInt_add_two_of_odd c₁ c₂ (n := 1) odd_one

/-- Evaluation $\widetilde{u}_4 = c_1 - 2 c_2$. -/
theorem lehmerSeqInt_four (c₁ c₂ : ℤ) : lehmerSeqInt c₁ c₂ 4 = c₁ - 2 * c₂ := by
  have h := lehmerSeqInt_add_two_of_even c₁ c₂ (n := 2) (by decide)
  rw [lehmerSeqInt_three, lehmerSeqInt_two] at h; linarith

private def lehmerCompanionIntStep (c₁ c₂ : ℤ) (s : ℕ × ℤ × ℤ) : ℕ × ℤ × ℤ :=
  (s.1 + 1, s.2.2, (if Even s.1 then c₁ else 1) * s.2.2 - c₂ * s.2.1)

/-- The integer companion Lehmer sequence $(\widetilde{v}_k)_{k \ge 0}$ with parameters
$(c_1, c_2)$, defined by $\widetilde{v}_0 = 2$, $\widetilde{v}_1 = 1$,
$\widetilde{v}_{n + 2} = c_1 \widetilde{v}_{n + 1} - c_2 \widetilde{v}_n$ for even $n$, and
$\widetilde{v}_{n + 2} = \widetilde{v}_{n + 1} - c_2 \widetilde{v}_n$ for odd $n$. -/
def lehmerCompanionInt (c₁ c₂ : ℤ) (k : ℕ) : ℤ :=
  (((fun s : ℕ × ℤ × ℤ ↦
    (s.1 + 1, s.2.2, (if Even s.1 then c₁ else 1) * s.2.2 - c₂ * s.2.1))^[k] (0, 2, 1)).2).1

/-- Definitional unfolding of `lehmerCompanionInt`. -/
lemma lehmerCompanionInt_def (c₁ c₂ : ℤ) (k : ℕ) :
    lehmerCompanionInt c₁ c₂ k =
      (((fun s : ℕ × ℤ × ℤ ↦
        (s.1 + 1, s.2.2, (if Even s.1 then c₁ else 1) * s.2.2 - c₂ * s.2.1))^[k] (0, 2, 1)).2).1 :=
  rfl

private lemma lehmerCompanionInt_iter_fst (c₁ c₂ : ℤ) (k : ℕ) :
    ((lehmerCompanionIntStep c₁ c₂)^[k] (0, 2, 1)).1 = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', lehmerCompanionIntStep, ih]

private lemma lehmerCompanionInt_iter_snd (c₁ c₂ : ℤ) (k : ℕ) :
    (((lehmerCompanionIntStep c₁ c₂)^[k] (0, 2, 1)).2).2 = lehmerCompanionInt c₁ c₂ (k + 1) := by
  rw [lehmerCompanionInt_def, Function.iterate_succ_apply']; rfl

/-- Initial value $\widetilde{v}_0 = 2$ of `lehmerCompanionInt`. -/
@[simp, grind =]
theorem lehmerCompanionInt_zero (c₁ c₂ : ℤ) : lehmerCompanionInt c₁ c₂ 0 = 2 := rfl

/-- Initial value $\widetilde{v}_1 = 1$ of `lehmerCompanionInt`. -/
@[simp, grind =]
theorem lehmerCompanionInt_one (c₁ c₂ : ℤ) : lehmerCompanionInt c₁ c₂ 1 = 1 := rfl

/-- Parity-dependent two-step recurrence for `lehmerCompanionInt`. -/
theorem lehmerCompanionInt_add_two (c₁ c₂ : ℤ) (n : ℕ) :
    lehmerCompanionInt c₁ c₂ (n + 2) =
      (if Even n then c₁ else 1) * lehmerCompanionInt c₁ c₂ (n + 1) -
        c₂ * lehmerCompanionInt c₁ c₂ n := by
  have hiter : lehmerCompanionInt c₁ c₂ (n + 2) =
      (((lehmerCompanionIntStep c₁ c₂)^[n + 1 + 1] (0, 2, 1)).2).1 := rfl
  rw [hiter, Function.iterate_succ_apply', Function.iterate_succ_apply']
  simp only [lehmerCompanionIntStep, lehmerCompanionInt_iter_fst, lehmerCompanionInt_iter_snd]; rfl

/-- Even-step recurrence $\widetilde{v}_{n + 2} = c_1 \widetilde{v}_{n + 1} - c_2 \widetilde{v}_n$
when $n$ is even. -/
theorem lehmerCompanionInt_add_two_of_even (c₁ c₂ : ℤ) {n : ℕ} (hn : Even n) :
    lehmerCompanionInt c₁ c₂ (n + 2) =
      c₁ * lehmerCompanionInt c₁ c₂ (n + 1) - c₂ * lehmerCompanionInt c₁ c₂ n := by
  simp [lehmerCompanionInt_add_two, hn]

/-- Odd-step recurrence $\widetilde{v}_{n + 2} = \widetilde{v}_{n + 1} - c_2 \widetilde{v}_n$ when
$n$ is odd. -/
theorem lehmerCompanionInt_add_two_of_odd (c₁ c₂ : ℤ) {n : ℕ} (hn : Odd n) :
    lehmerCompanionInt c₁ c₂ (n + 2) =
      lehmerCompanionInt c₁ c₂ (n + 1) - c₂ * lehmerCompanionInt c₁ c₂ n := by
  simp [lehmerCompanionInt_add_two, Nat.not_even_iff_odd.mpr hn]

/-- Evaluation $\widetilde{v}_2 = c_1 - 2 c_2$. -/
@[simp, grind =]
theorem lehmerCompanionInt_two (c₁ c₂ : ℤ) : lehmerCompanionInt c₁ c₂ 2 = c₁ - 2 * c₂ := by
  have h := lehmerCompanionInt_add_two_of_even c₁ c₂ (n := 0) Even.zero
  rw [lehmerCompanionInt_one, lehmerCompanionInt_zero] at h; linarith

end LehmerSequenceDefinitions

section LehmerProperties

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

/-- Symmetric square-sum parameter expression $(c_1 : \mathbb{C}) = (\zeta + \eta)^2$. -/
lemma c1_eq [hP : IsLehmerPair ζ η c₁ c₂] : (c₁ : ℂ) = (ζ + η) ^ 2 := hP.add_sq_eq.symm

/-- Symmetric product parameter expression $(c_2 : \mathbb{C}) = \zeta \eta$. -/
lemma c2_eq [hP : IsLehmerPair ζ η c₁ c₂] : (c₂ : ℂ) = ζ * η := hP.mul_eq.symm

variable (ζ η c₁ c₂) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$, $\zeta \ne 0$. -/
theorem zeta_ne_zero [hP : IsLehmerPair ζ η c₁ c₂] : ζ ≠ 0 :=
  left_ne_zero_of_mul <| hP.mul_eq.symm ▸ Int.cast_ne_zero.mpr hP.c2_ne_zero

variable (ζ η c₁ c₂) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$, $\eta \ne 0$. -/
theorem eta_ne_zero [hP : IsLehmerPair ζ η c₁ c₂] : η ≠ 0 :=
  right_ne_zero_of_mul <| hP.mul_eq.symm ▸ Int.cast_ne_zero.mpr hP.c2_ne_zero

variable (c₁ c₂) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$, $\zeta \ne \eta$. -/
theorem zeta_ne_eta [hP : IsLehmerPair ζ η c₁ c₂] : ζ ≠ η :=
  charRoots_ne_of_not_pow_eq_one (hP.mul_eq.symm ▸ Int.cast_ne_zero.mpr hP.c2_ne_zero)
    fun _ hm ↦ hP.div_pow_ne_one hm

variable (c₁ c₂) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$, $\zeta + \eta \ne 0$. -/
theorem zeta_add_eta_ne_zero [hP : IsLehmerPair ζ η c₁ c₂] :
    ζ + η ≠ 0 := fun h0 ↦
  Int.cast_ne_zero.mpr hP.c1_ne_zero (hP.add_sq_eq.symm.trans (by rw [h0, zero_pow two_ne_zero]))

variable (c₁ c₂) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$, $\zeta^2 \ne \eta^2$. -/
theorem zeta_sq_ne_eta_sq [IsLehmerPair ζ η c₁ c₂] :
    ζ ^ 2 ≠ η ^ 2 := fun hsq ↦ by
  rcases mul_eq_zero.mp (by linear_combination hsq : (ζ - η) * (ζ + η) = 0) with hsub | hadd
  · exact zeta_ne_eta c₁ c₂ (sub_eq_zero.mp hsub)
  · exact zeta_add_eta_ne_zero c₁ c₂ hadd

variable (ζ η) in
/-- For any Lehmer pair $(\zeta, \eta, c_1, c_2)$, the discriminant $c_1 - 4 c_2$ is nonzero. -/
theorem disc_ne_zero [hP : IsLehmerPair ζ η c₁ c₂] :
    c₁ - 4 * c₂ ≠ 0 := fun hdisc ↦ by
  have hsq : (ζ - η) ^ 2 = 0 := by
    calc
      (ζ - η) ^ 2 = (ζ + η) ^ 2 - 4 * (ζ * η) := by ring
      _ = ((c₁ - 4 * c₂ : ℤ) : ℂ) := by rw [hP.add_sq_eq, hP.mul_eq]; push_cast; ring
      _ = 0 := by rw [hdisc, Int.cast_zero]
  exact zeta_ne_eta c₁ c₂ (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

variable (η c₁ c₂) in
/-- Strict dominant modulus $|\zeta| > 1$ for any Lehmer pair $(\zeta, \eta, c_1, c_2)$. -/
theorem one_lt_norm_zeta [hP : IsLehmerPair ζ η c₁ c₂] : 1 < ‖ζ‖ := by
  have hc2_pos : (1 : ℝ) ≤ ‖(c₂ : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hP.c2_ne_zero
  have hprod_norm : ‖ζ‖ * ‖η‖ = ‖(c₂ : ℂ)‖ := by rw [← norm_mul, hP.mul_eq]
  have hge_one : 1 ≤ ‖ζ‖ := by nlinarith [norm_nonneg ζ, hP.norm_eta_le_norm_zeta]
  by_contra! hle_one
  have hzeta_one : ‖ζ‖ = 1 := le_antisymm hle_one hge_one
  have heta_one : ‖η‖ = 1 :=
    le_antisymm (hP.norm_eta_le_norm_zeta.trans_eq hzeta_one) (by nlinarith)
  have hc2_sq : c₂ * c₂ = 1 := by
    have hnorm1 : ‖(c₂ : ℂ)‖ = 1 := by rw [← hprod_norm, hzeta_one, heta_one, mul_one]
    rw [Complex.norm_intCast] at hnorm1
    have hc2_abs : |c₂| = 1 := by exact_mod_cast hnorm1
    simpa [abs_mul_abs_self] using (by rw [hc2_abs, mul_one] : |c₂| * |c₂| = 1)
  set ω : ℂ := ζ / η
  have hη_ne : η ≠ 0 := eta_ne_zero ζ η c₁ c₂
  have hω_ne : ω ≠ 0 := div_ne_zero (zeta_ne_zero ζ η c₁ c₂) hη_ne
  have hω_norm : ‖ω‖ = 1 := by simp [ω, hzeta_one, heta_one]
  let t : ℤ := (c₁ - 2 * c₂) * c₂
  have hω_sum : ω + ω⁻¹ = (t : ℂ) := by
    have hzeta_eq : ζ = ω * η := (div_mul_cancel₀ ζ hη_ne).symm
    have h1 : (ω + ω⁻¹) * (c₂ : ℂ) = ((c₁ - 2 * c₂ : ℤ) : ℂ) := by
      calc
        (ω + ω⁻¹) * (c₂ : ℂ) = (ω + ω⁻¹) * (ζ * η) := by rw [hP.mul_eq]
        _ = (ζ + η) ^ 2 - 2 * (ζ * η) := by rw [hzeta_eq]; field_simp [hω_ne, hη_ne]; ring
        _ = ((c₁ - 2 * c₂ : ℤ) : ℂ) := by rw [hP.add_sq_eq, hP.mul_eq]; push_cast; ring
    calc
      ω + ω⁻¹ = (ω + ω⁻¹) * (c₂ : ℂ) * (c₂ : ℂ) := by
          rw [mul_assoc, ← Int.cast_mul, hc2_sq, Int.cast_one, mul_one]
      _ = (t : ℂ) := by rw [h1]; dsimp [t]; push_cast; ring
  have ht_abs : |t| ≤ 2 := by
    have hnorm_t : ‖(t : ℂ)‖ ≤ 2 := by
      rw [← hω_sum]
      exact (norm_add_le ω ω⁻¹).trans_eq (by rw [norm_inv, hω_norm]; norm_num)
    rw [Complex.norm_intCast] at hnorm_t; exact_mod_cast hnorm_t
  have hquad : ω ^ 2 - (t : ℂ) * ω + 1 = 0 := by
    calc
      ω ^ 2 - (t : ℂ) * ω + 1 = ω * (ω + ω⁻¹ - (t : ℂ)) := by field_simp [hω_ne]; ring
      _ = 0 := by rw [hω_sum, sub_self, mul_zero]
  have hnotroot (m : ℕ) (hm : 1 ≤ m) := hP.div_pow_ne_one hm
  rcases abs_le.mp ht_abs with ⟨ht_lo, ht_hi⟩
  interval_cases t <;> push_cast at hquad
  · have hω1 : ω = -1 :=
      eq_neg_iff_add_eq_zero.mpr (sq_eq_zero_iff.mp (by linear_combination hquad))
    exact hnotroot 2 (by omega) (by dsimp [ω] at hω1 ⊢; rw [hω1]; norm_num)
  · exact hnotroot 3 (by omega) (sub_eq_zero.mp (by linear_combination (ω - 1) * hquad))
  · exact hnotroot 4 (by omega) (sub_eq_zero.mp (by linear_combination (ω ^ 2 - 1) * hquad))
  · exact hnotroot 6 (by omega)
      (sub_eq_zero.mp (by linear_combination (ω ^ 3 - 1) * (ω + 1) * hquad))
  · have hω1 : ω = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination hquad))
    exact hnotroot 1 (by omega) (by simpa [ω] using hω1)

variable (ζ η c₁ c₂) in
/-- Binet identity for the integer Lehmer sequence: for any Lehmer pair $(\zeta, \eta, c_1, c_2)$,
$(\widetilde{u}_k : \mathbb{C}) = \widetilde{u}_k(\zeta, \eta)$. -/
theorem cast_lehmerSeqInt [hP : IsLehmerPair ζ η c₁ c₂] (k : ℕ) :
    (lehmerSeqInt c₁ c₂ k : ℂ) = lehmerSeqComplex ζ η k := by
  have hsub : ζ - η ≠ 0 := sub_ne_zero.mpr (zeta_ne_eta c₁ c₂)
  have hadd : ζ + η ≠ 0 := zeta_add_eta_ne_zero c₁ c₂
  have hsq : ζ ^ 2 - η ^ 2 ≠ 0 := sub_ne_zero.mpr (zeta_sq_ne_eta_sq c₁ c₂)
  suffices h : ∀ n,
      (lehmerSeqInt c₁ c₂ n : ℂ) = lehmerSeqComplex ζ η n ∧
        (lehmerSeqInt c₁ c₂ (n + 1) : ℂ) = lehmerSeqComplex ζ η (n + 1) from
    (h k).1
  intro n
  induction n with
  | zero =>
    exact ⟨by simp,
      by rw [lehmerSeqInt_one, Int.cast_one, lehmerSeqComplex_one (zeta_ne_eta c₁ c₂)]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rcases Nat.even_or_odd n with hn | hn
    · have hn2 : Even (n + 2) := hn.add (by decide)
      rw [lehmerSeqInt_add_two_of_even c₁ c₂ hn, Int.cast_sub, Int.cast_mul, ih.2, ih.1,
        lehmerSeqComplex_of_odd _ _ hn.add_one, lehmerSeqComplex_of_even _ _ hn,
        lehmerSeqComplex_of_even _ _ hn2, ← hP.mul_eq]
      field_simp [hsub, hadd, hsq]; ring
    · have hn2 : Odd (n + 2) := hn.add_even (by decide)
      rw [lehmerSeqInt_add_two_of_odd c₁ c₂ hn, Int.cast_sub, Int.cast_mul, Int.cast_mul,
        ih.2, ih.1, lehmerSeqComplex_of_even _ _ (hn.add_odd odd_one),
        lehmerSeqComplex_of_odd _ _ hn, lehmerSeqComplex_of_odd _ _ hn2,
        ← hP.add_sq_eq, ← hP.mul_eq]
      field_simp [hsub, hadd, hsq]; ring

variable (ζ η c₁ c₂) in
private lemma cast_lehmerCompanionInt_aux [hP : IsLehmerPair ζ η c₁ c₂] (k : ℕ) :
    (lehmerCompanionInt c₁ c₂ k : ℂ) =
      if Odd k then (ζ ^ k + η ^ k) / (ζ + η) else ζ ^ k + η ^ k := by
  have hadd : ζ + η ≠ 0 := zeta_add_eta_ne_zero c₁ c₂
  suffices h : ∀ n,
      (lehmerCompanionInt c₁ c₂ n : ℂ) =
          (if Odd n then (ζ ^ n + η ^ n) / (ζ + η) else ζ ^ n + η ^ n) ∧
        (lehmerCompanionInt c₁ c₂ (n + 1) : ℂ) =
          (if Odd (n + 1) then (ζ ^ (n + 1) + η ^ (n + 1)) / (ζ + η)
            else ζ ^ (n + 1) + η ^ (n + 1)) from
    (h k).1
  intro n
  induction n with
  | zero => exact ⟨by norm_num, by simp [div_self hadd]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rcases Nat.even_or_odd n with hn | hn
    · have hn1 : Odd (n + 1) := hn.add_one
      have hn2 : ¬ Odd (n + 2) := Nat.not_odd_iff_even.mpr (hn.add (by decide))
      have hn0 : ¬ Odd n := Nat.not_odd_iff_even.mpr hn
      rw [lehmerCompanionInt_add_two_of_even c₁ c₂ hn]; push_cast; rw [ih.2, ih.1]
      simp only [hn1, hn0, hn2, ↓reduceIte, ← hP.add_sq_eq, ← hP.mul_eq]
      field_simp [hadd]; ring
    · have hn1 : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr (hn.add_odd odd_one)
      have hn2 : Odd (n + 2) := hn.add_even (by decide)
      rw [lehmerCompanionInt_add_two_of_odd c₁ c₂ hn]; push_cast; rw [ih.2, ih.1]
      simp only [hn, hn1, hn2, ↓reduceIte, ← hP.mul_eq]
      field_simp [hadd]; ring

variable (ζ η c₁ c₂) in
/-- Odd-index Binet formula for `lehmerCompanionInt`:
$(\widetilde{v}_k : \mathbb{C}) = (\zeta^k + \eta^k) / (\zeta + \eta)$. -/
theorem cast_lehmerCompanionInt_of_odd [IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : Odd k) :
    (lehmerCompanionInt c₁ c₂ k : ℂ) = (ζ ^ k + η ^ k) / (ζ + η) := by
  simp [cast_lehmerCompanionInt_aux ζ η c₁ c₂ k, hk]

variable (ζ η c₁ c₂) in
/-- Even-index Binet formula for `lehmerCompanionInt`:
$(\widetilde{v}_k : \mathbb{C}) = \zeta^k + \eta^k$. -/
theorem cast_lehmerCompanionInt_of_even [IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : Even k) :
    (lehmerCompanionInt c₁ c₂ k : ℂ) = ζ ^ k + η ^ k := by
  simp [cast_lehmerCompanionInt_aux ζ η c₁ c₂ k, Nat.not_odd_iff_even.mpr hk]

variable (ζ η) in
/-- Non-vanishing of the integer Lehmer sequence: $\widetilde{u}_k \ne 0$ for every $k \ge 1$. -/
theorem lehmerSeqInt_ne_zero [hP : IsLehmerPair ζ η c₁ c₂] {k : ℕ}
    (hk : 1 ≤ k) : lehmerSeqInt c₁ c₂ k ≠ 0 := by
  intro hk0
  have hcast : lehmerSeqComplex ζ η k = 0 := by
    rw [← cast_lehmerSeqInt ζ η c₁ c₂ k, hk0, Int.cast_zero]
  have hpow : ζ ^ k = η ^ k := by
    rcases Nat.even_or_odd k with he | ho
    · rw [lehmerSeqComplex_of_even _ _ he, div_eq_zero_iff] at hcast
      exact sub_eq_zero.mp (hcast.resolve_right (sub_ne_zero.mpr (zeta_sq_ne_eta_sq c₁ c₂)))
    · rw [lehmerSeqComplex_of_odd _ _ ho, div_eq_zero_iff] at hcast
      exact sub_eq_zero.mp (hcast.resolve_right (sub_ne_zero.mpr (zeta_ne_eta c₁ c₂)))
  have hdiv : (ζ / η) ^ k = 1 := by
    rw [div_pow, hpow, div_self (pow_ne_zero k (eta_ne_zero ζ η c₁ c₂))]
  exact hP.div_pow_ne_one hk hdiv

variable (ζ η) in
/-- Fourth-order shift recurrence for `lehmerSeqInt`:
$\widetilde{u}_{k + 4} = (c_1 - 2 c_2) \widetilde{u}_{k + 2} - c_2^2 \widetilde{u}_k$. -/
theorem lehmerSeqInt_add_four [hP : IsLehmerPair ζ η c₁ c₂] (k : ℕ) :
    lehmerSeqInt c₁ c₂ (k + 4) =
      (c₁ - 2 * c₂) * lehmerSeqInt c₁ c₂ (k + 2) - c₂ ^ 2 * lehmerSeqInt c₁ c₂ k := by
  apply Int.cast_injective (α := ℂ); push_cast
  rw [cast_lehmerSeqInt ζ η c₁ c₂ (k + 4), cast_lehmerSeqInt ζ η c₁ c₂ (k + 2),
    cast_lehmerSeqInt ζ η c₁ c₂ k, ← hP.add_sq_eq, ← hP.mul_eq]
  have hsub : ζ - η ≠ 0 := sub_ne_zero.mpr (zeta_ne_eta c₁ c₂)
  have hsq : ζ ^ 2 - η ^ 2 ≠ 0 := sub_ne_zero.mpr (zeta_sq_ne_eta_sq c₁ c₂)
  rcases Nat.even_or_odd k with hk | hk
  · rw [lehmerSeqComplex_of_even _ _ (hk.add (by decide)),
      lehmerSeqComplex_of_even _ _ (hk.add (by decide)), lehmerSeqComplex_of_even _ _ hk]
    field_simp [hsq]; ring
  · rw [lehmerSeqComplex_of_odd _ _ (hk.add_even (by decide)),
      lehmerSeqComplex_of_odd _ _ (hk.add_even (by decide)), lehmerSeqComplex_of_odd _ _ hk]
    field_simp [hsub]; ring

variable (ζ η) in
/-- Fourth-order shift recurrence for `lehmerCompanionInt`:
$\widetilde{v}_{k + 4} = (c_1 - 2 c_2) \widetilde{v}_{k + 2} - c_2^2 \widetilde{v}_k$. -/
theorem lehmerCompanionInt_add_four [hP : IsLehmerPair ζ η c₁ c₂] (k : ℕ) :
    lehmerCompanionInt c₁ c₂ (k + 4) =
      (c₁ - 2 * c₂) * lehmerCompanionInt c₁ c₂ (k + 2) - c₂ ^ 2 * lehmerCompanionInt c₁ c₂ k := by
  apply Int.cast_injective (α := ℂ); push_cast
  have hadd : ζ + η ≠ 0 := zeta_add_eta_ne_zero c₁ c₂
  rcases Nat.even_or_odd k with hk | hk
  · rw [cast_lehmerCompanionInt_of_even ζ η c₁ c₂ (hk.add (by decide)),
      cast_lehmerCompanionInt_of_even ζ η c₁ c₂ (hk.add (by decide)),
      cast_lehmerCompanionInt_of_even ζ η c₁ c₂ hk, ← hP.add_sq_eq, ← hP.mul_eq]
    ring
  · rw [cast_lehmerCompanionInt_of_odd ζ η c₁ c₂ (hk.add_even (by decide)),
      cast_lehmerCompanionInt_of_odd ζ η c₁ c₂ (hk.add_even (by decide)),
      cast_lehmerCompanionInt_of_odd ζ η c₁ c₂ hk, ← hP.add_sq_eq, ← hP.mul_eq]
    field_simp [hadd]; ring

variable (ζ η) in
/-- Duplication identity $\widetilde{u}_{2k} = \widetilde{u}_k \widetilde{v}_k$. -/
theorem lehmerSeqInt_two_mul [IsLehmerPair ζ η c₁ c₂] (k : ℕ) :
    lehmerSeqInt c₁ c₂ (2 * k) = lehmerSeqInt c₁ c₂ k * lehmerCompanionInt c₁ c₂ k := by
  apply Int.cast_injective (α := ℂ); push_cast
  have hsub : ζ - η ≠ 0 := sub_ne_zero.mpr (zeta_ne_eta c₁ c₂)
  have hadd : ζ + η ≠ 0 := zeta_add_eta_ne_zero c₁ c₂
  have hsq : ζ ^ 2 - η ^ 2 ≠ 0 := sub_ne_zero.mpr (zeta_sq_ne_eta_sq c₁ c₂)
  rw [cast_lehmerSeqInt ζ η c₁ c₂ (2 * k), cast_lehmerSeqInt ζ η c₁ c₂ k,
    lehmerSeqComplex_of_even _ _ (even_two_mul k)]
  rcases Nat.even_or_odd k with hk | hk
  · rw [lehmerSeqComplex_of_even _ _ hk, cast_lehmerCompanionInt_of_even ζ η c₁ c₂ hk]
    field_simp [hsq]; ring
  · rw [lehmerSeqComplex_of_odd _ _ hk, cast_lehmerCompanionInt_of_odd ζ η c₁ c₂ hk]
    field_simp [hsub, hadd, hsq]; ring

variable (ζ η) in
/-- Companion duplication identity $\widetilde{v}_{2k} = \widetilde{v}_k^2 - 2 c_2^k$ for even
$k$. -/
theorem lehmerCompanionInt_two_mul_of_even [hP : IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : Even k) :
    lehmerCompanionInt c₁ c₂ (2 * k) = lehmerCompanionInt c₁ c₂ k ^ 2 - 2 * c₂ ^ k := by
  apply Int.cast_injective (α := ℂ); push_cast
  rw [cast_lehmerCompanionInt_of_even ζ η c₁ c₂ (even_two_mul k),
    cast_lehmerCompanionInt_of_even ζ η c₁ c₂ hk, ← hP.mul_eq]
  ring

variable (ζ η) in
/-- Companion duplication identity $\widetilde{v}_{2k} = c_1 \widetilde{v}_k^2 - 2 c_2^k$ for odd
$k$. -/
theorem lehmerCompanionInt_two_mul_of_odd [hP : IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : Odd k) :
    lehmerCompanionInt c₁ c₂ (2 * k) = c₁ * lehmerCompanionInt c₁ c₂ k ^ 2 - 2 * c₂ ^ k := by
  apply Int.cast_injective (α := ℂ); push_cast
  have hadd : ζ + η ≠ 0 := zeta_add_eta_ne_zero c₁ c₂
  rw [cast_lehmerCompanionInt_of_even ζ η c₁ c₂ (even_two_mul k),
    cast_lehmerCompanionInt_of_odd ζ η c₁ c₂ hk, ← hP.add_sq_eq, ← hP.mul_eq]
  field_simp [hadd]; ring

variable (ζ η) in
/-- Norm identity $\widetilde{v}_k^2 - c_1 (c_1 - 4 c_2) \widetilde{u}_k^2 = 4 c_2^k$ for even
$k$. -/
theorem lehmerCompanionInt_sq_sub_of_even [hP : IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : Even k) :
    lehmerCompanionInt c₁ c₂ k ^ 2 - c₁ * (c₁ - 4 * c₂) * lehmerSeqInt c₁ c₂ k ^ 2 =
      4 * c₂ ^ k := by
  apply Int.cast_injective (α := ℂ); push_cast
  have hsq : ζ ^ 2 - η ^ 2 ≠ 0 := sub_ne_zero.mpr (zeta_sq_ne_eta_sq c₁ c₂)
  rw [cast_lehmerCompanionInt_of_even ζ η c₁ c₂ hk, cast_lehmerSeqInt ζ η c₁ c₂ k,
    lehmerSeqComplex_of_even _ _ hk, ← hP.add_sq_eq, ← hP.mul_eq]
  field_simp [hsq]; ring

variable (ζ η) in
/-- Norm identity $c_1 \widetilde{v}_k^2 - (c_1 - 4 c_2) \widetilde{u}_k^2 = 4 c_2^k$ for odd
$k$. -/
theorem lehmerCompanionInt_sq_sub_of_odd [hP : IsLehmerPair ζ η c₁ c₂] {k : ℕ} (hk : Odd k) :
    c₁ * lehmerCompanionInt c₁ c₂ k ^ 2 - (c₁ - 4 * c₂) * lehmerSeqInt c₁ c₂ k ^ 2 =
      4 * c₂ ^ k := by
  apply Int.cast_injective (α := ℂ); push_cast
  have hsub : ζ - η ≠ 0 := sub_ne_zero.mpr (zeta_ne_eta c₁ c₂)
  have hadd : ζ + η ≠ 0 := zeta_add_eta_ne_zero c₁ c₂
  rw [cast_lehmerCompanionInt_of_odd ζ η c₁ c₂ hk, cast_lehmerSeqInt ζ η c₁ c₂ k,
    lehmerSeqComplex_of_odd _ _ hk, ← hP.add_sq_eq, ← hP.mul_eq]
  field_simp [hsub, hadd]; ring

variable (ζ η c₁ c₂) in
private lemma sub_pow_eq_lehmerSeqInt_mul [IsLehmerPair ζ η c₁ c₂] (k : ℕ) :
    ζ ^ k - η ^ k =
      (lehmerSeqInt c₁ c₂ k : ℂ) * (if Odd k then ζ - η else ζ ^ 2 - η ^ 2) := by
  rw [cast_lehmerSeqInt ζ η c₁ c₂ k, lehmerSeqComplex_def]
  rcases Nat.even_or_odd k with hk | hk
  · simp only [Nat.not_odd_iff_even.mpr hk, ↓reduceIte]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (zeta_sq_ne_eta_sq c₁ c₂))).symm
  · simp only [hk, ↓reduceIte]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (zeta_ne_eta c₁ c₂))).symm

variable (ζ η c₁ c₂) in
private lemma add_pow_eq_lehmerCompanionInt_mul [IsLehmerPair ζ η c₁ c₂] (k : ℕ) :
    ζ ^ k + η ^ k =
      (lehmerCompanionInt c₁ c₂ k : ℂ) * (if Odd k then ζ + η else 1) := by
  rw [cast_lehmerCompanionInt_aux ζ η c₁ c₂ k]
  rcases Nat.even_or_odd k with hk | hk
  · simp [Nat.not_odd_iff_even.mpr hk]
  · simp only [hk, ↓reduceIte]
    exact (div_mul_cancel₀ _ (zeta_add_eta_ne_zero c₁ c₂)).symm

variable (ζ η c₁ c₂) in
private lemma euclidean_factor_prod_eq [hP : IsLehmerPair ζ η c₁ c₂] {h r m : ℕ}
    (hm : Odd m ↔ (Odd h ↔ ¬ Odd r)) :
    (if Odd m then ζ + η else 1) * (if Odd h then ζ - η else ζ ^ 2 - η ^ 2) =
      (if Even h ∧ Odd r then (c₁ : ℂ) else 1) *
        (if Odd r then ζ - η else ζ ^ 2 - η ^ 2) := by
  rcases Nat.even_or_odd h with hh | hh <;> rcases Nat.even_or_odd r with hr | hr
  · have hoh : ¬ Odd h := Nat.not_odd_iff_even.mpr hh
    have hor : ¬ Odd r := Nat.not_odd_iff_even.mpr hr
    have hom : ¬ Odd m := by simp [hm, hoh, hor]
    simp [hh, hoh, hor, hom]
  · have hoh : ¬ Odd h := Nat.not_odd_iff_even.mpr hh
    have hom : Odd m := by simp [hm, hoh, hr]
    simp only [hh, hr, hoh, hom, and_self, ↓reduceIte, ← hP.add_sq_eq]; ring
  · have hor : ¬ Odd r := Nat.not_odd_iff_even.mpr hr
    have heh : ¬ Even h := Nat.not_even_iff_odd.mpr hh
    have hom : Odd m := by simp [hm, hh, hor]
    simp only [hh, hor, heh, hom, false_and, ↓reduceIte, one_mul]; ring
  · have heh : ¬ Even h := Nat.not_even_iff_odd.mpr hh
    have hom : ¬ Odd m := by simp [hm, hh, hr]
    simp [hh, hr, heh, hom]

variable (ζ η) in
/-- Forward Euclidean step identity for `lehmerSeqInt`:
$\widetilde{u}_{2h + r} = \gamma(h, r) \widetilde{v}_{h + r} \widetilde{u}_h +
c_2^h \widetilde{u}_r$. -/
theorem lehmerSeqInt_two_mul_add [hP : IsLehmerPair ζ η c₁ c₂] (h r : ℕ) :
    lehmerSeqInt c₁ c₂ (2 * h + r) =
      (if Even h ∧ Odd r then c₁ else 1) *
          lehmerCompanionInt c₁ c₂ (h + r) * lehmerSeqInt c₁ c₂ h +
        c₂ ^ h * lehmerSeqInt c₁ c₂ r := by
  apply Int.cast_injective (α := ℂ)
  have hden : (if Odd r then ζ - η else ζ ^ 2 - η ^ 2) ≠ 0 := by
    split_ifs
    · exact sub_ne_zero.mpr (zeta_ne_eta c₁ c₂)
    · exact sub_ne_zero.mpr (zeta_sq_ne_eta_sq c₁ c₂)
  apply mul_right_cancel₀ hden
  have hm : Odd (h + r) ↔ (Odd h ↔ ¬ Odd r) := by simp [Nat.odd_iff]; omega
  have hlhs := sub_pow_eq_lehmerSeqInt_mul ζ η c₁ c₂ (2 * h + r)
  simp only [show Odd (2 * h + r) ↔ Odd r by simp [Nat.odd_iff]] at hlhs
  rw [← hlhs, show ζ ^ (2 * h + r) - η ^ (2 * h + r) =
    (ζ ^ (h + r) + η ^ (h + r)) * (ζ ^ h - η ^ h) + (ζ * η) ^ h * (ζ ^ r - η ^ r) by ring,
    add_pow_eq_lehmerCompanionInt_mul ζ η c₁ c₂ (h + r), sub_pow_eq_lehmerSeqInt_mul ζ η c₁ c₂ h,
    sub_pow_eq_lehmerSeqInt_mul ζ η c₁ c₂ r, hP.mul_eq]
  push_cast
  linear_combination
    (lehmerCompanionInt c₁ c₂ (h + r) : ℂ) * (lehmerSeqInt c₁ c₂ h : ℂ) *
      euclidean_factor_prod_eq ζ η c₁ c₂ hm

variable (ζ η) in
/-- Reflected Euclidean step identity for `lehmerSeqInt` when $r \le h$:
$\widetilde{u}_{2h - r} = \gamma(h, r) \widetilde{v}_{h - r} \widetilde{u}_h -
c_2^{h - r} \widetilde{u}_r$. -/
theorem lehmerSeqInt_two_mul_sub [hP : IsLehmerPair ζ η c₁ c₂] {h r : ℕ} (hr : r ≤ h) :
    lehmerSeqInt c₁ c₂ (2 * h - r) =
      (if Even h ∧ Odd r then c₁ else 1) *
          lehmerCompanionInt c₁ c₂ (h - r) * lehmerSeqInt c₁ c₂ h -
        c₂ ^ (h - r) * lehmerSeqInt c₁ c₂ r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 2 * (r + d) - r = r + 2 * d by omega, show r + d - r = d by omega]
  apply Int.cast_injective (α := ℂ)
  have hden : (if Odd r then ζ - η else ζ ^ 2 - η ^ 2) ≠ 0 := by
    split_ifs
    · exact sub_ne_zero.mpr (zeta_ne_eta c₁ c₂)
    · exact sub_ne_zero.mpr (zeta_sq_ne_eta_sq c₁ c₂)
  apply mul_right_cancel₀ hden
  have hm : Odd d ↔ (Odd (r + d) ↔ ¬ Odd r) := by simp [Nat.odd_iff]; omega
  have hlhs := sub_pow_eq_lehmerSeqInt_mul ζ η c₁ c₂ (r + 2 * d)
  simp only [show Odd (r + 2 * d) ↔ Odd r by simp [Nat.odd_iff]] at hlhs
  rw [← hlhs, show ζ ^ (r + 2 * d) - η ^ (r + 2 * d) =
    (ζ ^ d + η ^ d) * (ζ ^ (r + d) - η ^ (r + d)) - (ζ * η) ^ d * (ζ ^ r - η ^ r) by ring,
    add_pow_eq_lehmerCompanionInt_mul ζ η c₁ c₂ d, sub_pow_eq_lehmerSeqInt_mul ζ η c₁ c₂ (r + d),
    sub_pow_eq_lehmerSeqInt_mul ζ η c₁ c₂ r, hP.mul_eq]
  push_cast
  linear_combination
    (lehmerCompanionInt c₁ c₂ d : ℂ) * (lehmerSeqInt c₁ c₂ (r + d) : ℂ) *
      euclidean_factor_prod_eq ζ η c₁ c₂ hm

end IsLehmerPair

end LehmerProperties
