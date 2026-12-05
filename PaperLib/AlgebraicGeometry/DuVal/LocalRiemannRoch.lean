module

public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Local Orbifold Riemann–Roch and Blache Euler Identities for Cyclic Du Val Singularities

Algebraic and cyclotomic theory of local Kawasaki–Blache orbifold Riemann–Roch corrections at
cyclic quotient Du Val surface singularities $A_{N-1} \cong \mathbb{C}^2 / \mu_N$ ($N \ge 1$,
weights $(1, -1)$), together with Blache's orbifold Euler identities, single-step blow-up
transitions, and orbifold Riemann–Roch inequalities:

1. **Cyclic Du Val local Riemann–Roch correction (`duValLocalRR`)**: closed rational formula
   $\mu_N(m) = \frac{N^2 - 1}{12 N} - \frac{r(N - r)}{2 N}$ ($r = m \bmod N$), periodicity,
   evenness, uniqueness of the maximum at $m \equiv 0 \pmod{N}$, strict monotonicity of $\mu_N(0)$
   for $N \ge 1$, square completion for the global minimum $-\frac{N^2 + 2}{24 N}$, and small-order
   evaluations.
2. **Cyclotomic Dedekind–Kawasaki identity (`duValLocalRR_eq_sum_roots`)**: over any
   characteristic-zero field $K$ and primitive $N$-th root of unity $\zeta \in K$ ($N \ge 1$),
   $\mu_N(m) = \frac{1}{N} \sum_{k=1}^{N-1} \frac{\zeta^{m k}}{(1 - \zeta^k)(1 - \zeta^{N - k})}$,
   with $\zeta^{-k}$ and complex $\exp(2 \pi i / N)$ specializations.
3. **Blache orbifold Euler and Riemann–Roch bounds (`duValEulerDrop`, `duValMinResEulerDrop`,
   `duValTopEuler`, `duValOrbEuler`, `duValOrbRR`)**: $12 \, \mu_{n+1}(0) = n + \frac{n}{n+1}$,
   multiset Euler characteristics, single-step blow-up jumps ($A_1$, $A_2$, $A_n \to A_{n-2}$), and
   sharp upper/lower bounds on orbifold Riemann–Roch sums ($K_X = 0$, $\chi(\mathcal{O}_X) = 2$).

## Main declarations

* `AlgebraicGeometry.duValLocalRR`, `AlgebraicGeometry.duValLocalRR_zero_eq`,
  `AlgebraicGeometry.duValLocalRR_le_zero`, `AlgebraicGeometry.duValLocalRR_eq_zero_iff`,
  `AlgebraicGeometry.duValLocalRR_zero_pos`, `AlgebraicGeometry.duValLocalRR_zero_strictMono`,
  `AlgebraicGeometry.neg_sq_add_two_div_le_duValLocalRR`,
  `AlgebraicGeometry.duValLocalRR_eq_sum_roots`, `AlgebraicGeometry.duValLocalRR_eq_sum_roots_zpow`,
  `AlgebraicGeometry.duValLocalRR_eq_sum_complex_exp`.
* `AlgebraicGeometry.duValEulerDrop`, `AlgebraicGeometry.duValMinResEulerDrop`,
  `AlgebraicGeometry.twelve_mul_duValLocalRR_zero_eq`, `AlgebraicGeometry.duValTopEuler`,
  `AlgebraicGeometry.duValOrbEuler`, `AlgebraicGeometry.duValOrbEuler_eq_sub_twelve_localRR`,
  `AlgebraicGeometry.duValTopEuler_resolve_A1`, `AlgebraicGeometry.duValOrbEuler_resolve_A1`,
  `AlgebraicGeometry.duValTopEuler_resolve_A2`, `AlgebraicGeometry.duValOrbEuler_resolve_A2`,
  `AlgebraicGeometry.duValTopEuler_blowup_step`, `AlgebraicGeometry.duValOrbEuler_blowup_step`,
  `AlgebraicGeometry.duValOrbRR`, `AlgebraicGeometry.duValOrbRR_eq_of_duValOrbEuler`,
  `AlgebraicGeometry.duValOrbRR_le_trivial`, `AlgebraicGeometry.le_duValOrbRR`,
  `AlgebraicGeometry.exists_nontrivial_duValLocalRR_witnesses`.
-/

@[expose] public section

namespace AlgebraicGeometry

/-! ### 1. Cyclic Du Val local Riemann–Roch correction -/

section LocalRiemannRoch

/-- The Kawasaki–Blache local orbifold Riemann–Roch correction $\mu_N(m) \in \mathbb{Q}$ at a
cyclic Du Val singularity $A_{N-1} \cong \mathbb{C}^2 / \mu_N$ for isotropy weight
$m \in \mathbb{Z}$ (totalized to `0` at `N = 0`): for $N \ge 1$ and $r = m \bmod N$,
$\mu_N(m) = \frac{N^2 - 1}{12 N} - \frac{r(N - r)}{2 N}$. -/
def duValLocalRR (N : ℕ) (m : ℤ) : ℚ :=
  if N = 0 then 0
  else ((N : ℚ) ^ 2 - 1) / (12 * (N : ℚ)) -
    ((m % (N : ℤ) : ℤ) : ℚ) * ((N : ℚ) - ((m % (N : ℤ) : ℤ) : ℚ)) / (2 * (N : ℚ))

/-- Definitional unfolding of `AlgebraicGeometry.duValLocalRR`. -/
theorem duValLocalRR_def (N : ℕ) (m : ℤ) :
    duValLocalRR N m =
      if N = 0 then 0
      else ((N : ℚ) ^ 2 - 1) / (12 * (N : ℚ)) -
        ((m % (N : ℤ) : ℤ) : ℚ) * ((N : ℚ) - ((m % (N : ℤ) : ℤ) : ℚ)) / (2 * (N : ℚ)) := (rfl)

/-- Closed rational formula for `duValLocalRR N m` when `0 < N`. -/
theorem duValLocalRR_of_pos {N : ℕ} (hN : 0 < N) (m : ℤ) :
    duValLocalRR N m =
      ((N : ℚ) ^ 2 - 1) / (12 * (N : ℚ)) -
        ((m % (N : ℤ) : ℤ) : ℚ) * ((N : ℚ) - ((m % (N : ℤ) : ℤ) : ℚ)) / (2 * (N : ℚ)) := by
  simp [duValLocalRR_def, hN.ne']

/-- Totalized value `duValLocalRR 0 m = 0`. -/
@[simp, grind =] theorem duValLocalRR_zero_left (m : ℤ) : duValLocalRR 0 m = 0 := (rfl)

/-- At a smooth point (`N = 1`), the local Riemann–Roch correction vanishes for every weight `m`. -/
@[simp, grind =] theorem duValLocalRR_one_left (m : ℤ) : duValLocalRR 1 m = 0 := by
  rw [duValLocalRR_of_pos Nat.zero_lt_one]; simp

/-- At trivial isotropy weight `m = 0` and `0 < N`, `duValLocalRR N 0 = (N^2 - 1) / (12 * N)`. -/
@[simp, grind =] theorem duValLocalRR_zero_eq {N : ℕ} (hN : 0 < N) :
    duValLocalRR N 0 = ((N : ℚ) ^ 2 - 1) / (12 * (N : ℚ)) := by
  rw [duValLocalRR_of_pos hN, Int.zero_emod, Int.cast_zero, zero_mul, zero_div, sub_zero]

/-- Reduction of the isotropy weight modulo `N`. -/
@[simp, grind =] theorem duValLocalRR_emod (N : ℕ) (m : ℤ) :
    duValLocalRR N (m % (N : ℤ)) = duValLocalRR N m := by
  rw [duValLocalRR_def, duValLocalRR_def, Int.emod_emod]

/-- Periodicity of `duValLocalRR N` under shifting the weight by `N`. -/
@[simp, grind =] theorem duValLocalRR_add_natCast (N : ℕ) (m : ℤ) :
    duValLocalRR N (m + (N : ℤ)) = duValLocalRR N m := by
  rw [← duValLocalRR_emod N (m + (N : ℤ)), Int.add_emod_right, duValLocalRR_emod]

/-- Periodicity of `duValLocalRR N` under subtracting `N` from the weight. -/
@[simp, grind =] theorem duValLocalRR_sub_natCast (N : ℕ) (m : ℤ) :
    duValLocalRR N (m - (N : ℤ)) = duValLocalRR N m := by
  rw [← duValLocalRR_emod N (m - (N : ℤ)), Int.sub_emod_right, duValLocalRR_emod]

/-- Periodicity of `duValLocalRR N` under adding any integer multiple of `N`. -/
theorem duValLocalRR_add_mul (N : ℕ) (m k : ℤ) :
    duValLocalRR N (m + k * (N : ℤ)) = duValLocalRR N m := by
  rw [← duValLocalRR_emod N (m + k * (N : ℤ)), Int.add_mul_emod_self_right, duValLocalRR_emod]

@[simp, grind =] theorem duValLocalRR_natCast_self (N : ℕ) :
    duValLocalRR N (N : ℤ) = duValLocalRR N 0 := by simpa using duValLocalRR_add_natCast N 0

/-- Evenness of `duValLocalRR N` under negating the isotropy weight (`m ↦ -m`). -/
@[simp, grind =] theorem duValLocalRR_neg (N : ℕ) (m : ℤ) :
    duValLocalRR N (-m) = duValLocalRR N m := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [duValLocalRR_of_pos hN, duValLocalRR_of_pos hN]
  have hN_int : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
  set r : ℤ := m % (N : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg m hN_int.ne'
  have hrN : r < (N : ℤ) := Int.emod_lt_of_pos m hN_int
  by_cases hr_zero : r = 0
  · rw [Int.emod_eq_zero_of_dvd (dvd_neg.mpr (Int.dvd_iff_emod_eq_zero.mpr hr_zero)), hr_zero]
  · have hdecomp : -m = (-(m / (N : ℤ)) - 1) * (N : ℤ) + ((N : ℤ) - r) := by
      have hdiv : (N : ℤ) * (m / (N : ℤ)) + r = m := Int.mul_ediv_add_emod m (N : ℤ)
      linear_combination hdiv
    have hneg : (-m) % (N : ℤ) = (N : ℤ) - r := by
      rw [hdecomp, Int.add_comm, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hneg]; push_cast; ring

/-- Reflection symmetry `duValLocalRR N (N - m) = duValLocalRR N m`. -/
theorem duValLocalRR_natCast_sub (N : ℕ) (m : ℤ) :
    duValLocalRR N ((N : ℤ) - m) = duValLocalRR N m := by
  rw [sub_eq_neg_add, duValLocalRR_add_natCast, duValLocalRR_neg]

/-- Exact deficit between the trivial-weight value `duValLocalRR N 0` and `duValLocalRR N m`. -/
theorem duValLocalRR_zero_sub_eq {N : ℕ} (hN : 0 < N) (m : ℤ) :
    duValLocalRR N 0 - duValLocalRR N m =
      ((m % (N : ℤ) : ℤ) : ℚ) * ((N : ℚ) - ((m % (N : ℤ) : ℤ) : ℚ)) / (2 * (N : ℚ)) := by
  rw [duValLocalRR_zero_eq hN, duValLocalRR_of_pos hN]; ring

/-- For every `0 < N` and `m : ℤ`, `duValLocalRR N m` is bounded above by `duValLocalRR N 0`. -/
theorem duValLocalRR_le_zero {N : ℕ} (hN : 0 < N) (m : ℤ) :
    duValLocalRR N m ≤ duValLocalRR N 0 := by
  have hN_int : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
  have hr0 : (0 : ℚ) ≤ ((m % (N : ℤ) : ℤ) : ℚ) := by exact_mod_cast Int.emod_nonneg m hN_int.ne'
  have hrN : ((m % (N : ℤ) : ℤ) : ℚ) ≤ (N : ℚ) := by
    exact_mod_cast (Int.emod_lt_of_pos m hN_int).le
  have hsub : 0 ≤ duValLocalRR N 0 - duValLocalRR N m := by
    rw [duValLocalRR_zero_sub_eq hN]
    exact div_nonneg (mul_nonneg hr0 (sub_nonneg.mpr hrN)) (by positivity)
  linarith

/-- For `0 < N`, `duValLocalRR N m = duValLocalRR N 0` holds if and only if `(N : ℤ) ∣ m`. -/
theorem duValLocalRR_eq_zero_iff {N : ℕ} (hN : 0 < N) (m : ℤ) :
    duValLocalRR N m = duValLocalRR N 0 ↔ (N : ℤ) ∣ m := by
  have hN_int : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
  have hN_rat : (2 : ℚ) * (N : ℚ) ≠ 0 := by positivity
  have hr_lt : ((m % (N : ℤ) : ℤ) : ℚ) < (N : ℚ) := by exact_mod_cast Int.emod_lt_of_pos m hN_int
  have hsub_ne : (N : ℚ) - ((m % (N : ℤ) : ℤ) : ℚ) ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
  have hiff : duValLocalRR N m = duValLocalRR N 0 ↔ duValLocalRR N 0 - duValLocalRR N m = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hiff, duValLocalRR_zero_sub_eq hN, div_eq_zero_iff, or_iff_left hN_rat, mul_eq_zero,
    or_iff_left hsub_ne, Int.cast_eq_zero, ← Int.dvd_iff_emod_eq_zero]

/-- For `0 < N`, `duValLocalRR N m < duValLocalRR N 0` holds if and only if `¬ (N : ℤ) ∣ m`. -/
theorem duValLocalRR_lt_zero_iff {N : ℕ} (hN : 0 < N) (m : ℤ) :
    duValLocalRR N m < duValLocalRR N 0 ↔ ¬ (N : ℤ) ∣ m := by
  rw [lt_iff_le_and_ne, and_iff_right (duValLocalRR_le_zero hN m), Ne, duValLocalRR_eq_zero_iff hN]

/-- For every `N : ℕ`, `duValLocalRR N 0` is nonnegative. -/
theorem duValLocalRR_zero_nonneg (N : ℕ) : 0 ≤ duValLocalRR N 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [duValLocalRR_zero_eq hN]
    have h1 : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
    exact div_nonneg (by nlinarith) (by positivity)

/-- For every nontrivial group order `2 ≤ N`, `duValLocalRR N 0` is strictly positive. -/
theorem duValLocalRR_zero_pos {N : ℕ} (hN : 2 ≤ N) : 0 < duValLocalRR N 0 := by
  rw [duValLocalRR_zero_eq (by omega)]
  have h2 : (2 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  exact div_pos (by nlinarith) (by positivity)

/-- Strict monotonicity of `duValLocalRR N 0` for `1 ≤ M < N`. -/
theorem duValLocalRR_zero_lt_zero_of_lt {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) :
    duValLocalRR M 0 < duValLocalRR N 0 := by
  rw [duValLocalRR_zero_eq (by omega), duValLocalRR_zero_eq (by omega)]
  have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
  have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
  have hlt : (M : ℚ) < (N : ℚ) := by exact_mod_cast hMN
  have hdiff : ((N : ℚ) ^ 2 - 1) / (12 * (N : ℚ)) - ((M : ℚ) ^ 2 - 1) / (12 * (M : ℚ)) =
      ((N : ℚ) - (M : ℚ)) * ((M : ℚ) * (N : ℚ) + 1) / (12 * (M : ℚ) * (N : ℚ)) := by
    field_simp; ring
  have hpos : 0 < ((N : ℚ) - (M : ℚ)) * ((M : ℚ) * (N : ℚ) + 1) / (12 * (M : ℚ) * (N : ℚ)) :=
    div_pos (mul_pos (sub_pos.mpr hlt) (by positivity)) (by positivity)
  linarith

/-- The trivial-character local Riemann–Roch correction `N ↦ duValLocalRR N 0` is strictly
increasing on `N ≥ 1`. -/
theorem duValLocalRR_zero_strictMono : StrictMonoOn (fun N : ℕ ↦ duValLocalRR N 0) (Set.Ici 1) :=
  fun _ hM _ _ hMN ↦ duValLocalRR_zero_lt_zero_of_lt hM hMN

/-- Square-completion identity relating `duValLocalRR N m` to `-(N^2 + 2) / (24 * N)`. -/
theorem duValLocalRR_add_sq_add_two_div {N : ℕ} (hN : 0 < N) (m : ℤ) :
    duValLocalRR N m + ((N : ℚ) ^ 2 + 2) / (24 * (N : ℚ)) =
      ((N : ℚ) - 2 * ((m % (N : ℤ) : ℤ) : ℚ)) ^ 2 / (8 * (N : ℚ)) := by
  rw [duValLocalRR_of_pos hN]
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp; ring

/-- Sharp universal lower bound `-(N^2 + 2) / (24 * N) ≤ duValLocalRR N m` for `0 < N`. -/
theorem neg_sq_add_two_div_le_duValLocalRR {N : ℕ} (hN : 0 < N) (m : ℤ) :
    -(((N : ℚ) ^ 2 + 2) / (24 * (N : ℚ))) ≤ duValLocalRR N m := by
  have h := duValLocalRR_add_sq_add_two_div hN m
  have hnn : 0 ≤ ((N : ℚ) - 2 * ((m % (N : ℤ) : ℤ) : ℚ)) ^ 2 / (8 * (N : ℚ)) := by positivity
  linarith

/-- At an $A_1$ singularity (`N = 2`), the trivial-weight correction is `1 / 8`. -/
theorem duValLocalRR_two_zero : duValLocalRR 2 0 = 1 / 8 := by
  rw [duValLocalRR_zero_eq (by decide)]; norm_num

/-- At an $A_1$ singularity (`N = 2`), the nontrivial-weight correction is `-1 / 8`. -/
theorem duValLocalRR_two_one : duValLocalRR 2 1 = -1 / 8 := by
  rw [duValLocalRR_of_pos (by decide)]; norm_num

/-- At an $A_2$ singularity (`N = 3`), the trivial-weight correction is `2 / 9`. -/
theorem duValLocalRR_three_zero : duValLocalRR 3 0 = 2 / 9 := by
  rw [duValLocalRR_zero_eq (by decide)]; norm_num

/-- At an $A_2$ singularity (`N = 3`), the weight-`1` correction is `-1 / 9`. -/
theorem duValLocalRR_three_one : duValLocalRR 3 1 = -1 / 9 := by
  rw [duValLocalRR_of_pos (by decide)]; norm_num

/-- At an $A_2$ singularity (`N = 3`), the weight-`2` correction is `-1 / 9`. -/
theorem duValLocalRR_three_two : duValLocalRR 3 2 = -1 / 9 := by
  rw [duValLocalRR_of_pos (by decide)]; norm_num

end LocalRiemannRoch

/-! ### 2. Primitive-root-of-unity sum identity -/

section RootOfUnitySum

private lemma six_mul_sum_range_cast {K : Type*} [CommRing K] (M : ℕ) :
    6 * (∑ r ∈ Finset.range M, (r : K)) = 3 * (M : K) * ((M : K) - 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma six_mul_sum_range_sq_cast {K : Type*} [CommRing K] (M : ℕ) :
    6 * (∑ r ∈ Finset.range M, (r : K) ^ 2) = (M : K) * ((M : K) - 1) * (2 * (M : K) - 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma geom_sum_pow_eq_zero_of_lt {K : Type*} [Field K] {N : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) {s : ℕ} (hs0 : s ≠ 0) (hsN : s < N) :
    ∑ k ∈ Finset.range N, (ζ ^ s) ^ k = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hs0 hsN))
  rw [mul_zero, mul_comm, geom_sum_mul, ← pow_mul, mul_comm s N, pow_mul, hζ.pow_eq_one,
    one_pow, sub_self]

private lemma sum_Ico_pow_mul_eq_neg_one {K : Type*} [Field K] {N : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) {s : ℕ} (hs0 : s ≠ 0) (hsN : s < N) :
    ∑ k ∈ Finset.Ico 1 N, ζ ^ (s * k) = -1 := by
  have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsum := geom_sum_pow_eq_zero_of_lt hζ hs0 hsN
  simp_rw [← pow_mul] at hsum
  rw [hrange, Finset.sum_insert (by simp), mul_zero, pow_zero] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

/-- **Kawasaki–Blache cyclotomic Dedekind-sum identity**: over any characteristic-zero field `K`,
for every `0 < N`, primitive `N`-th root of unity `ζ : K`, and integer weight `m : ℤ`,
`(duValLocalRR N m : K)` equals the finite orbifold Lefschetz fixed-point sum. -/
theorem duValLocalRR_eq_sum_roots {K : Type*} [Field K] [CharZero K] {N : ℕ} (hN : 0 < N)
    {ζ : K} (hζ : IsPrimitiveRoot ζ N) (m : ℤ) :
    (duValLocalRR N m : K) =
      (N : K)⁻¹ * ∑ k ∈ Finset.Ico 1 N,
        ζ ^ (m * (k : ℤ)) / ((1 - ζ ^ k) * (1 - ζ ^ (N - k))) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hN1
  · simp
  have hNK : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.ne'
  have hN_int : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
  let r0 : ℕ := (m % (N : ℤ)).toNat
  have hr0_eq : (r0 : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m hN_int.ne')
  have hr0_lt : r0 < N := Nat.cast_lt.mp (hr0_eq ▸ Int.emod_lt_of_pos m hN_int)
  let d : ℕ → K := fun k ↦ (1 - ζ ^ k) * (1 - ζ ^ (N - k))
  let S : ℕ → K := fun r ↦ (N : K)⁻¹ * ∑ k ∈ Finset.Ico 1 N, ζ ^ (r * k) / d k
  let F : ℕ → K := fun r ↦
    ((N : K) ^ 2 - 1) / (12 * (N : K)) - (r : K) * ((N : K) - (r : K)) / (2 * (N : K))
  let D : ℕ → K := fun r ↦ S r - F r
  have hden : ∀ k ∈ Finset.Ico 1 N, d k ≠ 0 := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    exact mul_ne_zero (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) hk.2).symm)
      (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm)
  have hS_diff : ∀ r : ℕ, r + 1 < N → S (r + 2) - 2 * S (r + 1) + S r = (N : K)⁻¹ := by
    intro r hr
    have hterm : ∀ k ∈ Finset.Ico 1 N,
        ζ ^ ((r + 2) * k) / d k - 2 * (ζ ^ ((r + 1) * k) / d k) + ζ ^ (r * k) / d k =
          -ζ ^ ((r + 1) * k) := fun k hk ↦ by
      have hk_le : k ≤ N := (Finset.mem_Ico.mp hk).2.le
      have hp2 : ζ ^ ((r + 2) * k) = ζ ^ ((r + 1) * k) * ζ ^ k := by
        rw [← pow_add]; congr 1; ring
      have hp0 : ζ ^ (r * k) = ζ ^ ((r + 1) * k) * ζ ^ (N - k) := by
        rw [← pow_add, show (r + 1) * k + (N - k) = r * k + N by
          rw [Nat.succ_mul, Nat.add_assoc, Nat.add_sub_of_le hk_le], pow_add, hζ.pow_eq_one,
          mul_one]
      have hd_expand : d k = 2 - ζ ^ k - ζ ^ (N - k) := by
        have hmul : ζ ^ k * ζ ^ (N - k) = 1 := by
          rw [← pow_add, Nat.add_sub_of_le hk_le, hζ.pow_eq_one]
        dsimp only [d]; linear_combination hmul
      have hdk : d k ≠ 0 := hden k hk
      apply mul_right_cancel₀ hdk
      calc (ζ ^ ((r + 2) * k) / d k - 2 * (ζ ^ ((r + 1) * k) / d k) + ζ ^ (r * k) / d k) * d k
          = ζ ^ ((r + 2) * k) - 2 * ζ ^ ((r + 1) * k) + ζ ^ (r * k) := by
            rw [add_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hdk, div_mul_cancel₀ _ hdk,
              div_mul_cancel₀ _ hdk]
        _ = ζ ^ ((r + 1) * k) * (ζ ^ k - 2 + ζ ^ (N - k)) := by rw [hp2, hp0]; ring
        _ = -ζ ^ ((r + 1) * k) * d k := by rw [hd_expand]; ring
    have hcomb : S (r + 2) - 2 * S (r + 1) + S r =
        (N : K)⁻¹ * ∑ k ∈ Finset.Ico 1 N,
          (ζ ^ ((r + 2) * k) / d k - 2 * (ζ ^ ((r + 1) * k) / d k) + ζ ^ (r * k) / d k) := by
      dsimp only [S]
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    rw [hcomb, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
      sum_Ico_pow_mul_eq_neg_one hζ (by omega) hr, neg_neg, mul_one]
  have hF_diff : ∀ r : ℕ, F (r + 2) - 2 * F (r + 1) + F r = (N : K)⁻¹ := fun r ↦ by
    dsimp only [F]; push_cast; field_simp; ring
  have hD_step : ∀ r : ℕ, r + 1 < N → D (r + 2) = 2 * D (r + 1) - D r := fun r hr ↦ by
    have h1 := hS_diff r hr; have h2 := hF_diff r; dsimp only [D]; linear_combination h1 - h2
  have hD_aff : ∀ r : ℕ, r ≤ N → D r = D 0 + (r : K) * (D 1 - D 0) := by
    intro r; induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hrN; rcases r with _ | _ | r
      · simp
      · simp
      · rw [hD_step r (by omega), ih (r + 1) (by omega) (by omega), ih r (by omega) (by omega)]
        push_cast; ring
  have hDN : D N = D 0 := by
    have hSN : S N = S 0 := by
      dsimp only [S]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_mul, hζ.pow_eq_one, one_pow, zero_mul, pow_zero]
    have hFN : F N = F 0 := by dsimp only [F]; push_cast; ring
    dsimp only [D]; rw [hSN, hFN]
  have hD10 : D 1 - D 0 = 0 := by
    have hN_aff := hD_aff N le_rfl; rw [hDN] at hN_aff
    exact (mul_eq_zero.mp
      (by linear_combination -hN_aff : (N : K) * (D 1 - D 0) = 0)).resolve_left hNK
  have hD_const : ∀ r : ℕ, r ≤ N → D r = D 0 := fun r hr ↦ by
    rw [hD_aff r hr, hD10, mul_zero, add_zero]
  have hsum_S : ∑ r ∈ Finset.range N, S r = 0 := by
    dsimp only [S]; rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.Ico 1 N, (∑ r ∈ Finset.range N, ζ ^ (r * k) / d k) = 0 :=
      fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, mul_comm _ k, pow_mul,
          geom_sum_pow_eq_zero_of_lt hζ (by omega) hk.2, zero_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const_zero, mul_zero]
  have hsum_F : ∑ r ∈ Finset.range N, F r = 0 := by
    dsimp only [F]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
    have hquad : 6 * ∑ r ∈ Finset.range N, (r : K) * ((N : K) - (r : K)) =
        (N : K) * ((N : K) ^ 2 - 1) := by
      simp_rw [show ∀ r : ℕ, (r : K) * ((N : K) - (r : K)) = (N : K) * (r : K) - (r : K) ^ 2 from
        fun _ ↦ by ring, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linear_combination (N : K) * six_mul_sum_range_cast (K := K) N -
        six_mul_sum_range_sq_cast (K := K) N
    have h12 : (12 : K) * (N : K) ≠ 0 := mul_ne_zero (by norm_num) hNK
    have h2N : (2 : K) * (N : K) ≠ 0 := mul_ne_zero (by norm_num) hNK
    apply mul_left_cancel₀ (a := (12 : K) * (N : K)) h12; rw [mul_zero]
    calc (12 : K) * (N : K) * ((N : K) * (((N : K) ^ 2 - 1) * (12 * (N : K))⁻¹) -
            (∑ r ∈ Finset.range N, (r : K) * ((N : K) - (r : K))) * (2 * (N : K))⁻¹)
        = (N : K) * ((N : K) ^ 2 - 1) * ((12 * (N : K)) * (12 * (N : K))⁻¹) -
            (6 * ∑ r ∈ Finset.range N, (r : K) * ((N : K) - (r : K))) *
              ((2 * (N : K)) * (2 * (N : K))⁻¹) := by ring
      _ = 0 := by rw [mul_inv_cancel₀ h12, mul_inv_cancel₀ h2N, hquad]; ring
  have hD0 : D 0 = 0 := by
    have hsum_D : ∑ r ∈ Finset.range N, D r = (N : K) * D 0 := by
      rw [Finset.sum_congr rfl fun r hr ↦ hD_const r (Finset.mem_range.mp hr).le,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_D2 : ∑ r ∈ Finset.range N, D r = 0 := by
      dsimp only [D]; rw [Finset.sum_sub_distrib, hsum_S, hsum_F, sub_self]
    exact (mul_eq_zero.mp (hsum_D.symm.trans hsum_D2)).resolve_left hNK
  have hSr0 : S r0 = F r0 := sub_eq_zero.mp ((hD_const r0 hr0_lt.le).trans hD0)
  have hLHS : (duValLocalRR N m : K) = F r0 := by
    rw [duValLocalRR_of_pos hN, ← hr0_eq, Int.cast_natCast]; dsimp only [F]; push_cast; rfl
  have hRHS : (N : K)⁻¹ * ∑ k ∈ Finset.Ico 1 N, ζ ^ (m * (k : ℤ)) / d k = S r0 := by
    dsimp only [S]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    have hm_eq : m * (k : ℤ) = (N : ℤ) * ((m / (N : ℤ)) * (k : ℤ)) + ((r0 * k : ℕ) : ℤ) := by
      have hdiv := Int.mul_ediv_add_emod m (N : ℤ); rw [← hr0_eq] at hdiv
      push_cast; linear_combination -(k : ℤ) * hdiv
    rw [hm_eq, zpow_add₀ hζ0, zpow_mul, hζ.zpow_eq_one, one_zpow, one_mul, zpow_natCast]
  exact hLHS.trans (hSr0.symm.trans hRHS.symm)

/-- Variant of `duValLocalRR_eq_sum_roots` expressing the denominator factor `1 - ζ ^ (N - k)`
via negative integer powers `1 - ζ ^ (-(k : ℤ))`. -/
theorem duValLocalRR_eq_sum_roots_zpow {K : Type*} [Field K] [CharZero K] {N : ℕ} (hN : 0 < N)
    {ζ : K} (hζ : IsPrimitiveRoot ζ N) (m : ℤ) :
    (duValLocalRR N m : K) =
      (N : K)⁻¹ * ∑ k ∈ Finset.Ico 1 N,
        ζ ^ (m * (k : ℤ)) / ((1 - ζ ^ k) * (1 - ζ ^ (-(k : ℤ)))) := by
  rw [duValLocalRR_eq_sum_roots hN hζ m]
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.ne'
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ N := (Finset.mem_Ico.mp hk).2.le
  have hzpow : ζ ^ (N - k) = ζ ^ (-(k : ℤ)) := by
    rw [← zpow_natCast, Nat.cast_sub hk_le, sub_eq_add_neg, zpow_add₀ hζ0, hζ.zpow_eq_one, one_mul]
  rw [hzpow]

/-- Complex specialization of `duValLocalRR_eq_sum_roots` with `Complex.exp (2 * π * I / N)`. -/
theorem duValLocalRR_eq_sum_complex_exp {N : ℕ} (hN : 0 < N) (m : ℤ) :
    (duValLocalRR N m : ℂ) =
      (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 N,
        Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (m * (k : ℤ)) /
          ((1 - Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ k) *
            (1 - Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (N - k))) :=
  duValLocalRR_eq_sum_roots hN (Complex.isPrimitiveRoot_exp N hN.ne') m

end RootOfUnitySum

/-! ### 3. Blache orbifold Euler characteristic, blow-up transitions, and orbifold Riemann–Roch -/

section OrbifoldEuler

/-- The local orbifold Euler correction $1 - \frac{1}{n + 1} = \frac{n}{n + 1} \in \mathbb{Q}$ at
an $A_n$ Du Val singularity $\mathbb{C}^2 / \mu_{n+1}$. -/
def duValEulerDrop (n : ℕ) : ℚ := (n : ℚ) / ((n : ℚ) + 1)

/-- Definitional unfolding of `AlgebraicGeometry.duValEulerDrop`. -/
theorem duValEulerDrop_def (n : ℕ) : duValEulerDrop n = (n : ℚ) / ((n : ℚ) + 1) := (rfl)

@[simp, grind =] theorem duValEulerDrop_zero : duValEulerDrop 0 = 0 := by simp [duValEulerDrop_def]

/-- Geometric form $1 - \frac{1}{n + 1}$ of `duValEulerDrop n`. -/
theorem duValEulerDrop_eq_one_sub (n : ℕ) : duValEulerDrop n = 1 - 1 / ((n : ℚ) + 1) := by
  rw [duValEulerDrop_def]; have hpos : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp; ring

/-- Nonnegativity of `duValEulerDrop n`. -/
theorem duValEulerDrop_nonneg (n : ℕ) : 0 ≤ duValEulerDrop n := by
  rw [duValEulerDrop_def]; positivity

/-- Strict positivity of `duValEulerDrop n` for `0 < n`. -/
theorem duValEulerDrop_pos {n : ℕ} (hn : 0 < n) : 0 < duValEulerDrop n := by
  rw [duValEulerDrop_def]; have hnq : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn; positivity

/-- Upper bound `duValEulerDrop n < 1` for every `n : ℕ`. -/
theorem duValEulerDrop_lt_one (n : ℕ) : duValEulerDrop n < 1 := by
  rw [duValEulerDrop_eq_one_sub]
  have hpos : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
  linarith

/-- Total Euler characteristic drop $n + \frac{n}{n + 1} = (n + 1) - \frac{1}{n + 1}$ from the
minimal resolution $e(\widetilde{X}_{\min})$ to $e_{\mathrm{orb}}(X)$ at an $A_n$ Du Val point. -/
def duValMinResEulerDrop (n : ℕ) : ℚ := (n : ℚ) + duValEulerDrop n

/-- Definitional unfolding of `AlgebraicGeometry.duValMinResEulerDrop`. -/
theorem duValMinResEulerDrop_def (n : ℕ) :
    duValMinResEulerDrop n = (n : ℚ) + duValEulerDrop n := (rfl)

@[simp, grind =] theorem duValMinResEulerDrop_zero : duValMinResEulerDrop 0 = 0 := by
  simp [duValMinResEulerDrop_def]

/-- Equivalent form $(n + 1) - \frac{1}{n + 1}$ of `duValMinResEulerDrop n`. -/
theorem duValMinResEulerDrop_eq_sub_inv (n : ℕ) :
    duValMinResEulerDrop n = ((n : ℚ) + 1) - 1 / ((n : ℚ) + 1) := by
  rw [duValMinResEulerDrop_def, duValEulerDrop_eq_one_sub]; ring

/-- Nonnegativity of `duValMinResEulerDrop n`. -/
theorem duValMinResEulerDrop_nonneg (n : ℕ) : 0 ≤ duValMinResEulerDrop n := by
  rw [duValMinResEulerDrop_def]; exact add_nonneg (Nat.cast_nonneg n) (duValEulerDrop_nonneg n)

/-- Strict positivity of `duValMinResEulerDrop n` for `0 < n`. -/
theorem duValMinResEulerDrop_pos {n : ℕ} (hn : 0 < n) : 0 < duValMinResEulerDrop n := by
  rw [duValMinResEulerDrop_def]; exact add_pos (Nat.cast_pos.mpr hn) (duValEulerDrop_pos hn)

/-- **Exact Blache–Euler identity**: `12 * duValLocalRR (n + 1) 0 = duValMinResEulerDrop n`. -/
theorem twelve_mul_duValLocalRR_zero_eq (n : ℕ) :
    12 * duValLocalRR (n + 1) 0 = duValMinResEulerDrop n := by
  rw [duValLocalRR_zero_eq (Nat.succ_pos n), duValMinResEulerDrop_def, duValEulerDrop_def]
  push_cast; have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp; ring

/-- Solved form `duValLocalRR (n + 1) 0 = duValMinResEulerDrop n / 12` of Blache–Euler. -/
theorem duValLocalRR_succ_zero_eq_div (n : ℕ) :
    duValLocalRR (n + 1) 0 = duValMinResEulerDrop n / 12 := by
  linarith [twelve_mul_duValLocalRR_zero_eq n]

/-- Topological Euler characteristic $e_{\mathrm{top}}(X) = e_{\min} - \sum_i n_i$ of a surface
with minimal-resolution Euler characteristic `eMin` and $A_{n_i}$ singularities `sings`. -/
def duValTopEuler (eMin : ℚ) (sings : Multiset ℕ) : ℚ :=
  eMin - (sings.map (fun n : ℕ ↦ (n : ℚ))).sum

/-- Definitional unfolding of `AlgebraicGeometry.duValTopEuler`. -/
theorem duValTopEuler_def (eMin : ℚ) (sings : Multiset ℕ) :
    duValTopEuler eMin sings = eMin - (sings.map (fun n : ℕ ↦ (n : ℚ))).sum := (rfl)

@[simp, grind =] theorem duValTopEuler_zero (eMin : ℚ) : duValTopEuler eMin 0 = eMin := by
  simp [duValTopEuler_def]

@[simp, grind =] theorem duValTopEuler_cons (eMin : ℚ) (n : ℕ) (sings : Multiset ℕ) :
    duValTopEuler eMin (n ::ₘ sings) = duValTopEuler eMin sings - (n : ℚ) := by
  rw [duValTopEuler_def, duValTopEuler_def, Multiset.map_cons, Multiset.sum_cons]; ring

/-- The topological Euler characteristic `duValTopEuler eMin sings` never exceeds `eMin`. -/
theorem duValTopEuler_le (eMin : ℚ) (sings : Multiset ℕ) : duValTopEuler eMin sings ≤ eMin := by
  rw [duValTopEuler_def]
  have hnn : (0 : ℚ) ≤ (sings.map (fun n : ℕ ↦ (n : ℚ))).sum := Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨n, -, rfl⟩ := Multiset.mem_map.mp hx; exact Nat.cast_nonneg n
  linarith

/-- Orbifold Euler characteristic $e_{\mathrm{top}}(X) - \sum_i \frac{n_i}{n_i + 1}$ of a surface
with minimal-resolution Euler characteristic `eMin` and $A_{n_i}$ singularities `sings`. -/
def duValOrbEuler (eMin : ℚ) (sings : Multiset ℕ) : ℚ :=
  duValTopEuler eMin sings - (sings.map duValEulerDrop).sum

/-- Definitional unfolding of `AlgebraicGeometry.duValOrbEuler`. -/
theorem duValOrbEuler_def (eMin : ℚ) (sings : Multiset ℕ) :
    duValOrbEuler eMin sings = duValTopEuler eMin sings - (sings.map duValEulerDrop).sum := (rfl)

@[simp, grind =] theorem duValOrbEuler_zero (eMin : ℚ) : duValOrbEuler eMin 0 = eMin := by
  simp [duValOrbEuler_def]

@[simp, grind =] theorem duValOrbEuler_cons (eMin : ℚ) (n : ℕ) (sings : Multiset ℕ) :
    duValOrbEuler eMin (n ::ₘ sings) = duValOrbEuler eMin sings - duValMinResEulerDrop n := by
  rw [duValOrbEuler_def, duValOrbEuler_def, duValTopEuler_cons, Multiset.map_cons,
    Multiset.sum_cons, duValMinResEulerDrop_def]; ring

/-- Expression of `duValOrbEuler eMin sings` directly via `duValMinResEulerDrop`. -/
theorem duValOrbEuler_eq_sub_minResEulerDrop (eMin : ℚ) (sings : Multiset ℕ) :
    duValOrbEuler eMin sings = eMin - (sings.map duValMinResEulerDrop).sum := by
  induction sings using Multiset.induction_on with
  | empty => simp
  | cons n rest ih => rw [duValOrbEuler_cons, ih, Multiset.map_cons, Multiset.sum_cons]; ring

/-- `duValOrbEuler eMin sings` never exceeds `duValTopEuler eMin sings`. -/
theorem duValOrbEuler_le_duValTopEuler (eMin : ℚ) (sings : Multiset ℕ) :
    duValOrbEuler eMin sings ≤ duValTopEuler eMin sings := by
  rw [duValOrbEuler_def]
  have hnn : (0 : ℚ) ≤ (sings.map duValEulerDrop).sum := Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨n, -, rfl⟩ := Multiset.mem_map.mp hx; exact duValEulerDrop_nonneg n
  linarith

/-- **Global Blache–Euler identity**: `duValOrbEuler eMin sings` equals
`eMin - 12 * (sings.map (fun n ↦ duValLocalRR (n + 1) 0)).sum`. -/
theorem duValOrbEuler_eq_sub_twelve_localRR (eMin : ℚ) (sings : Multiset ℕ) :
    duValOrbEuler eMin sings = eMin - 12 * (sings.map (fun n ↦ duValLocalRR (n + 1) 0)).sum := by
  induction sings using Multiset.induction_on with
  | empty => simp
  | cons n rest ih =>
    rw [duValOrbEuler_cons, ih, Multiset.map_cons, Multiset.sum_cons, mul_add,
      twelve_mul_duValLocalRR_zero_eq]; ring

/-- Resolving $A_1$ (`1 ::ₘ rest` $\to$ `rest`) increases `duValTopEuler` by `1`. -/
theorem duValTopEuler_resolve_A1 (eMin : ℚ) (rest : Multiset ℕ) :
    duValTopEuler eMin rest = duValTopEuler eMin (1 ::ₘ rest) + 1 := by
  rw [duValTopEuler_cons]; norm_num

/-- Resolving $A_1$ (`1 ::ₘ rest` $\to$ `rest`) increases `duValOrbEuler` by `3 / 2`. -/
theorem duValOrbEuler_resolve_A1 (eMin : ℚ) (rest : Multiset ℕ) :
    duValOrbEuler eMin rest = duValOrbEuler eMin (1 ::ₘ rest) + 3 / 2 := by
  rw [duValOrbEuler_cons, duValMinResEulerDrop_def, duValEulerDrop_def]; norm_num

/-- Resolving $A_2$ (`2 ::ₘ rest` $\to$ `rest`) increases `duValTopEuler` by `2`. -/
theorem duValTopEuler_resolve_A2 (eMin : ℚ) (rest : Multiset ℕ) :
    duValTopEuler eMin rest = duValTopEuler eMin (2 ::ₘ rest) + 2 := by
  rw [duValTopEuler_cons]; norm_num

/-- Resolving $A_2$ (`2 ::ₘ rest` $\to$ `rest`) increases `duValOrbEuler` by `8 / 3`. -/
theorem duValOrbEuler_resolve_A2 (eMin : ℚ) (rest : Multiset ℕ) :
    duValOrbEuler eMin rest = duValOrbEuler eMin (2 ::ₘ rest) + 8 / 3 := by
  rw [duValOrbEuler_cons, duValMinResEulerDrop_def, duValEulerDrop_def]; norm_num

/-- Blowing up $A_n$ once (`n ::ₘ rest` $\to$ `(n - 2) ::ₘ rest`, $n \ge 2$) increases
`duValTopEuler` by `2`. -/
theorem duValTopEuler_blowup_step (eMin : ℚ) (rest : Multiset ℕ) {n : ℕ} (hn : 2 ≤ n) :
    duValTopEuler eMin ((n - 2) ::ₘ rest) = duValTopEuler eMin (n ::ₘ rest) + 2 := by
  rw [duValTopEuler_cons, duValTopEuler_cons, Nat.cast_sub hn, Nat.cast_ofNat]; ring

/-- Blowing up $A_n$ once ($n \ge 2$) increases `duValOrbEuler` by
`2 + n / (n + 1) - (n - 2) / (n - 1)`. -/
theorem duValOrbEuler_blowup_step_sub_drop (eMin : ℚ) (rest : Multiset ℕ) {n : ℕ} (hn : 2 ≤ n) :
    duValOrbEuler eMin ((n - 2) ::ₘ rest) = duValOrbEuler eMin (n ::ₘ rest) +
        (2 + (n : ℚ) / ((n : ℚ) + 1) - ((n : ℚ) - 2) / ((n : ℚ) - 1)) := by
  rw [duValOrbEuler_cons, duValOrbEuler_cons, duValMinResEulerDrop_def, duValMinResEulerDrop_def,
    duValEulerDrop_def, duValEulerDrop_def, Nat.cast_sub hn, Nat.cast_ofNat]; ring

/-- Closed form `2 + 2 / ((n + 1) * (n - 1))` for the `duValOrbEuler` jump under blowing up $A_n$
($n \ge 2$, partial blow-up $A_n \to A_{n-2}$ for $n \ge 3$). -/
theorem duValOrbEuler_blowup_step (eMin : ℚ) (rest : Multiset ℕ) {n : ℕ} (hn : 2 ≤ n) :
    duValOrbEuler eMin ((n - 2) ::ₘ rest) =
      duValOrbEuler eMin (n ::ₘ rest) + (2 + 2 / (((n : ℚ) + 1) * ((n : ℚ) - 1))) := by
  rw [duValOrbEuler_blowup_step_sub_drop eMin rest hn]
  have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hpos1 : (n : ℚ) + 1 ≠ 0 := by linarith
  have hpos2 : (n : ℚ) - 1 ≠ 0 := by linarith
  congr 1; field_simp; ring

private lemma sum_duValLocalRR_le_trivial (r : ℕ) {ι : Type*} (s : Finset ι) (n : ι → ℕ)
    (m : ι → Fin r → ℤ) :
    ∑ p ∈ s, ∑ j : Fin r, duValLocalRR (n p + 1) (m p j) ≤
      ∑ p ∈ s, (r : ℚ) * duValLocalRR (n p + 1) 0 := by
  refine Finset.sum_le_sum fun p _ ↦ ?_
  calc ∑ j : Fin r, duValLocalRR (n p + 1) (m p j)
      ≤ ∑ _ ∈ (Finset.univ : Finset (Fin r)), duValLocalRR (n p + 1) 0 :=
        Finset.sum_le_sum fun j _ ↦ duValLocalRR_le_zero (Nat.succ_pos (n p)) (m p j)
    _ = (r : ℚ) * duValLocalRR (n p + 1) 0 := by simp

private lemma neg_sum_min_le_sum_duValLocalRR (r : ℕ) {ι : Type*} (s : Finset ι) (n : ι → ℕ)
    (m : ι → Fin r → ℤ) :
    -(∑ p ∈ s, (r : ℚ) * ((((n p + 1 : ℕ) : ℚ) ^ 2 + 2) / (24 * ((n p + 1 : ℕ) : ℚ)))) ≤
      ∑ p ∈ s, ∑ j : Fin r, duValLocalRR (n p + 1) (m p j) := by
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun p _ ↦ ?_
  calc -((r : ℚ) * ((((n p + 1 : ℕ) : ℚ) ^ 2 + 2) / (24 * ((n p + 1 : ℕ) : ℚ))))
      = ∑ _ ∈ (Finset.univ : Finset (Fin r)),
          -((((n p + 1 : ℕ) : ℚ) ^ 2 + 2) / (24 * ((n p + 1 : ℕ) : ℚ))) := by simp
    _ ≤ ∑ j : Fin r, duValLocalRR (n p + 1) (m p j) :=
        Finset.sum_le_sum fun j _ ↦ neg_sq_add_two_div_le_duValLocalRR (Nat.succ_pos (n p)) (m p j)

/-- Blache's orbifold Hirzebruch–Riemann–Roch Euler characteristic functional for a rank-`r`
orbifold bundle with rational Chern invariants `c1Sq`, `c2Orb` and local isotropy weights
`m p : Fin r → ℤ` at $A_{n_p}$ singularities `p ∈ s` on a surface with $K_X = 0$ and orbifold
Euler characteristic `eOrb`. -/
def duValOrbRR (eOrb c1Sq c2Orb : ℚ) (r : ℕ) {ι : Type*} (s : Finset ι) (n : ι → ℕ)
    (m : ι → Fin r → ℤ) : ℚ :=
  (r : ℚ) * (eOrb / 12) + (c1Sq / 2 - c2Orb) + ∑ p ∈ s, ∑ j : Fin r, duValLocalRR (n p + 1) (m p j)

/-- Definitional unfolding of `AlgebraicGeometry.duValOrbRR`. -/
theorem duValOrbRR_def (eOrb c1Sq c2Orb : ℚ) (r : ℕ) {ι : Type*} (s : Finset ι) (n : ι → ℕ)
    (m : ι → Fin r → ℤ) :
    duValOrbRR eOrb c1Sq c2Orb r s n m = (r : ℚ) * (eOrb / 12) + (c1Sq / 2 - c2Orb) +
      ∑ p ∈ s, ∑ j : Fin r, duValLocalRR (n p + 1) (m p j) := (rfl)

/-- Substituting `eOrb = duValOrbEuler eMin (s.val.map n)` expresses `duValOrbRR` via
`r * (eMin / 12) + (c1Sq / 2 - c2Orb)` minus the nonnegative local deficits. -/
theorem duValOrbRR_eq_of_duValOrbEuler (eMin c1Sq c2Orb : ℚ) (r : ℕ) {ι : Type*} (s : Finset ι)
    (n : ι → ℕ) (m : ι → Fin r → ℤ) :
    duValOrbRR (duValOrbEuler eMin (s.val.map n)) c1Sq c2Orb r s n m =
      (r : ℚ) * (eMin / 12) + (c1Sq / 2 - c2Orb) -
        ∑ p ∈ s, ∑ j : Fin r, (duValLocalRR (n p + 1) 0 - duValLocalRR (n p + 1) (m p j)) := by
  rw [duValOrbRR_def, duValOrbEuler_eq_sub_twelve_localRR, Multiset.map_map]
  change (r : ℚ) * ((eMin - 12 * ∑ p ∈ s, duValLocalRR (n p + 1) 0) / 12) + (c1Sq / 2 - c2Orb) +
      ∑ p ∈ s, ∑ j : Fin r, duValLocalRR (n p + 1) (m p j) = _
  have hr_sum : (r : ℚ) * ∑ p ∈ s, duValLocalRR (n p + 1) 0 =
      ∑ p ∈ s, ∑ _ ∈ (Finset.univ : Finset (Fin r)), duValLocalRR (n p + 1) 0 := by
    simp [Finset.mul_sum]
  have hsplit : ∑ p ∈ s, ∑ j : Fin r, (duValLocalRR (n p + 1) 0 - duValLocalRR (n p + 1) (m p j)) =
      (∑ p ∈ s, ∑ _ ∈ (Finset.univ : Finset (Fin r)), duValLocalRR (n p + 1) 0) -
        ∑ p ∈ s, ∑ j : Fin r, duValLocalRR (n p + 1) (m p j) := by simp_rw [Finset.sum_sub_distrib]
  linarith

/-- Upper bound on `duValOrbRR` attained at trivial isotropy weights (`m p j ≡ 0`). -/
theorem duValOrbRR_le_trivial (eOrb c1Sq c2Orb : ℚ) (r : ℕ) {ι : Type*} (s : Finset ι)
    (n : ι → ℕ) (m : ι → Fin r → ℤ) :
    duValOrbRR eOrb c1Sq c2Orb r s n m ≤
      (r : ℚ) * (eOrb / 12) + (c1Sq / 2 - c2Orb) +
        ∑ p ∈ s, (r : ℚ) * duValLocalRR (n p + 1) 0 := by
  rw [duValOrbRR_def]; linarith [sum_duValLocalRR_le_trivial r s n m]

/-- Lower bound on `duValOrbRR` from the universal minimum of `duValLocalRR`. -/
theorem le_duValOrbRR (eOrb c1Sq c2Orb : ℚ) (r : ℕ) {ι : Type*} (s : Finset ι)
    (n : ι → ℕ) (m : ι → Fin r → ℤ) :
    (r : ℚ) * (eOrb / 12) + (c1Sq / 2 - c2Orb) -
        ∑ p ∈ s, (r : ℚ) * ((((n p + 1 : ℕ) : ℚ) ^ 2 + 2) / (24 * ((n p + 1 : ℕ) : ℚ))) ≤
      duValOrbRR eOrb c1Sq c2Orb r s n m := by
  rw [duValOrbRR_def]; linarith [neg_sum_min_le_sum_duValLocalRR r s n m]

end OrbifoldEuler

/-! ### 4. Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness on nontrivial carriers (`ℚ` and `ℂ`): positive (`duValLocalRR 2 0 = 1 / 8`)
and negative (`duValLocalRR 2 1 = -1 / 8`) local corrections, complex root-of-unity sum identity
with `Complex.exp (2 * Real.pi * Complex.I / N)`, and the Kummer K3 configuration (`16 × A₁`). -/
theorem exists_nontrivial_duValLocalRR_witnesses :
    Nontrivial ℚ ∧ Nontrivial ℂ ∧
    (duValLocalRR 2 0 = 1 / 8 ∧ 0 < duValLocalRR 2 0) ∧
    (duValLocalRR 2 1 = -1 / 8 ∧ duValLocalRR 2 1 < 0) ∧
    (∀ ⦃N : ℕ⦄, 0 < N → ∀ m : ℤ,
      (duValLocalRR N m : ℂ) =
        (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 N,
          Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (m * (k : ℤ)) /
            ((1 - Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ k) *
              (1 - Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (N - k)))) ∧
    (duValTopEuler 24 (Multiset.replicate 16 1) = 8 ∧
      duValOrbEuler 24 (Multiset.replicate 16 1) = 0) := by
  refine ⟨inferInstance, inferInstance,
    ⟨duValLocalRR_two_zero, by rw [duValLocalRR_two_zero]; norm_num⟩,
    ⟨duValLocalRR_two_one, by rw [duValLocalRR_two_one]; norm_num⟩,
    fun N hN m ↦ duValLocalRR_eq_sum_complex_exp hN m, ⟨?_, ?_⟩⟩
  · rw [duValTopEuler_def, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]; norm_num
  · rw [duValOrbEuler_eq_sub_twelve_localRR, Multiset.map_replicate, duValLocalRR_two_zero,
      Multiset.sum_replicate, nsmul_eq_mul]; norm_num

end Witnesses

end AlgebraicGeometry
