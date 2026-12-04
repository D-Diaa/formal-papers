module

public import PaperLib.Algebra.NonAssoc.PowerAssociative.Basic

/-!
# Albert's Fourth-Power Theorem for Commutative Algebras

Albert's 1948 criterion for power-associativity of commutative nonassociative algebras: over any
commutative ring `R` in which `2`, `3`, and `5` are invertible, fourth-power associativity
$(x \cdot x) \cdot (x \cdot x) = x \cdot (x \cdot (x \cdot x))$ implies full power-associativity.

The proof polarizes the degree-four identity via fourth differences (using `Invertible (2 : R)`) to
obtain `albert_polarized_fourth_power`, derives the recurrence for degree-$(s + 5)$ products
$f(k) = x^{\langle k + 1 \rangle} \cdot x^{\langle s + 4 - k \rangle}$, and solves the resulting
linear system using invertibility of `2`, `3`, and `5`.

## Main declarations

- `albert_polarized_fourth_power`: full fourth-difference polarization of
  $(x \cdot x) \cdot (x \cdot x) = x \cdot (x \cdot (x \cdot x))$ in a commutative nonassociative
  `R`-algebra with `Invertible (2 : R)`.
- `isPowerAssociative_of_isFourthPowerAssociative`: **Albert's fourth-power theorem** for
  commutative nonassociative `R`-algebras when `2`, `3`, and `5` are invertible in `R`.
- `isPowerAssociative_iff_fourth_power`: equivalence between `IsPowerAssociative A` and the
  fourth-power identity `(x * x) * (x * x) = x * (x * (x * x))` when `2`, `3`, and `5` are
  invertible in `R`.
-/

public section

/-! ### Albert's fourth-power theorem for commutative algebras -/

section AlbertFourthPower

private lemma eq_zero_of_nsmul_invertible (R : Type*) {A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (n : ℕ) [Invertible (n : R)] {x : A} (h : n • x = 0) : x = 0 := by
  have hcast : (n : R) • x = 0 := by rwa [Nat.cast_smul_eq_nsmul]
  simpa [smul_smul] using congrArg (⅟(n : R) • ·) hcast

/-- Full fourth-difference polarization of `(x * x) * (x * x) = x * (x * (x * x))` in a
commutative nonassociative `R`-algebra in which `2` is invertible:
`4 • ((a * b) * (c * d) + (a * c) * (b * d) + (a * d) * (b * c))` equals the `12`-term symmetric
sum of right-nested products `u * (v * (w * t))`. -/
theorem albert_polarized_fourth_power (R : Type*) {A : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing A] [Module R A] [IsFourthPowerAssociative A] [Invertible (2 : R)]
    (a b c d : A) :
    (4 : ℕ) • ((a * b) * (c * d) + (a * c) * (b * d) + (a * d) * (b * c)) =
      (a * (b * (c * d)) + b * (a * (c * d))) +
      (a * (c * (b * d)) + c * (a * (b * d))) +
      (a * (d * (b * c)) + d * (a * (b * c))) +
      (b * (c * (a * d)) + c * (b * (a * d))) +
      (b * (d * (a * c)) + d * (b * (a * c))) +
      (c * (d * (a * b)) + d * (c * (a * b))) := by
  let Q : A → A := fun x ↦ (x * x) * (x * x) - x * (x * (x * x))
  have hQ : ∀ x : A, Q x = 0 := fun x ↦ sub_eq_zero.mpr (IsFourthPowerAssociative.sq_mul_sq x)
  have hdiff :
      Q (a + b + c + d) -
      (Q (a + b + c) + Q (a + b + d) + Q (a + c + d) + Q (b + c + d)) +
      (Q (a + b) + Q (a + c) + Q (a + d) + Q (b + c) + Q (b + d) + Q (c + d)) -
      (Q a + Q b + Q c + Q d) = 0 := by
    simp only [hQ, add_zero, sub_self]
  dsimp only [Q] at hdiff
  simp only [add_mul, mul_add] at hdiff
  rw [mul_comm b a, mul_comm c a, mul_comm d a, mul_comm c b, mul_comm d b, mul_comm d c] at hdiff
  have h2 : (2 : ℕ) • ((4 : ℕ) • ((a * b) * (c * d) + (a * c) * (b * d) + (a * d) * (b * c)) -
      ((a * (b * (c * d)) + b * (a * (c * d))) +
       (a * (c * (b * d)) + c * (a * (b * d))) +
       (a * (d * (b * c)) + d * (a * (b * c))) +
       (b * (c * (a * d)) + c * (b * (a * d))) +
       (b * (d * (a * c)) + d * (b * (a * c))) +
       (c * (d * (a * b)) + d * (c * (a * b))))) = 0 := by
    rw [← hdiff]
    simp only [nsmul_sub, nsmul_add, ← mul_nsmul]
    simp only [
      mul_comm (a * a) (b * b), mul_comm (a * a) (c * c), mul_comm (a * a) (d * d),
      mul_comm (b * b) (c * c), mul_comm (b * b) (d * d), mul_comm (c * c) (d * d),
      mul_comm (a * a) (a * b), mul_comm (a * a) (a * c), mul_comm (a * a) (a * d),
      mul_comm (a * a) (b * c), mul_comm (a * a) (b * d), mul_comm (a * a) (c * d),
      mul_comm (b * b) (a * b), mul_comm (b * b) (a * c), mul_comm (b * b) (a * d),
      mul_comm (b * b) (b * c), mul_comm (b * b) (b * d), mul_comm (b * b) (c * d),
      mul_comm (c * c) (a * b), mul_comm (c * c) (a * c), mul_comm (c * c) (a * d),
      mul_comm (c * c) (b * c), mul_comm (c * c) (b * d), mul_comm (c * c) (c * d),
      mul_comm (d * d) (a * b), mul_comm (d * d) (a * c), mul_comm (d * d) (a * d),
      mul_comm (d * d) (b * c), mul_comm (d * d) (b * d), mul_comm (d * d) (c * d),
      mul_comm (a * b) (a * c), mul_comm (a * b) (a * d), mul_comm (a * b) (b * c),
      mul_comm (a * b) (b * d), mul_comm (c * d) (a * b), mul_comm (a * c) (a * d),
      mul_comm (a * c) (b * c), mul_comm (b * d) (a * c), mul_comm (a * c) (c * d),
      mul_comm (b * c) (a * d), mul_comm (a * d) (b * d), mul_comm (a * d) (c * d),
      mul_comm (b * c) (b * d), mul_comm (b * c) (c * d), mul_comm (b * d) (c * d)]
    abel
  exact sub_eq_zero.mp (eq_zero_of_nsmul_invertible R 2 h2)

private lemma albert_degree_step_eq (R : Type*) {A : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing A] [Module R A] [IsFourthPowerAssociative A] [Invertible (2 : R)]
    (x : A) (s : ℕ) (f : ℕ → A)
    (hf : ∀ k, f k = rightMulPow x k * rightMulPow x (s + 2 - k))
    (ih : ∀ m < s + 2, ∀ a b : ℕ, a + b = m →
      rightMulPow x a * rightMulPow x b = rightMulPow x (m + 1))
    {d₀ d₁ d₂ d₃ : ℕ} (hsum : d₀ + d₁ + d₂ + d₃ = s) :
    (4 : ℕ) • (f (d₀ + d₁ + 1) + f (d₀ + d₂ + 1) + f (d₀ + d₃ + 1)) =
      (3 : ℕ) • (f d₀ + f d₁ + f d₂ + f d₃) := by
  have hpol := albert_polarized_fourth_power R
    (rightMulPow x d₀) (rightMulPow x d₁) (rightMulPow x d₂) (rightMulPow x d₃)
  have hp01 : rightMulPow x d₀ * rightMulPow x d₁ = rightMulPow x (d₀ + d₁ + 1) :=
    ih (d₀ + d₁) (by omega) d₀ d₁ rfl
  have hp02 : rightMulPow x d₀ * rightMulPow x d₂ = rightMulPow x (d₀ + d₂ + 1) :=
    ih (d₀ + d₂) (by omega) d₀ d₂ rfl
  have hp03 : rightMulPow x d₀ * rightMulPow x d₃ = rightMulPow x (d₀ + d₃ + 1) :=
    ih (d₀ + d₃) (by omega) d₀ d₃ rfl
  have hp12 : rightMulPow x d₁ * rightMulPow x d₂ = rightMulPow x (d₁ + d₂ + 1) :=
    ih (d₁ + d₂) (by omega) d₁ d₂ rfl
  have hp13 : rightMulPow x d₁ * rightMulPow x d₃ = rightMulPow x (d₁ + d₃ + 1) :=
    ih (d₁ + d₃) (by omega) d₁ d₃ rfl
  have hp23 : rightMulPow x d₂ * rightMulPow x d₃ = rightMulPow x (d₂ + d₃ + 1) :=
    ih (d₂ + d₃) (by omega) d₂ d₃ rfl
  have hl01 : rightMulPow x (d₀ + d₁ + 1) * rightMulPow x (d₂ + d₃ + 1) = f (d₀ + d₁ + 1) := by
    rw [hf]; exact congrArg (rightMulPow x (d₀ + d₁ + 1) * rightMulPow x ·) (by omega)
  have hl02 : rightMulPow x (d₀ + d₂ + 1) * rightMulPow x (d₁ + d₃ + 1) = f (d₀ + d₂ + 1) := by
    rw [hf]; exact congrArg (rightMulPow x (d₀ + d₂ + 1) * rightMulPow x ·) (by omega)
  have hl03 : rightMulPow x (d₀ + d₃ + 1) * rightMulPow x (d₁ + d₂ + 1) = f (d₀ + d₃ + 1) := by
    rw [hf]; exact congrArg (rightMulPow x (d₀ + d₃ + 1) * rightMulPow x ·) (by omega)
  have ht {u v w : ℕ} (hw : u + v + w = s + 1) :
      rightMulPow x u * rightMulPow x v = rightMulPow x (s + 2 - w) :=
    (ih (u + v) (by omega) u v rfl).trans (congrArg (rightMulPow x) (by omega))
  rw [hp01, hp02, hp03, hp12, hp13, hp23, hl01, hl02, hl03,
    ht (u := d₁) (v := d₂ + d₃ + 1) (w := d₀) (by omega),
    ht (u := d₀) (v := d₂ + d₃ + 1) (w := d₁) (by omega),
    ht (u := d₂) (v := d₁ + d₃ + 1) (w := d₀) (by omega),
    ht (u := d₀) (v := d₁ + d₃ + 1) (w := d₂) (by omega),
    ht (u := d₃) (v := d₁ + d₂ + 1) (w := d₀) (by omega),
    ht (u := d₀) (v := d₁ + d₂ + 1) (w := d₃) (by omega),
    ht (u := d₂) (v := d₀ + d₃ + 1) (w := d₁) (by omega),
    ht (u := d₁) (v := d₀ + d₃ + 1) (w := d₂) (by omega),
    ht (u := d₃) (v := d₀ + d₂ + 1) (w := d₁) (by omega),
    ht (u := d₁) (v := d₀ + d₂ + 1) (w := d₃) (by omega),
    ht (u := d₃) (v := d₀ + d₁ + 1) (w := d₂) (by omega),
    ht (u := d₂) (v := d₀ + d₁ + 1) (w := d₃) (by omega),
    ← hf d₀, ← hf d₁, ← hf d₂, ← hf d₃] at hpol
  rw [hpol]
  abel

/-- **Albert's Fourth-Power Theorem (1948)**: if `2`, `3`, and `5` are invertible in a commutative
ring `R`, then every fourth-power associative commutative `R`-algebra is power-associative. -/
theorem isPowerAssociative_of_isFourthPowerAssociative (R : Type*) {A : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing A] [Module R A] [IsFourthPowerAssociative A]
    [Invertible (2 : R)] [Invertible (3 : R)] [Invertible (5 : R)] :
    IsPowerAssociative A where
  rightMulPow_mul x a b := by
    suffices hmain : ∀ m : ℕ, ∀ i j : ℕ, i + j = m →
        rightMulPow x i * rightMulPow x j = rightMulPow x (m + 1) from
      hmain (a + b) a b rfl
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      match m with
      | 0 =>
        intro i j hij
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
        simp
      | 1 =>
        intro i j hij
        obtain (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
        · simp
        · rw [rightMulPow_one, rightMulPow_zero, rightMulPow_two]
          exact mul_comm (x * x) x
      | 2 =>
        intro i j hij
        obtain (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) :
            (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by omega
        · simp
        · rw [rightMulPow_one, rightMulPow_three]
          exact IsFourthPowerAssociative.sq_mul_sq x
        · rw [rightMulPow_zero, rightMulPow_succ x 2]
          exact mul_comm (rightMulPow x 2) x
      | s + 3 =>
        let f : ℕ → A := fun k ↦ rightMulPow x k * rightMulPow x (s + 3 - k)
        have hf_def : ∀ k, f k = rightMulPow x k * rightMulPow x (s + 1 + 2 - k) := fun _ ↦ rfl
        have hf_symm : ∀ k ≤ s + 3, f (s + 3 - k) = f k := fun k hk ↦ by
          dsimp only [f]
          have hsub : s + 3 - (s + 3 - k) = k := by omega
          rw [hsub, mul_comm]
        have hf0 : f 0 = rightMulPow x (s + 4) := by
          dsimp only [f]
          simp [rightMulPow_succ]
        have ih' : ∀ m < s + 1 + 2, ∀ a b : ℕ, a + b = m →
            rightMulPow x a * rightMulPow x b = rightMulPow x (m + 1) :=
          fun m hm ↦ ih m (by omega)
        have hrec : ∀ k ≤ s + 1,
            (4 : ℕ) • (f 1 + (2 : ℕ) • f (k + 1)) =
              (3 : ℕ) • ((2 : ℕ) • f 0 + f k + f (k + 2)) := fun k hk ↦ by
          have hstep := albert_degree_step_eq R x (s + 1) f hf_def ih'
            (d₀ := 0) (d₁ := 0) (d₂ := k) (d₃ := s + 1 - k) (by omega)
          have heq1 : 0 + (s + 1 - k) + 1 = s + 3 - (k + 1) := by omega
          have heq2 : s + 1 - k = s + 3 - (k + 2) := by omega
          rw [Nat.zero_add, Nat.zero_add, heq1, hf_symm (k + 1) (by omega)] at hstep
          conv_rhs at hstep => rw [heq2, hf_symm (k + 2) (by omega)]
          calc
            (4 : ℕ) • (f 1 + (2 : ℕ) • f (k + 1))
                = (4 : ℕ) • (f 1 + f (k + 1) + f (k + 1)) := by congr 1; abel
            _ = (3 : ℕ) • (f 0 + f 0 + f k + f (k + 2)) := hstep
            _ = (3 : ℕ) • ((2 : ℕ) • f 0 + f k + f (k + 2)) := by congr 1; abel
        have hf2_eq : f 2 = (4 : ℕ) • f 1 - (3 : ℕ) • f 0 := by
          have hk0 := hrec 0 (by omega)
          change (4 : ℕ) • (f 1 + (2 : ℕ) • f 1) = (3 : ℕ) • ((2 : ℕ) • f 0 + f 0 + f 2) at hk0
          have h3 : (3 : ℕ) • (f 2 - ((4 : ℕ) • f 1 - (3 : ℕ) • f 0)) = 0 := by
            calc
              (3 : ℕ) • (f 2 - ((4 : ℕ) • f 1 - (3 : ℕ) • f 0))
                  = (3 : ℕ) • ((2 : ℕ) • f 0 + f 0 + f 2) -
                      (4 : ℕ) • (f 1 + (2 : ℕ) • f 1) := by abel
              _ = 0 := sub_eq_zero.mpr hk0.symm
          exact sub_eq_zero.mp (eq_zero_of_nsmul_invertible R 3 h3)
        have hf1 : f 1 = f 0 := by
          match s with
          | 0 =>
            have hf21 : f 2 = f 1 := hf_symm 1 (by omega)
            have h3 : (3 : ℕ) • (f 1 - f 0) = 0 := by
              calc
                (3 : ℕ) • (f 1 - f 0) = (f 2 - f 1) - (f 2 - ((4 : ℕ) • f 1 - (3 : ℕ) • f 0)) := by
                  abel
                _ = 0 := by rw [sub_eq_zero.mpr hf21, sub_eq_zero.mpr hf2_eq, sub_zero]
            exact sub_eq_zero.mp (eq_zero_of_nsmul_invertible R 3 h3)
          | 1 =>
            have hk1 := hrec 1 (by omega)
            have hf31 : f 3 = f 1 := hf_symm 1 (by omega)
            change (4 : ℕ) • (f 1 + (2 : ℕ) • f 2) = (3 : ℕ) • ((2 : ℕ) • f 0 + f 1 + f 3) at hk1
            rw [hf31, hf2_eq] at hk1
            have h30 : (2 : ℕ) • ((3 : ℕ) • ((5 : ℕ) • (f 1 - f 0))) = 0 := by
              calc
                (2 : ℕ) • ((3 : ℕ) • ((5 : ℕ) • (f 1 - f 0)))
                    = (4 : ℕ) • (f 1 + (2 : ℕ) • ((4 : ℕ) • f 1 - (3 : ℕ) • f 0)) -
                        (3 : ℕ) • ((2 : ℕ) • f 0 + f 1 + f 1) := by abel
                _ = 0 := sub_eq_zero.mpr hk1
            exact sub_eq_zero.mp (eq_zero_of_nsmul_invertible R 5
              (eq_zero_of_nsmul_invertible R 3 (eq_zero_of_nsmul_invertible R 2 h30)))
          | s0 + 2 =>
            have hk1 := hrec 1 (by omega)
            have hk2 := hrec 2 (by omega)
            change (4 : ℕ) • (f 1 + (2 : ℕ) • f 2) = (3 : ℕ) • ((2 : ℕ) • f 0 + f 1 + f 3) at hk1
            change (4 : ℕ) • (f 1 + (2 : ℕ) • f 3) = (3 : ℕ) • ((2 : ℕ) • f 0 + f 2 + f 4) at hk2
            have hstep122 := albert_degree_step_eq R x (s0 + 3) f hf_def ih'
              (d₀ := 0) (d₁ := 1) (d₂ := 1) (d₃ := s0 + 1) (by omega)
            have heq3 : 0 + (s0 + 1) + 1 = s0 + 5 - 3 := by omega
            have heq4 : s0 + 1 = s0 + 5 - 4 := by omega
            have hsym3 : f (s0 + 5 - 3) = f 3 := hf_symm 3 (by omega)
            have hsym4 : f (s0 + 5 - 4) = f 4 := hf_symm 4 (by omega)
            change (4 : ℕ) • (f 2 + f 2 + f (0 + (s0 + 1) + 1)) =
              (3 : ℕ) • (f 0 + f 1 + f 1 + f (s0 + 1)) at hstep122
            rw [heq3, hsym3] at hstep122
            conv_rhs at hstep122 => rw [heq4, hsym4]
            have h30 : (2 : ℕ) • ((3 : ℕ) • ((5 : ℕ) • (f 1 - f 0))) = 0 := by
              have he0 := sub_eq_zero.mpr hf2_eq
              have he1 := sub_eq_zero.mpr hk1
              have he2 := sub_eq_zero.mpr hk2
              have he3 := sub_eq_zero.mpr hstep122
              calc
                (2 : ℕ) • ((3 : ℕ) • ((5 : ℕ) • (f 1 - f 0)))
                    = (3 : ℕ) •
                        (((4 : ℕ) • (f 1 + (2 : ℕ) • f 3) - (3 : ℕ) • ((2 : ℕ) • f 0 + f 2 + f 4)) -
                         ((4 : ℕ) • (f 2 + f 2 + f 3) - (3 : ℕ) • (f 0 + f 1 + f 1 + f 4))) +
                      (4 : ℕ) •
                        ((4 : ℕ) • (f 1 + (2 : ℕ) • f 2) - (3 : ℕ) • ((2 : ℕ) • f 0 + f 1 + f 3)) +
                      (f 2 - ((4 : ℕ) • f 1 - (3 : ℕ) • f 0)) := by abel
                _ = 0 := by rw [he0, he1, he2, he3]; simp
            exact sub_eq_zero.mp (eq_zero_of_nsmul_invertible R 5
              (eq_zero_of_nsmul_invertible R 3 (eq_zero_of_nsmul_invertible R 2 h30)))
        have hfk : ∀ k ≤ s + 3, f k = f 0 := by
          intro k
          induction k using Nat.strongRecOn with
          | ind k ihk =>
            intro hk
            match k with
            | 0 => rfl
            | 1 => exact hf1
            | k0 + 2 =>
              have hstep := hrec k0 (by omega)
              rw [hf1, ihk k0 (by omega) (by omega), ihk (k0 + 1) (by omega) (by omega)] at hstep
              have h3 : (3 : ℕ) • (f (k0 + 2) - f 0) = 0 := by
                calc
                  (3 : ℕ) • (f (k0 + 2) - f 0)
                      = (3 : ℕ) • ((2 : ℕ) • f 0 + f 0 + f (k0 + 2)) -
                          (4 : ℕ) • (f 0 + (2 : ℕ) • f 0) := by abel
                  _ = 0 := sub_eq_zero.mpr hstep.symm
              exact sub_eq_zero.mp (eq_zero_of_nsmul_invertible R 3 h3)
        intro i j hij
        have hj : j = s + 3 - i := by omega
        rw [hj, ← hf0]
        exact hfk i (by omega)

/-- Over a commutative ring `R` in which `2`, `3`, and `5` are invertible, a commutative
nonassociative `R`-algebra `A` is power-associative if and only if
`(x * x) * (x * x) = x * (x * (x * x))` for all `x : A`. -/
theorem isPowerAssociative_iff_fourth_power (R : Type*) {A : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing A] [Module R A]
    [Invertible (2 : R)] [Invertible (3 : R)] [Invertible (5 : R)] :
    IsPowerAssociative A ↔ ∀ x : A, (x * x) * (x * x) = x * (x * (x * x)) := by
  refine ⟨fun h x ↦ (@IsPowerAssociative.toIsFourthPowerAssociative A _ h).sq_mul_sq x, fun h4 ↦ ?_⟩
  have : IsFourthPowerAssociative A := { sq_mul_sq := h4 }
  exact isPowerAssociative_of_isFourthPowerAssociative R

end AlbertFourthPower
