module

public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Regularized Bergman Bidifferentials and Root-of-Unity Projections

This module develops the pole-free algebraic theory of the regularized Bergman bidifferential
`f'(s₁) f'(s₂) / (f(s₁) - f(s₂))² - 1 / (s₁ - s₂)² ∈ R⟦s₁, s₂⟧` for a formal power series
`f : R⟦X⟧` over an arbitrary commutative ring `R` (with no characteristic-zero or field
assumption), together with the root-of-unity Bergman projection identity for `m`-th powers.

Working directly with formal divided differences on `MvPowerSeries (Fin 2) R`, we construct:
* Bivariate coordinate embeddings `PowerSeries.bivEmbed₀`, `PowerSeries.bivEmbed₁`, variable swap
  `PowerSeries.bivSwap`, diagonal substitution `PowerSeries.bivSubst`, and cancellation of
  `MvPowerSeries.X 0 - MvPowerSeries.X 1`.
* The divided difference `PowerSeries.diffQuot f`, its first divided derivative
  `PowerSeries.diffQuotDeriv f`, and its biderivative `PowerSeries.diffQuotBideriv f`, satisfying
  exact algebraic identities over any commutative ring `R`.
* The regularized Bergman numerator `PowerSeries.bergmanNum f` and regularized Bergman difference
  `PowerSeries.bergmanDiff f`, characterized uniquely when `IsUnit (coeff 1 f)` by the cleared
  identity `(bivEmbed₀ f - bivEmbed₁ f) ^ 2 * G = bivEmbed₀ (d⁄dX f) * bivEmbed₁ (d⁄dX f) -
  diffQuot f ^ 2`.
* Symmetry (`bivSwap (bergmanDiff f) = bergmanDiff f`), the constant-term Schwarzian formula,
  invariance under all fractional-linear (Möbius) transformations, and the cocycle / chain rule
  under formal substitution `f.subst g`.
* The cleared-denominator polynomial, field, and bivariate power-series root-of-unity Bergman
  projection identities relating `∑ k ∈ Finset.range m, ζ ^ k / (a - ζ ^ k * b) ^ 2` to
  `m ^ 2 * a ^ (m - 1) * b ^ (m - 1) / (a ^ m - b ^ m) ^ 2`.

## Main declarations

* `PowerSeries.bivEmbed₀`, `PowerSeries.bivEmbed₁`, `PowerSeries.bivSwap`, `PowerSeries.bivSubst`,
  `PowerSeries.mul_X_sub_X_eq_zero_iff`, `PowerSeries.cancel_X_sub_X`.
* `PowerSeries.diffQuot`, `PowerSeries.diffQuotDeriv`, `PowerSeries.diffQuotBideriv`,
  `PowerSeries.X_sub_X_mul_diffQuot`, `PowerSeries.isUnit_diffQuot_iff`,
  `PowerSeries.X_sub_X_mul_diffQuotDeriv`, `PowerSeries.X_sub_X_mul_diffQuotBideriv`.
* `PowerSeries.bergmanNum`, `PowerSeries.bergmanDiff`, `PowerSeries.X_sub_X_sq_mul_bergmanNum`,
  `PowerSeries.bivEmbed_sub_sq_mul_bergmanDiff`, `PowerSeries.eq_bergmanDiff_of_mul_sq_eq`,
  `PowerSeries.bivSwap_bergmanDiff`, `PowerSeries.constantCoeff_bergmanDiff_of_coeff_one_eq_one`.
* `PowerSeries.bergmanDiff_X`, `PowerSeries.bergmanDiff_add_C`, `PowerSeries.bergmanDiff_C_mul`,
  `PowerSeries.bergmanDiff_ringInverse`, `PowerSeries.bergmanDiff_mobius`,
  `PowerSeries.bergmanDiff_subst`.
* `PowerSeries.rootOfUnity_bergman_poly_identity`,
  `PowerSeries.rootOfUnity_bergman_poly_identity_of_isPrimitiveRoot`,
  `PowerSeries.rootOfUnity_bergman_field_identity`,
  `PowerSeries.rootOfUnity_bergman_biv_identity`.
-/

@[expose] public section

namespace PowerSeries

section BivariateSetup

variable {R : Type*} [CommRing R]

private noncomputable def idx2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma idx2_zero (a b : ℕ) : idx2 a b 0 = a := by simp [idx2]

private lemma idx2_one (a b : ℕ) : idx2 a b 1 = b := by simp [idx2]

private lemma eq_idx2 (n : Fin 2 →₀ ℕ) : n = idx2 (n 0) (n 1) := by
  ext i; fin_cases i <;> simp [idx2]

/-- Embed a univariate formal power series `f : R⟦X⟧` into `MvPowerSeries (Fin 2) R` in the first
variable `X 0`. -/
noncomputable def bivEmbed₀ : R⟦X⟧ →+* MvPowerSeries (Fin 2) R :=
  (MvPowerSeries.rename (R := R)
    (⟨fun _ : Unit ↦ (0 : Fin 2), fun _ _ _ ↦ rfl⟩ : Unit ↪ Fin 2)).toRingHom

/-- Embed a univariate formal power series `f : R⟦X⟧` into `MvPowerSeries (Fin 2) R` in the second
variable `X 1`. -/
noncomputable def bivEmbed₁ : R⟦X⟧ →+* MvPowerSeries (Fin 2) R :=
  (MvPowerSeries.rename (R := R)
    (⟨fun _ : Unit ↦ (1 : Fin 2), fun _ _ _ ↦ rfl⟩ : Unit ↪ Fin 2)).toRingHom

/-- Ring automorphism of `MvPowerSeries (Fin 2) R` exchanging the two indeterminates `X 0` and
`X 1`. -/
noncomputable def bivSwap : MvPowerSeries (Fin 2) R ≃+* MvPowerSeries (Fin 2) R :=
  (MvPowerSeries.renameEquiv R (Equiv.swap (0 : Fin 2) 1)).toRingEquiv

/-- Definitional expansion of `PowerSeries.bivEmbed₀`. -/
theorem bivEmbed₀_def (f : R⟦X⟧) :
    bivEmbed₀ f =
      MvPowerSeries.rename (R := R)
        (⟨fun _ : Unit ↦ (0 : Fin 2), fun _ _ _ ↦ rfl⟩ : Unit ↪ Fin 2) f := rfl

/-- Definitional expansion of `PowerSeries.bivEmbed₁`. -/
theorem bivEmbed₁_def (f : R⟦X⟧) :
    bivEmbed₁ f =
      MvPowerSeries.rename (R := R)
        (⟨fun _ : Unit ↦ (1 : Fin 2), fun _ _ _ ↦ rfl⟩ : Unit ↪ Fin 2) f := rfl

/-- Definitional expansion of `PowerSeries.bivSwap`. -/
theorem bivSwap_def (F : MvPowerSeries (Fin 2) R) :
    bivSwap F = MvPowerSeries.rename (R := R) (Equiv.swap (0 : Fin 2) 1) F := rfl

private lemma embDomain_swap_zero (n : Fin 2 →₀ ℕ) :
    Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding n 0 = n 1 := by
  have h : (0 : Fin 2) = Equiv.swap (0 : Fin 2) 1 1 := (Equiv.swap_apply_right 0 1).symm
  conv_lhs => rw [h]
  exact Finsupp.embDomain_apply_self _ _ _

private lemma embDomain_swap_one (n : Fin 2 →₀ ℕ) :
    Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding n 1 = n 0 := by
  have h : (1 : Fin 2) = Equiv.swap (0 : Fin 2) 1 0 := (Equiv.swap_apply_left 0 1).symm
  conv_lhs => rw [h]
  exact Finsupp.embDomain_apply_self _ _ _

private lemma embDomain_swap_invol (n : Fin 2 →₀ ℕ) :
    Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding
      (Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding n) = n := by
  ext i
  fin_cases i
  · exact (by rw [embDomain_swap_zero, embDomain_swap_one] :
      Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding
        (Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding n) 0 = n 0)
  · exact (by rw [embDomain_swap_one, embDomain_swap_zero] :
      Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding
        (Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding n) 1 = n 1)

private lemma coeff_rename_const_fin2 (k j : Fin 2) (hkj : k ≠ j) (f : R⟦X⟧) (n : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff n
        (MvPowerSeries.rename (R := R) (⟨fun _ : Unit ↦ k, fun _ _ _ ↦ rfl⟩ : Unit ↪ Fin 2) f) =
      if n j = 0 then coeff (n k) f else 0 := by
  set e : Unit ↪ Fin 2 := ⟨fun _ ↦ k, fun _ _ _ ↦ rfl⟩
  by_cases hj : n j = 0
  · rw [ite_eq_left hj]
    have hn : n = Finsupp.embDomain e (Finsupp.single () (n k)) := by
      ext i
      rw [Finsupp.embDomain_single]
      have he : e () = k := rfl
      rw [he]
      fin_cases k <;> fin_cases j <;> fin_cases i <;> simp_all
    conv_lhs => rw [hn]
    rw [MvPowerSeries.coeff_embDomain_rename]
    rfl
  · rw [ite_eq_right hj]
    refine MvPowerSeries.coeff_rename_eq_zero _ _ fun ⟨u, hu⟩ ↦ hj ?_
    rw [← hu]
    exact Finsupp.mapDomain_of_notMem_range u j fun ⟨_, h⟩ ↦ hkj h

/-- Coefficient formula for `PowerSeries.bivEmbed₀`: it retains `coeff (n 0) f` when `n 1 = 0` and
vanishes otherwise. -/
@[simp, grind =]
theorem coeff_bivEmbed₀ (f : R⟦X⟧) (n : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff n (bivEmbed₀ f) = if n 1 = 0 then coeff (n 0) f else 0 :=
  coeff_rename_const_fin2 0 1 zero_ne_one f n

/-- Coefficient formula for `PowerSeries.bivEmbed₁`: it retains `coeff (n 1) f` when `n 0 = 0` and
vanishes otherwise. -/
@[simp, grind =]
theorem coeff_bivEmbed₁ (f : R⟦X⟧) (n : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff n (bivEmbed₁ f) = if n 0 = 0 then coeff (n 1) f else 0 :=
  coeff_rename_const_fin2 1 0 one_ne_zero f n

/-- Coefficient formula for `PowerSeries.bivSwap`: the coefficient at `n` of `bivSwap F` is the
coefficient of `F` at the swapped multi-index. -/
@[simp, grind =]
theorem coeff_bivSwap (F : MvPowerSeries (Fin 2) R) (n : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff n (bivSwap F) =
      MvPowerSeries.coeff (Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding n) F := by
  rw [bivSwap_def]
  conv_lhs => rw [← embDomain_swap_invol n]
  exact MvPowerSeries.coeff_embDomain_rename (Equiv.swap (0 : Fin 2) 1).toEmbedding F _

@[simp, grind =]
theorem bivEmbed₀_C (r : R) : bivEmbed₀ (C r) = MvPowerSeries.C r := MvPowerSeries.rename_C _ r

@[simp, grind =]
theorem bivEmbed₁_C (r : R) : bivEmbed₁ (C r) = MvPowerSeries.C r := MvPowerSeries.rename_C _ r

@[simp, grind =]
theorem bivEmbed₀_X : bivEmbed₀ (X : R⟦X⟧) = MvPowerSeries.X 0 := by
  rw [bivEmbed₀_def]; exact MvPowerSeries.rename_X _ ()

@[simp, grind =]
theorem bivEmbed₁_X : bivEmbed₁ (X : R⟦X⟧) = MvPowerSeries.X 1 := by
  rw [bivEmbed₁_def]; exact MvPowerSeries.rename_X _ ()

@[simp, grind =]
theorem constantCoeff_bivEmbed₀ (f : R⟦X⟧) :
    MvPowerSeries.constantCoeff (bivEmbed₀ f) = constantCoeff f :=
  MvPowerSeries.constantCoeff_rename _ f

@[simp, grind =]
theorem constantCoeff_bivEmbed₁ (f : R⟦X⟧) :
    MvPowerSeries.constantCoeff (bivEmbed₁ f) = constantCoeff f :=
  MvPowerSeries.constantCoeff_rename _ f

@[simp, grind =]
theorem constantCoeff_bivSwap (F : MvPowerSeries (Fin 2) R) :
    MvPowerSeries.constantCoeff (bivSwap F) = MvPowerSeries.constantCoeff F :=
  MvPowerSeries.constantCoeff_rename _ F

@[simp, grind =]
theorem bivSwap_C (r : R) : bivSwap (MvPowerSeries.C r) = MvPowerSeries.C r :=
  MvPowerSeries.rename_C _ r

@[simp, grind =]
theorem bivSwap_X_zero :
    bivSwap (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) = MvPowerSeries.X 1 := by
  simp [bivSwap_def]

@[simp, grind =]
theorem bivSwap_X_one :
    bivSwap (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = MvPowerSeries.X 0 := by
  simp [bivSwap_def]

@[simp, grind =]
theorem bivSwap_bivEmbed₀ (f : R⟦X⟧) : bivSwap (bivEmbed₀ f) = bivEmbed₁ f := by
  ext n; simp [embDomain_swap_zero, embDomain_swap_one]

@[simp, grind =]
theorem bivSwap_bivEmbed₁ (f : R⟦X⟧) : bivSwap (bivEmbed₁ f) = bivEmbed₀ f := by
  ext n; simp [embDomain_swap_zero, embDomain_swap_one]

@[simp, grind =]
theorem bivSwap_bivSwap (F : MvPowerSeries (Fin 2) R) : bivSwap (bivSwap F) = F := by
  ext n; simp [embDomain_swap_invol]

@[simp, grind =]
theorem bivSwap_symm : (bivSwap (R := R)).symm = bivSwap := by
  apply RingEquiv.ext; intro F; apply bivSwap.injective; simp

private lemma coeff_X_zero_mul (F : MvPowerSeries (Fin 2) R) (a b : ℕ) :
    MvPowerSeries.coeff (idx2 a b) (MvPowerSeries.X 0 * F) =
      if a = 0 then 0 else MvPowerSeries.coeff (idx2 (a - 1) b) F := by
  have hX : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) =
      MvPowerSeries.monomial (Finsupp.single 0 1) 1 := rfl
  rw [hX, MvPowerSeries.coeff_monomial_mul]
  by_cases ha : a = 0
  · rw [ite_eq_left ha, ite_eq_right]
    intro hle; have h0 := hle 0; simp [idx2, ha] at h0
  · rw [ite_eq_right ha, ite_eq_left]
    · simp only [one_mul]
      refine congrArg (fun m ↦ MvPowerSeries.coeff m F) ?_
      ext i; fin_cases i <;> simp [idx2]
    · intro i; fin_cases i
      · change (Finsupp.single (0 : Fin 2) 1) 0 ≤ idx2 a b 0
        rw [Finsupp.single_eq_same, idx2_zero]; omega
      · simp [idx2]

private lemma coeff_X_one_mul (F : MvPowerSeries (Fin 2) R) (a b : ℕ) :
    MvPowerSeries.coeff (idx2 a b) (MvPowerSeries.X 1 * F) =
      if b = 0 then 0 else MvPowerSeries.coeff (idx2 a (b - 1)) F := by
  have hswap := coeff_X_zero_mul (bivSwap F) b a
  have hsw : bivSwap (MvPowerSeries.X 0 * bivSwap F) = MvPowerSeries.X 1 * F := by simp
  have hidx : ∀ u v : ℕ,
      Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding (idx2 u v) = idx2 v u := by
    intro u v; ext i; fin_cases i
    · change Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding (idx2 u v) 0 = idx2 v u 0
      rw [embDomain_swap_zero, idx2_one, idx2_zero]
    · change Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding (idx2 u v) 1 = idx2 v u 1
      rw [embDomain_swap_one, idx2_zero, idx2_one]
  rw [← hsw, coeff_bivSwap, hidx, hswap]
  split_ifs <;> simp [hidx]

/-- Multiplication by `X 0 - X 1` has trivial kernel in `MvPowerSeries (Fin 2) R` over any
commutative ring `R`. -/
theorem mul_X_sub_X_eq_zero_iff (F : MvPowerSeries (Fin 2) R) :
    (MvPowerSeries.X 0 - MvPowerSeries.X 1) * F = 0 ↔ F = 0 := by
  constructor
  · intro h
    have hcoeff : ∀ a b : ℕ, MvPowerSeries.coeff (idx2 a b) F = 0 := by
      intro a
      induction a with
      | zero =>
        intro b
        have h0 := congrArg (MvPowerSeries.coeff (idx2 0 (b + 1))) h
        rw [sub_mul, map_sub, coeff_X_zero_mul, coeff_X_one_mul] at h0
        simpa using h0
      | succ a ih =>
        intro b
        have h1 := congrArg (MvPowerSeries.coeff (idx2 (a + 1) (b + 1))) h
        rw [sub_mul, map_sub, coeff_X_zero_mul, coeff_X_one_mul] at h1
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, map_zero, ih (b + 1), zero_sub, neg_eq_zero] at h1
        exact h1
    ext n; rw [eq_idx2 n, hcoeff (n 0) (n 1), map_zero]
  · rintro rfl; simp

/-- Cancellation of the non-zero-divisor `X 0 - X 1` in `MvPowerSeries (Fin 2) R`. -/
theorem cancel_X_sub_X {F G : MvPowerSeries (Fin 2) R}
    (h : (MvPowerSeries.X 0 - MvPowerSeries.X 1) * F =
      (MvPowerSeries.X 0 - MvPowerSeries.X 1) * G) : F = G := by
  apply sub_eq_zero.mp; rw [← mul_X_sub_X_eq_zero_iff, mul_sub, h, sub_self]

/-- Cancellation of `(X 0 - X 1) ^ 2` in `MvPowerSeries (Fin 2) R`. -/
theorem cancel_X_sub_X_sq {F G : MvPowerSeries (Fin 2) R}
    (h : (MvPowerSeries.X 0 - MvPowerSeries.X 1) ^ 2 * F =
      (MvPowerSeries.X 0 - MvPowerSeries.X 1) ^ 2 * G) : F = G :=
  cancel_X_sub_X (cancel_X_sub_X (by simpa only [sq, mul_assoc] using h))

/-- Diagonal bivariate substitution: substitute `g(X 0)` for `X 0` and `g(X 1)` for `X 1` in
`F : MvPowerSeries (Fin 2) R`. -/
noncomputable def bivSubst (g : R⟦X⟧) (F : MvPowerSeries (Fin 2) R) : MvPowerSeries (Fin 2) R :=
  MvPowerSeries.subst ![bivEmbed₀ g, bivEmbed₁ g] F

/-- Definitional expansion of `PowerSeries.bivSubst`. -/
theorem bivSubst_def (g : R⟦X⟧) (F : MvPowerSeries (Fin 2) R) :
    bivSubst g F = MvPowerSeries.subst ![bivEmbed₀ g, bivEmbed₁ g] F := rfl

/-- If `constantCoeff g = 0`, the diagonal pair `![bivEmbed₀ g, bivEmbed₁ g]` satisfies
`MvPowerSeries.HasSubst`. -/
theorem hasSubst_bivPair {g : R⟦X⟧} (hg : constantCoeff g = 0) :
    MvPowerSeries.HasSubst ![bivEmbed₀ g, bivEmbed₁ g] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [hg]

@[simp, grind =]
theorem bivSubst_C (g : R⟦X⟧) (r : R) :
    bivSubst g (MvPowerSeries.C r) = MvPowerSeries.C r := MvPowerSeries.subst_C r

theorem bivSubst_add {g : R⟦X⟧} (hg : constantCoeff g = 0) (F G : MvPowerSeries (Fin 2) R) :
    bivSubst g (F + G) = bivSubst g F + bivSubst g G :=
  MvPowerSeries.subst_add (hasSubst_bivPair hg) F G

theorem bivSubst_sub {g : R⟦X⟧} (hg : constantCoeff g = 0) (F G : MvPowerSeries (Fin 2) R) :
    bivSubst g (F - G) = bivSubst g F - bivSubst g G :=
  MvPowerSeries.subst_sub (hasSubst_bivPair hg) F G

theorem bivSubst_mul {g : R⟦X⟧} (hg : constantCoeff g = 0) (F G : MvPowerSeries (Fin 2) R) :
    bivSubst g (F * G) = bivSubst g F * bivSubst g G :=
  MvPowerSeries.subst_mul (hasSubst_bivPair hg) F G

theorem bivSubst_pow {g : R⟦X⟧} (hg : constantCoeff g = 0) (F : MvPowerSeries (Fin 2) R) (k : ℕ) :
    bivSubst g (F ^ k) = (bivSubst g F) ^ k :=
  MvPowerSeries.subst_pow (hasSubst_bivPair hg) F k

theorem bivSubst_X_zero {g : R⟦X⟧} (hg : constantCoeff g = 0) :
    bivSubst g (MvPowerSeries.X 0) = bivEmbed₀ g :=
  MvPowerSeries.subst_X (hasSubst_bivPair hg) 0

theorem bivSubst_X_one {g : R⟦X⟧} (hg : constantCoeff g = 0) :
    bivSubst g (MvPowerSeries.X 1) = bivEmbed₁ g :=
  MvPowerSeries.subst_X (hasSubst_bivPair hg) 1

private lemma bivSubst_rename_const {g : R⟦X⟧} (hg : constantCoeff g = 0) (k : Fin 2)
    (f : R⟦X⟧) :
    bivSubst g (MvPowerSeries.rename (R := R) (⟨fun _ : Unit ↦ k, fun _ _ _ ↦ rfl⟩ : Unit ↪ Fin 2)
        f) =
      MvPowerSeries.rename (R := R) (⟨fun _ : Unit ↦ k, fun _ _ _ ↦ rfl⟩ : Unit ↪ Fin 2)
        (f.subst g) := by
  let e : Unit ↪ Fin 2 := ⟨fun _ ↦ k, fun _ _ _ ↦ rfl⟩
  have hXg : MvPowerSeries.HasSubst (fun (_ : Unit) ↦ g) :=
    (PowerSeries.HasSubst.of_constantCoeff_zero' hg).const
  have hXk : MvPowerSeries.HasSubst (MvPowerSeries.X ∘ e : Unit → MvPowerSeries (Fin 2) R) :=
    MvPowerSeries.HasSubst.X_comp e
  rw [bivSubst_def, MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst,
    PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hXk (hasSubst_bivPair hg),
    MvPowerSeries.subst_comp_subst_apply hXg hXk]
  congr 1; funext u
  change MvPowerSeries.subst ![bivEmbed₀ g, bivEmbed₁ g] (MvPowerSeries.X k) =
    MvPowerSeries.subst (MvPowerSeries.X ∘ e) g
  rw [MvPowerSeries.subst_X (hasSubst_bivPair hg) k]
  fin_cases k
  · simp only [bivEmbed₀_def, MvPowerSeries.rename_eq_subst]; rfl
  · simp only [bivEmbed₁_def, MvPowerSeries.rename_eq_subst]; rfl

/-- Substituting `g` diagonally into `bivEmbed₀ f` yields `bivEmbed₀ (f.subst g)`. -/
theorem bivSubst_bivEmbed₀ {g : R⟦X⟧} (hg : constantCoeff g = 0) (f : R⟦X⟧) :
    bivSubst g (bivEmbed₀ f) = bivEmbed₀ (f.subst g) := bivSubst_rename_const hg 0 f

/-- Substituting `g` diagonally into `bivEmbed₁ f` yields `bivEmbed₁ (f.subst g)`. -/
theorem bivSubst_bivEmbed₁ {g : R⟦X⟧} (hg : constantCoeff g = 0) (f : R⟦X⟧) :
    bivSubst g (bivEmbed₁ f) = bivEmbed₁ (f.subst g) := bivSubst_rename_const hg 1 f

end BivariateSetup

section DividedDifferences

variable {R : Type*} [CommRing R]

/-- The formal divided difference `(f(s₁) - f(s₂)) / (s₁ - s₂) ∈ R⟦s₁, s₂⟧`, defined directly on
coefficients by `n ↦ coeff (n 0 + n 1 + 1) f`. -/
noncomputable def diffQuot (f : R⟦X⟧) : MvPowerSeries (Fin 2) R :=
  fun n ↦ coeff (n 0 + n 1 + 1) f

/-- Definitional expansion of `PowerSeries.diffQuot`. -/
theorem diffQuot_def (f : R⟦X⟧) :
    diffQuot f = fun n ↦ coeff (n 0 + n 1 + 1) f := rfl

/-- The first divided derivative `(f'(s₁) - diffQuot f(s₁, s₂)) / (s₁ - s₂) ∈ R⟦s₁, s₂⟧`, with
coefficient `(n 0 + 1) * coeff (n 0 + n 1 + 2) f` at `n`. -/
noncomputable def diffQuotDeriv (f : R⟦X⟧) : MvPowerSeries (Fin 2) R :=
  fun n ↦ ((n 0 + 1 : ℕ) : R) * coeff (n 0 + n 1 + 2) f

/-- Definitional expansion of `PowerSeries.diffQuotDeriv`. -/
theorem diffQuotDeriv_def (f : R⟦X⟧) :
    diffQuotDeriv f = fun n ↦ ((n 0 + 1 : ℕ) : R) * coeff (n 0 + n 1 + 2) f := rfl

/-- The symmetric divided biderivative `(diffQuotDeriv f(s₁, s₂) - diffQuotDeriv f(s₂, s₁)) /
(s₁ - s₂) ∈ R⟦s₁, s₂⟧`, with coefficient `(n 0 + 1) * (n 1 + 1) * coeff (n 0 + n 1 + 3) f`. -/
noncomputable def diffQuotBideriv (f : R⟦X⟧) : MvPowerSeries (Fin 2) R :=
  fun n ↦ ((n 0 + 1 : ℕ) : R) * ((n 1 + 1 : ℕ) : R) * coeff (n 0 + n 1 + 3) f

/-- Definitional expansion of `PowerSeries.diffQuotBideriv`. -/
theorem diffQuotBideriv_def (f : R⟦X⟧) :
    diffQuotBideriv f =
      fun n ↦ ((n 0 + 1 : ℕ) : R) * ((n 1 + 1 : ℕ) : R) * coeff (n 0 + n 1 + 3) f := rfl

@[simp, grind =]
theorem coeff_diffQuot (f : R⟦X⟧) (n : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff n (diffQuot f) = coeff (n 0 + n 1 + 1) f := rfl

@[simp, grind =]
theorem coeff_diffQuotDeriv (f : R⟦X⟧) (n : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff n (diffQuotDeriv f) =
      ((n 0 + 1 : ℕ) : R) * coeff (n 0 + n 1 + 2) f := rfl

@[simp, grind =]
theorem coeff_diffQuotBideriv (f : R⟦X⟧) (n : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff n (diffQuotBideriv f) =
      ((n 0 + 1 : ℕ) : R) * ((n 1 + 1 : ℕ) : R) * coeff (n 0 + n 1 + 3) f := rfl

@[simp, grind =]
theorem constantCoeff_diffQuot (f : R⟦X⟧) :
    MvPowerSeries.constantCoeff (diffQuot f) = coeff 1 f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_diffQuot]
  simp

@[simp, grind =]
theorem constantCoeff_diffQuotDeriv (f : R⟦X⟧) :
    MvPowerSeries.constantCoeff (diffQuotDeriv f) = coeff 2 f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_diffQuotDeriv]
  simp

@[simp, grind =]
theorem constantCoeff_diffQuotBideriv (f : R⟦X⟧) :
    MvPowerSeries.constantCoeff (diffQuotBideriv f) = coeff 3 f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_diffQuotBideriv]
  simp

/-- `diffQuot f` is a unit in `MvPowerSeries (Fin 2) R` if and only if `coeff 1 f` is a unit
in `R`. -/
@[simp, grind =]
theorem isUnit_diffQuot_iff (f : R⟦X⟧) :
    IsUnit (diffQuot f) ↔ IsUnit (coeff 1 f) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_diffQuot]

/-- Symmetry of the formal divided difference under swapping the two variables. -/
@[simp, grind =]
theorem bivSwap_diffQuot (f : R⟦X⟧) : bivSwap (diffQuot f) = diffQuot f := by
  ext n
  simp [embDomain_swap_zero, embDomain_swap_one, add_comm]

/-- Symmetry of the divided biderivative under swapping the two variables. -/
@[simp, grind =]
theorem bivSwap_diffQuotBideriv (f : R⟦X⟧) :
    bivSwap (diffQuotBideriv f) = diffQuotBideriv f := by
  ext n
  simp only [coeff_bivSwap, coeff_diffQuotBideriv, embDomain_swap_zero, embDomain_swap_one]
  rw [add_comm (n 1) (n 0), mul_comm (((n 1 + 1 : ℕ) : R))]

/-- Exact divided-difference identity `(X 0 - X 1) * diffQuot f = bivEmbed₀ f - bivEmbed₁ f`. -/
theorem X_sub_X_mul_diffQuot (f : R⟦X⟧) :
    (MvPowerSeries.X 0 - MvPowerSeries.X 1) * diffQuot f = bivEmbed₀ f - bivEmbed₁ f := by
  ext n
  rw [eq_idx2 n, sub_mul, map_sub, coeff_X_zero_mul, coeff_X_one_mul, map_sub,
    coeff_bivEmbed₀, coeff_bivEmbed₁]
  simp only [idx2_zero, idx2_one, coeff_diffQuot]
  rcases eq_or_ne (n 0) 0 with h0 | h0 <;> rcases eq_or_ne (n 1) 0 with h1 | h1
  · simp [h0, h1]
  · simp only [h0, h1, ↓reduceIte, zero_sub, zero_add]
    have hsub : n 1 - 1 + 1 = n 1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero h1)
    rw [hsub]
  · simp only [h0, h1, ↓reduceIte, sub_zero, add_zero]
    have hsub : n 0 - 1 + 1 = n 0 := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
    rw [hsub]
  · simp only [h0, h1, ↓reduceIte, sub_self]
    have hsub : n 0 - 1 + n 1 + 1 = n 0 + (n 1 - 1) + 1 := by omega
    rw [hsub, sub_self]

/-- Exact first divided-derivative identity
`(X 0 - X 1) * diffQuotDeriv f = bivEmbed₀ (d⁄dX f) - diffQuot f`. -/
theorem X_sub_X_mul_diffQuotDeriv (f : R⟦X⟧) :
    (MvPowerSeries.X 0 - MvPowerSeries.X 1) * diffQuotDeriv f =
      bivEmbed₀ (d⁄dX f) - diffQuot f := by
  ext n
  rw [eq_idx2 n, sub_mul, map_sub, coeff_X_zero_mul, coeff_X_one_mul, map_sub,
    coeff_bivEmbed₀, coeff_diffQuot]
  simp only [idx2_zero, idx2_one, coeff_diffQuotDeriv, coeff_derivative]
  rcases eq_or_ne (n 0) 0 with h0 | h0 <;> rcases eq_or_ne (n 1) 0 with h1 | h1
  · simp [h0, h1]
  · simp only [h0, h1, ↓reduceIte, zero_sub, zero_add]
    have hsub : n 1 - 1 + 2 = n 1 + 1 := by omega
    rw [hsub]
    ring
  · simp only [h0, h1, ↓reduceIte, sub_zero, add_zero]
    have hsub1 : n 0 - 1 + 1 = n 0 := by omega
    have hsub2 : n 0 - 1 + 2 = n 0 + 1 := by omega
    rw [hsub1, hsub2]
    ring
  · simp only [h0, h1, ↓reduceIte, zero_sub]
    have hsub1 : n 0 - 1 + 1 = n 0 := by omega
    have hsub2 : n 0 - 1 + n 1 + 2 = n 0 + n 1 + 1 := by omega
    have hsub3 : n 0 + (n 1 - 1) + 2 = n 0 + n 1 + 1 := by omega
    rw [hsub1, hsub2, hsub3]
    push_cast
    ring

/-- Swapped form of `X_sub_X_mul_diffQuotDeriv`:
`(X 0 - X 1) * bivSwap (diffQuotDeriv f) = diffQuot f - bivEmbed₁ (d⁄dX f)`. -/
theorem X_sub_X_mul_bivSwap_diffQuotDeriv (f : R⟦X⟧) :
    (MvPowerSeries.X 0 - MvPowerSeries.X 1) * bivSwap (diffQuotDeriv f) =
      diffQuot f - bivEmbed₁ (d⁄dX f) := by
  have h := congrArg bivSwap (X_sub_X_mul_diffQuotDeriv f)
  simp only [map_mul, map_sub, bivSwap_X_zero, bivSwap_X_one, bivSwap_bivEmbed₀,
    bivSwap_diffQuot] at h
  have hneg : (MvPowerSeries.X 0 - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
      -(MvPowerSeries.X 1 - MvPowerSeries.X 0) := by ring
  rw [hneg, neg_mul, h]
  ring

/-- Exact biderivative identity
`(X 0 - X 1) * diffQuotBideriv f = diffQuotDeriv f - bivSwap (diffQuotDeriv f)`. -/
theorem X_sub_X_mul_diffQuotBideriv (f : R⟦X⟧) :
    (MvPowerSeries.X 0 - MvPowerSeries.X 1) * diffQuotBideriv f =
      diffQuotDeriv f - bivSwap (diffQuotDeriv f) := by
  ext n
  rw [eq_idx2 n, sub_mul, map_sub, coeff_X_zero_mul, coeff_X_one_mul, map_sub,
    coeff_bivSwap, coeff_diffQuotDeriv, coeff_diffQuotDeriv]
  simp only [embDomain_swap_zero, embDomain_swap_one, idx2_zero, idx2_one, coeff_diffQuotBideriv]
  rcases eq_or_ne (n 0) 0 with h0 | h0 <;> rcases eq_or_ne (n 1) 0 with h1 | h1
  · simp [h0, h1]
  · simp only [h0, h1, ↓reduceIte, zero_sub, zero_add]
    have hsub1 : n 1 - 1 + 1 = n 1 := by omega
    have hsub2 : n 1 - 1 + 3 = n 1 + 2 := by omega
    rw [hsub1, hsub2]
    push_cast
    ring
  · simp only [h0, h1, ↓reduceIte, sub_zero, add_zero, zero_add]
    have hsub1 : n 0 - 1 + 1 = n 0 := by omega
    have hsub2 : n 0 - 1 + 3 = n 0 + 2 := by omega
    rw [hsub1, hsub2]
    push_cast
    ring
  · simp only [h0, h1, ↓reduceIte]
    have hsub1 : n 0 - 1 + 1 = n 0 := by omega
    have hsub2 : n 1 - 1 + 1 = n 1 := by omega
    have hsub3 : n 0 - 1 + n 1 + 3 = n 0 + n 1 + 2 := by omega
    have hsub4 : n 0 + (n 1 - 1) + 3 = n 0 + n 1 + 2 := by omega
    have hcomm : n 1 + n 0 + 2 = n 0 + n 1 + 2 := by omega
    rw [hsub1, hsub2, hsub3, hsub4, hcomm]
    push_cast
    ring

@[simp, grind =]
theorem diffQuot_X : diffQuot (X : R⟦X⟧) = 1 := by
  ext n
  rw [coeff_diffQuot, coeff_X, MvPowerSeries.coeff_one]
  by_cases hn : n = 0
  · simp [hn]
  · rw [ite_eq_right hn]
    have hpos : n 0 + n 1 + 1 ≠ 1 := by
      intro heq
      apply hn
      ext i
      fin_cases i
      · change n 0 = 0; omega
      · change n 1 = 0; omega
    rw [ite_eq_right hpos]

@[simp, grind =]
theorem diffQuotDeriv_X : diffQuotDeriv (X : R⟦X⟧) = 0 := by
  ext n
  rw [coeff_diffQuotDeriv, coeff_X, ite_eq_right (by omega), mul_zero, map_zero]

@[simp, grind =]
theorem diffQuotBideriv_X : diffQuotBideriv (X : R⟦X⟧) = 0 := by
  ext n
  rw [coeff_diffQuotBideriv, coeff_X, ite_eq_right (by omega), mul_zero, map_zero]

@[simp, grind =]
theorem diffQuot_add_C (f : R⟦X⟧) (c : R) : diffQuot (f + C c) = diffQuot f := by
  ext n
  simp

@[simp, grind =]
theorem diffQuotDeriv_add_C (f : R⟦X⟧) (c : R) : diffQuotDeriv (f + C c) = diffQuotDeriv f := by
  ext n
  simp

@[simp, grind =]
theorem diffQuotBideriv_add_C (f : R⟦X⟧) (c : R) :
    diffQuotBideriv (f + C c) = diffQuotBideriv f := by
  ext n
  simp

@[simp, grind =]
theorem diffQuot_C_mul (a : R) (f : R⟦X⟧) :
    diffQuot (C a * f) = MvPowerSeries.C a * diffQuot f := by
  ext n
  simp

@[simp, grind =]
theorem diffQuotDeriv_C_mul (a : R) (f : R⟦X⟧) :
    diffQuotDeriv (C a * f) = MvPowerSeries.C a * diffQuotDeriv f := by
  ext n
  simp only [coeff_diffQuotDeriv, coeff_C_mul, MvPowerSeries.coeff_C_mul]
  ring

@[simp, grind =]
theorem diffQuotBideriv_C_mul (a : R) (f : R⟦X⟧) :
    diffQuotBideriv (C a * f) = MvPowerSeries.C a * diffQuotBideriv f := by
  ext n
  simp only [coeff_diffQuotBideriv, coeff_C_mul, MvPowerSeries.coeff_C_mul]
  ring

end DividedDifferences

section BergmanKernel

variable {R : Type*} [CommRing R]

/-- The regularized Bergman numerator
`diffQuot f * diffQuotBideriv f - diffQuotDeriv f * bivSwap (diffQuotDeriv f)`. -/
noncomputable def bergmanNum (f : R⟦X⟧) : MvPowerSeries (Fin 2) R :=
  diffQuot f * diffQuotBideriv f - diffQuotDeriv f * bivSwap (diffQuotDeriv f)

/-- Definitional expansion of `PowerSeries.bergmanNum`. -/
theorem bergmanNum_def (f : R⟦X⟧) :
    bergmanNum f = diffQuot f * diffQuotBideriv f - diffQuotDeriv f * bivSwap (diffQuotDeriv f) :=
  rfl

/-- The regularized Bergman bidifferential difference
`f'(s₁) f'(s₂) / (f(s₁) - f(s₂))² - 1 / (s₁ - s₂)² ∈ R⟦s₁, s₂⟧`, defined algebraically as
`bergmanNum f * Ring.inverse (diffQuot f ^ 2)` (totalized to `0` when `coeff 1 f` is not a unit). -/
noncomputable def bergmanDiff (f : R⟦X⟧) : MvPowerSeries (Fin 2) R :=
  bergmanNum f * Ring.inverse (diffQuot f ^ 2)

/-- Definitional expansion of `PowerSeries.bergmanDiff`. -/
theorem bergmanDiff_def (f : R⟦X⟧) :
    bergmanDiff f = bergmanNum f * Ring.inverse (diffQuot f ^ 2) := rfl

/-- Fundamental cleared identity for `PowerSeries.bergmanNum`:
`(X 0 - X 1) ^ 2 * bergmanNum f = bivEmbed₀ (d⁄dX f) * bivEmbed₁ (d⁄dX f) - diffQuot f ^ 2`. -/
theorem X_sub_X_sq_mul_bergmanNum (f : R⟦X⟧) :
    (MvPowerSeries.X 0 - MvPowerSeries.X 1) ^ 2 * bergmanNum f =
      bivEmbed₀ (d⁄dX f) * bivEmbed₁ (d⁄dX f) - diffQuot f ^ 2 := by
  set D : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0 - MvPowerSeries.X 1
  set Q := diffQuot f
  set L := diffQuotDeriv f
  set L' := bivSwap (diffQuotDeriv f)
  set K := diffQuotBideriv f
  have hL : D * L = bivEmbed₀ (d⁄dX f) - Q := X_sub_X_mul_diffQuotDeriv f
  have hL' : D * L' = Q - bivEmbed₁ (d⁄dX f) := X_sub_X_mul_bivSwap_diffQuotDeriv f
  have hK : D * K = L - L' := X_sub_X_mul_diffQuotBideriv f
  calc
    D ^ 2 * (Q * K - L * L')
      = D * Q * (D * K) - (D * L) * (D * L') := by ring
    _ = D * Q * (L - L') - (bivEmbed₀ (d⁄dX f) - Q) * (Q - bivEmbed₁ (d⁄dX f)) := by
          rw [hK, hL, hL']
    _ = Q * (D * L) - Q * (D * L') -
          (bivEmbed₀ (d⁄dX f) - Q) * (Q - bivEmbed₁ (d⁄dX f)) := by ring
    _ = Q * (bivEmbed₀ (d⁄dX f) - Q) - Q * (Q - bivEmbed₁ (d⁄dX f)) -
          (bivEmbed₀ (d⁄dX f) - Q) * (Q - bivEmbed₁ (d⁄dX f)) := by rw [hL, hL']
    _ = bivEmbed₀ (d⁄dX f) * bivEmbed₁ (d⁄dX f) - Q ^ 2 := by ring

/-- When `IsUnit (coeff 1 f)`, `diffQuot f ^ 2 * bergmanDiff f = bergmanNum f`. -/
theorem diffQuot_sq_mul_bergmanDiff {f : R⟦X⟧} (hf : IsUnit (coeff 1 f)) :
    diffQuot f ^ 2 * bergmanDiff f = bergmanNum f := by
  have hu : IsUnit (diffQuot f ^ 2) := ((isUnit_diffQuot_iff f).mpr hf).pow 2
  rw [bergmanDiff_def, mul_comm (bergmanNum f), ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]

/-- Characteristic defining equation of `PowerSeries.bergmanDiff` in factored denominator form. -/
theorem X_sub_X_sq_mul_diffQuot_sq_mul_bergmanDiff {f : R⟦X⟧} (hf : IsUnit (coeff 1 f)) :
    (MvPowerSeries.X 0 - MvPowerSeries.X 1) ^ 2 * diffQuot f ^ 2 * bergmanDiff f =
      bivEmbed₀ (d⁄dX f) * bivEmbed₁ (d⁄dX f) - diffQuot f ^ 2 := by
  rw [mul_assoc, diffQuot_sq_mul_bergmanDiff hf, X_sub_X_sq_mul_bergmanNum]

/-- Characteristic defining equation of `PowerSeries.bergmanDiff`:
`(bivEmbed₀ f - bivEmbed₁ f) ^ 2 * bergmanDiff f =
  bivEmbed₀ (d⁄dX f) * bivEmbed₁ (d⁄dX f) - diffQuot f ^ 2`. -/
theorem bivEmbed_sub_sq_mul_bergmanDiff {f : R⟦X⟧} (hf : IsUnit (coeff 1 f)) :
    (bivEmbed₀ f - bivEmbed₁ f) ^ 2 * bergmanDiff f =
      bivEmbed₀ (d⁄dX f) * bivEmbed₁ (d⁄dX f) - diffQuot f ^ 2 := by
  rw [← X_sub_X_mul_diffQuot f, mul_pow, X_sub_X_sq_mul_diffQuot_sq_mul_bergmanDiff hf]

/-- Uniqueness characterization of `PowerSeries.bergmanDiff`: when `IsUnit (coeff 1 f)`, any
bivariate series `G` satisfying the cleared Bergman equation equals `bergmanDiff f`. -/
theorem eq_bergmanDiff_of_mul_sq_eq {f : R⟦X⟧} (hf : IsUnit (coeff 1 f))
    {G : MvPowerSeries (Fin 2) R}
    (hG : (bivEmbed₀ f - bivEmbed₁ f) ^ 2 * G =
      bivEmbed₀ (d⁄dX f) * bivEmbed₁ (d⁄dX f) - diffQuot f ^ 2) :
    G = bergmanDiff f := by
  have hEq : (MvPowerSeries.X 0 - MvPowerSeries.X 1) ^ 2 * (diffQuot f ^ 2 * G) =
      (MvPowerSeries.X 0 - MvPowerSeries.X 1) ^ 2 * (diffQuot f ^ 2 * bergmanDiff f) := by
    rw [← mul_assoc, ← mul_pow, X_sub_X_mul_diffQuot f, hG,
      ← mul_assoc, ← mul_pow, X_sub_X_mul_diffQuot f, bivEmbed_sub_sq_mul_bergmanDiff hf]
  have hQ : diffQuot f ^ 2 * G = diffQuot f ^ 2 * bergmanDiff f := cancel_X_sub_X_sq hEq
  have hu : IsUnit (diffQuot f ^ 2) := ((isUnit_diffQuot_iff f).mpr hf).pow 2
  exact hu.mul_left_cancel hQ

/-- Symmetry of `PowerSeries.bergmanNum` under swapping the two variables. -/
@[simp, grind =]
theorem bivSwap_bergmanNum (f : R⟦X⟧) : bivSwap (bergmanNum f) = bergmanNum f := by
  simp only [bergmanNum_def, map_sub, map_mul, bivSwap_diffQuot, bivSwap_diffQuotBideriv,
    bivSwap_bivSwap]
  ring

/-- Symmetry of `PowerSeries.bergmanDiff` under swapping the two variables. -/
@[simp, grind =]
theorem bivSwap_bergmanDiff (f : R⟦X⟧) : bivSwap (bergmanDiff f) = bergmanDiff f := by
  rw [bergmanDiff_def, map_mul, bivSwap_bergmanNum]
  congr 1
  have hpow : bivSwap (diffQuot f ^ 2) = diffQuot f ^ 2 := by
    rw [map_pow, bivSwap_diffQuot]
  by_cases hu : IsUnit (diffQuot f ^ 2)
  · have hinv : bivSwap (diffQuot f ^ 2) * bivSwap (Ring.inverse (diffQuot f ^ 2)) = 1 := by
      rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
    rw [hpow] at hinv
    exact hu.mul_left_cancel (hinv.trans (Ring.mul_inverse_cancel _ hu).symm)
  · rw [Ring.inverse_non_unit _ hu, map_zero]

/-- Constant coefficient of `PowerSeries.bergmanNum f`, equal to
`coeff 1 f * coeff 3 f - coeff 2 f ^ 2` (up to scaling, the Schwarzian derivative at `0`). -/
@[simp, grind =]
theorem constantCoeff_bergmanNum (f : R⟦X⟧) :
    MvPowerSeries.constantCoeff (bergmanNum f) = coeff 1 f * coeff 3 f - coeff 2 f ^ 2 := by
  simp [bergmanNum_def, sq]

/-- Constant coefficient of `PowerSeries.bergmanDiff f` when `IsUnit (coeff 1 f)`. -/
theorem constantCoeff_bergmanDiff {f : R⟦X⟧} (hf : IsUnit (coeff 1 f)) :
    MvPowerSeries.constantCoeff (bergmanDiff f) =
      (coeff 1 f * coeff 3 f - coeff 2 f ^ 2) * Ring.inverse (coeff 1 f ^ 2) := by
  have hu : IsUnit (diffQuot f ^ 2) := ((isUnit_diffQuot_iff f).mpr hf).pow 2
  have hu0 : IsUnit (coeff 1 f ^ 2) := hf.pow 2
  have hc : MvPowerSeries.constantCoeff (Ring.inverse (diffQuot f ^ 2)) =
      Ring.inverse (coeff 1 f ^ 2) := by
    apply hu0.mul_left_cancel
    have hmul := congrArg MvPowerSeries.constantCoeff (Ring.mul_inverse_cancel _ hu)
    simp only [map_mul, map_pow, constantCoeff_diffQuot, map_one] at hmul
    rw [hmul, Ring.mul_inverse_cancel _ hu0]
  rw [bergmanDiff_def, map_mul, constantCoeff_bergmanNum, hc]

/-- For a normalized series with `coeff 1 f = 1`, the constant coefficient of `bergmanDiff f` is
`coeff 3 f - coeff 2 f ^ 2` (one-sixth of the Schwarzian derivative at `0`). -/
theorem constantCoeff_bergmanDiff_of_coeff_one_eq_one {f : R⟦X⟧} (hf : coeff 1 f = 1) :
    MvPowerSeries.constantCoeff (bergmanDiff f) = coeff 3 f - coeff 2 f ^ 2 := by
  rw [constantCoeff_bergmanDiff (hf ▸ isUnit_one), hf, one_mul, one_pow, Ring.inverse_one, mul_one]

/-- The regularized Bergman difference of the coordinate `X` vanishes identically. -/
@[simp, grind =]
theorem bergmanDiff_X : bergmanDiff (X : R⟦X⟧) = 0 := by
  simp [bergmanDiff_def, bergmanNum_def]

/-- Translation invariance: adding a constant `C c` leaves `PowerSeries.bergmanDiff` unchanged. -/
@[simp, grind =]
theorem bergmanDiff_add_C (f : R⟦X⟧) (c : R) : bergmanDiff (f + C c) = bergmanDiff f := by
  simp [bergmanDiff_def, bergmanNum_def]

/-- Scaling invariance: multiplying by a unit scalar `C a` leaves `PowerSeries.bergmanDiff`
unchanged. -/
theorem bergmanDiff_C_mul {a : R} (ha : IsUnit a) (f : R⟦X⟧) :
    bergmanDiff (C a * f) = bergmanDiff f := by
  have hnum : bergmanNum (C a * f) = MvPowerSeries.C a ^ 2 * bergmanNum f := by
    simp only [bergmanNum_def, diffQuot_C_mul, diffQuotDeriv_C_mul, diffQuotBideriv_C_mul,
      map_mul, bivSwap_C]
    ring
  have hQ : diffQuot (C a * f) ^ 2 = MvPowerSeries.C a ^ 2 * diffQuot f ^ 2 := by
    rw [diffQuot_C_mul, mul_pow]
  have haC : IsUnit (MvPowerSeries.C a ^ 2 : MvPowerSeries (Fin 2) R) :=
    (ha.map MvPowerSeries.C).pow 2
  rw [bergmanDiff_def, bergmanDiff_def, hnum, hQ]
  by_cases hQf : IsUnit (diffQuot f ^ 2)
  · have hprod : IsUnit (MvPowerSeries.C a ^ 2 * diffQuot f ^ 2) := haC.mul hQf
    apply hprod.mul_left_cancel
    calc
      (MvPowerSeries.C a ^ 2 * diffQuot f ^ 2) *
          (MvPowerSeries.C a ^ 2 * bergmanNum f *
            Ring.inverse (MvPowerSeries.C a ^ 2 * diffQuot f ^ 2))
        = (MvPowerSeries.C a ^ 2 * bergmanNum f) *
            ((MvPowerSeries.C a ^ 2 * diffQuot f ^ 2) *
              Ring.inverse (MvPowerSeries.C a ^ 2 * diffQuot f ^ 2)) := by ring
      _ = MvPowerSeries.C a ^ 2 * bergmanNum f := by
            rw [Ring.mul_inverse_cancel _ hprod, mul_one]
      _ = MvPowerSeries.C a ^ 2 *
            (bergmanNum f * (diffQuot f ^ 2 * Ring.inverse (diffQuot f ^ 2))) := by
            rw [Ring.mul_inverse_cancel _ hQf, mul_one]
      _ = (MvPowerSeries.C a ^ 2 * diffQuot f ^ 2) *
            (bergmanNum f * Ring.inverse (diffQuot f ^ 2)) := by ring
  · have hnot : ¬ IsUnit (MvPowerSeries.C a ^ 2 * diffQuot f ^ 2) := fun h ↦
      hQf (isUnit_of_mul_isUnit_right h)
    rw [Ring.inverse_non_unit _ hnot, Ring.inverse_non_unit _ hQf, mul_zero, mul_zero]

/-- Derivative of `Ring.inverse f` for a unit power series `f : R⟦X⟧`. -/
private lemma derivative_ringInverse {f : R⟦X⟧} (hf : IsUnit f) :
    d⁄dX (Ring.inverse f) = -(Ring.inverse f) ^ 2 * d⁄dX f := by
  obtain ⟨u, rfl⟩ := hf
  simp

/-- `Ring.inverse f` is a unit whenever `f` is a unit. -/
private lemma isUnit_ringInverse {A : Type*} [CommRing A] {x : A} (hx : IsUnit x) :
    IsUnit (Ring.inverse x) := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit]
  exact u⁻¹.isUnit

/-- Möbius (fractional-linear) invariance of `PowerSeries.bergmanDiff`: for any `a, b, c, d : R`
with `IsUnit (a * d - b * c)` and `IsUnit (c * constantCoeff f + d)`,
`bergmanDiff ((C a * f + C b) * Ring.inverse (C c * f + C d)) = bergmanDiff f`. -/
theorem bergmanDiff_mobius {a b c d : R} {f : R⟦X⟧}
    (hdet : IsUnit (a * d - b * c)) (hden : IsUnit (c * constantCoeff f + d))
    (hf1 : IsUnit (coeff 1 f)) :
    bergmanDiff ((C a * f + C b) * Ring.inverse (C c * f + C d)) = bergmanDiff f := by
  have hden_series : IsUnit (C c * f + C d) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [map_add, map_mul] using hden
  set D := C c * f + C d
  set N := C a * f + C b
  set u := Ring.inverse D
  set h := N * u
  have hDu : D * u = 1 := Ring.mul_inverse_cancel D hden_series
  have hderD : d⁄dX D = C c * d⁄dX f := by simp [D]
  have hderN : d⁄dX N = C a * d⁄dX f := by simp [N]
  have hderu : d⁄dX u = -u ^ 2 * d⁄dX D := derivative_ringInverse hden_series
  have hderh : d⁄dX h = C (a * d - b * c) * u ^ 2 * d⁄dX f := by
    have hleib : d⁄dX h = N * d⁄dX u + u * d⁄dX N := by
      simp [h, Derivation.leibniz, smul_eq_mul]
    rw [hleib, hderu, hderN, hderD]
    have hlin : C a * D - N * C c = C (a * d - b * c) := by
      simp only [D, N, map_sub, map_mul]
      ring
    calc
      N * (-u ^ 2 * (C c * d⁄dX f)) + u * (C a * d⁄dX f)
        = N * (-u ^ 2 * (C c * d⁄dX f)) + u * (D * u) * (C a * d⁄dX f) := by
            rw [hDu, mul_one]
      _ = (C a * D - N * C c) * u ^ 2 * d⁄dX f := by ring
      _ = C (a * d - b * c) * u ^ 2 * d⁄dX f := by rw [hlin]
  have hh1 : IsUnit (coeff 1 h) := by
    have hc := congrArg constantCoeff hderh
    simp only [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, zero_add, Nat.cast_zero,
      mul_one, map_mul, map_pow, coeff_zero_C] at hc
    have hu0 : IsUnit (constantCoeff u) :=
      PowerSeries.isUnit_iff_constantCoeff.mp (isUnit_ringInverse hden_series)
    rw [hc]
    simpa only [← coeff_zero_eq_constantCoeff_apply] using (hdet.mul (hu0.pow 2)).mul hf1
  have hDu0 : bivEmbed₀ D * bivEmbed₀ u = 1 := by rw [← map_mul, hDu, map_one]
  have hDu1 : bivEmbed₁ D * bivEmbed₁ u = 1 := by rw [← map_mul, hDu, map_one]
  have hsub : bivEmbed₀ h - bivEmbed₁ h =
      MvPowerSeries.C (a * d - b * c) * (bivEmbed₀ u * bivEmbed₁ u) *
        (bivEmbed₀ f - bivEmbed₁ f) := by
    have hdet_eq : bivEmbed₀ N * bivEmbed₁ D - bivEmbed₁ N * bivEmbed₀ D =
        MvPowerSeries.C (a * d - b * c) * (bivEmbed₀ f - bivEmbed₁ f) := by
      simp only [N, D, map_add, map_mul, bivEmbed₀_C, bivEmbed₁_C, map_sub]
      ring
    calc
      bivEmbed₀ h - bivEmbed₁ h
        = bivEmbed₀ N * bivEmbed₀ u * (bivEmbed₁ D * bivEmbed₁ u) -
            bivEmbed₁ N * bivEmbed₁ u * (bivEmbed₀ D * bivEmbed₀ u) := by
            simp only [h, map_mul, hDu0, hDu1, mul_one]
      _ = (bivEmbed₀ N * bivEmbed₁ D - bivEmbed₁ N * bivEmbed₀ D) *
            (bivEmbed₀ u * bivEmbed₁ u) := by ring
      _ = MvPowerSeries.C (a * d - b * c) * (bivEmbed₀ u * bivEmbed₁ u) *
            (bivEmbed₀ f - bivEmbed₁ f) := by rw [hdet_eq]; ring
  have hQh : diffQuot h =
      MvPowerSeries.C (a * d - b * c) * (bivEmbed₀ u * bivEmbed₁ u) * diffQuot f := by
    apply cancel_X_sub_X
    rw [X_sub_X_mul_diffQuot h, hsub, ← X_sub_X_mul_diffQuot f]
    ring
  symm
  refine eq_bergmanDiff_of_mul_sq_eq hh1 ?_
  calc
    (bivEmbed₀ h - bivEmbed₁ h) ^ 2 * bergmanDiff f
      = (MvPowerSeries.C (a * d - b * c) * (bivEmbed₀ u * bivEmbed₁ u)) ^ 2 *
          ((bivEmbed₀ f - bivEmbed₁ f) ^ 2 * bergmanDiff f) := by
          rw [hsub]; ring
    _ = (MvPowerSeries.C (a * d - b * c) * (bivEmbed₀ u * bivEmbed₁ u)) ^ 2 *
          (bivEmbed₀ (d⁄dX f) * bivEmbed₁ (d⁄dX f) - diffQuot f ^ 2) := by
          rw [bivEmbed_sub_sq_mul_bergmanDiff hf1]
    _ = (MvPowerSeries.C (a * d - b * c) * bivEmbed₀ u ^ 2 * bivEmbed₀ (d⁄dX f)) *
          (MvPowerSeries.C (a * d - b * c) * bivEmbed₁ u ^ 2 * bivEmbed₁ (d⁄dX f)) -
        (MvPowerSeries.C (a * d - b * c) * (bivEmbed₀ u * bivEmbed₁ u) * diffQuot f) ^ 2 := by
          ring
    _ = bivEmbed₀ (d⁄dX h) * bivEmbed₁ (d⁄dX h) - diffQuot h ^ 2 := by
          rw [← hQh, hderh]
          simp only [map_mul, map_pow, bivEmbed₀_C, bivEmbed₁_C]

/-- Inversion invariance: for a unit power series `f : R⟦X⟧` with `IsUnit (coeff 1 f)`, the
regularized Bergman difference satisfies `bergmanDiff (Ring.inverse f) = bergmanDiff f`. -/
theorem bergmanDiff_ringInverse {f : R⟦X⟧} (hf0 : IsUnit (constantCoeff f))
    (hf1 : IsUnit (coeff 1 f)) : bergmanDiff (Ring.inverse f) = bergmanDiff f := by
  have h := bergmanDiff_mobius (a := 0) (b := 1) (c := 1) (d := 0) (f := f)
    (by simp) (by simpa using hf0) hf1
  simpa using h

/-- Chain rule / cocycle law for `PowerSeries.bergmanDiff`: for `g : R⟦X⟧` with
`constantCoeff g = 0` and `IsUnit (coeff 1 g)`, and `f : R⟦X⟧` with `IsUnit (coeff 1 f)`,
`bergmanDiff (f.subst g) = bivSubst g (bergmanDiff f) * bivEmbed₀ (d⁄dX g) * bivEmbed₁ (d⁄dX g) +
bergmanDiff g`. -/
theorem bergmanDiff_subst {f g : R⟦X⟧} (hg0 : constantCoeff g = 0)
    (hg1 : IsUnit (coeff 1 g)) (hf1 : IsUnit (coeff 1 f)) :
    bergmanDiff (f.subst g) =
      bivSubst g (bergmanDiff f) * bivEmbed₀ (d⁄dX g) * bivEmbed₁ (d⁄dX g) + bergmanDiff g := by
  have hgSubst : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have hder : d⁄dX (f.subst g) = (d⁄dX f).subst g * d⁄dX g :=
    PowerSeries.derivative_subst hgSubst
  have hfg1 : IsUnit (coeff 1 (f.subst g)) := by
    have hc := congrArg constantCoeff hder
    simp only [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, zero_add, Nat.cast_zero,
      mul_one, map_mul] at hc
    have hconst : coeff 0 ((d⁄dX f).subst g) = coeff 1 f := by
      rw [coeff_zero_eq_constantCoeff_apply]
      have h0 : MvPowerSeries.constantCoeff ((d⁄dX f).subst g) = coeff 1 f := by
        rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hg0]
        simp [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
      exact h0
    rw [hc, hconst]
    exact hf1.mul hg1
  have hsub_fg : bivEmbed₀ (f.subst g) - bivEmbed₁ (f.subst g) =
      bivSubst g (diffQuot f) * (bivEmbed₀ g - bivEmbed₁ g) := by
    have h1 := congrArg (bivSubst g) (X_sub_X_mul_diffQuot f)
    rw [bivSubst_mul hg0, bivSubst_sub hg0, bivSubst_sub hg0, bivSubst_X_zero hg0,
      bivSubst_X_one hg0, bivSubst_bivEmbed₀ hg0, bivSubst_bivEmbed₁ hg0] at h1
    rw [← h1, mul_comm]
  have hQ_fg : diffQuot (f.subst g) = bivSubst g (diffQuot f) * diffQuot g := by
    apply cancel_X_sub_X
    rw [X_sub_X_mul_diffQuot, hsub_fg, ← X_sub_X_mul_diffQuot g]
    ring
  have hBf := congrArg (bivSubst g) (bivEmbed_sub_sq_mul_bergmanDiff hf1)
  rw [bivSubst_mul hg0, bivSubst_pow hg0, bivSubst_sub hg0, bivSubst_sub hg0, bivSubst_mul hg0,
    bivSubst_pow hg0, bivSubst_bivEmbed₀ hg0, bivSubst_bivEmbed₁ hg0,
    bivSubst_bivEmbed₀ hg0, bivSubst_bivEmbed₁ hg0] at hBf
  symm
  refine eq_bergmanDiff_of_mul_sq_eq hfg1 ?_
  calc
    (bivEmbed₀ (f.subst g) - bivEmbed₁ (f.subst g)) ^ 2 *
        (bivSubst g (bergmanDiff f) * bivEmbed₀ (d⁄dX g) * bivEmbed₁ (d⁄dX g) + bergmanDiff g)
      = ((bivEmbed₀ (f.subst g) - bivEmbed₁ (f.subst g)) ^ 2 * bivSubst g (bergmanDiff f)) *
          bivEmbed₀ (d⁄dX g) * bivEmbed₁ (d⁄dX g) +
        (bivEmbed₀ (f.subst g) - bivEmbed₁ (f.subst g)) ^ 2 * bergmanDiff g := by ring
    _ = (bivEmbed₀ ((d⁄dX f).subst g) * bivEmbed₁ ((d⁄dX f).subst g) -
          bivSubst g (diffQuot f) ^ 2) * bivEmbed₀ (d⁄dX g) * bivEmbed₁ (d⁄dX g) +
        bivSubst g (diffQuot f) ^ 2 *
          ((bivEmbed₀ g - bivEmbed₁ g) ^ 2 * bergmanDiff g) := by
          rw [hBf, hsub_fg]
          ring
    _ = (bivEmbed₀ ((d⁄dX f).subst g) * bivEmbed₁ ((d⁄dX f).subst g) -
          bivSubst g (diffQuot f) ^ 2) * bivEmbed₀ (d⁄dX g) * bivEmbed₁ (d⁄dX g) +
        bivSubst g (diffQuot f) ^ 2 *
          (bivEmbed₀ (d⁄dX g) * bivEmbed₁ (d⁄dX g) - diffQuot g ^ 2) := by
          rw [bivEmbed_sub_sq_mul_bergmanDiff hg1]
    _ = (bivEmbed₀ ((d⁄dX f).subst g) * bivEmbed₀ (d⁄dX g)) *
          (bivEmbed₁ ((d⁄dX f).subst g) * bivEmbed₁ (d⁄dX g)) -
        (bivSubst g (diffQuot f) * diffQuot g) ^ 2 := by ring
    _ = bivEmbed₀ (d⁄dX (f.subst g)) * bivEmbed₁ (d⁄dX (f.subst g)) -
        diffQuot (f.subst g) ^ 2 := by
          rw [← map_mul, ← map_mul, ← hder, ← hQ_fg]

end BergmanKernel

section RootOfUnityProjection

open Polynomial

/-- Scaling the roots of `∏ k ∈ s, (X - C (c k))` by `y` scales the degree-`j` coefficient by
`y ^ (#s - j)`. -/
private lemma coeff_prod_X_sub_C_mul {R : Type*} [CommRing R] (s : Finset ℕ) (c : ℕ → R)
    (y : R) (j : ℕ) :
    (∏ k ∈ s, (Polynomial.X - Polynomial.C (c k * y))).coeff j =
      if j ≤ s.card then
        y ^ (s.card - j) * (∏ k ∈ s, (Polynomial.X - Polynomial.C (c k))).coeff j
      else 0 := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    cases j <;> simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      sub_mul, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    cases j with
    | zero =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Polynomial.coeff_X_mul_zero,
        ih 0, pow_succ]
      ring
    | succ j =>
      simp only [Nat.succ_le_succ_iff, Nat.add_sub_add_right, Polynomial.coeff_X_mul,
        ih j, ih (j + 1)]
      by_cases hj : j ≤ s.card
      · rw [ite_eq_left hj, ite_eq_left hj]
        by_cases hj1 : j + 1 ≤ s.card
        · rw [ite_eq_left hj1]
          have hpow : s.card - j = (s.card - (j + 1)) + 1 := by omega
          rw [hpow, pow_succ]
          ring
        · rw [ite_eq_right hj1, mul_zero, sub_zero]
          have hdeg : (∏ k ∈ s, (Polynomial.X - Polynomial.C (c k))).natDegree ≤ s.card := by
            have h1 := Polynomial.natDegree_prod_le s (fun k ↦ Polynomial.X - Polynomial.C (c k))
            have h2 : ∑ k ∈ s, (Polynomial.X - Polynomial.C (c k)).natDegree ≤ ∑ _k ∈ s, 1 :=
              Finset.sum_le_sum fun k _ ↦
                (Polynomial.natDegree_sub_le _ _).trans
                  (max_le Polynomial.natDegree_X_le (by simp))
            simpa using h1.trans h2
          have hzero : (∏ k ∈ s, (Polynomial.X - Polynomial.C (c k))).coeff (j + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hzero, mul_zero, sub_zero]
      · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right (by omega : ¬ j + 1 ≤ s.card)]
        simp

/-- Homogenized polynomial factorization in `R[T]`: if `∏ k ∈ range m, (X - C (ζ ^ k)) = X ^ m - 1`
in `R[X]`, then for every `y : R`, `∏ k ∈ range m, (X - C (ζ ^ k * y)) = X ^ m - C (y ^ m)`. -/
private lemma prod_X_sub_C_mul_eq {R : Type*} [CommRing R] {m : ℕ} {ζ : R}
    (hsplit : ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k)) =
      Polynomial.X ^ m - 1) (y : R) :
    ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k * y)) =
      Polynomial.X ^ m - Polynomial.C (y ^ m) := by
  ext j
  rw [coeff_prod_X_sub_C_mul, Finset.card_range, hsplit]
  by_cases hj : j ≤ m
  · rw [ite_eq_left hj, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_one, Polynomial.coeff_C]
    by_cases hjm : j = m
    · subst hjm
      by_cases hm0 : j = 0 <;> simp [hm0]
    · by_cases hj0 : j = 0
      · subst hj0
        simp [hjm]
      · simp [hjm, hj0]
  · rw [ite_eq_right hj, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]

/-- First logarithmic-derivative identity in `R`: for `∏ k ∈ range m, (X - C (ζ ^ k)) = X ^ m - 1`,
`∑ k ∈ range m, ∏ j ∈ (range m).erase k, (a - ζ ^ j * b) = m * a ^ (m - 1)`. -/
private lemma sum_prod_erase_eq {R : Type*} [CommRing R] {m : ℕ} {ζ : R}
    (hsplit : ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k)) =
      Polynomial.X ^ m - 1) (a b : R) :
    ∑ k ∈ Finset.range m, ∏ j ∈ (Finset.range m).erase k, (a - ζ ^ j * b) =
      (m : R) * a ^ (m - 1) := by
  have hder := congrArg Polynomial.derivative (prod_X_sub_C_mul_eq hsplit b)
  rw [Polynomial.derivative_prod_finset, map_sub, Polynomial.derivative_X_pow,
    Polynomial.derivative_C, sub_zero] at hder
  have hder' : ∑ k ∈ Finset.range m,
      ∏ j ∈ (Finset.range m).erase k, (Polynomial.X - Polynomial.C (ζ ^ j * b)) =
      (m : R[X]) * Polynomial.X ^ (m - 1) := by
    simpa only [map_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
      Polynomial.C_eq_natCast] using hder
  have hev := congrArg (Polynomial.evalRingHom a) hder'
  simpa [map_sum, map_prod, map_sub, map_mul, map_pow] using hev

/-- Pure polynomial root-of-unity Bergman projection identity over any commutative ring `R`:
whenever `∏ k ∈ Finset.range m, (X - C (ζ ^ k)) = X ^ m - 1` in `R[X]`, for all `a b : R`,
`∑ k ∈ Finset.range m, ζ ^ k * ∏ j ∈ (Finset.range m).erase k, (a - ζ ^ j * b) ^ 2 =
  (m : R) ^ 2 * a ^ (m - 1) * b ^ (m - 1)`. -/
theorem rootOfUnity_bergman_poly_identity {R : Type*} [CommRing R] {m : ℕ} {ζ : R}
    (hsplit : ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k)) =
      Polynomial.X ^ m - 1) (a b : R) :
    ∑ k ∈ Finset.range m,
        ζ ^ k * ∏ j ∈ (Finset.range m).erase k, (a - ζ ^ j * b) ^ 2 =
      (m : R) ^ 2 * a ^ (m - 1) * b ^ (m - 1) := by
  let S := R[X]
  let cR : R →+* S := Polynomial.C
  have hsplitS :
      ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (cR ζ ^ k)) =
        (Polynomial.X ^ m - 1 : S[X]) := by
    have hmap := congrArg (Polynomial.map cR) hsplit
    simpa only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_one, map_pow] using hmap
  let F : S := Polynomial.C (a ^ m) - Polynomial.X ^ m
  let f : ℕ → S := fun k ↦ Polynomial.C a - Polynomial.C (ζ ^ k) * Polynomial.X
  let P : ℕ → S := fun k ↦ ∏ j ∈ (Finset.range m).erase k, f j
  have hF : ∏ k ∈ Finset.range m, f k = F := by
    have h1 := prod_X_sub_C_mul_eq (R := S) hsplitS (Polynomial.X : S)
    have h2 := congrArg (Polynomial.evalRingHom (cR a)) h1
    simp only [map_prod, map_sub, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.eval_C] at h2
    simpa only [F, f, cR, map_pow] using h2
  have hS : ∑ k ∈ Finset.range m, P k = Polynomial.C ((m : R) * a ^ (m - 1)) := by
    have h1 := sum_prod_erase_eq (R := S) hsplitS (cR a) (Polynomial.X : S)
    simpa only [P, f, cR, map_mul, map_pow, map_natCast] using h1
  have hderf : ∀ k : ℕ, Polynomial.derivative (f k) = -Polynomial.C (ζ ^ k) := by
    intro k
    simp only [f, map_sub, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_X, zero_mul, mul_one, zero_add, zero_sub]
  have hderF : Polynomial.derivative F = -((m : S) * Polynomial.X ^ (m - 1)) := by
    simp only [F, map_sub, Polynomial.derivative_C, Polynomial.derivative_X_pow,
      Polynomial.C_eq_natCast, zero_sub]
  have hderS : Polynomial.derivative (∑ k ∈ Finset.range m, P k) = 0 := by
    rw [hS, Polynomial.derivative_C]
  have hterm : ∀ k ∈ Finset.range m,
      F * Polynomial.derivative (P k) - P k * Polynomial.derivative F =
        Polynomial.C (ζ ^ k) * P k ^ 2 := by
    intro k hk
    have hfkP : f k * P k = F := by
      rw [← hF]
      exact Finset.mul_prod_erase (Finset.range m) f hk
    have hder_fkP := congrArg Polynomial.derivative hfkP
    rw [Polynomial.derivative_mul, hderf k] at hder_fkP
    calc
      F * Polynomial.derivative (P k) - P k * Polynomial.derivative F
        = (f k * P k) * Polynomial.derivative (P k) -
            P k * (-Polynomial.C (ζ ^ k) * P k + f k * Polynomial.derivative (P k)) := by
            rw [hfkP, ← hder_fkP]
      _ = Polynomial.C (ζ ^ k) * P k ^ 2 := by ring
  have hpoly_id :
      ∑ k ∈ Finset.range m, Polynomial.C (ζ ^ k) * P k ^ 2 =
        Polynomial.C ((m : R) ^ 2 * a ^ (m - 1)) * Polynomial.X ^ (m - 1) := by
    calc
      ∑ k ∈ Finset.range m, Polynomial.C (ζ ^ k) * P k ^ 2
        = ∑ k ∈ Finset.range m, (F * Polynomial.derivative (P k) -
            P k * Polynomial.derivative F) := by
            refine Finset.sum_congr rfl fun k hk ↦ (hterm k hk).symm
      _ = F * (∑ k ∈ Finset.range m, Polynomial.derivative (P k)) -
            (∑ k ∈ Finset.range m, P k) * Polynomial.derivative F := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = F * Polynomial.derivative (∑ k ∈ Finset.range m, P k) -
            (∑ k ∈ Finset.range m, P k) * Polynomial.derivative F := by
            rw [map_sum]
      _ = -(Polynomial.C ((m : R) * a ^ (m - 1)) *
            (-((m : S) * Polynomial.X ^ (m - 1)))) := by
            rw [hderS, mul_zero, zero_sub, hS, hderF]
      _ = Polynomial.C ((m : R) ^ 2 * a ^ (m - 1)) * Polynomial.X ^ (m - 1) := by
            simp only [map_mul, map_pow, map_natCast]
            ring
  have hev := congrArg (Polynomial.evalRingHom b) hpoly_id
  simp only [map_sum, map_mul, map_pow, map_prod, map_sub, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X, P, f, ← Finset.prod_pow] at hev
  exact hev

/-- Specialization of `PowerSeries.rootOfUnity_bergman_poly_identity` to any primitive `m`-th root
of unity `ζ` (`0 < m`) in an integral domain `R`. -/
theorem rootOfUnity_bergman_poly_identity_of_isPrimitiveRoot {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} {ζ : R} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (a b : R) :
    ∑ k ∈ Finset.range m,
        ζ ^ k * ∏ j ∈ (Finset.range m).erase k, (a - ζ ^ j * b) ^ 2 =
      (m : R) ^ 2 * a ^ (m - 1) * b ^ (m - 1) := by
  have hsplit : ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k)) =
      Polynomial.X ^ m - 1 := by
    have h := X_pow_sub_C_eq_prod hζ hm (one_pow m)
    simpa [mul_one] using h.symm
  exact rootOfUnity_bergman_poly_identity hsplit a b

/-- Divided root-of-unity Bergman projection identity over any field `K`: for a primitive `m`-th
root of unity `ζ : K` (`0 < m`) and any `a, b : K` with `a ^ m ≠ b ^ m`,
`∑ k ∈ Finset.range m, ζ ^ k / (a - ζ ^ k * b) ^ 2 =
  (m : K) ^ 2 * a ^ (m - 1) * b ^ (m - 1) / (a ^ m - b ^ m) ^ 2`. -/
theorem rootOfUnity_bergman_field_identity {K : Type*} [Field K] {m : ℕ} {ζ : K}
    (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {a b : K} (hab : a ^ m ≠ b ^ m) :
    ∑ k ∈ Finset.range m, ζ ^ k / (a - ζ ^ k * b) ^ 2 =
      (m : K) ^ 2 * a ^ (m - 1) * b ^ (m - 1) / (a ^ m - b ^ m) ^ 2 := by
  have hsplit : ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k)) =
      Polynomial.X ^ m - 1 := by
    have h := X_pow_sub_C_eq_prod hζ hm (one_pow m)
    simpa [mul_one] using h.symm
  have hprod : ∏ k ∈ Finset.range m, (a - ζ ^ k * b) = a ^ m - b ^ m := by
    have h := congrArg (Polynomial.evalRingHom a) (prod_X_sub_C_mul_eq hsplit b)
    simpa [map_prod, map_sub, map_pow] using h
  have hsub_ne : a ^ m - b ^ m ≠ 0 := sub_ne_zero.mpr hab
  have hfac_ne : ∀ k ∈ Finset.range m, a - ζ ^ k * b ≠ 0 := by
    intro k hk hzero
    apply hsub_ne
    rw [← hprod]
    exact Finset.prod_eq_zero hk hzero
  rw [eq_div_iff (pow_ne_zero 2 hsub_ne), Finset.sum_mul]
  calc
    ∑ k ∈ Finset.range m, ζ ^ k / (a - ζ ^ k * b) ^ 2 * (a ^ m - b ^ m) ^ 2
      = ∑ k ∈ Finset.range m,
          ζ ^ k * ∏ j ∈ (Finset.range m).erase k, (a - ζ ^ j * b) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hsplitk : a ^ m - b ^ m =
            (a - ζ ^ k * b) * ∏ j ∈ (Finset.range m).erase k, (a - ζ ^ j * b) := by
          rw [← hprod, ← Finset.mul_prod_erase (Finset.range m) (fun j ↦ a - ζ ^ j * b) hk]
        rw [hsplitk, mul_pow, Finset.prod_pow, div_mul_eq_mul_div, mul_div_assoc,
          mul_div_cancel_left₀ _ (pow_ne_zero 2 (hfac_ne k hk))]
    _ = (m : K) ^ 2 * a ^ (m - 1) * b ^ (m - 1) :=
        rootOfUnity_bergman_poly_identity hsplit a b

/-- Cleared-denominator bivariate formal power series root-of-unity Bergman projection identity:
for any `f : R⟦X⟧` and `ζ : R` with `∏ k ∈ range m, (X - C (ζ ^ k)) = X ^ m - 1`,
multiplying by `bivEmbed₀ (d⁄dX f) * bivEmbed₁ (d⁄dX f)` relates the root-of-unity Bergman sum
directly to the `m`-th power `f ^ m`. -/
theorem rootOfUnity_bergman_biv_identity {R : Type*} [CommRing R] {m : ℕ} {ζ : R}
    (hsplit : ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k)) =
      Polynomial.X ^ m - 1) (f : R⟦X⟧) :
    ∑ k ∈ Finset.range m,
        MvPowerSeries.C (ζ ^ k) *
          (∏ j ∈ (Finset.range m).erase k,
            (bivEmbed₀ f - MvPowerSeries.C (ζ ^ j) * bivEmbed₁ f) ^ 2) *
          (bivEmbed₀ (d⁄dX f) * bivEmbed₁ (d⁄dX f)) =
      bivEmbed₀ (d⁄dX (f ^ m)) * bivEmbed₁ (d⁄dX (f ^ m)) := by
  let A := MvPowerSeries (Fin 2) R
  let cA : R →+* A := MvPowerSeries.C
  have hsplitBiv :
      ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (cA ζ ^ k)) =
        (Polynomial.X ^ m - 1 : A[X]) := by
    have hmap := congrArg (Polynomial.map cA) hsplit
    simpa only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_one, map_pow] using hmap
  have hpoly := rootOfUnity_bergman_poly_identity (R := A) hsplitBiv (bivEmbed₀ f) (bivEmbed₁ f)
  simp only [← map_pow cA] at hpoly
  rw [← Finset.sum_mul, hpoly, PowerSeries.derivative_pow]
  simp only [map_mul, map_pow, map_natCast]
  ring

end RootOfUnityProjection

section Witnesses

/-- Concrete integer witness: for `f = X + X ^ 2 ∈ ℤ⟦X⟧`, the constant coefficient of
`PowerSeries.bergmanDiff (X + X ^ 2)` is `-1`. -/
theorem constantCoeff_bergmanDiff_X_add_X_sq_int :
    MvPowerSeries.constantCoeff (bergmanDiff (X + X ^ 2 : ℤ⟦X⟧)) = -1 := by
  have h1 : coeff 1 (X + X ^ 2 : ℤ⟦X⟧) = 1 := by
    simp [map_add, coeff_X, coeff_X_pow]
  rw [constantCoeff_bergmanDiff_of_coeff_one_eq_one h1]
  simp [map_add, coeff_X, coeff_X_pow]

/-- Non-triviality witness over `ℤ`: `PowerSeries.bergmanDiff (X + X ^ 2) ≠ 0`, proving that
`bergmanDiff` is not identically zero and works over `ℤ` without characteristic-zero division. -/
theorem bergmanDiff_X_add_X_sq_ne_zero_int :
    bergmanDiff (X + X ^ 2 : ℤ⟦X⟧) ≠ 0 := by
  intro h
  have hc := congrArg MvPowerSeries.constantCoeff h
  rw [constantCoeff_bergmanDiff_X_add_X_sq_int, map_zero] at hc
  norm_num at hc

/-- Möbius vanishing witness over `ℤ`: `bergmanDiff (X * Ring.inverse (1 - X)) = 0`. -/
theorem bergmanDiff_X_mul_inv_one_sub_X_int :
    bergmanDiff ((X : ℤ⟦X⟧) * Ring.inverse (1 - X)) = 0 := by
  have h := bergmanDiff_mobius (a := (1 : ℤ)) (b := 0) (c := -1) (d := 1) (f := (X : ℤ⟦X⟧))
    (by norm_num) (by simp) (by simp)
  have heq : (C (1 : ℤ) * (X : ℤ⟦X⟧) + C 0) * Ring.inverse (C (-1) * X + C 1) =
      X * Ring.inverse (1 - X) := by
    simp [sub_eq_add_neg, add_comm]
  rw [heq, bergmanDiff_X] at h
  exact h

end Witnesses

end PowerSeries


