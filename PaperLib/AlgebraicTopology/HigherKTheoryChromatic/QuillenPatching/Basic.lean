module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Matrix Quillen Patching: Basic Homomorphisms and Matrix Homotopy Lifting

Basic polynomial endomorphisms (`constAtZero`, `scaleXHom`), their functoriality with respect to
matrix conjugation in `GeneralLinearGroup`, localization-clearing lemmas for polynomial matrices,
and Quillen's matrix homotopy lifting lemma used in the proof of Quillen's patching theorem.

## Main declarations

- `Matrix.constAtZero`: the ring endomorphism `p(X) ↦ C (p.eval 0)` of `Polynomial A`.
- `Matrix.constAtZero_def`, `Matrix.constAtZero_C`, `Matrix.constAtZero_X`,
  `Matrix.constAtZero_comp_constAtZero`, `Matrix.mapRingHom_comp_constAtZero`,
  `Matrix.conj_constAtZero_map`: basic properties and base change for `Matrix.constAtZero`.
- `Matrix.scaleXHom`: the ring endomorphism `p(X) ↦ p(a * X)` of `Polynomial A`, with
  `Matrix.scaleXHom_def` and `@[simp]` laws `Matrix.scaleXHom_C`, `Matrix.scaleXHom_X`,
  `Matrix.scaleXHom_zero`, `Matrix.scaleXHom_one`, and `Matrix.scaleXHom_comp`.
- `Matrix.constAtZero_X_ne_X`, `Matrix.constAtZero_X_ne_X_int`,
  `Matrix.scaleXHom_two_X_ne_X_int`: non-degeneracy witnesses.
- `Matrix.quillen_lemma1`: Quillen's matrix homotopy lifting lemma along a localization-like
  ring homomorphism.
-/

public section

noncomputable section

universe u

namespace Matrix

/-- The ring endomorphism of `Polynomial A` sending `p(X)` to the constant polynomial
`C (p(0))`. -/
def constAtZero (A : Type u) [CommRing A] : Polynomial A →+* Polynomial A :=
  Polynomial.C.comp (Polynomial.evalRingHom 0)

/-- Explicit definition of `Matrix.constAtZero`. -/
theorem constAtZero_def (A : Type u) [CommRing A] :
    constAtZero A = Polynomial.C.comp (Polynomial.evalRingHom 0) := by
  rfl

/-- `Matrix.constAtZero A` fixes constant polynomials `Polynomial.C a`. -/
@[simp]
theorem constAtZero_C {A : Type u} [CommRing A] (a : A) :
    constAtZero A (Polynomial.C a) = Polynomial.C a := by
  simp [constAtZero]

/-- `Matrix.constAtZero A` sends the indeterminate `Polynomial.X` to `0`. -/
@[simp]
theorem constAtZero_X {A : Type u} [CommRing A] :
    constAtZero A Polynomial.X = 0 := by
  simp [constAtZero]

/-- `Matrix.constAtZero A` is idempotent as a ring endomorphism of `Polynomial A`. -/
@[simp]
theorem constAtZero_comp_constAtZero (A : Type u) [CommRing A] :
    (constAtZero A).comp (constAtZero A) = constAtZero A := by
  apply Polynomial.ringHom_ext
  · intro a; simp
  · simp

/-- `Matrix.constAtZero` commutes with `Polynomial.mapRingHom f` for every ring homomorphism `f`. -/
theorem mapRingHom_comp_constAtZero {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    (Polynomial.mapRingHom f).comp (constAtZero A) =
      (constAtZero B).comp (Polynomial.mapRingHom f) := by
  apply Polynomial.ringHom_ext
  · intro a; simp [constAtZero]
  · simp [constAtZero]

/-- The ring endomorphism of `Polynomial A` sending `p(X)` to `p(a * X)`. -/
def scaleXHom {A : Type u} [CommRing A] (a : A) : Polynomial A →+* Polynomial A :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C a * Polynomial.X)

/-- Explicit definition of `Matrix.scaleXHom`. -/
theorem scaleXHom_def {A : Type u} [CommRing A] (a : A) :
    scaleXHom a = Polynomial.eval₂RingHom Polynomial.C (Polynomial.C a * Polynomial.X) := by
  rfl

/-- `Matrix.scaleXHom a` fixes constant polynomials `Polynomial.C b`. -/
@[simp]
theorem scaleXHom_C {A : Type u} [CommRing A] (a b : A) :
    scaleXHom a (Polynomial.C b) = Polynomial.C b :=
  Polynomial.eval₂_C _ _

/-- `Matrix.scaleXHom a` sends `Polynomial.X` to `Polynomial.C a * Polynomial.X`. -/
@[simp]
theorem scaleXHom_X {A : Type u} [CommRing A] (a : A) :
    scaleXHom a Polynomial.X = Polynomial.C a * Polynomial.X :=
  Polynomial.eval₂_X _ _

/-- Scaling `Polynomial.X` by `0` agrees with evaluation at `0` (`Matrix.constAtZero A`). -/
@[simp]
theorem scaleXHom_zero {A : Type u} [CommRing A] :
    scaleXHom (0 : A) = constAtZero A := by
  apply Polynomial.ringHom_ext
  · intro b; simp
  · simp

/-- Scaling `Polynomial.X` by `1` is the identity ring homomorphism on `Polynomial A`. -/
@[simp]
theorem scaleXHom_one {A : Type u} [CommRing A] :
    scaleXHom (1 : A) = RingHom.id (Polynomial A) := by
  apply Polynomial.ringHom_ext
  · intro b; simp
  · simp

/-- Composing `Matrix.scaleXHom a` with `Matrix.scaleXHom b` scales `Polynomial.X` by `a * b`. -/
@[simp]
theorem scaleXHom_comp {A : Type u} [CommRing A] (a b : A) :
    (scaleXHom a).comp (scaleXHom b) = scaleXHom (a * b) := by
  apply Polynomial.ringHom_ext
  · intro c; simp
  · simp only [RingHom.comp_apply, scaleXHom_X, map_mul, scaleXHom_C]
    ring

/-- Over any nontrivial commutative ring `A`, `Matrix.constAtZero A` is not the identity on
`Polynomial A`, since it maps `Polynomial.X` to `0 ≠ Polynomial.X`. -/
theorem constAtZero_X_ne_X {A : Type u} [CommRing A] [Nontrivial A] :
    constAtZero A Polynomial.X ≠ Polynomial.X := by
  rw [constAtZero_X]
  exact Polynomial.X_ne_zero.symm

/-- Concrete non-degeneracy witness over `ℤ`: `Matrix.constAtZero ℤ` maps `Polynomial.X` to
`0 ≠ Polynomial.X`. -/
theorem constAtZero_X_ne_X_int : constAtZero ℤ Polynomial.X ≠ Polynomial.X :=
  constAtZero_X_ne_X

/-- Concrete non-degeneracy witness over `ℤ`: `Matrix.scaleXHom (2 : ℤ)` maps `Polynomial.X` to
`2 * X ≠ X`. -/
theorem scaleXHom_two_X_ne_X_int : scaleXHom (2 : ℤ) Polynomial.X ≠ Polynomial.X := by
  intro h
  have h1 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) h
  simp at h1

section BasicHelpers

private theorem coeff_finset_sum {R : Type u} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simp

private theorem evalRingHom_apply {R : Type u} [CommSemiring R] (r : R) (p : Polynomial R) :
    Polynomial.evalRingHom r p = p.eval r :=
  rfl

private theorem eval₂RingHom_apply {R S : Type u} [Semiring R] [CommSemiring S] (f : R →+* S)
    (x : S) (p : Polynomial R) :
    Polynomial.eval₂RingHom f x p = Polynomial.eval₂ f x p :=
  rfl

private theorem mapRingHom_apply {R S : Type u} [Semiring R] [Semiring S] (f : R →+* S)
    (p : Polynomial R) :
    Polynomial.mapRingHom f p = Polynomial.map f p :=
  rfl

private theorem mapMatrix_mul {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (M N : Matrix (Fin m) (Fin m) R) :
    f.mapMatrix (M * N) = f.mapMatrix M * f.mapMatrix N :=
  map_mul f.mapMatrix M N

private theorem mapMatrix_sub {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (M N : Matrix (Fin m) (Fin m) R) :
    f.mapMatrix (M - N) = f.mapMatrix M - f.mapMatrix N :=
  map_sub f.mapMatrix M N

private theorem mapMatrix_one {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) :
    f.mapMatrix (1 : Matrix (Fin m) (Fin m) R) = 1 :=
  map_one f.mapMatrix

private theorem mapMatrix_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {m : ℕ} (g : S →+* T) (f : R →+* S) (M : Matrix (Fin m) (Fin m) R) :
    (g.comp f).mapMatrix M = g.mapMatrix (f.mapMatrix M) :=
  Matrix.ext fun _ _ ↦ rfl

private theorem exists_pow_mul_mem_range_poly {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (t : R) (hsurj : ∀ x : S, ∃ n : ℕ, ∃ y : R, (φ t) ^ n * x = φ y)
    (p : Polynomial S) :
    ∃ n : ℕ, ∃ q : Polynomial R,
      (Polynomial.mapRingHom φ (Polynomial.C t)) ^ n * p = Polynomial.mapRingHom φ q := by
  have hc : ∀ d ∈ p.support, ∃ n : ℕ, ∃ y : R, (φ t) ^ n * p.coeff d = φ y :=
    fun d _ ↦ hsurj (p.coeff d)
  classical
  let nfun : ℕ → ℕ := fun d ↦ if hd : d ∈ p.support then (hc d hd).choose else 0
  let N : ℕ := p.support.sup nfun
  have hmul : ∀ d : ℕ, ∃ y : R, (φ t) ^ N * p.coeff d = φ y := by
    intro d
    by_cases hd : d ∈ p.support
    · have hle : nfun d ≤ N := Finset.le_sup hd
      have hspec := (hc d hd).choose_spec
      have hn : nfun d = (hc d hd).choose := by simp only [nfun, hd, ↓reduceDIte]
      obtain ⟨y₀, hy₀⟩ := hspec
      refine ⟨t ^ (N - nfun d) * y₀, ?_⟩
      rw [map_mul, map_pow, ← hy₀, ← mul_assoc, ← pow_add, ← hn, Nat.sub_add_cancel hle]
    · refine ⟨0, ?_⟩
      have h0 : p.coeff d = 0 := by simpa [Polynomial.mem_support_iff] using hd
      simp [h0]
  choose y hy using hmul
  refine ⟨N, ∑ d ∈ p.support, Polynomial.monomial d (y d), ?_⟩
  ext d
  simp only [mapRingHom_apply, Polynomial.map_C, ← Polynomial.C_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_map, coeff_finset_sum]
  by_cases hd : d ∈ p.support
  · rw [Finset.sum_eq_single d]
    · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same]
      exact hy d
    · intro b _ hbd; simp [Polynomial.coeff_monomial, hbd]
    · intro h'; exact absurd hd h'
  · have h0 : p.coeff d = 0 := by simpa [Polynomial.mem_support_iff] using hd
    rw [Finset.sum_eq_zero]
    · simp [h0]
    · intro b hb
      have hbd : b ≠ d := fun hEq ↦ hd (hEq ▸ hb)
      simp [Polynomial.coeff_monomial, hbd]

private theorem exists_pow_mul_eq_zero_poly {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (t : R) (hker : ∀ y : R, φ y = 0 → ∃ n : ℕ, t ^ n * y = 0)
    (q : Polynomial R) (hq : Polynomial.mapRingHom φ q = 0) :
    ∃ n : ℕ, (Polynomial.C t) ^ n * q = 0 := by
  have hc : ∀ d ∈ q.support, ∃ n : ℕ, t ^ n * q.coeff d = 0 := fun d _ ↦ by
    apply hker
    have := congrArg (fun p : Polynomial S ↦ p.coeff d) hq
    simpa [Polynomial.coeff_map] using this
  classical
  let nfun : ℕ → ℕ := fun d ↦ if hd : d ∈ q.support then (hc d hd).choose else 0
  let N : ℕ := q.support.sup nfun
  refine ⟨N, ?_⟩
  ext d
  rw [← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_zero]
  by_cases hd : d ∈ q.support
  · have hle : nfun d ≤ N := Finset.le_sup hd
    have hspec : t ^ nfun d * q.coeff d = 0 := by
      have hn : nfun d = (hc d hd).choose := by simp only [nfun, hd, ↓reduceDIte]
      rw [hn]
      exact (hc d hd).choose_spec
    calc t ^ N * q.coeff d = t ^ (N - nfun d) * (t ^ nfun d * q.coeff d) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      _ = 0 := by rw [hspec, mul_zero]
  · have h0 : q.coeff d = 0 := by simpa [Polynomial.mem_support_iff] using hd
    rw [h0, mul_zero]

private theorem exists_scale_lift_poly_of_coeff_zero {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (t : R)
    (hsurj : ∀ x : S, ∃ n : ℕ, ∃ y : R, (φ t) ^ n * x = φ y)
    {ι : Type*} [Finite ι] (F : ι → Polynomial S) (hF0 : ∀ i, (F i).coeff 0 = 0) :
    ∃ (k : ℕ) (G : ι → Polynomial R),
      (∀ i, (G i).coeff 0 = 0) ∧
      (∀ i, Polynomial.mapRingHom φ (G i) = scaleXHom ((φ t) ^ k) (F i)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsingle : ∀ i : ι, ∃ n : ℕ, ∃ q : Polynomial R,
      (Polynomial.mapRingHom φ (Polynomial.C t)) ^ n * F i = Polynomial.mapRingHom φ q :=
    fun i ↦ exists_pow_mul_mem_range_poly φ t hsurj (F i)
  choose nf qf hqf using hsingle
  let k : ℕ := Finset.univ.sup nf
  have hlift : ∀ i : ι, ∀ d : ℕ, ∃ b : R, (φ t) ^ k * (F i).coeff d = φ b := by
    intro i d
    have hle : nf i ≤ k := Finset.le_sup (Finset.mem_univ i)
    have hcoeff := congrArg (fun p : Polynomial S ↦ p.coeff d) (hqf i)
    simp only [mapRingHom_apply, Polynomial.map_C, ← Polynomial.C_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_map] at hcoeff
    refine ⟨t ^ (k - nf i) * (qf i).coeff d, ?_⟩
    rw [map_mul, map_pow, ← hcoeff, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  choose b hb using hlift
  let G : ι → Polynomial R := fun i ↦
    ∑ d ∈ (F i).support, Polynomial.monomial d (t ^ (k * (d - 1)) * b i d)
  refine ⟨k, G, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [G, coeff_finset_sum]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0] at hd
      exact (Polynomial.mem_support_iff.mp hd) (hF0 i)
    simp [Polynomial.coeff_monomial, hd0]
  · ext d
    have hscale : (scaleXHom ((φ t) ^ k) (F i)).coeff d = ((φ t) ^ k) ^ d * (F i).coeff d := by
      rw [scaleXHom, eval₂RingHom_apply, Polynomial.eval₂_eq_sum_range, coeff_finset_sum]
      by_cases hle : d < (F i).natDegree + 1
      · rw [Finset.sum_eq_single d]
        · rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
            Polynomial.coeff_C_mul_X_pow]
          simp [mul_comm]
        · intro j _ hjd
          rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
            Polynomial.coeff_C_mul_X_pow]
          simp [Ne.symm hjd]
        · intro h'; exact absurd (Finset.mem_range.mpr hle) h'
      · have hgt : (F i).natDegree < d := Nat.lt_of_succ_le (Nat.le_of_not_lt hle)
        rw [Finset.sum_eq_zero]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
        · intro j hj
          have hjd : d ≠ j := Nat.ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hj)
            (Nat.le_of_not_lt hle))
          rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
            Polynomial.coeff_C_mul_X_pow]
          simp [hjd]
    rw [hscale, mapRingHom_apply, Polynomial.coeff_map]
    simp only [G, coeff_finset_sum]
    by_cases hd : d ∈ (F i).support
    · have hd_pos : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        rw [hd0] at hd
        exact (Polynomial.mem_support_iff.mp hd) (hF0 i)
      rw [Finset.sum_eq_single d]
      · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same, map_mul, map_pow, ← hb i d]
        rw [← mul_assoc, ← pow_add, ← pow_mul]
        congr 2
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hd_pos]
      · intro j _ hjd; simp [Polynomial.coeff_monomial, hjd]
      · intro h'; exact absurd hd h'
    · have h0 : (F i).coeff d = 0 := by simpa [Polynomial.mem_support_iff] using hd
      rw [Finset.sum_eq_zero]
      · simp [h0]
      · intro j hj
        have hjd : j ≠ d := fun hEq ↦ hd (hEq ▸ hj)
        simp [Polynomial.coeff_monomial, hjd]

private theorem eval_eq_zero_of_coeff_zero_of_pow_kill {R : Type u} [CommRing R]
    {t : R} {k : ℕ} {p : Polynomial R} (hp0 : p.coeff 0 = 0)
    (hkill : (Polynomial.C t) ^ k * p = 0) (w : R) :
    p.eval (t ^ k * w) = 0 := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  by_cases hd0 : d = 0
  · subst hd0; simp [hp0]
  · have hcoeff0 : t ^ k * p.coeff d = 0 := by
      have h := congrArg (fun q : Polynomial R ↦ q.coeff d) hkill
      rw [← Polynomial.C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at h
      exact h
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    calc p.coeff d * (t ^ k * w) ^ d
        = p.coeff d * ((t ^ k * w) * (t ^ k * w) ^ (d - 1)) := by
            rw [← pow_succ', Nat.sub_add_cancel hd1]
      _ = (t ^ k * p.coeff d) * (w * (t ^ k * w) ^ (d - 1)) := by ring
      _ = 0 := by rw [hcoeff0, zero_mul]

end BasicHelpers

/-- Conjugation of `M` to `(constAtZero R).mapMatrix M` pushes forward along any ring homomorphism
`f : R →+* S` via `GeneralLinearGroup.map (Polynomial.mapRingHom f)`. -/
theorem conj_constAtZero_map {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (M : Matrix (Fin m) (Fin m) (Polynomial R))
    (U : GeneralLinearGroup (Fin m) (Polynomial R))
    (hU : U.1 * M * (U⁻¹).1 = (constAtZero R).mapMatrix M) :
    (GeneralLinearGroup.map (Polynomial.mapRingHom f) U).1 *
        (Polynomial.mapRingHom f).mapMatrix M *
        ((GeneralLinearGroup.map (Polynomial.mapRingHom f) U)⁻¹).1 =
      (constAtZero S).mapMatrix ((Polynomial.mapRingHom f).mapMatrix M) := by
  have h := congrArg (Polynomial.mapRingHom f).mapMatrix hU
  rw [mapMatrix_mul, mapMatrix_mul, ← mapMatrix_comp, mapRingHom_comp_constAtZero,
    mapMatrix_comp] at h
  exact h

/-- **Quillen's Matrix Homotopy Lifting Lemma**: given a ring homomorphism `φ : B →+* C` that
behaves like localization away from `t : B`, a matrix `E₀ ∈ M_m(B)`, and `θ ∈ GL_m(C[X])` commuting
with `C(φ(E₀))`, there exists `k : ℕ` such that for all `z w : B`,
`θ((φ z + (φ t)^k * φ w) X) * θ((φ z) X)⁻¹` lifts to `GL_m(B[X])` commuting with `C(E₀)`. -/
theorem quillen_lemma1 {B C : Type u} [CommRing B] [CommRing C]
    (φ : B →+* C) (t : B)
    (hsurj : ∀ x : C, ∃ n : ℕ, ∃ y : B, (φ t) ^ n * x = φ y)
    (hker : ∀ y : B, φ y = 0 → ∃ n : ℕ, t ^ n * y = 0)
    {m : ℕ} (E₀ : Matrix (Fin m) (Fin m) B)
    (θ : GeneralLinearGroup (Fin m) (Polynomial C))
    (hcomm : θ.1 * (Polynomial.C.comp φ).mapMatrix E₀ =
      (Polynomial.C.comp φ).mapMatrix E₀ * θ.1) :
    ∃ k : ℕ, ∀ z w : B,
      ∃ Ψ : GeneralLinearGroup (Fin m) (Polynomial B),
        Ψ.1 * Polynomial.C.mapMatrix E₀ = Polynomial.C.mapMatrix E₀ * Ψ.1 ∧
        (Polynomial.mapRingHom φ).mapMatrix Ψ.1 =
          (scaleXHom (φ z + (φ t) ^ k * φ w)).mapMatrix θ.1 *
            (scaleXHom (φ z)).mapMatrix (θ⁻¹).1 := by
  let φ₁ := Polynomial.mapRingHom φ
  let φ₂ := Polynomial.mapRingHom φ₁
  let φ₃ := Polynomial.mapRingHom φ₂
  let t₁ : Polynomial B := Polynomial.C t
  let t₂ : Polynomial (Polynomial B) := Polynomial.C t₁
  have hsurj₁ : ∀ x : Polynomial C, ∃ n : ℕ, ∃ y : Polynomial B, (φ₁ t₁) ^ n * x = φ₁ y :=
    exists_pow_mul_mem_range_poly φ t hsurj
  have hsurj₂ : ∀ x : Polynomial (Polynomial C),
      ∃ n : ℕ, ∃ y : Polynomial (Polynomial B), (φ₂ t₂) ^ n * x = φ₂ y :=
    exists_pow_mul_mem_range_poly φ₁ t₁ hsurj₁
  have hker₁ : ∀ y : Polynomial B, φ₁ y = 0 → ∃ n : ℕ, t₁ ^ n * y = 0 :=
    exists_pow_mul_eq_zero_poly φ t hker
  have hker₂ : ∀ y : Polynomial (Polynomial B), φ₂ y = 0 → ∃ n : ℕ, t₂ ^ n * y = 0 :=
    exists_pow_mul_eq_zero_poly φ₁ t₁ hker₁
  let liftC : C →+* Polynomial (Polynomial (Polynomial C)) :=
    Polynomial.C.comp (Polynomial.C.comp Polynomial.C)
  let σ₁ : Polynomial C →+* Polynomial (Polynomial (Polynomial C)) := Polynomial.eval₂RingHom liftC
    (Polynomial.C (Polynomial.C Polynomial.X) * (Polynomial.C Polynomial.X + Polynomial.X))
  let σ₀ : Polynomial C →+* Polynomial (Polynomial (Polynomial C)) := Polynomial.eval₂RingHom liftC
    (Polynomial.C (Polynomial.C Polynomial.X) * Polynomial.C Polynomial.X)
  let P := σ₁.mapMatrix θ.1 * σ₀.mapMatrix (θ⁻¹).1
  let Pinv := σ₀.mapMatrix θ.1 * σ₁.mapMatrix (θ⁻¹).1
  have hσ_eval0 : (Polynomial.evalRingHom (0 : Polynomial (Polynomial C))).comp σ₁ =
      (Polynomial.evalRingHom (0 : Polynomial (Polynomial C))).comp σ₀ := by
    apply Polynomial.ringHom_ext
    · intro c; simp [σ₁, σ₀, liftC]
    · simp [σ₁, σ₀]
  have hP0 : (Polynomial.evalRingHom (0 : Polynomial (Polynomial C))).mapMatrix P = 1 := by
    change (Polynomial.evalRingHom (0 : Polynomial (Polynomial C))).mapMatrix
      (σ₁.mapMatrix θ.1 * σ₀.mapMatrix (θ⁻¹).1) = 1
    rw [mapMatrix_mul, ← mapMatrix_comp, ← mapMatrix_comp, hσ_eval0, mapMatrix_comp, mapMatrix_comp,
      ← mapMatrix_mul, ← mapMatrix_mul, Units.mul_inv, mapMatrix_one, mapMatrix_one]
  have hPinv0 : (Polynomial.evalRingHom (0 : Polynomial (Polynomial C))).mapMatrix Pinv = 1 := by
    change (Polynomial.evalRingHom (0 : Polynomial (Polynomial C))).mapMatrix
      (σ₀.mapMatrix θ.1 * σ₁.mapMatrix (θ⁻¹).1) = 1
    rw [mapMatrix_mul, ← mapMatrix_comp, ← mapMatrix_comp, hσ_eval0, mapMatrix_comp, mapMatrix_comp,
      ← mapMatrix_mul, ← mapMatrix_mul, Units.mul_inv, mapMatrix_one, mapMatrix_one]
  have hPPinv : P * Pinv = 1 := by
    calc P * Pinv = σ₁.mapMatrix θ.1 * (σ₀.mapMatrix (θ⁻¹).1 * σ₀.mapMatrix θ.1) *
            σ₁.mapMatrix (θ⁻¹).1 := by simp only [P, Pinv, Matrix.mul_assoc]
      _ = σ₁.mapMatrix θ.1 * σ₁.mapMatrix (θ⁻¹).1 := by
            rw [← mapMatrix_mul, Units.inv_mul, mapMatrix_one, Matrix.mul_one]
      _ = 1 := by rw [← mapMatrix_mul, Units.mul_inv, mapMatrix_one]
  have hPinvP : Pinv * P = 1 := by
    calc Pinv * P = σ₀.mapMatrix θ.1 * (σ₁.mapMatrix (θ⁻¹).1 * σ₁.mapMatrix θ.1) *
            σ₀.mapMatrix (θ⁻¹).1 := by simp only [P, Pinv, Matrix.mul_assoc]
      _ = σ₀.mapMatrix θ.1 * σ₀.mapMatrix (θ⁻¹).1 := by
            rw [← mapMatrix_mul, Units.inv_mul, mapMatrix_one, Matrix.mul_one]
      _ = 1 := by rw [← mapMatrix_mul, Units.mul_inv, mapMatrix_one]
  have hcomm_inv : (θ⁻¹).1 * (Polynomial.C.comp φ).mapMatrix E₀ =
      (Polynomial.C.comp φ).mapMatrix E₀ * (θ⁻¹).1 := by
    calc (θ⁻¹).1 * (Polynomial.C.comp φ).mapMatrix E₀
        = (θ⁻¹).1 * ((Polynomial.C.comp φ).mapMatrix E₀ * θ.1) * (θ⁻¹).1 := by
            simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = (θ⁻¹).1 * (θ.1 * (Polynomial.C.comp φ).mapMatrix E₀) * (θ⁻¹).1 := by rw [← hcomm]
      _ = (Polynomial.C.comp φ).mapMatrix E₀ * (θ⁻¹).1 := by
            rw [← Matrix.mul_assoc (θ⁻¹).1 θ.1, Units.inv_mul, Matrix.one_mul]
  let liftB : B →+* Polynomial (Polynomial (Polynomial B)) :=
    Polynomial.C.comp (Polynomial.C.comp Polynomial.C)
  have hσ₁_C : σ₁.comp (Polynomial.C.comp φ) = φ₃.comp liftB :=
    RingHom.ext fun b ↦ by
      simp [σ₁, liftC, liftB, φ₃, φ₂, φ₁, mapRingHom_apply]
  have hσ₀_C : σ₀.comp (Polynomial.C.comp φ) = φ₃.comp liftB :=
    RingHom.ext fun b ↦ by
      simp [σ₀, liftC, liftB, φ₃, φ₂, φ₁, mapRingHom_apply]
  have hP_comm : P * (φ₃.comp liftB).mapMatrix E₀ = (φ₃.comp liftB).mapMatrix E₀ * P := by
    have hc1 := congrArg σ₁.mapMatrix hcomm
    have hc0 := congrArg σ₀.mapMatrix hcomm_inv
    simp only [mapMatrix_mul, ← mapMatrix_comp, hσ₁_C, hσ₀_C] at hc1 hc0
    calc P * (φ₃.comp liftB).mapMatrix E₀
        = σ₁.mapMatrix θ.1 * (σ₀.mapMatrix (θ⁻¹).1 * (φ₃.comp liftB).mapMatrix E₀) := by
            simp only [P, Matrix.mul_assoc]
      _ = σ₁.mapMatrix θ.1 * ((φ₃.comp liftB).mapMatrix E₀ * σ₀.mapMatrix (θ⁻¹).1) := by
            rw [hc0]
      _ = (σ₁.mapMatrix θ.1 * (φ₃.comp liftB).mapMatrix E₀) * σ₀.mapMatrix (θ⁻¹).1 := by
            simp only [Matrix.mul_assoc]
      _ = (φ₃.comp liftB).mapMatrix E₀ * P := by rw [hc1]; simp only [P, Matrix.mul_assoc]
  let pairF : Bool × Fin m × Fin m → Polynomial (Polynomial (Polynomial C)) := fun
    | (false, i, j) => (P - 1) i j
    | (true, i, j) => (Pinv - 1) i j
  have hpairF0 : ∀ idx, (pairF idx).coeff 0 = 0 := by
    have hstep : ∀ (Q : Matrix (Fin m) (Fin m) (Polynomial (Polynomial (Polynomial C)))),
        (Polynomial.evalRingHom (0 : Polynomial (Polynomial C))).mapMatrix Q = 1 →
        ∀ i j, ((Q - 1) i j).coeff 0 = 0 := fun Q hQ i j ↦ by
      have h : Polynomial.eval 0 (Q i j) =
          (1 : Matrix (Fin m) (Fin m) (Polynomial (Polynomial C))) i j :=
        congrFun (congrFun hQ i) j
      have h1 :
          ((1 : Matrix (Fin m) (Fin m) (Polynomial (Polynomial (Polynomial C)))) i j).coeff 0 =
          (1 : Matrix (Fin m) (Fin m) (Polynomial (Polynomial C))) i j := by
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      change (Q i j - (1 : Matrix (Fin m) (Fin m) _) i j).coeff 0 = 0
      rw [Polynomial.coeff_sub, Polynomial.coeff_zero_eq_eval_zero, h, h1, sub_self]
    rintro ⟨b, i, j⟩
    cases b
    · exact hstep P hP0 i j
    · exact hstep Pinv hPinv0 i j
  obtain ⟨k₁, pairG, hpairG0, hpairG_map⟩ :=
    exists_scale_lift_poly_of_coeff_zero φ₂ t₂ hsurj₂ pairF hpairF0
  let tildeP : Matrix (Fin m) (Fin m) (Polynomial (Polynomial (Polynomial B))) :=
    1 + Matrix.of fun i j ↦ pairG (false, i, j)
  let tildePinv : Matrix (Fin m) (Fin m) (Polynomial (Polynomial (Polynomial B))) :=
    1 + Matrix.of fun i j ↦ pairG (true, i, j)
  have htilde_map : ∀ (b : Bool)
      (Q : Matrix (Fin m) (Fin m) (Polynomial (Polynomial (Polynomial C)))),
      (∀ i j, pairF (b, i, j) = (Q - 1) i j) →
      φ₃.mapMatrix (1 + Matrix.of fun i j ↦ pairG (b, i, j)) =
        (scaleXHom ((φ₂ t₂) ^ k₁)).mapMatrix Q := fun b Q hQ ↦ Matrix.ext fun i j ↦ by
    change φ₃ ((1 : Matrix (Fin m) (Fin m) _) i j + pairG (b, i, j)) =
      scaleXHom ((φ₂ t₂) ^ k₁) (Q i j)
    rw [map_add]
    have h1 : φ₃ ((1 : Matrix (Fin m) (Fin m) _) i j) =
        scaleXHom ((φ₂ t₂) ^ k₁) ((1 : Matrix (Fin m) (Fin m) _) i j) := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have h2 : φ₃ (pairG (b, i, j)) =
        scaleXHom ((φ₂ t₂) ^ k₁) (Q i j - (1 : Matrix (Fin m) (Fin m) _) i j) := by
      rw [hpairG_map (b, i, j), hQ i j]; rfl
    rw [h1, h2, ← map_add, add_sub_cancel]
  have htildeP_map := htilde_map false P (fun _ _ ↦ rfl)
  have htildePinv_map := htilde_map true Pinv (fun _ _ ↦ rfl)
  have htilde_eval0 : ∀ b : Bool,
      (Polynomial.evalRingHom (0 : Polynomial (Polynomial B))).mapMatrix
        (1 + Matrix.of fun i j ↦ pairG (b, i, j)) = 1 := fun b ↦ Matrix.ext fun i j ↦ by
    change Polynomial.eval 0 ((1 : Matrix (Fin m) (Fin m) _) i j + pairG (b, i, j)) =
      (1 : Matrix (Fin m) (Fin m) (Polynomial (Polynomial B))) i j
    rw [Polynomial.eval_add, ← Polynomial.coeff_zero_eq_eval_zero (pairG (b, i, j)),
      hpairG0 (b, i, j), add_zero]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have htildeP0 := htilde_eval0 false
  have htildePinv0 := htilde_eval0 true
  let D₁ := tildeP * tildePinv - 1
  let D₂ := tildePinv * tildeP - 1
  let D₃ := tildeP * liftB.mapMatrix E₀ - liftB.mapMatrix E₀ * tildeP
  have hD₁_map : φ₃.mapMatrix D₁ = 0 := by
    rw [show D₁ = tildeP * tildePinv - 1 from rfl, mapMatrix_sub, mapMatrix_mul, mapMatrix_one,
      htildeP_map, htildePinv_map, ← mapMatrix_mul, hPPinv, mapMatrix_one, sub_self]
  have hD₂_map : φ₃.mapMatrix D₂ = 0 := by
    rw [show D₂ = tildePinv * tildeP - 1 from rfl, mapMatrix_sub, mapMatrix_mul, mapMatrix_one,
      htildeP_map, htildePinv_map, ← mapMatrix_mul, hPinvP, mapMatrix_one, sub_self]
  have hD₃_map : φ₃.mapMatrix D₃ = 0 := by
    rw [show D₃ = tildeP * liftB.mapMatrix E₀ - liftB.mapMatrix E₀ * tildeP from rfl,
      mapMatrix_sub, mapMatrix_mul, mapMatrix_mul, htildeP_map, ← mapMatrix_comp]
    have hfix : (scaleXHom ((φ₂ t₂) ^ k₁)).comp (φ₃.comp liftB) = φ₃.comp liftB :=
      RingHom.ext fun b ↦ by simp [φ₃, φ₂, φ₁, liftB, mapRingHom_apply]
    rw [← hfix, mapMatrix_comp, ← mapMatrix_mul, ← mapMatrix_mul, hP_comm, sub_self]
  have hD₁0 : (Polynomial.evalRingHom (0 : Polynomial (Polynomial B))).mapMatrix D₁ = 0 := by
    rw [show D₁ = tildeP * tildePinv - 1 from rfl, mapMatrix_sub, mapMatrix_mul, mapMatrix_one,
      htildeP0, htildePinv0, Matrix.mul_one, sub_self]
  have hD₂0 : (Polynomial.evalRingHom (0 : Polynomial (Polynomial B))).mapMatrix D₂ = 0 := by
    rw [show D₂ = tildePinv * tildeP - 1 from rfl, mapMatrix_sub, mapMatrix_mul, mapMatrix_one,
      htildeP0, htildePinv0, Matrix.mul_one, sub_self]
  have hD₃0 : (Polynomial.evalRingHom (0 : Polynomial (Polynomial B))).mapMatrix D₃ = 0 := by
    rw [show D₃ = tildeP * liftB.mapMatrix E₀ - liftB.mapMatrix E₀ * tildeP from rfl,
      mapMatrix_sub, mapMatrix_mul, mapMatrix_mul, htildeP0, Matrix.one_mul, Matrix.mul_one,
      sub_self]
  let allD : Fin 3 × Fin m × Fin m → Polynomial (Polynomial (Polynomial B)) := fun
    | (0, i, j) => D₁ i j
    | (1, i, j) => D₂ i j
    | (2, i, j) => D₃ i j
  have hallD_kill : ∀ idx, ∃ n : ℕ, (Polynomial.C t₂) ^ n * allD idx = 0 := by
    rintro ⟨tag, i, j⟩
    fin_cases tag
    · exact exists_pow_mul_eq_zero_poly φ₂ t₂ hker₂ (D₁ i j) (congrFun (congrFun hD₁_map i) j)
    · exact exists_pow_mul_eq_zero_poly φ₂ t₂ hker₂ (D₂ i j) (congrFun (congrFun hD₂_map i) j)
    · exact exists_pow_mul_eq_zero_poly φ₂ t₂ hker₂ (D₃ i j) (congrFun (congrFun hD₃_map i) j)
  choose nk hnk using hallD_kill
  let k₂ : ℕ := Finset.univ.sup nk
  have hallD_k₂ : ∀ idx, (Polynomial.C t₂) ^ k₂ * allD idx = 0 := fun idx ↦ by
    have hle : nk idx ≤ k₂ := Finset.le_sup (Finset.mem_univ idx)
    calc (Polynomial.C t₂) ^ k₂ * allD idx
        = (Polynomial.C t₂) ^ (k₂ - nk idx) * ((Polynomial.C t₂) ^ nk idx * allD idx) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      _ = 0 := by rw [hnk idx, mul_zero]
  refine ⟨k₁ + k₂, fun z w ↦ ?_⟩
  let evT := Polynomial.evalRingHom (t₂ ^ k₂ * Polynomial.C (Polynomial.C w))
  let evZ := Polynomial.evalRingHom (Polynomial.C z)
  let ev := evZ.comp evT
  let M₁ := ev.mapMatrix tildeP
  let M₂ := ev.mapMatrix tildePinv
  have hevT_D₁ : evT.mapMatrix D₁ = 0 := Matrix.ext fun i j ↦ by
    refine eval_eq_zero_of_coeff_zero_of_pow_kill ?_ (hallD_k₂ (0, i, j)) _
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact congrFun (congrFun hD₁0 i) j
  have hevT_D₂ : evT.mapMatrix D₂ = 0 := Matrix.ext fun i j ↦ by
    refine eval_eq_zero_of_coeff_zero_of_pow_kill ?_ (hallD_k₂ (1, i, j)) _
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact congrFun (congrFun hD₂0 i) j
  have hevT_D₃ : evT.mapMatrix D₃ = 0 := Matrix.ext fun i j ↦ by
    refine eval_eq_zero_of_coeff_zero_of_pow_kill ?_ (hallD_k₂ (2, i, j)) _
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact congrFun (congrFun hD₃0 i) j
  have hM₁M₂ : M₁ * M₂ = 1 := by
    have h := congrArg evZ.mapMatrix hevT_D₁
    rw [← mapMatrix_comp, map_zero, show D₁ = tildeP * tildePinv - 1 from rfl,
      mapMatrix_sub, mapMatrix_mul, mapMatrix_one, sub_eq_zero] at h
    exact h
  have hM₂M₁ : M₂ * M₁ = 1 := by
    have h := congrArg evZ.mapMatrix hevT_D₂
    rw [← mapMatrix_comp, map_zero, show D₂ = tildePinv * tildeP - 1 from rfl,
      mapMatrix_sub, mapMatrix_mul, mapMatrix_one, sub_eq_zero] at h
    exact h
  have hev_liftB : ev.comp liftB = Polynomial.C :=
    RingHom.ext fun b ↦ by simp [ev, evZ, evT, liftB]
  have hM₁_comm : M₁ * Polynomial.C.mapMatrix E₀ = Polynomial.C.mapMatrix E₀ * M₁ := by
    have h := congrArg evZ.mapMatrix hevT_D₃
    rw [← mapMatrix_comp, map_zero,
      show D₃ = tildeP * liftB.mapMatrix E₀ - liftB.mapMatrix E₀ * tildeP from rfl,
      mapMatrix_sub, mapMatrix_mul, mapMatrix_mul, ← mapMatrix_comp, hev_liftB, sub_eq_zero] at h
    exact h
  refine ⟨⟨M₁, M₂, hM₁M₂, hM₂M₁⟩, hM₁_comm, ?_⟩
  let evTC := Polynomial.evalRingHom ((φ₂ t₂) ^ k₂ * Polynomial.C (Polynomial.C (φ w)))
  let evZC := Polynomial.evalRingHom (Polynomial.C (φ z))
  let evC := evZC.comp evTC
  have hcomm_evZ : φ₁.comp evZ = evZC.comp φ₂ := by
    apply Polynomial.ringHom_ext
    · intro q₁; simp [evZ, evZC, φ₂]
    · simp [evZ, evZC, φ₂, φ₁]
  have hcomm_evT : φ₂.comp evT = evTC.comp φ₃ := by
    apply Polynomial.ringHom_ext
    · intro q₂; simp [evT, evTC, φ₃]
    · simp [evT, evTC, φ₃, φ₂, φ₁, mapRingHom_apply]
  have hcomm_ev : φ₁.comp ev = evC.comp φ₃ := by
    calc φ₁.comp (evZ.comp evT) = (φ₁.comp evZ).comp evT := (RingHom.comp_assoc _ _ _).symm
      _ = (evZC.comp φ₂).comp evT := by rw [hcomm_evZ]
      _ = evZC.comp (φ₂.comp evT) := RingHom.comp_assoc _ _ _
      _ = evZC.comp (evTC.comp φ₃) := by rw [hcomm_evT]
      _ = (evZC.comp evTC).comp φ₃ := (RingHom.comp_assoc _ _ _).symm
  have hcomp_σ₁ : (evC.comp (scaleXHom ((φ₂ t₂) ^ k₁))).comp σ₁ =
      scaleXHom (φ z + (φ t) ^ (k₁ + k₂) * φ w) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [σ₁, liftC, evC, evZC, evTC]
    · simp only [RingHom.comp_apply, σ₁, eval₂RingHom_apply, Polynomial.eval₂_X, map_mul,
        map_add, scaleXHom_C, scaleXHom_X, evC, evZC, evTC, evalRingHom_apply, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, φ₂, φ₁, t₂, t₁, mapRingHom_apply,
        Polynomial.map_C, Polynomial.C_pow, pow_add]
      ring
  have hcomp_σ₀ : (evC.comp (scaleXHom ((φ₂ t₂) ^ k₁))).comp σ₀ = scaleXHom (φ z) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [σ₀, liftC, evC, evZC, evTC]
    · simp only [RingHom.comp_apply, σ₀, eval₂RingHom_apply, Polynomial.eval₂_X, map_mul,
        scaleXHom_C, scaleXHom_X, evC, evZC, evTC, evalRingHom_apply, Polynomial.eval_C,
        Polynomial.eval_X]
      ring
  calc φ₁.mapMatrix M₁
      = (φ₁.comp ev).mapMatrix tildeP := (mapMatrix_comp φ₁ ev tildeP).symm
    _ = (evC.comp φ₃).mapMatrix tildeP := by rw [hcomm_ev]
    _ = evC.mapMatrix (φ₃.mapMatrix tildeP) := mapMatrix_comp evC φ₃ tildeP
    _ = (evC.comp (scaleXHom ((φ₂ t₂) ^ k₁))).mapMatrix P := by
          rw [htildeP_map, ← mapMatrix_comp]
    _ = (scaleXHom (φ z + (φ t) ^ (k₁ + k₂) * φ w)).mapMatrix θ.1 *
          (scaleXHom (φ z)).mapMatrix (θ⁻¹).1 := by
          simp only [P, mapMatrix_mul, ← mapMatrix_comp, hcomp_σ₁, hcomp_σ₀]

end Matrix

end
