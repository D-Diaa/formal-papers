module

public import PaperLib.CategoryTheory.ModularTensorExtension.KacPeterson
public import Mathlib.Data.Finsupp.Basic

/-!
# Quantum $\mathfrak{so}_{2r}$ Weight Lattice, Skew-Derivations, and Lusztig Pairing

Constructs the combinatorial and root-lattice foundations for quantum $\mathfrak{so}_{2r}$
($D_r$) modules at parameter $v(t) = e^{\pi i t}$ ($\zeta(t) = e^{\pi i t / 4}$):

* The doubled weight lattice `SoEvenWt r` ($w = 2\lambda$), simple roots `soEvenSimpleRoot`,
  Cartan pairing `soEvenCartanPair`, symmetric Cartan matrix `soEvenCartanMat`, and $4\rho$
  (`soEvenFourRho`).
* Finite degree-graded word types `Word r ν`, Lusztig skew-derivations `leftDeriv` / `rightDeriv`,
  and the twisted coproduct `rCoprod` with coassociativity, twisted multiplication homomorphism,
  boundary recovery of `leftDeriv` / `rightDeriv`, and reversal identity.
* The symmetric Lusztig bilinear pairing `lusztigPair` with coproduct/append duality, symmetry,
  right-derivation adjointness, and reversal invariance.
-/

@[expose] public section

namespace CategoryTheory

open scoped BigOperators

/-! ### Doubled Weight Lattice, Simple Roots, and Cartan Matrix -/

/-- The doubled weight lattice of $\mathfrak{so}_{2r}$: vectors $w = 2\lambda \in \mathbb{Z}^r$
whose coordinates share a common parity. -/
def soEvenWtLattice (r : ℕ) : AddSubgroup (Fin r → ℤ) where
  carrier := { w | ∀ a b : Fin r, w a % 2 = w b % 2 }
  zero_mem' _ _ := rfl
  add_mem' {w u} hw hu a b := by
    change (w a + u a) % 2 = (w b + u b) % 2
    have h1 := hw a b
    have h2 := hu a b
    omega
  neg_mem' {w} hw a b := by
    change (-w a) % 2 = (-w b) % 2
    have h1 := hw a b
    omega

/-- Elements of the doubled weight lattice of $\mathfrak{so}_{2r}$. -/
abbrev SoEvenWt (r : ℕ) : Type := soEvenWtLattice r

/-- Embed an integrable alcove weight into the doubled weight lattice `SoEvenWt r`. -/
def soEvenAlcoveToWt {r k : ℕ} (w : soEvenAlcove r k) : SoEvenWt r :=
  ⟨w.1, w.2.1⟩

@[simp] lemma soEvenAlcoveToWt_val {r k : ℕ} (w : soEvenAlcove r k) :
    (soEvenAlcoveToWt w).1 = w.1 := rfl

/-- Four times the standard Euclidean inner product on doubled weights:
`soEvenInner4 (2λ) (2μ) = 4 ⟨λ, μ⟩`. -/
def soEvenInner4 {r : ℕ} (w u : Fin r → ℤ) : ℤ :=
  ∑ a : Fin r, w a * u a

lemma soEvenInner4_comm {r : ℕ} (w u : Fin r → ℤ) :
    soEvenInner4 w u = soEvenInner4 u w :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp] lemma soEvenInner4_zero_left {r : ℕ} (u : Fin r → ℤ) :
    soEvenInner4 0 u = 0 := by simp [soEvenInner4]

@[simp] lemma soEvenInner4_zero_right {r : ℕ} (w : Fin r → ℤ) :
    soEvenInner4 w 0 = 0 := by simp [soEvenInner4]

lemma soEvenInner4_add_left {r : ℕ} (w₁ w₂ u : Fin r → ℤ) :
    soEvenInner4 (w₁ + w₂) u = soEvenInner4 w₁ u + soEvenInner4 w₂ u := by
  simp only [soEvenInner4, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma soEvenInner4_add_right {r : ℕ} (w u₁ u₂ : Fin r → ℤ) :
    soEvenInner4 w (u₁ + u₂) = soEvenInner4 w u₁ + soEvenInner4 w u₂ := by
  simp only [soEvenInner4, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma soEvenInner4_neg_left {r : ℕ} (w u : Fin r → ℤ) :
    soEvenInner4 (-w) u = -soEvenInner4 w u := by
  simp only [soEvenInner4, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma soEvenInner4_neg_right {r : ℕ} (w u : Fin r → ℤ) :
    soEvenInner4 w (-u) = -soEvenInner4 w u := by
  simp only [soEvenInner4, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma soEvenInner4_smul_left {r : ℕ} (c : ℤ) (w u : Fin r → ℤ) :
    soEvenInner4 (c • w) u = c * soEvenInner4 w u := by
  simp only [soEvenInner4, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma soEvenInner4_smul_right {r : ℕ} (c : ℤ) (w u : Fin r → ℤ) :
    soEvenInner4 w (c • u) = c * soEvenInner4 w u := by
  rw [soEvenInner4_comm, soEvenInner4_smul_left, soEvenInner4_comm]

/-- Doubled simple roots of $D_r$: $\alpha_i^{\times 2} = 2e_i - 2e_{i+1}$ ($i + 1 < r$) and
$\alpha_{r-1}^{\times 2} = 2e_{r-2} + 2e_{r-1}$. -/
def soEvenSimpleRootVec (r : ℕ) (i : Fin r) (a : Fin r) : ℤ :=
  if i.1 + 1 < r then
    (if a.1 = i.1 then 2 else 0) - (if a.1 = i.1 + 1 then 2 else 0)
  else
    (if a.1 = r - 2 then 2 else 0) + (if a.1 = r - 1 then 2 else 0)

/-- Doubled simple roots as elements of `SoEvenWt r`. -/
def soEvenSimpleRoot (r : ℕ) (i : Fin r) : SoEvenWt r :=
  ⟨soEvenSimpleRootVec r i, fun a b ↦ by
    simp only [soEvenSimpleRootVec]
    split_ifs <;> omega⟩

@[simp] lemma soEvenSimpleRoot_val (r : ℕ) (i : Fin r) :
    (soEvenSimpleRoot r i).1 = soEvenSimpleRootVec r i := rfl

/-- Exact Cartan pairing $\langle \lambda, \alpha_i \rangle \in \mathbb{Z}$ for a doubled weight
$w = 2\lambda \in \mathrm{SoEvenWt}\ r$. -/
def soEvenCartanPair (r : ℕ) (w : SoEvenWt r) (i : Fin r) : ℤ :=
  if h : i.1 + 1 < r then
    (w.1 i - w.1 ⟨i.1 + 1, h⟩) / 2
  else if h2 : 2 ≤ r then
    (w.1 ⟨r - 2, by omega⟩ + w.1 ⟨r - 1, by omega⟩) / 2
  else 0

@[simp] lemma soEvenCartanPair_zero (r : ℕ) (i : Fin r) :
    soEvenCartanPair r 0 i = 0 := by
  simp only [soEvenCartanPair, ZeroMemClass.coe_zero, Pi.zero_apply]
  split_ifs <;> simp

lemma soEvenCartanPair_add (r : ℕ) (w u : SoEvenWt r) (i : Fin r) :
    soEvenCartanPair r (w + u) i = soEvenCartanPair r w i + soEvenCartanPair r u i := by
  simp only [soEvenCartanPair, AddSubgroup.coe_add, Pi.add_apply]
  split_ifs with h h2
  · have hw := w.2 i ⟨i.1 + 1, h⟩
    have hu := u.2 i ⟨i.1 + 1, h⟩
    omega
  · have hw := w.2 ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩
    have hu := u.2 ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩
    omega
  · simp

lemma soEvenCartanPair_neg (r : ℕ) (w : SoEvenWt r) (i : Fin r) :
    soEvenCartanPair r (-w) i = -soEvenCartanPair r w i := by
  have h := soEvenCartanPair_add r w (-w) i
  rw [add_neg_cancel, soEvenCartanPair_zero] at h
  omega

lemma soEvenCartanPair_sub (r : ℕ) (w u : SoEvenWt r) (i : Fin r) :
    soEvenCartanPair r (w - u) i = soEvenCartanPair r w i - soEvenCartanPair r u i := by
  rw [sub_eq_add_neg, soEvenCartanPair_add, soEvenCartanPair_neg, sub_eq_add_neg]

lemma soEvenCartanPair_zsmul (r : ℕ) (c : ℤ) (w : SoEvenWt r) (i : Fin r) :
    soEvenCartanPair r (c • w) i = c * soEvenCartanPair r w i := by
  induction c using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_zsmul, one_zsmul, soEvenCartanPair_add, ih]; ring
  | pred n ih =>
    rw [sub_zsmul, one_zsmul, sub_eq_add_neg, soEvenCartanPair_add, soEvenCartanPair_neg, ih]
    ring

lemma soEvenCartanPair_sum {r : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SoEvenWt r) (i : Fin r) :
    soEvenCartanPair r (∑ a ∈ s, f a) i = ∑ a ∈ s, soEvenCartanPair r (f a) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, soEvenCartanPair_add, ih]

/-- Pairing a doubled weight with a doubled simple root equals `4 * soEvenCartanPair`. -/
theorem soEvenInner4_simpleRoot {r : ℕ} (hr : 2 ≤ r) (w : SoEvenWt r) (i : Fin r) :
    soEvenInner4 w.1 (soEvenSimpleRoot r i).1 = 4 * soEvenCartanPair r w i := by
  simp only [soEvenInner4, soEvenSimpleRoot_val, soEvenSimpleRootVec, soEvenCartanPair]
  by_cases h : i.1 + 1 < r
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    have hsum : ∑ a : Fin r,
        w.1 a * ((if a.1 = i.1 then (2 : ℤ) else 0) - (if a.1 = i.1 + 1 then 2 else 0)) =
        2 * (w.1 i - w.1 ⟨i.1 + 1, h⟩) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
      have h1 : (∑ a : Fin r, if a.1 = i.1 then w.1 a * 2 else 0) = w.1 i * 2 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hbi; simp [Fin.ext_iff.not.mp hbi]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have h2 : (∑ a : Fin r, if a.1 = i.1 + 1 then w.1 a * 2 else 0) =
          w.1 ⟨i.1 + 1, h⟩ * 2 := by
        rw [Finset.sum_eq_single ⟨i.1 + 1, h⟩]
        · simp
        · intro b _ hb
          have hne : b.1 ≠ i.1 + 1 := fun h' ↦ hb (Fin.ext h')
          simp [hne]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      rw [h1, h2]; ring
    rw [hsum]
    have hw := w.2 i ⟨i.1 + 1, h⟩
    omega
  · simp only [h, ↓reduceIte, ↓reduceDIte, hr]
    have hsum : ∑ a : Fin r,
        w.1 a * ((if a.1 = r - 2 then (2 : ℤ) else 0) + (if a.1 = r - 1 then 2 else 0)) =
        2 * (w.1 ⟨r - 2, by omega⟩ + w.1 ⟨r - 1, by omega⟩) := by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
      have h1 : (∑ a : Fin r, if a.1 = r - 2 then w.1 a * 2 else 0) =
          w.1 ⟨r - 2, by omega⟩ * 2 := by
        rw [Finset.sum_eq_single ⟨r - 2, by omega⟩]
        · simp
        · intro b _ hb
          have hne : b.1 ≠ r - 2 := fun h' ↦ hb (Fin.ext h')
          simp [hne]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      have h2 : (∑ a : Fin r, if a.1 = r - 1 then w.1 a * 2 else 0) =
          w.1 ⟨r - 1, by omega⟩ * 2 := by
        rw [Finset.sum_eq_single ⟨r - 1, by omega⟩]
        · simp
        · intro b _ hb
          have hne : b.1 ≠ r - 1 := fun h' ↦ hb (Fin.ext h')
          simp [hne]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      rw [h1, h2]; ring
    rw [hsum]
    have hw := w.2 ⟨r - 2, by omega⟩ ⟨r - 1, by omega⟩
    omega

/-- Cartan matrix of type $D_r$: `A i j = ⟨α_j, α_i⟩`. -/
def soEvenCartanMat (r : ℕ) (i j : Fin r) : ℤ :=
  soEvenCartanPair r (soEvenSimpleRoot r j) i

theorem soEvenInner4_simpleRoot_simpleRoot {r : ℕ} (hr : 2 ≤ r) (i j : Fin r) :
    soEvenInner4 (soEvenSimpleRoot r i).1 (soEvenSimpleRoot r j).1 =
      4 * soEvenCartanMat r j i :=
  soEvenInner4_simpleRoot hr (soEvenSimpleRoot r i) j

/-- The $D_r$ Cartan matrix is symmetric for every `r : ℕ`. -/
theorem soEvenCartanMat_symm (r : ℕ) (i j : Fin r) :
    soEvenCartanMat r i j = soEvenCartanMat r j i := by
  by_cases hr : 2 ≤ r
  · have h1 := soEvenInner4_simpleRoot_simpleRoot hr i j
    have h2 := soEvenInner4_simpleRoot_simpleRoot hr j i
    rw [soEvenInner4_comm] at h1
    omega
  · have hij : i = j := Fin.ext (by omega)
    rw [hij]

/-- Diagonal entries of `soEvenCartanMat` equal `2` whenever `2 ≤ r`. -/
theorem soEvenCartanMat_diag {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    soEvenCartanMat r i i = 2 := by
  simp only [soEvenCartanMat, soEvenCartanPair, soEvenSimpleRoot_val, soEvenSimpleRootVec]
  by_cases h : i.1 + 1 < r
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    have hne : i.1 + 1 ≠ i.1 := by omega
    have hne' : i.1 ≠ i.1 + 1 := by omega
    simp only [hne, hne', ↓reduceIte]
    norm_num
  · simp only [h, ↓reduceIte, ↓reduceDIte, hr]
    have hne : r - 2 ≠ r - 1 := by omega
    have hne' : r - 1 ≠ r - 2 := by omega
    simp only [hne, hne', ↓reduceIte]
    norm_num

/-- The doubled $2\rho$ weight $4\rho$ with $a$-th entry $4(r - 1 - a)$. -/
def soEvenFourRho (r : ℕ) : SoEvenWt r :=
  ⟨fun a ↦ 4 * ((r : ℤ) - 1 - (a.1 : ℤ)), fun a b ↦ by
    change (4 * ((r : ℤ) - 1 - (a.1 : ℤ))) % 2 = (4 * ((r : ℤ) - 1 - (b.1 : ℤ))) % 2
    omega⟩

@[simp] lemma soEvenFourRho_val (r : ℕ) (a : Fin r) :
    (soEvenFourRho r).1 a = 4 * ((r : ℤ) - 1 - (a.1 : ℤ)) := rfl

/-- The Cartan pairing of $4\rho$ with every simple root is `2`. -/
theorem soEvenCartanPair_fourRho {r : ℕ} (hr : 2 ≤ r) (i : Fin r) :
    soEvenCartanPair r (soEvenFourRho r) i = 2 := by
  simp only [soEvenCartanPair, soEvenFourRho_val]
  by_cases h : i.1 + 1 < r
  · simp only [h, ↓reduceDIte]
    push_cast; omega
  · simp only [h, ↓reduceDIte, hr]
    have h1 : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by omega
    have h2 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    rw [h1, h2]; omega

/-! ### Quantum Parameters $\zeta(t) = e^{\pi i t / 4}$ and $v(t) = e^{\pi i t}$ -/

/-- Fourth root of the quantum parameter: $\zeta(t) = e^{\pi i t / 4}$. -/
noncomputable def qZeta (t : ℝ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (t : ℂ) / 4)

/-- Quantum parameter $v(t) = e^{\pi i t} = \zeta(t)^4$. -/
noncomputable def qParam (t : ℝ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (t : ℂ))

/-- Denominator $v(t) - v(t)^{-1}$ appearing in quantum commutators and Lusztig's form. -/
noncomputable def qDiff (t : ℝ) : ℂ :=
  qParam t - (qParam t)⁻¹

lemma qZeta_ne_zero (t : ℝ) : qZeta t ≠ 0 := Complex.exp_ne_zero _

lemma qParam_ne_zero (t : ℝ) : qParam t ≠ 0 := Complex.exp_ne_zero _

@[simp] lemma qZeta_zero : qZeta 0 = 1 := by simp [qZeta]

@[simp] lemma qParam_zero : qParam 0 = 1 := by simp [qParam]

@[simp] lemma qDiff_zero : qDiff 0 = 0 := by simp [qDiff]

lemma qZeta_zpow_four_mul (t : ℝ) (n : ℤ) : qZeta t ^ (4 * n) = qParam t ^ n := by
  rw [qZeta, qParam, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
  congr 1; push_cast; ring

lemma qZeta_pow_four (t : ℝ) : qZeta t ^ 4 = qParam t := by
  have h := qZeta_zpow_four_mul t 1
  simpa using h

lemma qParam_inv (t : ℝ) : (qParam t)⁻¹ = qParam (-t) := by
  rw [qParam, qParam, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma qZeta_inv (t : ℝ) : (qZeta t)⁻¹ = qZeta (-t) := by
  rw [qZeta, qZeta, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma qParam_zpow_eq_exp (t : ℝ) (n : ℤ) :
    qParam t ^ n = Complex.exp ((n : ℂ) * Real.pi * Complex.I * (t : ℂ)) := by
  rw [qParam, ← Complex.exp_int_mul]; congr 1; ring

lemma qZeta_zpow_eq_exp (t : ℝ) (n : ℤ) :
    qZeta t ^ n = Complex.exp ((n : ℂ) * Real.pi * Complex.I * (t : ℂ) / 4) := by
  rw [qZeta, ← Complex.exp_int_mul]; congr 1; ring

lemma qParam_zpow_sub_inv_eq_sin (t : ℝ) (n : ℤ) :
    qParam t ^ n - qParam t ^ (-n) =
      2 * Complex.I * (Real.sin ((n : ℝ) * Real.pi * t) : ℂ) := by
  rw [qParam_zpow_eq_exp, qParam_zpow_eq_exp, Complex.ofReal_sin, Complex.sin]
  push_cast
  have h1 : (n : ℂ) * Real.pi * Complex.I * (t : ℂ) =
      (n : ℂ) * Real.pi * (t : ℂ) * Complex.I := by ring
  have h2 : -(n : ℂ) * Real.pi * Complex.I * (t : ℂ) =
      -((n : ℂ) * Real.pi * (t : ℂ) * Complex.I) := by ring
  rw [h1, h2]
  have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp [hI]
  rw [Complex.I_sq]; ring

lemma qDiff_eq_two_I_sin (t : ℝ) :
    qDiff t = 2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
  have h := qParam_zpow_sub_inv_eq_sin t 1
  simp only [zpow_one, zpow_neg_one, Int.cast_one, one_mul] at h
  exact h

lemma qParam_zpow_sub_inv_ne_zero {t : ℝ} {n : ℕ} (hn : 0 < n)
    (ht0 : 0 < t) (htn : (n : ℝ) * t < 1) :
    qParam t ^ (n : ℤ) - qParam t ^ (-(n : ℤ)) ≠ 0 := by
  rw [qParam_zpow_sub_inv_eq_sin]
  have hpos : 0 < Real.sin ((n : ℝ) * Real.pi * t) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · calc (n : ℝ) * Real.pi * t = ((n : ℝ) * t) * Real.pi := by ring
        _ < 1 * Real.pi := mul_lt_mul_of_pos_right htn Real.pi_pos
        _ = Real.pi := one_mul _
  simp only [Int.cast_natCast, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.I_ne_zero,
    or_self, Complex.ofReal_eq_zero, false_or]
  exact ne_of_gt hpos

lemma qDiff_ne_zero_of_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : qDiff t ≠ 0 := by
  have h := qParam_zpow_sub_inv_ne_zero (t := t) (n := 1) Nat.one_pos ht0 (by simpa using ht1)
  simpa [qDiff] using h

/-! ### Degree-Graded Words, Root Pairing, and Finite Enumeration -/

/-- Root-degree vector of a word in simple root generators: `wordDeg w i = w.count i`. -/
def wordDeg {r : ℕ} (w : List (Fin r)) (i : Fin r) : ℕ :=
  w.count i

@[simp] lemma wordDeg_nil (r : ℕ) : wordDeg ([] : List (Fin r)) = 0 := rfl

@[simp] lemma wordDeg_cons {r : ℕ} (i : Fin r) (xs : List (Fin r)) :
    wordDeg (i :: xs) = Pi.single i 1 + wordDeg xs := by
  ext j
  simp only [wordDeg, List.count_cons, Pi.add_apply, Pi.single_apply, beq_iff_eq]
  split_ifs with h1 h2 h2 <;> omega

lemma wordDeg_singleton {r : ℕ} (i : Fin r) :
    wordDeg [i] = Pi.single i 1 := by
  simp

@[simp] lemma wordDeg_append {r : ℕ} (x y : List (Fin r)) :
    wordDeg (x ++ y) = wordDeg x + wordDeg y := by
  ext j
  simp [wordDeg, List.count_append]

@[simp] lemma wordDeg_reverse {r : ℕ} (x : List (Fin r)) :
    wordDeg x.reverse = wordDeg x := by
  ext j
  simp [wordDeg, List.count_reverse]

lemma length_eq_sum_wordDeg {r : ℕ} (w : List (Fin r)) :
    w.length = ∑ i : Fin r, wordDeg w i := by
  induction w with
  | nil => simp
  | cons i xs ih =>
    simp only [List.length_cons, wordDeg_cons, Pi.add_apply, Finset.sum_add_distrib,
      Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, ih]
    omega

/-- Weight in `SoEvenWt r` associated to a root-degree vector `ν : Fin r → ℕ`. -/
def degWt (r : ℕ) (ν : Fin r → ℕ) : SoEvenWt r :=
  ∑ i : Fin r, (ν i : ℤ) • soEvenSimpleRoot r i

@[simp] lemma degWt_zero (r : ℕ) : degWt r 0 = 0 := by simp [degWt]

lemma degWt_add (r : ℕ) (ν₁ ν₂ : Fin r → ℕ) :
    degWt r (ν₁ + ν₂) = degWt r ν₁ + degWt r ν₂ := by
  simp only [degWt, Pi.add_apply, Nat.cast_add, add_zsmul, Finset.sum_add_distrib]

@[simp] lemma degWt_single (r : ℕ) (i : Fin r) :
    degWt r (Pi.single i 1) = soEvenSimpleRoot r i := by
  simp only [degWt]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Symmetric Cartan pairing on root-degree vectors. -/
def degPair (r : ℕ) (ν₁ ν₂ : Fin r → ℕ) : ℤ :=
  ∑ i : Fin r, ∑ j : Fin r, (ν₁ i : ℤ) * (ν₂ j : ℤ) * soEvenCartanMat r i j

lemma degPair_symm (r : ℕ) (ν₁ ν₂ : Fin r → ℕ) :
    degPair r ν₁ ν₂ = degPair r ν₂ ν₁ := by
  simp only [degPair]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [soEvenCartanMat_symm]; ring

@[simp] lemma degPair_zero_left (r : ℕ) (ν : Fin r → ℕ) : degPair r 0 ν = 0 := by
  simp [degPair]

@[simp] lemma degPair_zero_right (r : ℕ) (ν : Fin r → ℕ) : degPair r ν 0 = 0 := by
  simp [degPair]

lemma degPair_add_left (r : ℕ) (ν₁ ν₂ ν₃ : Fin r → ℕ) :
    degPair r (ν₁ + ν₂) ν₃ = degPair r ν₁ ν₃ + degPair r ν₂ ν₃ := by
  simp only [degPair, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

lemma degPair_add_right (r : ℕ) (ν₁ ν₂ ν₃ : Fin r → ℕ) :
    degPair r ν₁ (ν₂ + ν₃) = degPair r ν₁ ν₂ + degPair r ν₁ ν₃ := by
  rw [degPair_symm, degPair_add_left, degPair_symm, degPair_symm r ν₃]

lemma degPair_single_left (r : ℕ) (i : Fin r) (ν : Fin r → ℕ) :
    degPair r (Pi.single i 1) ν = ∑ j : Fin r, (ν j : ℤ) * soEvenCartanMat r i j := by
  simp only [degPair]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ hai; simp [Pi.single_eq_of_ne hai]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma degPair_single_right (r : ℕ) (ν : Fin r → ℕ) (i : Fin r) :
    degPair r ν (Pi.single i 1) = ∑ j : Fin r, (ν j : ℤ) * soEvenCartanMat r i j := by
  rw [degPair_symm, degPair_single_left]

lemma degPair_single_single (r : ℕ) (i j : Fin r) :
    degPair r (Pi.single i 1) (Pi.single j 1) = soEvenCartanMat r i j := by
  rw [degPair_single_left, Finset.sum_eq_single j]
  · simp
  · intro a _ haj; simp [Pi.single_eq_of_ne haj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

lemma soEvenCartanPair_degWt (r : ℕ) (ν : Fin r → ℕ) (i : Fin r) :
    soEvenCartanPair r (degWt r ν) i = degPair r (Pi.single i 1) ν := by
  rw [degWt, soEvenCartanPair_sum, degPair_single_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [soEvenCartanPair_zsmul, soEvenCartanMat]

lemma soEvenInner4_degWt {r : ℕ} (hr : 2 ≤ r) (w : SoEvenWt r) (ν : Fin r → ℕ) :
    soEvenInner4 w.1 (degWt r ν).1 = 4 * ∑ i : Fin r, (ν i : ℤ) * soEvenCartanPair r w i := by
  have hcoe : (degWt r ν).1 = ∑ i : Fin r, (ν i : ℤ) • (soEvenSimpleRoot r i).1 := by
    change (soEvenWtLattice r).subtype (degWt r ν) = _
    rw [degWt, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact AddSubgroup.coe_zsmul _ _ _
  rw [hcoe]
  have hlin : ∀ s : Finset (Fin r),
      soEvenInner4 w.1 (∑ i ∈ s, (ν i : ℤ) • (soEvenSimpleRoot r i).1) =
        4 * ∑ i ∈ s, (ν i : ℤ) * soEvenCartanPair r w i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, soEvenInner4_add_right, ih,
        soEvenInner4_smul_right, soEvenInner4_simpleRoot hr]
      ring
  exact hlin Finset.univ

/-- The finite type of words in `List (Fin r)` of exact root-degree `ν`. -/
abbrev Word (r : ℕ) (ν : Fin r → ℕ) : Type :=
  { w : List (Fin r) // wordDeg w = ν }

/-- Empty word as the unique element of `Word r 0`. -/
def nilWord (r : ℕ) : Word r 0 := ⟨[], wordDeg_nil r⟩

@[simp] lemma nilWord_val (r : ℕ) : (nilWord r).1 = [] := rfl

/-- Singleton word `[i]` as the unique element of `Word r (Pi.single i 1)`. -/
def singletonWord {r : ℕ} (i : Fin r) : Word r (Pi.single i 1) :=
  ⟨[i], wordDeg_singleton i⟩

@[simp] lemma singletonWord_val {r : ℕ} (i : Fin r) : (singletonWord i).1 = [i] := rfl

/-- Reversal of a degree-`ν` word. -/
def reverseWord {r : ℕ} {ν : Fin r → ℕ} (w : Word r ν) : Word r ν :=
  ⟨w.1.reverse, by rw [wordDeg_reverse, w.2]⟩

@[simp] lemma reverseWord_val {r : ℕ} {ν : Fin r → ℕ} (w : Word r ν) :
    (reverseWord w).1 = w.1.reverse := rfl

@[simp] lemma reverseWord_reverseWord {r : ℕ} {ν : Fin r → ℕ} (w : Word r ν) :
    reverseWord (reverseWord w) = w :=
  Subtype.ext (List.reverse_reverse w.1)

/-- Finite enumeration of `Word r ν` via `Fin (∑ i, ν i) → Fin r`. -/
noncomputable instance instFintypeWord (r : ℕ) (ν : Fin r → ℕ) : Fintype (Word r ν) := by
  let n := ∑ i : Fin r, ν i
  let f : Word r ν → (Fin n → Fin r) := fun w k ↦
    w.1.get (k.cast (by rw [length_eq_sum_wordDeg, w.2]))
  have hf : Function.Injective f := by
    intro w₁ w₂ h
    apply Subtype.ext
    have hlen : w₁.1.length = w₂.1.length := by
      rw [length_eq_sum_wordDeg, w₁.2, length_eq_sum_wordDeg, w₂.2]
    refine List.ext_get hlen fun k hk₁ hk₂ ↦ ?_
    have hk : k < n := by rwa [length_eq_sum_wordDeg, w₁.2] at hk₁
    have := congrFun h ⟨k, hk⟩
    simpa [f] using this
  exact Fintype.ofInjective f hf

lemma word_zero_eq_nil {r : ℕ} (w : Word r 0) : w = nilWord r := by
  apply Subtype.ext
  have hlen : w.1.length = 0 := by rw [length_eq_sum_wordDeg, w.2]; simp
  exact List.eq_nil_of_length_eq_zero hlen

lemma word_single_eq_singleton {r : ℕ} (i : Fin r) (w : Word r (Pi.single i 1)) :
    w = singletonWord i := by
  apply Subtype.ext
  have hlen : w.1.length = 1 := by
    rw [length_eq_sum_wordDeg, w.2]
    simp
  rcases List.length_eq_one_iff.mp hlen with ⟨j, hj⟩
  have hcnt : wordDeg w.1 i = 1 := by rw [w.2]; simp
  rw [hj, wordDeg_singleton] at hcnt
  have hij : j = i := by
    by_contra hne
    have h0 : (Pi.single j (1 : ℕ) : Fin r → ℕ) i = 0 := by
      simp [Ne.symm hne]
    rw [h0] at hcnt
    omega
  rw [hj, hij, singletonWord_val]

/-! ### Lusztig Skew-Derivations and Twisted Coproduct `rCoprod` -/

/-- Left skew-derivation $l_i$ on words in the free algebra, satisfying
$l_i(x y) = l_i(x) y + v^{-\langle \mathrm{wt}(x), \alpha_i \rangle} x l_i(y)$. -/
noncomputable def leftDeriv (r : ℕ) (t : ℝ) (i : Fin r) :
    List (Fin r) → (List (Fin r) →₀ ℂ)
  | [] => 0
  | j :: xs =>
    (if j = i then Finsupp.single xs 1 else 0) +
      (qParam t ^ (-soEvenCartanMat r i j)) •
        (leftDeriv r t i xs).mapDomain (j :: ·)

/-- Right skew-derivation $r_i$ on words in the free algebra, satisfying
$r_i(x y) = x r_i(y) + v^{-\langle \mathrm{wt}(y), \alpha_i \rangle} r_i(x) y$. -/
noncomputable def rightDeriv (r : ℕ) (t : ℝ) (i : Fin r) :
    List (Fin r) → (List (Fin r) →₀ ℂ)
  | [] => 0
  | j :: xs =>
    (rightDeriv r t i xs).mapDomain (j :: ·) +
      if j = i then
        Finsupp.single xs (qParam t ^ (-degPair r (wordDeg xs) (Pi.single i 1)))
      else 0

@[simp] lemma leftDeriv_nil (r : ℕ) (t : ℝ) (i : Fin r) :
    leftDeriv r t i [] = 0 := rfl

lemma leftDeriv_cons (r : ℕ) (t : ℝ) (i j : Fin r) (xs : List (Fin r)) :
    leftDeriv r t i (j :: xs) =
      (if j = i then Finsupp.single xs 1 else 0) +
        (qParam t ^ (-soEvenCartanMat r i j)) •
          (leftDeriv r t i xs).mapDomain (j :: ·) := rfl

@[simp] lemma rightDeriv_nil (r : ℕ) (t : ℝ) (i : Fin r) :
    rightDeriv r t i [] = 0 := rfl

lemma rightDeriv_cons (r : ℕ) (t : ℝ) (i j : Fin r) (xs : List (Fin r)) :
    rightDeriv r t i (j :: xs) =
      (rightDeriv r t i xs).mapDomain (j :: ·) +
        if j = i then
          Finsupp.single xs (qParam t ^ (-degPair r (wordDeg xs) (Pi.single i 1)))
        else 0 := rfl

lemma leftDeriv_singleton (r : ℕ) (t : ℝ) (i j : Fin r) :
    leftDeriv r t i [j] = if j = i then Finsupp.single [] 1 else 0 := by
  simp [leftDeriv]

lemma rightDeriv_singleton (r : ℕ) (t : ℝ) (i j : Fin r) :
    rightDeriv r t i [j] = if j = i then Finsupp.single [] 1 else 0 := by
  simp [rightDeriv]

lemma leftDeriv_support_deg {r : ℕ} {t : ℝ} {i : Fin r} {w y : List (Fin r)}
    (hy : y ∈ (leftDeriv r t i w).support) :
    Pi.single i 1 + wordDeg y = wordDeg w := by
  induction w generalizing y with
  | nil => simp [leftDeriv] at hy
  | cons j xs ih =>
    simp only [leftDeriv] at hy
    rcases Finset.mem_union.mp (Finsupp.support_add hy) with h1 | h2
    · split_ifs at h1 with hji
      · have hy' := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
        subst hji; subst hy'; simp
      · simp at h1
    · have h3 := Finsupp.support_smul h2
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support h3) with ⟨y', hy', rfl⟩
      have hih := ih hy'
      simp only [wordDeg_cons]
      rw [← hih]
      abel

lemma rightDeriv_support_deg {r : ℕ} {t : ℝ} {i : Fin r} {w y : List (Fin r)}
    (hy : y ∈ (rightDeriv r t i w).support) :
    Pi.single i 1 + wordDeg y = wordDeg w := by
  induction w generalizing y with
  | nil => simp [rightDeriv] at hy
  | cons j xs ih =>
    simp only [rightDeriv] at hy
    rcases Finset.mem_union.mp (Finsupp.support_add hy) with h1 | h2
    · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨y', hy', rfl⟩
      have hih := ih hy'
      simp only [wordDeg_cons]
      rw [← hih]
      abel
    · split_ifs at h2 with hji
      · have hy' := Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
        subst hji; subst hy'; simp
      · simp at h2

lemma leftDeriv_length {r : ℕ} {t : ℝ} {i : Fin r} {w y : List (Fin r)}
    (hy : y ∈ (leftDeriv r t i w).support) :
    y.length + 1 = w.length := by
  have h := leftDeriv_support_deg hy
  have h1 := length_eq_sum_wordDeg y
  have h2 := length_eq_sum_wordDeg w
  rw [← h] at h2
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
    ↓reduceIte] at h2
  omega

/-- Lusztig twisted coproduct $r : \mathbf{f} \to \mathbf{f} \otimes \mathbf{f}$ on words. -/
noncomputable def rCoprod (r : ℕ) (t : ℝ) :
    List (Fin r) → ((List (Fin r) × List (Fin r)) →₀ ℂ)
  | [] => Finsupp.single ([], []) 1
  | j :: xs =>
    (rCoprod r t xs).sum fun p c ↦
      Finsupp.single (j :: p.1, p.2) c +
        Finsupp.single (p.1, j :: p.2)
          (c * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg p.1)))

@[simp] lemma rCoprod_nil (r : ℕ) (t : ℝ) :
    rCoprod r t [] = Finsupp.single ([], []) 1 := rfl

lemma rCoprod_cons (r : ℕ) (t : ℝ) (j : Fin r) (xs : List (Fin r)) :
    rCoprod r t (j :: xs) =
      (rCoprod r t xs).sum fun p c ↦
        Finsupp.single (j :: p.1, p.2) c +
          Finsupp.single (p.1, j :: p.2)
            (c * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg p.1))) := rfl

lemma rCoprod_support_deg {r : ℕ} {t : ℝ} {w a b : List (Fin r)}
    (h : (a, b) ∈ (rCoprod r t w).support) :
    wordDeg a + wordDeg b = wordDeg w := by
  induction w generalizing a b with
  | nil =>
    simp only [rCoprod] at h
    have hab := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
    cases hab; simp
  | cons j xs ih =>
    simp only [rCoprod] at h
    rcases Finset.mem_biUnion.mp (Finsupp.support_sum h) with ⟨⟨p₁, p₂⟩, hp, hmem⟩
    have hpdeg := ih hp
    rcases Finset.mem_union.mp (Finsupp.support_add hmem) with h1 | h2
    · have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
      cases heq
      simp only [wordDeg_cons, ← hpdeg]; abel
    · have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
      cases heq
      simp only [wordDeg_cons, ← hpdeg]; abel

/-- Twisted multiplication on pairs of words corresponding to the algebra structure on
$\mathbf{f} \otimes \mathbf{f}$. -/
noncomputable def twMul (r : ℕ) (t : ℝ)
    (f g : (List (Fin r) × List (Fin r)) →₀ ℂ) :
    (List (Fin r) × List (Fin r)) →₀ ℂ :=
  f.sum fun p c₁ ↦ g.sum fun q c₂ ↦
    Finsupp.single (p.1 ++ q.1, p.2 ++ q.2)
      (c₁ * c₂ * qParam t ^ (-degPair r (wordDeg p.2) (wordDeg q.1)))

lemma twMul_single_left (r : ℕ) (t : ℝ) (p : List (Fin r) × List (Fin r)) (c₁ : ℂ)
    (g : (List (Fin r) × List (Fin r)) →₀ ℂ) :
    twMul r t (Finsupp.single p c₁) g =
      g.sum fun q c₂ ↦
        Finsupp.single (p.1 ++ q.1, p.2 ++ q.2)
          (c₁ * c₂ * qParam t ^ (-degPair r (wordDeg p.2) (wordDeg q.1))) := by
  simp only [twMul]
  rw [Finsupp.sum_single_index]
  simp

/-- `rCoprod` is an algebra homomorphism into the twisted tensor square. -/
theorem rCoprod_append (r : ℕ) (t : ℝ) (x y : List (Fin r)) :
    rCoprod r t (x ++ y) = twMul r t (rCoprod r t x) (rCoprod r t y) := by
  induction x with
  | nil =>
    simp only [List.nil_append, rCoprod_nil, twMul_single_left, wordDeg_nil, degPair_zero_left,
      neg_zero, zpow_zero, one_mul, mul_one]
    exact (Finsupp.sum_single (rCoprod r t y)).symm
  | cons j xs ih =>
    simp only [List.cons_append, rCoprod, ih, twMul]
    rw [Finsupp.sum_sum_index]
    · have hadd : ∀ (a : List (Fin r) × List (Fin r)) (b₁ b₂ : ℂ),
          (Finsupp.single (j :: a.1, a.2) (b₁ + b₂) +
            Finsupp.single (a.1, j :: a.2)
              ((b₁ + b₂) * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg a.1)))) =
          (Finsupp.single (j :: a.1, a.2) b₁ +
            Finsupp.single (a.1, j :: a.2)
              (b₁ * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg a.1)))) +
          (Finsupp.single (j :: a.1, a.2) b₂ +
            Finsupp.single (a.1, j :: a.2)
              (b₂ * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg a.1)))) := by
        intro a b₁ b₂; simp only [add_mul, Finsupp.single_add]; abel
      rw [Finsupp.sum_sum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun q _ ↦ by rw [← Finsupp.single_add]; congr 1; ring)]
      refine Finsupp.sum_congr fun p _ ↦ ?_
      rw [Finsupp.sum_sum_index (fun _ ↦ by simp) hadd]
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun q _ ↦ by rw [← Finsupp.single_add]; congr 1; ring)]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun q _ ↦ ?_
      rw [Finsupp.sum_single_index (by simp)]
      simp only [List.cons_append, wordDeg_append, wordDeg_cons, degPair_add_right,
        degPair_add_left, neg_add, zpow_add₀ (qParam_ne_zero t)]
      congr 1
      · congr 1; ring
    · intro _; simp
    · intro a b₁ b₂
      simp only [add_mul, Finsupp.single_add]; abel

/-- Left-iterated triple coproduct `(rCoprod ⊗ id) ∘ rCoprod`. -/
noncomputable def rCoprodL (r : ℕ) (t : ℝ) (w : List (Fin r)) :
    (List (Fin r) × List (Fin r) × List (Fin r)) →₀ ℂ :=
  (rCoprod r t w).sum fun p c₁ ↦
    (rCoprod r t p.1).sum fun q c₂ ↦
      Finsupp.single (q.1, q.2, p.2) (c₁ * c₂)

/-- Right-iterated triple coproduct `(id ⊗ rCoprod) ∘ rCoprod`. -/
noncomputable def rCoprodR (r : ℕ) (t : ℝ) (w : List (Fin r)) :
    (List (Fin r) × List (Fin r) × List (Fin r)) →₀ ℂ :=
  (rCoprod r t w).sum fun p c₁ ↦
    (rCoprod r t p.2).sum fun q c₂ ↦
      Finsupp.single (p.1, q.1, q.2) (c₁ * c₂)

/-- Coassociativity of `rCoprod`: `(rCoprod ⊗ id) ∘ rCoprod = (id ⊗ rCoprod) ∘ rCoprod`. -/
theorem rCoprod_coassoc (r : ℕ) (t : ℝ) (w : List (Fin r)) :
    rCoprodL r t w = rCoprodR r t w := by
  have hstep_add : ∀ (j : Fin r) (u : List (Fin r) × List (Fin r) × List (Fin r)) (b₁ b₂ : ℂ),
      (Finsupp.single (j :: u.1, u.2.1, u.2.2) (b₁ + b₂) +
        Finsupp.single (u.1, j :: u.2.1, u.2.2)
          ((b₁ + b₂) * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg u.1))) +
        Finsupp.single (u.1, u.2.1, j :: u.2.2)
          ((b₁ + b₂) * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg u.1 + wordDeg u.2.1)))) =
      (Finsupp.single (j :: u.1, u.2.1, u.2.2) b₁ +
        Finsupp.single (u.1, j :: u.2.1, u.2.2)
          (b₁ * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg u.1))) +
        Finsupp.single (u.1, u.2.1, j :: u.2.2)
          (b₁ * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg u.1 + wordDeg u.2.1)))) +
      (Finsupp.single (j :: u.1, u.2.1, u.2.2) b₂ +
        Finsupp.single (u.1, j :: u.2.1, u.2.2)
          (b₂ * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg u.1))) +
        Finsupp.single (u.1, u.2.1, j :: u.2.2)
          (b₂ * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg u.1 + wordDeg u.2.1)))) := by
    intro j u b₁ b₂; simp only [add_mul, Finsupp.single_add]; abel
  induction w with
  | nil =>
    simp [rCoprodL, rCoprodR, rCoprod]
  | cons j xs ih =>
    have hstepL : rCoprodL r t (j :: xs) =
        (rCoprodL r t xs).sum fun u c ↦
          Finsupp.single (j :: u.1, u.2.1, u.2.2) c +
          Finsupp.single (u.1, j :: u.2.1, u.2.2)
            (c * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg u.1))) +
          Finsupp.single (u.1, u.2.1, j :: u.2.2)
            (c * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg u.1 + wordDeg u.2.1))) := by
      simp only [rCoprodL]
      rw [rCoprod, Finsupp.sum_sum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun q _ ↦ by rw [← Finsupp.single_add]; congr 1; ring)]
      rw [Finsupp.sum_sum_index (fun _ ↦ by simp) (hstep_add j)]
      refine Finsupp.sum_congr fun p _ ↦ ?_
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun q _ ↦ by rw [← Finsupp.single_add]; congr 1; ring)]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      rw [Finsupp.sum_sum_index (fun _ ↦ by simp) (hstep_add j)]
      dsimp only
      rw [rCoprod, Finsupp.sum_sum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by
        simp only [mul_add, Finsupp.single_add])]
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun q hq ↦ ?_
      have hqdeg := rCoprod_support_deg hq
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
        simp only [mul_add, Finsupp.single_add])]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]
      rw [hqdeg]
      congr 1
      · congr 1; congr 1; ring
      · congr 1; ring
    have hstepR : rCoprodR r t (j :: xs) =
        (rCoprodR r t xs).sum fun u c ↦
          Finsupp.single (j :: u.1, u.2.1, u.2.2) c +
          Finsupp.single (u.1, j :: u.2.1, u.2.2)
            (c * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg u.1))) +
          Finsupp.single (u.1, u.2.1, j :: u.2.2)
            (c * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg u.1 + wordDeg u.2.1))) := by
      simp only [rCoprodR]
      rw [rCoprod, Finsupp.sum_sum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun q _ ↦ by rw [← Finsupp.single_add]; congr 1; ring)]
      rw [Finsupp.sum_sum_index (fun _ ↦ by simp) (hstep_add j)]
      refine Finsupp.sum_congr fun p _ ↦ ?_
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun q _ ↦ by rw [← Finsupp.single_add]; congr 1; ring)]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      rw [Finsupp.sum_sum_index (fun _ ↦ by simp) (hstep_add j)]
      dsimp only
      rw [rCoprod, Finsupp.sum_sum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by
        simp only [mul_add, Finsupp.single_add])]
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun q _ ↦ ?_
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
        simp only [mul_add, Finsupp.single_add])]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]
      simp only [degPair_add_right, neg_add, zpow_add₀ (qParam_ne_zero t)]
      rw [add_assoc]
      congr 1
      congr 1
      · congr 1; ring
      · congr 1; ring
    rw [hstepL, ih, ← hstepR]

lemma rCoprod_apply_nil_left (r : ℕ) (t : ℝ) (w y : List (Fin r)) :
    rCoprod r t w ([], y) = if y = w then 1 else 0 := by
  induction w generalizing y with
  | nil =>
    simp only [rCoprod_nil, Finsupp.single_apply, Prod.mk.injEq, true_and]
    by_cases h : y = [] <;> simp [h, eq_comm]
  | cons j xs ih =>
    simp only [rCoprod, Finsupp.sum_apply, Finsupp.add_apply, Finsupp.single_apply,
      Prod.mk.injEq, reduceCtorEq, false_and, ↓reduceIte, zero_add]
    cases y with
    | nil =>
      rw [Finsupp.sum]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp
    | cons k ys =>
      have hsimp : ∀ (p : List (Fin r) × List (Fin r)) (c : ℂ),
          (if p.1 = [] ∧ j :: p.2 = k :: ys then
            c * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg p.1)) else 0) =
          if p = ([], ys) then (if j = k then c else 0) else 0 := by
        intro ⟨p₁, p₂⟩ c
        by_cases h1 : p₁ = [] ∧ p₂ = ys
        · rcases h1 with ⟨rfl, rfl⟩
          by_cases hjk : j = k <;> simp [hjk]
        · have hne1 : ¬ (p₁ = [] ∧ j :: p₂ = k :: ys) := fun ⟨h1a, h1b⟩ ↦
            h1 ⟨h1a, (List.cons.inj h1b).2⟩
          have hne2 : ¬ ((p₁, p₂) = ([], ys)) :=
            fun h ↦ h1 ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
          simp only [hne1, hne2, ↓reduceIte]
      simp_rw [hsimp]
      rw [Finsupp.sum_ite_eq']
      by_cases hmem : ([], ys) ∈ (rCoprod r t xs).support
      · simp only [hmem, ↓reduceIte, ih]
        by_cases hjk : j = k <;> by_cases hys : ys = xs
        · subst hjk; subst hys; simp
        · simp [hjk, hys]
        · simp [hjk, Ne.symm hjk]
        · simp [hjk, Ne.symm hjk]
      · simp only [hmem, ↓reduceIte]
        have hzero : rCoprod r t xs ([], ys) = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [ih] at hzero
        have hne : ys ≠ xs := fun h ↦ by simp [h] at hzero
        simp [hne]

lemma rCoprod_apply_nil_right (r : ℕ) (t : ℝ) (w x : List (Fin r)) :
    rCoprod r t w (x, []) = if x = w then 1 else 0 := by
  induction w generalizing x with
  | nil =>
    simp only [rCoprod_nil, Finsupp.single_apply, Prod.mk.injEq, and_true]
    by_cases h : x = [] <;> simp [h, eq_comm]
  | cons j xs ih =>
    simp only [rCoprod, Finsupp.sum_apply, Finsupp.add_apply, Finsupp.single_apply,
      Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte, add_zero]
    cases x with
    | nil =>
      rw [Finsupp.sum]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp
    | cons k ys =>
      have hsimp : ∀ (p : List (Fin r) × List (Fin r)) (c : ℂ),
          (if j :: p.1 = k :: ys ∧ p.2 = [] then c else 0) =
          if p = (ys, []) then (if j = k then c else 0) else 0 := by
        intro ⟨p₁, p₂⟩ c
        by_cases h1 : p₁ = ys ∧ p₂ = []
        · rcases h1 with ⟨rfl, rfl⟩
          by_cases hjk : j = k <;> simp [hjk]
        · have hne1 : ¬ (j :: p₁ = k :: ys ∧ p₂ = []) := fun ⟨h1a, h1b⟩ ↦
            h1 ⟨(List.cons.inj h1a).2, h1b⟩
          have hne2 : ¬ ((p₁, p₂) = (ys, [])) :=
            fun h ↦ h1 ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
          simp only [hne1, hne2, ↓reduceIte]
      simp_rw [hsimp]
      rw [Finsupp.sum_ite_eq']
      by_cases hmem : (ys, []) ∈ (rCoprod r t xs).support
      · simp only [hmem, ↓reduceIte, ih]
        by_cases hjk : j = k <;> by_cases hys : ys = xs
        · subst hjk; subst hys; simp
        · simp [hjk, hys]
        · simp [hjk, Ne.symm hjk]
        · simp [hjk, Ne.symm hjk]
      · simp only [hmem, ↓reduceIte]
        have hzero : rCoprod r t xs (ys, []) = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [ih] at hzero
        have hne : ys ≠ xs := fun h ↦ by simp [h] at hzero
        simp [hne]

/-- The `([i], y)` component of `rCoprod` recovers `leftDeriv`. -/
theorem rCoprod_apply_singleton_left (r : ℕ) (t : ℝ) (i : Fin r) (w y : List (Fin r)) :
    rCoprod r t w ([i], y) = leftDeriv r t i w y := by
  induction w generalizing y with
  | nil =>
    simp [rCoprod, leftDeriv]
  | cons j xs ih =>
    simp only [rCoprod, Finsupp.sum_apply, Finsupp.add_apply, Finsupp.single_apply,
      Prod.mk.injEq, List.cons.injEq, leftDeriv, Finsupp.smul_apply, smul_eq_mul]
    rw [Finsupp.sum_add]
    congr 1
    · have h1 : ∀ (p : List (Fin r) × List (Fin r)) (c : ℂ),
          (if (j = i ∧ p.1 = []) ∧ p.2 = y then c else 0) =
          if p = ([], y) then (if j = i then c else 0) else 0 := by
        intro ⟨p₁, p₂⟩ c
        by_cases h : p₁ = [] ∧ p₂ = y
        · rcases h with ⟨rfl, rfl⟩; simp
        · have hne1 : ¬ ((j = i ∧ p₁ = []) ∧ p₂ = y) := fun ⟨⟨_, h1⟩, h2⟩ ↦ h ⟨h1, h2⟩
          have hne2 : ¬ ((p₁, p₂) = ([], y)) :=
            fun h' ↦ h ⟨(Prod.mk.inj h').1, (Prod.mk.inj h').2⟩
          simp only [hne1, hne2, ↓reduceIte]
      simp_rw [h1]
      rw [Finsupp.sum_ite_eq']
      by_cases hmem : ([], y) ∈ (rCoprod r t xs).support
      · simp only [hmem, ↓reduceIte, rCoprod_apply_nil_left]
        by_cases hji : j = i <;> by_cases hy : y = xs
        · subst hji; subst hy; simp
        · simp [hji, hy]
        · simp [hji]
        · simp [hji]
      · simp only [hmem, ↓reduceIte]
        have hz : rCoprod r t xs ([], y) = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [rCoprod_apply_nil_left] at hz
        have hne : y ≠ xs := fun h ↦ by simp [h] at hz
        by_cases hji : j = i <;> simp [hji, hne]
    · cases y with
      | nil =>
        have hmap : ((leftDeriv r t i xs).mapDomain (j :: ·)) [] = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; simp
        simp [hmap]
      | cons k ys =>
        by_cases hjk : j = k
        · subst hjk
          have hmap : ((leftDeriv r t i xs).mapDomain (j :: ·)) (j :: ys) =
              leftDeriv r t i xs ys :=
            Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ (List.cons.inj h).2) _ ys
          rw [hmap, ← ih ys]
          simp only [List.cons.injEq, true_and]
          have h2 : ∀ (p : List (Fin r) × List (Fin r)) (c : ℂ),
              (if p.1 = [i] ∧ p.2 = ys then
                c * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg p.1)) else 0) =
              if p = ([i], ys) then c * qParam t ^ (-soEvenCartanMat r i j) else 0 := by
            intro ⟨p₁, p₂⟩ c
            by_cases h : p₁ = [i] ∧ p₂ = ys
            · rcases h with ⟨rfl, rfl⟩
              simp [degPair_single_single, soEvenCartanMat_symm]
            · have hne2 : ¬ ((p₁, p₂) = ([i], ys)) :=
                fun h' ↦ h ⟨(Prod.mk.inj h').1, (Prod.mk.inj h').2⟩
              simp only [h, hne2, ↓reduceIte]
          simp_rw [h2]
          rw [Finsupp.sum_ite_eq']
          by_cases hmem : ([i], ys) ∈ (rCoprod r t xs).support
          · simp only [hmem, ↓reduceIte]; ring
          · have hz : rCoprod r t xs ([i], ys) = 0 := Finsupp.notMem_support_iff.mp hmem
            simp only [hmem, ↓reduceIte, hz, mul_zero]
        · have hmap : ((leftDeriv r t i xs).mapDomain (j :: ·)) (k :: ys) = 0 := by
            rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨u, hu⟩
            exact hjk (List.cons.inj hu).1
          simp [hjk, hmap]

/-- The `(x, [i])` component of `rCoprod` recovers `rightDeriv`. -/
theorem rCoprod_apply_singleton_right (r : ℕ) (t : ℝ) (i : Fin r) (w x : List (Fin r)) :
    rCoprod r t w (x, [i]) = rightDeriv r t i w x := by
  induction w generalizing x with
  | nil =>
    simp [rCoprod, rightDeriv]
  | cons j xs ih =>
    simp only [rCoprod, Finsupp.sum_apply, Finsupp.add_apply, Finsupp.single_apply,
      Prod.mk.injEq, List.cons.injEq, rightDeriv]
    rw [Finsupp.sum_add]
    congr 1
    · cases x with
      | nil =>
        have hmap : ((rightDeriv r t i xs).mapDomain (j :: ·)) [] = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; simp
        simp [hmap]
      | cons k ys =>
        by_cases hjk : j = k
        · subst hjk
          have hmap : ((rightDeriv r t i xs).mapDomain (j :: ·)) (j :: ys) =
              rightDeriv r t i xs ys :=
            Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ (List.cons.inj h).2) _ ys
          rw [hmap, ← ih ys]
          simp only [List.cons.injEq, true_and]
          have h1 : ∀ (p : List (Fin r) × List (Fin r)) (c : ℂ),
              (if p.1 = ys ∧ p.2 = [i] then c else 0) =
              if p = (ys, [i]) then c else 0 := by
            intro ⟨p₁, p₂⟩ c
            by_cases h : p₁ = ys ∧ p₂ = [i]
            · rcases h with ⟨rfl, rfl⟩; simp
            · have hne2 : ¬ ((p₁, p₂) = (ys, [i])) :=
                fun h' ↦ h ⟨(Prod.mk.inj h').1, (Prod.mk.inj h').2⟩
              simp only [h, hne2, ↓reduceIte]
          simp_rw [h1]
          rw [Finsupp.sum_ite_eq']
          by_cases hmem : (ys, [i]) ∈ (rCoprod r t xs).support
          · simp [hmem]
          · have hz : rCoprod r t xs (ys, [i]) = 0 := Finsupp.notMem_support_iff.mp hmem
            simp only [hmem, ↓reduceIte, hz]
        · have hmap : ((rightDeriv r t i xs).mapDomain (j :: ·)) (k :: ys) = 0 := by
            rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨u, hu⟩
            exact hjk (List.cons.inj hu).1
          simp [hjk, hmap]
    · have h2 : ∀ (p : List (Fin r) × List (Fin r)) (c : ℂ),
          (if p.1 = x ∧ (j = i ∧ p.2 = []) then
            c * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg p.1)) else 0) =
          if p = (x, []) then
            (if j = i then c * qParam t ^ (-degPair r (wordDeg x) (Pi.single i 1)) else 0)
          else 0 := by
        intro ⟨p₁, p₂⟩ c
        by_cases h : p₁ = x ∧ p₂ = []
        · rcases h with ⟨rfl, rfl⟩
          by_cases hji : j = i
          · subst hji; simp [degPair_symm]
          · simp [hji]
        · have hne1 : ¬ (p₁ = x ∧ (j = i ∧ p₂ = [])) := fun ⟨h1, _, h2⟩ ↦ h ⟨h1, h2⟩
          have hne2 : ¬ ((p₁, p₂) = (x, [])) :=
            fun h' ↦ h ⟨(Prod.mk.inj h').1, (Prod.mk.inj h').2⟩
          simp only [hne1, hne2, ↓reduceIte]
      simp_rw [h2]
      rw [Finsupp.sum_ite_eq']
      by_cases hmem : (x, []) ∈ (rCoprod r t xs).support
      · simp only [hmem, ↓reduceIte, rCoprod_apply_nil_right]
        by_cases hji : j = i <;> by_cases hx : x = xs
        · subst hji; subst hx; simp
        · simp [hji, hx]
        · simp [hji]
        · simp [hji]
      · simp only [hmem, ↓reduceIte]
        have hz : rCoprod r t xs (x, []) = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [rCoprod_apply_nil_right] at hz
        have hne : x ≠ xs := fun h ↦ by simp [h] at hz
        by_cases hji : j = i <;> simp [hji, hne]

lemma sum_rCoprod_filter_singleton_left {r : ℕ} (t : ℝ) (i : Fin r) (w : List (Fin r))
    (g : List (Fin r) → ℂ) :
    (rCoprod r t w).sum (fun p c ↦ if p.1 = [i] then c * g p.2 else 0) =
      (leftDeriv r t i w).sum fun y c ↦ c * g y := by
  rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
  · intro ⟨p₁, p₂⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, rfl⟩
    rw [Finsupp.mem_support_iff, ← rCoprod_apply_singleton_left]
    exact Finsupp.mem_support_iff.mp hmem
  · intro ⟨p₁, p₂⟩ hp ⟨q₁, q₂⟩ hq heq
    exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) heq
  · intro y hy
    refine ⟨([i], y), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
    rw [Finsupp.mem_support_iff, rCoprod_apply_singleton_left]
    exact Finsupp.mem_support_iff.mp hy
  · intro ⟨p₁, p₂⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨_, rfl⟩
    rw [rCoprod_apply_singleton_left]

lemma sum_rCoprod_filter_singleton_right {r : ℕ} (t : ℝ) (i : Fin r) (w : List (Fin r))
    (g : List (Fin r) → ℂ) :
    (rCoprod r t w).sum (fun p c ↦ if p.2 = [i] then c * g p.1 else 0) =
      (rightDeriv r t i w).sum fun x c ↦ c * g x := by
  rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
  · intro ⟨p₁, p₂⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, rfl⟩
    rw [Finsupp.mem_support_iff, ← rCoprod_apply_singleton_right]
    exact Finsupp.mem_support_iff.mp hmem
  · intro ⟨p₁, p₂⟩ hp ⟨q₁, q₂⟩ hq heq
    exact Prod.ext heq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  · intro x hx
    refine ⟨(x, [i]), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
    rw [Finsupp.mem_support_iff, rCoprod_apply_singleton_right]
    exact Finsupp.mem_support_iff.mp hx
  · intro ⟨p₁, p₂⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨_, rfl⟩
    rw [rCoprod_apply_singleton_right]

/-- Reversal symmetry of `rCoprod`: reversing the word reverses and swaps the tensor factors. -/
theorem rCoprod_reverse (r : ℕ) (t : ℝ) (w : List (Fin r)) :
    rCoprod r t w.reverse =
      (rCoprod r t w).mapDomain (fun p ↦ (p.2.reverse, p.1.reverse)) := by
  induction w with
  | nil => simp [rCoprod]
  | cons j xs ih =>
    rw [List.reverse_cons, rCoprod_append, ih]
    have hsingle : rCoprod r t [j] =
        Finsupp.single ([j], []) 1 + Finsupp.single ([], [j]) 1 := by
      simp [rCoprod]
    rw [hsingle]
    have hrhs : (rCoprod r t (j :: xs)).mapDomain (fun p ↦ (p.2.reverse, p.1.reverse)) =
        (rCoprod r t xs).sum fun p c ↦
          Finsupp.single (p.2.reverse, p.1.reverse ++ [j]) c +
            Finsupp.single (p.2.reverse ++ [j], p.1.reverse)
              (c * qParam t ^ (-degPair r (Pi.single j 1) (wordDeg p.1))) := by
      rw [rCoprod, Finsupp.mapDomain_sum]
      refine Finsupp.sum_congr fun p _ ↦ ?_
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      simp [List.reverse_cons]
    rw [hrhs]
    simp only [twMul]
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun q _ ↦ by rw [← Finsupp.single_add]; congr 1; ring)]
    refine Finsupp.sum_congr fun p _ ↦ ?_
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
      rw [← Finsupp.single_add]; congr 1; ring)]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp only [List.append_nil, wordDeg_reverse, wordDeg_singleton, wordDeg_nil,
      degPair_zero_right, neg_zero, zpow_zero, mul_one]
    rw [add_comm, degPair_symm]

/-- Reversal intertwines `leftDeriv` and `rightDeriv`. -/
theorem rightDeriv_reverse (r : ℕ) (t : ℝ) (i : Fin r) (w : List (Fin r)) :
    rightDeriv r t i w.reverse = (leftDeriv r t i w).mapDomain List.reverse := by
  ext x
  rw [← rCoprod_apply_singleton_right, rCoprod_reverse]
  have hrev_inj : Function.Injective
      (fun p : List (Fin r) × List (Fin r) ↦ (p.2.reverse, p.1.reverse)) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.mk.injEq, List.reverse_inj] at h
    exact Prod.ext h.2 h.1
  have h1 : x = x.reverse.reverse := (List.reverse_reverse x).symm
  have hpair : (x, [i]) =
      (fun p : List (Fin r) × List (Fin r) ↦ (p.2.reverse, p.1.reverse)) ([i], x.reverse) := by
    simp
  rw [hpair, Finsupp.mapDomain_apply_of_injective hrev_inj, rCoprod_apply_singleton_left]
  conv_rhs => rw [h1]
  rw [Finsupp.mapDomain_apply_of_injective List.reverse_injective]

/-! ### The Lusztig Bilinear Pairing on Words -/

/-- Lusztig's bilinear pairing on words in the free algebra $\mathbf{f}$. -/
noncomputable def lusztigPair (r : ℕ) (t : ℝ) : List (Fin r) → List (Fin r) → ℂ
  | [], y => if y = [] then 1 else 0
  | i :: xs, y =>
    (qDiff t)⁻¹ * (leftDeriv r t i y).sum fun y' c ↦ c * lusztigPair r t xs y'

@[simp] lemma lusztigPair_nil_nil (r : ℕ) (t : ℝ) : lusztigPair r t [] [] = 1 := rfl

@[simp] lemma lusztigPair_nil_cons (r : ℕ) (t : ℝ) (j : Fin r) (ys : List (Fin r)) :
    lusztigPair r t [] (j :: ys) = 0 := rfl

@[simp] lemma lusztigPair_cons_nil (r : ℕ) (t : ℝ) (i : Fin r) (xs : List (Fin r)) :
    lusztigPair r t (i :: xs) [] = 0 := by
  simp [lusztigPair]

lemma lusztigPair_singleton (r : ℕ) (t : ℝ) (i : Fin r) (y : List (Fin r)) :
    lusztigPair r t [i] y = if y = [i] then (qDiff t)⁻¹ else 0 := by
  cases y with
  | nil => simp [lusztigPair]
  | cons j ys =>
    cases ys with
    | nil =>
      simp only [lusztigPair, leftDeriv_singleton, List.cons.injEq, and_true]
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    | cons k zs =>
      simp only [lusztigPair, List.cons.injEq, reduceCtorEq, and_false, ↓reduceIte]
      have hzero : ((leftDeriv r t i (j :: k :: zs)).sum fun y' c ↦
          c * if y' = [] then (1 : ℂ) else 0) = 0 := by
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun y' hy' ↦ ?_
        have hlen := leftDeriv_length hy'
        have hne : y' ≠ [] := by intro h; rw [h] at hlen; simp at hlen
        simp [hne]
      rw [hzero, mul_zero]

/-- `lusztigPair` vanishes whenever the two words have different root-degrees. -/
theorem lusztigPair_eq_zero_of_ne_deg {r : ℕ} {t : ℝ} {x y : List (Fin r)}
    (h : wordDeg x ≠ wordDeg y) : lusztigPair r t x y = 0 := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact (h rfl).elim
    | cons _ _ => rfl
  | cons i xs ih =>
    simp only [lusztigPair]
    suffices hsum : ((leftDeriv r t i y).sum fun y' c ↦ c * lusztigPair r t xs y') = 0 by
      rw [hsum, mul_zero]
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun y' hy' ↦ ?_
    have hydeg := leftDeriv_support_deg hy'
    have hne : wordDeg xs ≠ wordDeg y' := by
      intro heq
      apply h
      rw [wordDeg_cons, heq, hydeg]
    rw [ih hne, mul_zero]

/-- Coproduct/concatenation duality of `lusztigPair`. -/
theorem lusztigPair_append (r : ℕ) (t : ℝ) (x₁ x₂ y : List (Fin r)) :
    lusztigPair r t (x₁ ++ x₂) y =
      (rCoprod r t y).sum fun p c ↦ c * lusztigPair r t x₁ p.1 * lusztigPair r t x₂ p.2 := by
  induction x₁ generalizing y with
  | nil =>
    simp only [List.nil_append, lusztigPair]
    have hsimp : ∀ (p : List (Fin r) × List (Fin r)) (c : ℂ),
        c * (if p.1 = [] then (1 : ℂ) else 0) * lusztigPair r t x₂ p.2 =
          if p.1 = [] then c * lusztigPair r t x₂ p.2 else 0 := by
      intro p c; split_ifs <;> ring
    simp_rw [hsimp]
    rw [Finsupp.sum]
    have hsub : ∀ p ∈ (rCoprod r t y).support,
        (if p.1 = [] then rCoprod r t y p * lusztigPair r t x₂ p.2 else 0) =
        if p = ([], y) then lusztigPair r t x₂ y else 0 := by
      intro ⟨p₁, p₂⟩ _
      by_cases h1 : p₁ = []
      · subst h1
        rw [rCoprod_apply_nil_left]
        by_cases h2 : p₂ = y <;> simp [h2]
      · have hne : (p₁, p₂) ≠ ([], y) := fun h ↦ h1 (Prod.mk.inj h).1
        simp [h1, hne]
    rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq']
    by_cases hmem : ([], y) ∈ (rCoprod r t y).support
    · simp [hmem]
    · have hz := Finsupp.notMem_support_iff.mp hmem
      rw [rCoprod_apply_nil_left] at hz
      simp at hz
  | cons i xs ih =>
    simp only [List.cons_append, lusztigPair]
    simp_rw [ih]
    have hL : (rCoprodL r t y).sum (fun u c ↦
        if u.1 = [i] then c * lusztigPair r t xs u.2.1 * lusztigPair r t x₂ u.2.2 else 0) =
        (rCoprod r t y).sum fun p c ↦
          c * ((leftDeriv r t i p.1).sum fun a c' ↦ c' * lusztigPair r t xs a) *
            lusztigPair r t x₂ p.2 := by
      simp only [rCoprodL]
      rw [Finsupp.sum_sum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
      refine Finsupp.sum_congr fun p _ ↦ ?_
      rw [Finsupp.sum_sum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
      have hsing : ∀ (q : List (Fin r) × List (Fin r)) (c₂ : ℂ),
          (Finsupp.single (q.1, q.2, p.2) (rCoprod r t y p * c₂)).sum (fun u c ↦
            if u.1 = [i] then c * lusztigPair r t xs u.2.1 * lusztigPair r t x₂ u.2.2 else 0) =
          if q.1 = [i] then (rCoprod r t y p * c₂) * lusztigPair r t xs q.2 *
            lusztigPair r t x₂ p.2 else 0 := fun q c₂ ↦
        Finsupp.sum_single_index (by simp)
      simp_rw [hsing]
      have hfactor : ((rCoprod r t p.1).sum fun q c₂ ↦
          if q.1 = [i] then (rCoprod r t y p * c₂) * lusztigPair r t xs q.2 *
            lusztigPair r t x₂ p.2 else 0) =
          rCoprod r t y p * ((rCoprod r t p.1).sum fun q c₂ ↦
            if q.1 = [i] then c₂ * lusztigPair r t xs q.2 else 0) *
            lusztigPair r t x₂ p.2 := by
        rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs <;> ring
      rw [hfactor, sum_rCoprod_filter_singleton_left]
    have hR : (rCoprodR r t y).sum (fun u c ↦
        if u.1 = [i] then c * lusztigPair r t xs u.2.1 * lusztigPair r t x₂ u.2.2 else 0) =
        (leftDeriv r t i y).sum fun y' c ↦
          c * (rCoprod r t y').sum fun p c' ↦
            c' * lusztigPair r t xs p.1 * lusztigPair r t x₂ p.2 := by
      simp only [rCoprodR]
      rw [Finsupp.sum_sum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
      have hfactor : ((rCoprod r t y).sum fun p c₁ ↦
          ((rCoprod r t p.2).sum fun q c₂ ↦ Finsupp.single (p.1, q.1, q.2) (c₁ * c₂)).sum
            fun u c ↦
              if u.1 = [i] then c * lusztigPair r t xs u.2.1 *
                lusztigPair r t x₂ u.2.2 else 0) =
          (rCoprod r t y).sum fun p c₁ ↦
            if p.1 = [i] then c₁ * ((rCoprod r t p.2).sum fun q c₂ ↦
              c₂ * lusztigPair r t xs q.1 * lusztigPair r t x₂ q.2) else 0 := by
        refine Finsupp.sum_congr fun p _ ↦ ?_
        rw [Finsupp.sum_sum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
        have hsing : ∀ (q : List (Fin r) × List (Fin r)) (c₂ : ℂ),
            (Finsupp.single (p.1, q.1, q.2) (rCoprod r t y p * c₂)).sum (fun u c ↦
              if u.1 = [i] then c * lusztigPair r t xs u.2.1 *
                lusztigPair r t x₂ u.2.2 else 0) =
            if p.1 = [i] then (rCoprod r t y p * c₂) * lusztigPair r t xs q.1 *
              lusztigPair r t x₂ q.2 else 0 := fun q c₂ ↦
          Finsupp.sum_single_index (by simp)
        simp_rw [hsing]
        by_cases hp : p.1 = [i]
        · simp only [hp, ↓reduceIte, Finsupp.sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by ring
        · simp only [hp, ↓reduceIte, Finsupp.sum]
          exact Finset.sum_const_zero
      rw [hfactor]
      exact sum_rCoprod_filter_singleton_left t i y
        (fun z ↦ (rCoprod r t z).sum fun p c' ↦
          c' * lusztigPair r t xs p.1 * lusztigPair r t x₂ p.2)
    rw [← hR, ← rCoprod_coassoc, hL, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Symmetry of the Lusztig bilinear pairing. -/
theorem lusztigPair_symm (r : ℕ) (t : ℝ) (x y : List (Fin r)) :
    lusztigPair r t x y = lusztigPair r t y x := by
  have hmain : ∀ n : ℕ, ∀ x y : List (Fin r), x.length + y.length ≤ n →
      lusztigPair r t x y = lusztigPair r t y x := by
    intro n
    induction n with
    | zero =>
      intro x y hle
      have hx : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hy : y = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hx, hy]
    | succ n ih =>
      intro x y hle
      cases x with
      | nil =>
        cases y with
        | nil => rfl
        | cons j ys => simp
      | cons i xs =>
        cases y with
        | nil => simp
        | cons j ys =>
          have h1 : lusztigPair r t (i :: xs) (j :: ys) =
              (qDiff t)⁻¹ * ((if j = i then lusztigPair r t xs ys else 0) +
                qParam t ^ (-soEvenCartanMat r i j) *
                  (leftDeriv r t i ys).sum fun y'' d ↦ d * lusztigPair r t xs (j :: y'')) := by
            simp only [lusztigPair, leftDeriv]
            rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
            congr 1
            congr 1
            · split_ifs with hji <;> simp
            · rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
              rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
              rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y'' _ ↦ by ring
          have h2 : lusztigPair r t (j :: ys) (i :: xs) =
              (qDiff t)⁻¹ * ((if i = j then lusztigPair r t ys xs else 0) +
                qParam t ^ (-soEvenCartanMat r j i) *
                  (leftDeriv r t j xs).sum fun x'' c ↦ c * lusztigPair r t ys (i :: x'')) := by
            simp only [lusztigPair, leftDeriv]
            rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
            congr 1
            congr 1
            · split_ifs with hij <;> simp
            · rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
              rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
              rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x'' _ ↦ by ring
          rw [h1, h2]
          congr 1
          have hdiag : (if j = i then lusztigPair r t xs ys else 0) =
              if i = j then lusztigPair r t ys xs else 0 := by
            by_cases hji : j = i
            · subst hji
              simp only [↓reduceIte]
              exact ih xs ys (by simp at hle; omega)
            · simp [hji, Ne.symm hji]
          rw [hdiag, soEvenCartanMat_symm r j i]
          congr 1
          congr 1
          have hsumL : ((leftDeriv r t i ys).sum fun y'' d ↦ d * lusztigPair r t xs (j :: y'')) =
              (qDiff t)⁻¹ * ∑ y'' ∈ (leftDeriv r t i ys).support,
                ∑ x'' ∈ (leftDeriv r t j xs).support,
                  leftDeriv r t i ys y'' * leftDeriv r t j xs x'' * lusztigPair r t x'' y'' := by
            rw [Finsupp.sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y'' hy'' ↦ ?_
            have hylen := leftDeriv_length hy''
            have hsym1 : lusztigPair r t xs (j :: y'') = lusztigPair r t (j :: y'') xs :=
              ih xs (j :: y'') (by simp only [List.length_cons] at hle ⊢; omega)
            rw [hsym1, lusztigPair, Finsupp.sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x'' hx'' ↦ ?_
            have hxlen := leftDeriv_length hx''
            have hsym2 : lusztigPair r t y'' x'' = lusztigPair r t x'' y'' :=
              ih y'' x'' (by simp only [List.length_cons] at hle ⊢; omega)
            rw [hsym2]; ring
          have hsumR : ((leftDeriv r t j xs).sum fun x'' c ↦ c * lusztigPair r t ys (i :: x'')) =
              (qDiff t)⁻¹ * ∑ x'' ∈ (leftDeriv r t j xs).support,
                ∑ y'' ∈ (leftDeriv r t i ys).support,
                  leftDeriv r t i ys y'' * leftDeriv r t j xs x'' * lusztigPair r t x'' y'' := by
            rw [Finsupp.sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x'' hx'' ↦ ?_
            have hxlen := leftDeriv_length hx''
            have hsym1 : lusztigPair r t ys (i :: x'') = lusztigPair r t (i :: x'') ys :=
              ih ys (i :: x'') (by simp only [List.length_cons] at hle ⊢; omega)
            rw [hsym1, lusztigPair, Finsupp.sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y'' _ ↦ by ring
          rw [hsumL, hsumR, Finset.sum_comm]
  exact hmain (x.length + y.length) x y le_rfl

/-- Right-derivation adjointness of `lusztigPair`. -/
theorem lusztigPair_append_singleton (r : ℕ) (t : ℝ) (x : List (Fin r)) (i : Fin r)
    (y : List (Fin r)) :
    lusztigPair r t (x ++ [i]) y =
      (qDiff t)⁻¹ * (rightDeriv r t i y).sum fun y' c ↦ c * lusztigPair r t x y' := by
  rw [lusztigPair_append]
  have hsimp : ∀ (p : List (Fin r) × List (Fin r)) (c : ℂ),
      c * lusztigPair r t x p.1 * lusztigPair r t [i] p.2 =
        (qDiff t)⁻¹ * (if p.2 = [i] then c * lusztigPair r t x p.1 else 0) := by
    intro p c
    rw [lusztigPair_singleton]
    split_ifs <;> ring
  simp_rw [hsimp]
  rw [← sum_rCoprod_filter_singleton_right, Finsupp.sum, Finsupp.sum, Finset.mul_sum]

/-- Reversal invariance of the Lusztig pairing. -/
theorem lusztigPair_reverse (r : ℕ) (t : ℝ) (x y : List (Fin r)) :
    lusztigPair r t x.reverse y.reverse = lusztigPair r t x y := by
  induction x generalizing y with
  | nil =>
    simp only [List.reverse_nil, lusztigPair, List.reverse_eq_nil_iff]
  | cons i xs ih =>
    rw [List.reverse_cons, lusztigPair_append_singleton, rightDeriv_reverse]
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
    simp only [lusztigPair]
    congr 1
    refine Finsupp.sum_congr fun y' _ ↦ ?_
    rw [ih]

end CategoryTheory
