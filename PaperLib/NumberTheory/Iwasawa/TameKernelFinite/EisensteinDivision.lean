module

public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.DedekindDomain.PID
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Eisenstein Integers, Sixfold Units, and Sharp Hexagonal Euclidean Division

We construct the ring $\mathbb{Z}[\omega]$ of Eisenstein integers ($\omega^2 + \omega + 1 = 0$) in
its integral basis $\{1, \omega\}$, prove positive-definiteness and multiplicativity of its
algebraic norm $N(a + b\omega) = a^2 - ab + b^2$, establish the norm gap $N(z) \neq 2$ and the
cyclic sixfold unit group $\mathbb{Z}[\omega]^\times = \langle -\omega \rangle$, and prove the
sharp $1/3$ hexagonal Voronoi Euclidean division bound $3 N(r) \le N(y)$, equipping
$\mathbb{Z}[\omega]$ with Euclidean domain, principal ideal domain, and Dedekind domain instances
using only standard Lean axioms.

## Main declarations

- `KTheory.EisensteinDivision.EisensteinInt`, `KTheory.EisensteinDivision.omega`,
  `KTheory.EisensteinDivision.eisensteinConj`, `KTheory.EisensteinDivision.eisensteinNorm`,
  `KTheory.EisensteinDivision.eisensteinNatNorm`, `KTheory.EisensteinDivision.EisensteinFrac`:
  concrete Eisenstein integer ring $\mathbb{Z}[\omega]$, Galois conjugation, integer/natural
  algebraic norms, and fraction field $F = \mathrm{Frac}(\mathbb{Z}[\omega])$.
- `KTheory.EisensteinDivision.omega_sq_add_omega_add_one`,
  `KTheory.EisensteinDivision.eisensteinNorm_nonneg`,
  `KTheory.EisensteinDivision.eisensteinNorm_eq_zero_iff`,
  `KTheory.EisensteinDivision.eisensteinNorm_mul`,
  `KTheory.EisensteinDivision.parallelogram_eisensteinNorm`,
  `KTheory.EisensteinDivision.eisensteinNorm_ne_two`,
  `KTheory.EisensteinDivision.eisensteinNorm_one_sub_omega`,
  `KTheory.EisensteinDivision.not_isField_eisensteinInt`,
  `KTheory.EisensteinDivision.isUnit_iff_eisensteinNorm_eq_one`,
  `KTheory.EisensteinDivision.negOmegaUnit`,
  `KTheory.EisensteinDivision.exists_fin_six_pow_negOmegaUnit`,
  `KTheory.EisensteinDivision.card_eisensteinUnits`: arithmetic norm identities, norm gap at $2$,
  ramified element of norm $3$, and sixfold unit classification.
- `KTheory.EisensteinDivision.hexRound`,
  `KTheory.EisensteinDivision.three_mul_eisensteinNorm_mod_le`,
  `KTheory.EisensteinDivision.exists_quot_rem_three_mul_norm_le`,
  `KTheory.EisensteinDivision.instEuclideanDomainEisensteinInt`,
  `KTheory.EisensteinDivision.instIsPrincipalIdealRingEisensteinInt`,
  `KTheory.EisensteinDivision.instIsDedekindDomainEisensteinInt`,
  `KTheory.EisensteinDivision.primeGenerator`,
  `KTheory.EisensteinDivision.primeNatNorm`,
  `KTheory.EisensteinDivision.three_le_primeNatNorm`,
  `KTheory.EisensteinDivision.exists_small_rep_of_residueUnit`: sharp $1/3$ hexagonal Euclidean
  division, Dedekind domain structure, height-one prime norms, and small residue representatives.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.TameKernelFinite.EisensteinDivision

/-! ### The Ring of Eisenstein Integers, Galois Conjugation, and Algebraic Norm -/

/-- The ring $\mathbb{Z}[\omega]$ of **Eisenstein integers**, represented in the integral basis
$\{1, \omega\}$ with $\omega^2 + \omega + 1 = 0$ by `re + im * ω`. -/
@[ext]
structure EisensteinInt where
  /-- Rational-integer coordinate along $1$. -/
  re : ℤ
  /-- Eisenstein coordinate along $\omega$. -/
  im : ℤ
  deriving DecidableEq

namespace EisensteinInt

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩

instance : One EisensteinInt := ⟨⟨1, 0⟩⟩

instance : Add EisensteinInt := ⟨fun z w ↦ ⟨z.re + w.re, z.im + w.im⟩⟩

instance : Neg EisensteinInt := ⟨fun z ↦ ⟨-z.re, -z.im⟩⟩

instance : Sub EisensteinInt := ⟨fun z w ↦ ⟨z.re - w.re, z.im - w.im⟩⟩

instance : Mul EisensteinInt :=
  ⟨fun z w ↦ ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re - z.im * w.im⟩⟩

instance : SMul ℕ EisensteinInt := ⟨fun n z ↦ ⟨n * z.re, n * z.im⟩⟩

instance : SMul ℤ EisensteinInt := ⟨fun n z ↦ ⟨n * z.re, n * z.im⟩⟩

instance : NatCast EisensteinInt := ⟨fun n ↦ ⟨n, 0⟩⟩

instance : IntCast EisensteinInt := ⟨fun n ↦ ⟨n, 0⟩⟩

@[simp] lemma zero_re : (0 : EisensteinInt).re = 0 := rfl

@[simp] lemma zero_im : (0 : EisensteinInt).im = 0 := rfl

@[simp] lemma one_re : (1 : EisensteinInt).re = 1 := rfl

@[simp] lemma one_im : (1 : EisensteinInt).im = 0 := rfl

@[simp] lemma add_re (z w : EisensteinInt) : (z + w).re = z.re + w.re := rfl

@[simp] lemma add_im (z w : EisensteinInt) : (z + w).im = z.im + w.im := rfl

@[simp] lemma neg_re (z : EisensteinInt) : (-z).re = -z.re := rfl

@[simp] lemma neg_im (z : EisensteinInt) : (-z).im = -z.im := rfl

@[simp] lemma sub_re (z w : EisensteinInt) : (z - w).re = z.re - w.re := rfl

@[simp] lemma sub_im (z w : EisensteinInt) : (z - w).im = z.im - w.im := rfl

@[simp] lemma mul_re (z w : EisensteinInt) : (z * w).re = z.re * w.re - z.im * w.im := rfl

@[simp] lemma mul_im (z w : EisensteinInt) :
    (z * w).im = z.re * w.im + z.im * w.re - z.im * w.im := rfl

@[simp] lemma natCast_re (n : ℕ) : (n : EisensteinInt).re = n := rfl

@[simp] lemma natCast_im (n : ℕ) : (n : EisensteinInt).im = 0 := rfl

@[simp] lemma intCast_re (n : ℤ) : (n : EisensteinInt).re = n := rfl

@[simp] lemma intCast_im (n : ℤ) : (n : EisensteinInt).im = 0 := rfl

/-- Commutative ring structure on the Eisenstein integers $\mathbb{Z}[\omega]$. -/
instance instCommRing : CommRing EisensteinInt where
  add_assoc _ _ _ := EisensteinInt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := EisensteinInt.ext (zero_add _) (zero_add _)
  add_zero _ := EisensteinInt.ext (add_zero _) (add_zero _)
  nsmul n a := n • a
  nsmul_zero a := EisensteinInt.ext (zero_mul a.re) (zero_mul a.im)
  nsmul_succ n a := EisensteinInt.ext
    (by
      change ((n + 1 : ℕ) : ℤ) * a.re = (n : ℤ) * a.re + a.re
      push_cast
      ring)
    (by
      change ((n + 1 : ℕ) : ℤ) * a.im = (n : ℤ) * a.im + a.im
      push_cast
      ring)
  zsmul n a := n • a
  zsmul_zero' a := EisensteinInt.ext (zero_mul a.re) (zero_mul a.im)
  zsmul_succ' n a := EisensteinInt.ext
    (by
      change ((n + 1 : ℕ) : ℤ) * a.re = (n : ℤ) * a.re + a.re
      push_cast
      ring)
    (by
      change ((n + 1 : ℕ) : ℤ) * a.im = (n : ℤ) * a.im + a.im
      push_cast
      ring)
  zsmul_neg' n a := EisensteinInt.ext
    (by
      change Int.negSucc n * a.re = -(((n + 1 : ℕ) : ℤ) * a.re)
      rw [Int.negSucc_eq]
      push_cast
      ring)
    (by
      change Int.negSucc n * a.im = -(((n + 1 : ℕ) : ℤ) * a.im)
      rw [Int.negSucc_eq]
      push_cast
      ring)
  neg_add_cancel _ := EisensteinInt.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := EisensteinInt.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := EisensteinInt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc a b c := EisensteinInt.ext (by simp only [mul_re, mul_im]
                                           ring)
    (by simp only [mul_re, mul_im]
        ring)
  one_mul a := EisensteinInt.ext (by simp) (by simp)
  mul_one a := EisensteinInt.ext (by simp) (by simp)
  zero_mul a := EisensteinInt.ext (by simp) (by simp)
  mul_zero a := EisensteinInt.ext (by simp) (by simp)
  left_distrib a b c := EisensteinInt.ext
    (by simp only [mul_re, add_re, add_im]
        ring)
    (by simp only [mul_im, add_re, add_im]
        ring)
  right_distrib a b c := EisensteinInt.ext
    (by simp only [mul_re, add_re, add_im]
        ring)
    (by simp only [mul_im, add_re, add_im]
        ring)
  mul_comm a b := EisensteinInt.ext
    (by simp only [mul_re]
        ring)
    (by simp only [mul_im]
        ring)
  natCast_zero := rfl
  natCast_succ _ := EisensteinInt.ext rfl (add_zero 0).symm
  intCast_ofNat _ := rfl
  intCast_negSucc _ := rfl

instance instNontrivial : Nontrivial EisensteinInt :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg EisensteinInt.re h)⟩⟩

end EisensteinInt

/-- The primitive cube root of unity $\omega = (0, 1) \in \mathbb{Z}[\omega]$. -/
@[expose]
def omega : EisensteinInt := ⟨0, 1⟩

@[simp] lemma omega_re : omega.re = 0 := rfl

@[simp] lemma omega_im : omega.im = 1 := rfl

/-- Cyclotomic relation $\omega^2 + \omega + 1 = 0$ in $\mathbb{Z}[\omega]$. -/
theorem omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  ext
  · decide
  · decide

/-- Basis decomposition $z = z.\mathrm{re} + z.\mathrm{im} \cdot \omega$ in
$\mathbb{Z}[\omega]$. -/
theorem eq_re_add_im_mul_omega (z : EisensteinInt) : z = z.re + z.im * omega := by
  ext
  · simp
  · simp

/-- Galois conjugation $\overline{a + b\omega} = (a - b) - b\omega$ on $\mathbb{Z}[\omega]$. -/
@[expose]
def eisensteinConj : EisensteinInt →+* EisensteinInt where
  toFun z := ⟨z.re - z.im, -z.im⟩
  map_one' := rfl
  map_mul' z w := EisensteinInt.ext
    (by
      simp only [EisensteinInt.mul_re, EisensteinInt.mul_im]
      ring)
    (by
      simp only [EisensteinInt.mul_im]
      ring)
  map_zero' := rfl
  map_add' z w := EisensteinInt.ext
    (by
      simp only [EisensteinInt.add_re, EisensteinInt.add_im]
      ring)
    (by
      simp only [EisensteinInt.add_im]
      ring)

/-- Integer-valued algebraic norm $N(a + b\omega) = a^2 - a b + b^2$ on $\mathbb{Z}[\omega]$. -/
@[expose]
def eisensteinNorm (z : EisensteinInt) : ℤ :=
  z.re ^ 2 - z.re * z.im + z.im ^ 2

/-- Natural-number algebraic norm $|N(z)|$ on $\mathbb{Z}[\omega]$. -/
@[expose]
def eisensteinNatNorm (z : EisensteinInt) : ℕ :=
  (eisensteinNorm z).natAbs

@[simp] lemma eisensteinNorm_zero : eisensteinNorm 0 = 0 := rfl

@[simp] lemma eisensteinNorm_one : eisensteinNorm 1 = 1 := rfl

@[simp] lemma eisensteinNorm_neg (z : EisensteinInt) :
    eisensteinNorm (-z) = eisensteinNorm z := by
  simp only [eisensteinNorm, EisensteinInt.neg_re, EisensteinInt.neg_im]
  ring

@[simp] lemma eisensteinNorm_intCast (n : ℤ) : eisensteinNorm n = n ^ 2 := by
  simp [eisensteinNorm]

/-- Product of an Eisenstein integer with its Galois conjugate equals its integer norm. -/
theorem mul_eisensteinConj (z : EisensteinInt) :
    z * eisensteinConj z = (eisensteinNorm z : EisensteinInt) := by
  ext
  · simp only [EisensteinInt.mul_re, eisensteinConj, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, eisensteinNorm, EisensteinInt.intCast_re]
    ring
  · simp only [EisensteinInt.mul_im, eisensteinConj, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, EisensteinInt.intCast_im]
    ring

/-- Completing the square: $4 N(a + b\omega) = (2a - b)^2 + 3 b^2$. -/
theorem four_mul_eisensteinNorm (z : EisensteinInt) :
    4 * eisensteinNorm z = (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 := by
  simp only [eisensteinNorm]
  ring

/-- Nonnegativity of the Eisenstein integer norm: $N(z) \ge 0$ for all
$z \in \mathbb{Z}[\omega]$. -/
theorem eisensteinNorm_nonneg (z : EisensteinInt) : 0 ≤ eisensteinNorm z := by
  have h := four_mul_eisensteinNorm z
  have h1 : 0 ≤ (2 * z.re - z.im) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ z.im ^ 2 := sq_nonneg _
  omega

/-- Cast of `eisensteinNatNorm` back to $\mathbb{Z}$ equals `eisensteinNorm`. -/
@[simp] theorem natCast_eisensteinNatNorm (z : EisensteinInt) :
    (eisensteinNatNorm z : ℤ) = eisensteinNorm z :=
  Int.natAbs_of_nonneg (eisensteinNorm_nonneg z)

theorem le_eisensteinNatNorm_iff {n : ℕ} {z : EisensteinInt} :
    n ≤ eisensteinNatNorm z ↔ (n : ℤ) ≤ eisensteinNorm z := by
  rw [← Int.ofNat_le, natCast_eisensteinNatNorm]

theorem eisensteinNatNorm_le_iff {z : EisensteinInt} {n : ℕ} :
    eisensteinNatNorm z ≤ n ↔ eisensteinNorm z ≤ (n : ℤ) := by
  rw [← Int.ofNat_le, natCast_eisensteinNatNorm]

theorem eisensteinNatNorm_lt_iff {z : EisensteinInt} {n : ℕ} :
    eisensteinNatNorm z < n ↔ eisensteinNorm z < (n : ℤ) := by
  rw [← Int.ofNat_lt, natCast_eisensteinNatNorm]

/-- Positive-definiteness of the Eisenstein norm: $N(z) = 0 \iff z = 0$. -/
@[simp] theorem eisensteinNorm_eq_zero_iff {z : EisensteinInt} :
    eisensteinNorm z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have h4 := four_mul_eisensteinNorm z
    rw [hz, mul_zero] at h4
    have h1 : 0 ≤ (2 * z.re - z.im) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ z.im ^ 2 := sq_nonneg _
    have him2 : z.im ^ 2 = 0 := by omega
    have him : z.im = 0 := sq_eq_zero_iff.mp him2
    have hre2 : (2 * z.re - z.im) ^ 2 = 0 := by omega
    have hre0 : 2 * z.re - z.im = 0 := sq_eq_zero_iff.mp hre2
    ext
    · simp only [EisensteinInt.zero_re]
      omega
    · exact him
  · rintro rfl
    rfl

/-- Strict positivity of the Eisenstein norm on nonzero elements. -/
theorem eisensteinNorm_pos_iff {z : EisensteinInt} : 0 < eisensteinNorm z ↔ z ≠ 0 := by
  constructor
  · rintro h rfl
    rw [eisensteinNorm_zero] at h
    exact lt_irrefl 0 h
  · intro hz
    have h0 : eisensteinNorm z ≠ 0 := mt eisensteinNorm_eq_zero_iff.mp hz
    have hnn := eisensteinNorm_nonneg z
    omega

/-- Multiplicativity of the Eisenstein norm: $N(z w) = N(z) N(w)$. -/
@[simp] theorem eisensteinNorm_mul (z w : EisensteinInt) :
    eisensteinNorm (z * w) = eisensteinNorm z * eisensteinNorm w := by
  simp only [eisensteinNorm, EisensteinInt.mul_re, EisensteinInt.mul_im]
  ring

@[simp] theorem eisensteinNatNorm_mul (z w : EisensteinInt) :
    eisensteinNatNorm (z * w) = eisensteinNatNorm z * eisensteinNatNorm w := by
  simp [eisensteinNatNorm, Int.natAbs_mul]

/-- Parallelogram inequality $N(z - w) \le 2 N(z) + 2 N(w)$ on $\mathbb{Z}[\omega]$. -/
theorem parallelogram_eisensteinNorm (z w : EisensteinInt) :
    eisensteinNorm (z - w) ≤ 2 * eisensteinNorm z + 2 * eisensteinNorm w := by
  have hsum : eisensteinNorm (z - w) + eisensteinNorm (z + w) =
      2 * eisensteinNorm z + 2 * eisensteinNorm w := by
    simp only [eisensteinNorm, EisensteinInt.sub_re, EisensteinInt.sub_im,
      EisensteinInt.add_re, EisensteinInt.add_im]
    ring
  have hnn := eisensteinNorm_nonneg (z + w)
  omega

instance instNoZeroDivisorsEisensteinInt : NoZeroDivisors EisensteinInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hn : eisensteinNorm a * eisensteinNorm b = 0 := by
      rw [← eisensteinNorm_mul, hab, eisensteinNorm_zero]
    rcases mul_eq_zero.mp hn with ha | hb
    · exact Or.inl (eisensteinNorm_eq_zero_iff.mp ha)
    · exact Or.inr (eisensteinNorm_eq_zero_iff.mp hb)

/-- Integral domain instance on $\mathbb{Z}[\omega]$ deduced from positive-definite norm
multiplicativity. -/
instance instIsDomainEisensteinInt : IsDomain EisensteinInt :=
  NoZeroDivisors.to_isDomain EisensteinInt

/-- Fraction field $F = \mathrm{Frac}(\mathbb{Z}[\omega])$ of the Eisenstein integers. -/
abbrev EisensteinFrac : Type := FractionRing EisensteinInt

/-! ### Norm Gap at $2$, Ramified Prime Witness, and the Sixfold Unit Group -/

/-- No Eisenstein integer has algebraic norm equal to $2$. -/
theorem eisensteinNorm_ne_two (z : EisensteinInt) : eisensteinNorm z ≠ 2 := by
  intro h2
  have h4 := four_mul_eisensteinNorm z
  rw [h2] at h4
  set t : ℤ := 2 * z.re - z.im
  have hmod : (t ^ 2 + 3 * z.im ^ 2) % 3 = 8 % 3 := congrArg (· % 3) h4.symm
  rw [Int.add_mul_emod_self_left, sq, Int.mul_emod] at hmod
  have ht0 : 0 ≤ t % 3 := Int.emod_nonneg t (by decide)
  have ht3 : t % 3 < 3 := Int.emod_lt_of_pos t (by decide)
  rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h0 | h1 | h2'
  · rw [h0] at hmod
    omega
  · rw [h1] at hmod
    omega
  · rw [h2'] at hmod
    omega

/-- The ramified Eisenstein element $1 - \omega$ above $3$ has algebraic norm $3$. -/
theorem eisensteinNorm_one_sub_omega : eisensteinNorm (1 - omega) = 3 := by
  decide

/-- An Eisenstein integer is a unit if and only if its algebraic norm equals $1$. -/
theorem isUnit_iff_eisensteinNorm_eq_one {z : EisensteinInt} :
    IsUnit z ↔ eisensteinNorm z = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : eisensteinNorm u.val * eisensteinNorm u.inv = 1 := by
      rw [← eisensteinNorm_mul, u.val_inv, eisensteinNorm_one]
    have hnn1 := eisensteinNorm_nonneg u.val
    have hinv_pos : 0 < eisensteinNorm u.inv := eisensteinNorm_pos_iff.mpr (Units.ne_zero u⁻¹)
    nlinarith
  · intro hz
    refine IsUnit.of_mul_eq_one (eisensteinConj z) ?_
    rw [mul_eisensteinConj, hz, Int.cast_one]

/-- $\mathbb{Z}[\omega]$ is not a field, witnessed by the nonzero non-unit $1 - \omega$ of norm
$3$. -/
theorem not_isField_eisensteinInt : ¬ IsField EisensteinInt := by
  intro hf
  have hne : (1 - omega : EisensteinInt) ≠ 0 := by decide
  obtain ⟨b, hb⟩ := hf.mul_inv_cancel hne
  have hu : IsUnit (1 - omega : EisensteinInt) := IsUnit.of_mul_eq_one b hb
  have hn := isUnit_iff_eisensteinNorm_eq_one.mp hu
  rw [eisensteinNorm_one_sub_omega] at hn
  omega

/-- The canonical sixth-root generator $-\omega \in \mathbb{Z}[\omega]^\times$ of the Eisenstein
unit group, with inverse $1 + \omega = -\omega^2$. -/
@[expose]
def negOmegaUnit : EisensteinIntˣ where
  val := -omega
  inv := 1 + omega
  val_inv := by
    ext
    · decide
    · decide
  inv_val := by
    ext
    · decide
    · decide

/-- Every unit of $\mathbb{Z}[\omega]$ is one of the six powers $(-\omega)^k$
($k \in \mathrm{Fin}\,6$). -/
theorem exists_fin_six_pow_negOmegaUnit (u : EisensteinIntˣ) :
    ∃ k : Fin 6, u = negOmegaUnit ^ (k : ℕ) := by
  have hn : eisensteinNorm u.val = 1 := isUnit_iff_eisensteinNorm_eq_one.mp u.isUnit
  have h4 := four_mul_eisensteinNorm u.val
  rw [hn] at h4
  set a : ℤ := u.val.re
  set b : ℤ := u.val.im
  have hsq1 : 0 ≤ (2 * a - b) ^ 2 := sq_nonneg _
  have hb2 : b ^ 2 ≤ 1 := by omega
  have hb_lo : -1 ≤ b := by nlinarith
  have hb_hi : b ≤ 1 := by nlinarith
  rcases (by omega : b = -1 ∨ b = 0 ∨ b = 1) with hb | hb | hb
  · have ha2 : (2 * a + 1) ^ 2 = 1 := by
      rw [hb] at h4
      linarith
    have ha_lo : -1 ≤ a := by nlinarith
    have ha_hi : a ≤ 0 := by nlinarith
    rcases (by omega : a = -1 ∨ a = 0) with ha | ha
    · exact ⟨2, Units.ext (EisensteinInt.ext ha hb)⟩
    · exact ⟨1, Units.ext (EisensteinInt.ext ha hb)⟩
  · have ha2 : a ^ 2 = 1 := by
      rw [hb] at h4
      nlinarith
    have ha_lo : -1 ≤ a := by nlinarith
    have ha_hi : a ≤ 1 := by nlinarith
    rcases (by omega : a = -1 ∨ a = 0 ∨ a = 1) with ha | ha | ha
    · exact ⟨3, Units.ext (EisensteinInt.ext ha hb)⟩
    · exfalso
      rw [ha] at ha2
      omega
    · exact ⟨0, Units.ext (EisensteinInt.ext ha hb)⟩
  · have ha2 : (2 * a - 1) ^ 2 = 1 := by
      rw [hb] at h4
      linarith
    have ha_lo : 0 ≤ a := by nlinarith
    have ha_hi : a ≤ 1 := by nlinarith
    rcases (by omega : a = 0 ∨ a = 1) with ha | ha
    · exact ⟨4, Units.ext (EisensteinInt.ext ha hb)⟩
    · exact ⟨5, Units.ext (EisensteinInt.ext ha hb)⟩

private lemma negOmegaUnit_pow_injOn_fin_six :
    Function.Injective (fun k : Fin 6 ↦ negOmegaUnit ^ (k : ℕ)) := by
  have hdec : ∀ i j : Fin 6, (negOmegaUnit ^ (i : ℕ)).val = (negOmegaUnit ^ (j : ℕ)).val →
      i = j := by decide
  intro i j hij
  exact hdec i j (congrArg Units.val hij)

private noncomputable def finSixEquivEisensteinUnits : Fin 6 ≃ EisensteinIntˣ :=
  Equiv.ofBijective (fun k : Fin 6 ↦ negOmegaUnit ^ (k : ℕ))
    ⟨negOmegaUnit_pow_injOn_fin_six,
     fun u ↦ (exists_fin_six_pow_negOmegaUnit u).imp fun _ hk ↦ hk.symm⟩

/-- The unit group $\mathbb{Z}[\omega]^\times$ has cardinality $6$. -/
theorem card_eisensteinUnits : Nat.card EisensteinIntˣ = 6 := by
  rw [Nat.card_congr finSixEquivEisensteinUnits.symm, Nat.card_fin]

/-! ### Sharp $1/3$ Hexagonal Voronoi Division and Euclidean/Dedekind Instances -/

private def ratEisensteinQuad (a b : ℚ) : ℚ :=
  a ^ 2 - a * b + b ^ 2

private lemma ratEisensteinQuad_same_sign {d e : ℚ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 2)
    (he0 : 0 ≤ e) (he : e ≤ 1 / 2) : 3 * ratEisensteinQuad d e ≤ 1 := by
  simp only [ratEisensteinQuad]
  rcases le_total d e with hde | hed
  · nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hde),
      mul_nonneg (by linarith : (0 : ℚ) ≤ 1 / 2 - e) (by linarith : (0 : ℚ) ≤ 1 / 2 + e)]
  · nlinarith [mul_nonneg he0 (sub_nonneg.mpr hed),
      mul_nonneg (by linarith : (0 : ℚ) ≤ 1 / 2 - d) (by linarith : (0 : ℚ) ≤ 1 / 2 + d)]

private lemma ratEisensteinQuad_opp_le {x y : ℚ} (hy0 : 0 ≤ y) (hyx : y ≤ x)
    (h2 : 2 * x + y ≤ 1) : 3 * ratEisensteinQuad x (-y) ≤ 1 := by
  simp only [ratEisensteinQuad]
  have h1 : 0 ≤ (x - y) * (x + 2 * y) :=
    mul_nonneg (sub_nonneg.mpr hyx) (by linarith)
  have hsq : (2 * x + y) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ 1 - (2 * x + y))
      (by linarith : (0 : ℚ) ≤ 1 + (2 * x + y))]
  nlinarith

private lemma ratEisensteinQuad_opp_gt {x y : ℚ} (hyx : y ≤ x) (hx : x ≤ 1 / 2)
    (h2 : 1 ≤ 2 * x + y) : 3 * ratEisensteinQuad (x - 1) (-y) ≤ 1 := by
  simp only [ratEisensteinQuad]
  have h1 : 0 ≤ (2 * x + y - 1) * (2 - x - 2 * y) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (x - y) * (1 - x + y) :=
    mul_nonneg (sub_nonneg.mpr hyx) (by linarith)
  nlinarith

private lemma ratEisensteinQuad_symm (a b : ℚ) :
    ratEisensteinQuad a b = ratEisensteinQuad b a := by
  simp only [ratEisensteinQuad]
  ring

private lemma ratEisensteinQuad_neg (a b : ℚ) :
    ratEisensteinQuad (-a) (-b) = ratEisensteinQuad a b := by
  simp only [ratEisensteinQuad]
  ring

/-- Hexagonal Voronoi rounding on $\mathbb{Q}^2$, selecting an Eisenstein lattice point within
algebraic-norm squared distance $1/3$ of $(u, v)$. -/
@[expose]
def hexRound (u v : ℚ) : EisensteinInt :=
  let m₀ : ℤ := round u
  let n₀ : ℤ := round v
  let d : ℚ := u - m₀
  let e : ℚ := v - n₀
  if 0 ≤ d ∧ e ≤ 0 then
    if -e ≤ d then
      if 2 * d - e ≤ 1 then ⟨m₀, n₀⟩ else ⟨m₀ + 1, n₀⟩
    else
      if -2 * e + d ≤ 1 then ⟨m₀, n₀⟩ else ⟨m₀, n₀ - 1⟩
  else if d ≤ 0 ∧ 0 ≤ e then
    if e ≤ -d then
      if -2 * d + e ≤ 1 then ⟨m₀, n₀⟩ else ⟨m₀ - 1, n₀⟩
    else
      if 2 * e - d ≤ 1 then ⟨m₀, n₀⟩ else ⟨m₀, n₀ + 1⟩
  else
    ⟨m₀, n₀⟩

private lemma three_mul_ratEisensteinQuad_hexRound_le (u v : ℚ) :
    3 * ratEisensteinQuad (u - (hexRound u v).re) (v - (hexRound u v).im) ≤ 1 := by
  have hdu : |u - round u| ≤ 1 / 2 := abs_sub_round u
  have hev : |v - round v| ≤ 1 / 2 := abs_sub_round v
  have hd_lo : -(1 / 2 : ℚ) ≤ u - round u := (abs_le.mp hdu).1
  have hd_hi : u - round u ≤ 1 / 2 := (abs_le.mp hdu).2
  have he_lo : -(1 / 2 : ℚ) ≤ v - round v := (abs_le.mp hev).1
  have he_hi : v - round v ≤ 1 / 2 := (abs_le.mp hev).2
  dsimp only [hexRound]
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · have hn : v - (round v : ℚ) = -(round v - v) := by ring
    rw [hn]
    exact ratEisensteinQuad_opp_le (by linarith [h1.2]) (by linarith) (by linarith)
  · push_cast
    have hm : u - ((round u : ℚ) + 1) = (u - round u) - 1 := by ring
    have hn : v - (round v : ℚ) = -(round v - v) := by ring
    rw [hm, hn]
    exact ratEisensteinQuad_opp_gt (by linarith) hd_hi (by linarith)
  · rw [ratEisensteinQuad_symm, ← ratEisensteinQuad_neg]
    have h1' : -(v - (round v : ℚ)) = round v - v := by ring
    rw [h1']
    exact ratEisensteinQuad_opp_le h1.1 (by linarith) (by linarith)
  · push_cast
    rw [ratEisensteinQuad_symm, ← ratEisensteinQuad_neg]
    have h1' : -(v - ((round v : ℚ) - 1)) = (round v - v) - 1 := by ring
    rw [h1']
    exact ratEisensteinQuad_opp_gt (by linarith) (by linarith) (by linarith)
  · rw [← ratEisensteinQuad_neg]
    have h1' : -(u - (round u : ℚ)) = round u - u := by ring
    rw [h1']
    exact ratEisensteinQuad_opp_le h5.2 (by linarith) (by linarith)
  · push_cast
    rw [← ratEisensteinQuad_neg]
    have h1' : -(u - ((round u : ℚ) - 1)) = (round u - u) - 1 := by ring
    rw [h1']
    exact ratEisensteinQuad_opp_gt (by linarith) (by linarith) (by linarith)
  · rw [ratEisensteinQuad_symm]
    have h2' : u - (round u : ℚ) = -(round u - u) := by ring
    rw [h2']
    exact ratEisensteinQuad_opp_le (by linarith [h5.1]) (by linarith) (by linarith)
  · push_cast
    rw [ratEisensteinQuad_symm]
    have h1' : v - ((round v : ℚ) + 1) = (v - round v) - 1 := by ring
    have h2' : u - (round u : ℚ) = -(round u - u) := by ring
    rw [h1', h2']
    exact ratEisensteinQuad_opp_gt (by linarith) he_hi (by linarith)
  · rcases le_total 0 (u - round u) with hd0 | hd0
    · have he0 : 0 ≤ v - round v := by
        by_contra hneg
        exact h1 ⟨hd0, le_of_not_ge hneg⟩
      exact ratEisensteinQuad_same_sign hd0 hd_hi he0 he_hi
    · have he0 : v - round v ≤ 0 := by
        by_contra hpos
        exact h5 ⟨hd0, le_of_not_ge hpos⟩
      rw [← ratEisensteinQuad_neg]
      exact ratEisensteinQuad_same_sign (by linarith) (by linarith) (by linarith) (by linarith)

/-- Hexagonal Euclidean quotient on $\mathbb{Z}[\omega]$. -/
@[expose]
def eisensteinDiv (x y : EisensteinInt) : EisensteinInt :=
  if y = 0 then 0
  else
    let z := x * eisensteinConj y
    let N : ℚ := (eisensteinNorm y : ℚ)
    hexRound ((z.re : ℚ) / N) ((z.im : ℚ) / N)

instance : Div EisensteinInt := ⟨eisensteinDiv⟩

instance : Mod EisensteinInt := ⟨fun x y ↦ x - (x / y) * y⟩

lemma div_zero_eisenstein (x : EisensteinInt) : x / 0 = 0 := by
  change eisensteinDiv x 0 = 0
  simp [eisensteinDiv]

lemma mod_def_eisenstein (x y : EisensteinInt) : x % y = x - (x / y) * y := rfl

lemma eq_div_mul_add_mod_eisenstein (x y : EisensteinInt) : x = (x / y) * y + x % y := by
  rw [mod_def_eisenstein]
  ring

/-- **Sharp $1/3$ Hexagonal Euclidean Remainder Bound**: for every $x, y \in \mathbb{Z}[\omega]$
with $y \neq 0$, the remainder $x \bmod y = x - (x / y) y$ satisfies $3 N(x \bmod y) \le N(y)$. -/
theorem three_mul_eisensteinNorm_mod_le (x : EisensteinInt) {y : EisensteinInt} (hy : y ≠ 0) :
    3 * eisensteinNorm (x % y) ≤ eisensteinNorm y := by
  have hNy_pos : 0 < eisensteinNorm y := eisensteinNorm_pos_iff.mpr hy
  have hNy_q : (0 : ℚ) < (eisensteinNorm y : ℚ) := Int.cast_pos.mpr hNy_pos
  have hNy_ne : (eisensteinNorm y : ℚ) ≠ 0 := ne_of_gt hNy_q
  let z := x * eisensteinConj y
  let N : ℚ := (eisensteinNorm y : ℚ)
  let q := hexRound ((z.re : ℚ) / N) ((z.im : ℚ) / N)
  have hdiv : x / y = q := by
    change eisensteinDiv x y = q
    simp [eisensteinDiv, hy, z, N, q]
  have hrc : (x % y) * eisensteinConj y = z - (eisensteinNorm y : EisensteinInt) * q := by
    rw [mod_def_eisenstein, sub_mul, hdiv, mul_assoc, mul_eisensteinConj, mul_comm q]
  have hnorm_mul : eisensteinNorm (x % y) * eisensteinNorm y =
      (z.re - eisensteinNorm y * q.re) ^ 2 -
        (z.re - eisensteinNorm y * q.re) * (z.im - eisensteinNorm y * q.im) +
        (z.im - eisensteinNorm y * q.im) ^ 2 := by
    have hec : eisensteinNorm (eisensteinConj y) = eisensteinNorm y := by
      simp only [eisensteinNorm, eisensteinConj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      ring
    set Mz : ℤ := eisensteinNorm y
    have hsub : z - (Mz : EisensteinInt) * q = ⟨z.re - Mz * q.re, z.im - Mz * q.im⟩ := by
      ext
      · simp
      · simp
    calc eisensteinNorm (x % y) * eisensteinNorm y
        = eisensteinNorm (x % y) * eisensteinNorm (eisensteinConj y) := by rw [hec]
      _ = eisensteinNorm ((x % y) * eisensteinConj y) := (eisensteinNorm_mul _ _).symm
      _ = eisensteinNorm ⟨z.re - Mz * q.re, z.im - Mz * q.im⟩ := by rw [hrc, hsub]
      _ = (z.re - Mz * q.re) ^ 2 - (z.re - Mz * q.re) * (z.im - Mz * q.im) +
            (z.im - Mz * q.im) ^ 2 := rfl
  have hrat_eq : (eisensteinNorm (x % y) : ℚ) / N =
      ratEisensteinQuad ((z.re : ℚ) / N - q.re) ((z.im : ℚ) / N - q.im) := by
    have hq_mul : (eisensteinNorm (x % y) : ℚ) * N =
        ((z.re : ℚ) - N * q.re) ^ 2 -
          ((z.re : ℚ) - N * q.re) * ((z.im : ℚ) - N * q.im) +
          ((z.im : ℚ) - N * q.im) ^ 2 := by
      dsimp only [N]
      exact_mod_cast hnorm_mul
    have hN0 : N ≠ 0 := hNy_ne
    simp only [ratEisensteinQuad]
    field_simp [hN0]
    linear_combination hq_mul
  have hbound := three_mul_ratEisensteinQuad_hexRound_le ((z.re : ℚ) / N) ((z.im : ℚ) / N)
  change 3 * ratEisensteinQuad ((z.re : ℚ) / N - q.re) ((z.im : ℚ) / N - q.im) ≤ 1 at hbound
  rw [← hrat_eq] at hbound
  have hq_le : ((3 * eisensteinNorm (x % y) : ℤ) : ℚ) ≤ (eisensteinNorm y : ℚ) := by
    have hm := mul_le_mul_of_nonneg_right hbound (le_of_lt hNy_q)
    dsimp only [N] at hm
    field_simp [hNy_ne] at hm
    push_cast
    linarith
  exact Int.cast_le.mp hq_le

/-- Explicit division with remainder satisfying $x = q y + r$ and $3 N(r) \le N(y)$ for all
$x, y \in \mathbb{Z}[\omega]$ with $y \neq 0$. -/
theorem exists_quot_rem_three_mul_norm_le (x : EisensteinInt) {y : EisensteinInt} (hy : y ≠ 0) :
    ∃ q r : EisensteinInt, x = q * y + r ∧ 3 * eisensteinNorm r ≤ eisensteinNorm y :=
  ⟨x / y, x % y, eq_div_mul_add_mod_eisenstein x y, three_mul_eisensteinNorm_mod_le x hy⟩

/-- Norm-Euclidean domain structure on the Eisenstein integers $\mathbb{Z}[\omega]$. -/
instance instEuclideanDomainEisensteinInt : EuclideanDomain EisensteinInt where
  quotient := (· / ·)
  quotient_zero := div_zero_eisenstein
  remainder := (· % ·)
  quotient_mul_add_remainder_eq x y := by
    rw [mul_comm y (x / y), ← eq_div_mul_add_mod_eisenstein]
  r a b := eisensteinNatNorm a < eisensteinNatNorm b
  r_wellFounded := (measure eisensteinNatNorm).wf
  remainder_lt x {y} hy := by
    rw [eisensteinNatNorm_lt_iff, natCast_eisensteinNatNorm]
    have h3 := three_mul_eisensteinNorm_mod_le x hy
    have hpos := eisensteinNorm_pos_iff.mpr hy
    have hnn := eisensteinNorm_nonneg (x % y)
    omega
  mul_left_not_lt a {b} hb := by
    apply not_lt_of_ge
    rw [eisensteinNatNorm_mul]
    have hpos : 0 < eisensteinNatNorm b := by
      rw [← Nat.succ_le_iff, le_eisensteinNatNorm_iff]
      have hp := eisensteinNorm_pos_iff.mpr hb
      omega
    exact Nat.le_mul_of_pos_right _ hpos

/-- Principal ideal domain instance on $\mathbb{Z}[\omega]$. -/
instance instIsPrincipalIdealRingEisensteinInt : IsPrincipalIdealRing EisensteinInt :=
  inferInstance

/-- Dedekind domain instance on $\mathbb{Z}[\omega]$. -/
instance instIsDedekindDomainEisensteinInt : IsDedekindDomain EisensteinInt :=
  inferInstance

/-! ### Height-One Prime Norms, Finiteness, and Small Residue Representatives -/

/-- Localization of $\mathbb{Z}[\omega]$ at any height-one prime ideal is a discrete valuation
ring. -/
noncomputable instance instIsDVRAtPrimeEisenstein
    (v : IsDedekindDomain.HeightOneSpectrum EisensteinInt) :
    IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    EisensteinInt v.ne_bot (Localization.AtPrime v.asIdeal)

/-- Canonical algebra structure from $\mathbb{Z}[\omega]_{\mathfrak{p}_v}$ to
$\mathrm{Frac}(\mathbb{Z}[\omega])$. -/
@[instance_reducible]
noncomputable instance instAlgebraAtPrimeEisensteinFrac
    (v : IsDedekindDomain.HeightOneSpectrum EisensteinInt) :
    Algebra (Localization.AtPrime v.asIdeal) EisensteinFrac :=
  RingHom.toAlgebra (IsLocalization.lift (M := v.asIdeal.primeCompl)
    (g := algebraMap EisensteinInt EisensteinFrac) fun s ↦
      IsUnit.mk0 _ (mt IsFractionRing.to_map_eq_zero_iff.mp
        (nonZeroDivisors.ne_zero (v.asIdeal.primeCompl_le_nonZeroDivisors s.2))))

instance instIsScalarTowerAtPrimeEisensteinFrac
    (v : IsDedekindDomain.HeightOneSpectrum EisensteinInt) :
    IsScalarTower EisensteinInt (Localization.AtPrime v.asIdeal) EisensteinFrac :=
  IsScalarTower.of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq _ x).symm

instance instIsFractionRingAtPrimeEisensteinFrac
    (v : IsDedekindDomain.HeightOneSpectrum EisensteinInt) :
    IsFractionRing (Localization.AtPrime v.asIdeal) EisensteinFrac :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    v.asIdeal.primeCompl (Localization.AtPrime v.asIdeal) EisensteinFrac

/-- Chosen principal generator $\pi_v \in \mathbb{Z}[\omega]$ of a height-one prime ideal $v$. -/
@[expose]
noncomputable def primeGenerator (v : IsDedekindDomain.HeightOneSpectrum EisensteinInt) :
    EisensteinInt :=
  Submodule.IsPrincipal.generator v.asIdeal

lemma span_primeGenerator (v : IsDedekindDomain.HeightOneSpectrum EisensteinInt) :
    Ideal.span {primeGenerator v} = v.asIdeal :=
  Ideal.span_singleton_generator v.asIdeal

lemma primeGenerator_ne_zero (v : IsDedekindDomain.HeightOneSpectrum EisensteinInt) :
    primeGenerator v ≠ 0 := by
  intro h0
  apply v.ne_bot
  rw [← span_primeGenerator v, h0, Ideal.span_singleton_eq_bot]

lemma primeGenerator_prime (v : IsDedekindDomain.HeightOneSpectrum EisensteinInt) :
    Prime (primeGenerator v) := by
  rw [← Ideal.span_singleton_prime (primeGenerator_ne_zero v), span_primeGenerator]
  exact v.isPrime

lemma primeGenerator_irreducible (v : IsDedekindDomain.HeightOneSpectrum EisensteinInt) :
    Irreducible (primeGenerator v) :=
  (primeGenerator_prime v).irreducible

/-- Intrinsic natural norm $N(v) = |N(\pi_v)|$ of a height-one prime $v$ of
$\mathbb{Z}[\omega]$. -/
@[expose]
noncomputable def primeNatNorm (v : IsDedekindDomain.HeightOneSpectrum EisensteinInt) : ℕ :=
  eisensteinNatNorm (primeGenerator v)

/-- Every height-one prime $v$ of $\mathbb{Z}[\omega]$ has prime norm $N(v) \ge 3$. -/
theorem three_le_primeNatNorm (v : IsDedekindDomain.HeightOneSpectrum EisensteinInt) :
    3 ≤ primeNatNorm v := by
  rw [primeNatNorm, le_eisensteinNatNorm_iff]
  have hpos := eisensteinNorm_pos_iff.mpr (primeGenerator_ne_zero v)
  have hne1 : eisensteinNorm (primeGenerator v) ≠ 1 :=
    mt isUnit_iff_eisensteinNorm_eq_one.mpr (primeGenerator_irreducible v).not_isUnit
  have hne2 := eisensteinNorm_ne_two (primeGenerator v)
  omega

/-- Explicit unfolding of `primeNatNorm` as the natural norm of `primeGenerator`. -/
theorem primeNatNorm_def (v : IsDedekindDomain.HeightOneSpectrum EisensteinInt) :
    primeNatNorm v = eisensteinNatNorm (primeGenerator v) :=
  rfl

/-- Unit in $\mathrm{Frac}(\mathbb{Z}[\omega])^\times$ attached to a nonzero Eisenstein integer. -/
@[expose]
noncomputable def fracUnitOfNeZero {a : EisensteinInt} (ha : a ≠ 0) : EisensteinFracˣ :=
  Units.mk0 (algebraMap EisensteinInt EisensteinFrac a)
    ((map_ne_zero_iff (algebraMap EisensteinInt EisensteinFrac)
      (IsFractionRing.injective EisensteinInt EisensteinFrac)).mpr ha)

@[simp] lemma coe_fracUnitOfNeZero {a : EisensteinInt} (ha : a ≠ 0) :
    (fracUnitOfNeZero ha : EisensteinFrac) = algebraMap EisensteinInt EisensteinFrac a := rfl

lemma fracUnitOfNeZero_mul {a b : EisensteinInt} (ha : a ≠ 0) (hb : b ≠ 0) :
    fracUnitOfNeZero (mul_ne_zero ha hb) = fracUnitOfNeZero ha * fracUnitOfNeZero hb := by
  ext
  simp [fracUnitOfNeZero]

lemma ne_zero_of_notMem_ideal {I : Ideal EisensteinInt} {x : EisensteinInt} (hx : x ∉ I) :
    x ≠ 0 := by
  rintro rfl
  exact hx I.zero_mem

private lemma finite_eisensteinNatNorm_le (M : ℕ) :
    {z : EisensteinInt | eisensteinNatNorm z ≤ M}.Finite := by
  let L : ℤ := 2 * ((M : ℤ) + 1)
  let N_bnd : ℕ := 4 * (M + 1) + 1
  let B : Finset (ℕ × ℕ) := Finset.range N_bnd ×ˢ Finset.range N_bnd
  refine (B.finite_toSet.image
    fun p : ℕ × ℕ ↦ (⟨(p.1 : ℤ) - L, (p.2 : ℤ) - L⟩ : EisensteinInt)).subset ?_
  intro z hz
  have hnorm : eisensteinNorm z ≤ (M : ℤ) := eisensteinNatNorm_le_iff.mp hz
  have h4 := four_mul_eisensteinNorm z
  have hsq1 : 0 ≤ (2 * z.re - z.im) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ z.im ^ 2 := sq_nonneg _
  have hM_sq : 4 * (M : ℤ) ≤ L ^ 2 := by
    dsimp only [L]
    nlinarith [sq_nonneg (M : ℤ)]
  have hb_sq : z.im ^ 2 ≤ L ^ 2 := by nlinarith
  have hL0 : 0 ≤ L := by
    dsimp only [L]
    omega
  have hb_lo : -L ≤ z.im := by nlinarith
  have hb_hi : z.im ≤ L := by nlinarith
  have ht_sq : (2 * z.re - z.im) ^ 2 ≤ L ^ 2 := by nlinarith
  have ht_lo : -L ≤ 2 * z.re - z.im := by nlinarith
  have ht_hi : 2 * z.re - z.im ≤ L := by nlinarith
  have ha_lo : -L ≤ z.re := by omega
  have ha_hi : z.re ≤ L := by omega
  refine ⟨((z.re + L).toNat, (z.im + L).toNat), ?_, ?_⟩
  · simp only [B, N_bnd, L, Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    omega
  · ext
    · dsimp only [L]
      omega
    · dsimp only [L]
      omega

/-- For every $M \in \mathbb{N}$, only finitely many height-one primes $v$ of $\mathbb{Z}[\omega]$
satisfy $N(v) \le M$. -/
theorem finite_primeNatNorm_le (M : ℕ) :
    {v : IsDedekindDomain.HeightOneSpectrum EisensteinInt | primeNatNorm v ≤ M}.Finite := by
  have hinj : Function.Injective primeGenerator := fun v₁ v₂ h ↦ by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rw [← span_primeGenerator v₁, ← span_primeGenerator v₂, h]
  exact (finite_eisensteinNatNorm_le M).preimage hinj.injOn

/-- Every residue unit in $\kappa(v)^\times$ lifts to $r \in \mathbb{Z}[\omega] \setminus
\mathfrak{p}_v$ satisfying $3 N(r) \le N(\pi_v)$. -/
theorem exists_small_rep_of_residueUnit
    (v : IsDedekindDomain.HeightOneSpectrum EisensteinInt)
    (κ : (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ) :
    ∃ r : EisensteinInt, r ∉ v.asIdeal ∧
      3 * eisensteinNorm r ≤ eisensteinNorm (primeGenerator v) ∧
      algebraMap EisensteinInt v.asIdeal.ResidueField r = (κ : v.asIdeal.ResidueField) := by
  obtain ⟨x, hx⟩ := Ideal.algebraMap_residueField_surjective v.asIdeal (κ : v.asIdeal.ResidueField)
  let π := primeGenerator v
  have hπ0 : π ≠ 0 := primeGenerator_ne_zero v
  let r := x % π
  have h3 := three_mul_eisensteinNorm_mod_le x hπ0
  have hπ_mem : π ∈ v.asIdeal := by
    rw [← span_primeGenerator v]
    exact Ideal.subset_span rfl
  have hπ_zero : algebraMap EisensteinInt v.asIdeal.ResidueField π = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr hπ_mem
  have hr_res : algebraMap EisensteinInt v.asIdeal.ResidueField r =
      (κ : v.asIdeal.ResidueField) := by
    dsimp only [r]
    rw [mod_def_eisenstein, map_sub, map_mul, hπ_zero, mul_zero, sub_zero, hx]
  have hr_notMem : r ∉ v.asIdeal := by
    rw [← Ideal.algebraMap_residueField_eq_zero, hr_res]
    exact κ.ne_zero
  exact ⟨r, hr_notMem, h3, hr_res⟩

lemma small_rep_natNorm_le_pred
    (v : IsDedekindDomain.HeightOneSpectrum EisensteinInt) {r : EisensteinInt}
    (hr : r ≠ 0) (h3 : 3 * eisensteinNorm r ≤ eisensteinNorm (primeGenerator v)) :
    eisensteinNatNorm r ≤ primeNatNorm v - 1 := by
  have hpos := eisensteinNorm_pos_iff.mpr hr
  have hπ_pos := eisensteinNorm_pos_iff.mpr (primeGenerator_ne_zero v)
  have hlt : eisensteinNorm r < eisensteinNorm (primeGenerator v) := by omega
  have hnat_lt : eisensteinNatNorm r < primeNatNorm v := by
    rw [primeNatNorm, eisensteinNatNorm_lt_iff, natCast_eisensteinNatNorm]
    exact hlt
  omega

lemma primeGenerator_irreducible_in_localization
    (v : IsDedekindDomain.HeightOneSpectrum EisensteinInt) :
    Irreducible
      (algebraMap EisensteinInt (Localization.AtPrime v.asIdeal) (primeGenerator v)) := by
  let Rᵥ := Localization.AtPrime v.asIdeal
  let ϖ : Rᵥ := algebraMap EisensteinInt Rᵥ (primeGenerator v)
  have hmax : Ideal.span {ϖ} = IsLocalRing.maximalIdeal Rᵥ := by
    calc Ideal.span {ϖ}
        = Ideal.map (algebraMap EisensteinInt Rᵥ) (Ideal.span {primeGenerator v}) := by
          rw [Ideal.map_span, Set.image_singleton]
      _ = Ideal.map (algebraMap EisensteinInt Rᵥ) v.asIdeal := by
          rw [span_primeGenerator]
      _ = IsLocalRing.maximalIdeal Rᵥ := Localization.AtPrime.map_eq_maximalIdeal
  have hne0 : ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective Rᵥ
      v.asIdeal.primeCompl_le_nonZeroDivisors)).mpr (primeGenerator_ne_zero v)
  have hpr_ideal : (Ideal.span {ϖ}).IsPrime :=
    hmax.symm ▸ (IsLocalRing.maximalIdeal.isMaximal Rᵥ).isPrime
  exact ((Ideal.span_singleton_prime hne0).mp hpr_ideal).irreducible

end PaperLib.NumberTheory.Iwasawa.TameKernelFinite.EisensteinDivision
