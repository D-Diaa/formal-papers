module

public import PaperLib.NumberTheory.Zsqrtd.GaussDivision

/-!
# Norm-Euclidean Division on Real Quadratic Rings $\mathbb{Z}[\sqrt{d}]$ ($2 \le d \le 3$)

Extending `PaperLib.NumberTheory.Zsqrtd.GaussDivision` from negative radicands $-2 \le d < 0$
to the real quadratic integer rings $\mathbb{Z}[\sqrt{d}]$ with $2 \le d \le 3$ (specifically
$d \in \{2, 3\}$), this module establishes nondegeneracy of the algebraic norm for nonsquare
radicands, defines signed nearest-integer Euclidean division on $\mathbb{Z}[\sqrt{d}]$, proves
strict decay of $|\mathrm{Nm}(r)|$ under division, and constructs explicit `EuclideanDomain`,
`UniqueFactorizationMonoid`, and `IsPrincipalIdealRing` witnesses under standard Lean axioms.

## Main declarations

- `Zsqrtd.norm_ne_zero_of_not_isSquare`: nonvanishing of $z.\mathrm{norm}$ for $z \ne 0$ when $d$
  is not a square in $\mathbb{Z}$.
- `Zsqrtd.signedNearestDiv`, `Zsqrtd.signedNearestMod`: signed nearest-integer Euclidean quotient
  and remainder on $\mathbb{Z}[\sqrt{d}]$ handling both positive and negative divisor norms.
- `Zsqrtd.natAbs_norm_signedNearestMod_lt`: strict norm inequality
  $|\mathrm{Nm}(\mathrm{signedNearestMod}(x, y))| < |\mathrm{Nm}(y)|$ for $2 \le d \le 3$ and
  $y \ne 0$.
- `Zsqrtd.euclideanDomainOfTwoLeLeThree`, `Zsqrtd.uniqueFactorizationMonoid_of_two_le_le_three`,
  `Zsqrtd.isPrincipalIdealRing_of_two_le_le_three`: explicit norm-Euclidean domain structure and
  UFD/PID consequences on $\mathbb{Z}[\sqrt{d}]$ for $2 \le d \le 3$.
-/

public section

private lemma not_isSquare_of_two_le_le_three {d : ℤ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    ¬ IsSquare d := by
  rintro ⟨k, hk⟩
  have hcases : k ≤ -2 ∨ (-1 ≤ k ∧ k ≤ 1) ∨ 2 ≤ k := by omega
  rcases hcases with h | ⟨h1, h2⟩ | h <;> nlinarith

private lemma two_mul_sub_mul_ediv_pos_sq_le {a n : ℤ} (hn : 0 < n) :
    (2 * (a - n * ((2 * a + n) / (2 * n)))) ^ 2 ≤ n ^ 2 := by
  have h1 := Int.emod_nonneg (2 * a + n) (by omega : 2 * n ≠ 0)
  have h2 := Int.emod_lt_of_pos (2 * a + n) (by omega : 0 < 2 * n)
  rw [Int.emod_def] at h1 h2
  nlinarith

private lemma two_mul_sub_mul_ediv_neg_sq_le {a n : ℤ} (hn : n < 0) :
    (2 * (a - n * ((2 * a - n) / (2 * n)))) ^ 2 ≤ n ^ 2 := by
  have h1 := Int.emod_nonneg (2 * a - n) (by omega : 2 * n ≠ 0)
  have h2 := Int.emod_lt (2 * a - n) (by omega : 2 * n ≠ 0)
  rw [Int.emod_def] at h1 h2
  have habs : ((2 * n).natAbs : ℤ) = -(2 * n) := by omega
  nlinarith

namespace Zsqrtd

/-- For any integer $d$ that is not a square in $\mathbb{Z}$, every nonzero element
$z \in \mathbb{Z}[\sqrt{d}]$ has nonzero norm $z.\mathrm{norm} \ne 0$. -/
theorem norm_ne_zero_of_not_isSquare {d : ℤ} (hsq : ¬ IsSquare d) {z : ℤ√d} (hz : z ≠ 0) :
    z.norm ≠ 0 :=
  (Zsqrtd.norm_eq_zero (fun n h ↦ hsq ⟨n, h⟩) z).not.mpr hz

/-- Signed nearest-integer Euclidean quotient in $\mathbb{Z}[\sqrt{d}]$, rounding the coordinates
of $x \overline{y} / N(y)$ to the nearest integer for any $y \ne 0$ (using
$(2 a + N(y)) / (2 N(y))$ when $N(y) \ge 0$ and $(2 a - N(y)) / (2 N(y))$ when $N(y) < 0$), and
returning $0$ when $y = 0$. -/
def signedNearestDiv {d : ℤ} (x y : ℤ√d) : ℤ√d :=
  if y = 0 then 0
  else
    let n := y.norm; let w := x * star y
    if 0 ≤ n then ⟨(2 * w.re + n) / (2 * n), (2 * w.im + n) / (2 * n)⟩
    else ⟨(2 * w.re - n) / (2 * n), (2 * w.im - n) / (2 * n)⟩

/-- Definitional formula for `Zsqrtd.signedNearestDiv`. -/
theorem signedNearestDiv_def {d : ℤ} (x y : ℤ√d) :
    signedNearestDiv x y =
      if y = 0 then 0
      else
        let n := y.norm; let w := x * star y
        if 0 ≤ n then ⟨(2 * w.re + n) / (2 * n), (2 * w.im + n) / (2 * n)⟩
        else ⟨(2 * w.re - n) / (2 * n), (2 * w.im - n) / (2 * n)⟩ := by
  unfold signedNearestDiv; rfl

/-- Dividing any element of $\mathbb{Z}[\sqrt{d}]$ by $0$ yields signed nearest-integer quotient
$0$. -/
@[simp, grind =]
theorem signedNearestDiv_zero {d : ℤ} (x : ℤ√d) : signedNearestDiv x 0 = 0 := by
  simp [signedNearestDiv_def]

/-- Coordinate formula for `Zsqrtd.signedNearestDiv x y` when $y \ne 0$. -/
@[simp]
theorem signedNearestDiv_of_ne_zero {d : ℤ} (x : ℤ√d) {y : ℤ√d} (hy : y ≠ 0) :
    signedNearestDiv x y =
      if 0 ≤ y.norm then
        ⟨(2 * (x * star y).re + y.norm) / (2 * y.norm),
          (2 * (x * star y).im + y.norm) / (2 * y.norm)⟩
      else
        ⟨(2 * (x * star y).re - y.norm) / (2 * y.norm),
          (2 * (x * star y).im - y.norm) / (2 * y.norm)⟩ := by
  simp [signedNearestDiv_def, hy]

/-- Signed nearest-integer Euclidean remainder $x - y \cdot \mathrm{signedNearestDiv}(x, y)$ in
$\mathbb{Z}[\sqrt{d}]$. -/
def signedNearestMod {d : ℤ} (x y : ℤ√d) : ℤ√d := x - y * signedNearestDiv x y

/-- Definitional formula for `Zsqrtd.signedNearestMod`. -/
theorem signedNearestMod_def {d : ℤ} (x y : ℤ√d) :
    signedNearestMod x y = x - y * signedNearestDiv x y := by
  unfold signedNearestMod; rfl

/-- Dividing $x \in \mathbb{Z}[\sqrt{d}]$ by $0$ leaves signed nearest-integer remainder $x$. -/
@[simp, grind =]
theorem signedNearestMod_zero {d : ℤ} (x : ℤ√d) : signedNearestMod x 0 = x := by
  simp [signedNearestMod_def]

/-- Euclidean division identity
$y \cdot \mathrm{signedNearestDiv}(x, y) + \mathrm{signedNearestMod}(x, y) = x$ in
$\mathbb{Z}[\sqrt{d}]$. -/
@[simp, grind =]
theorem mul_signedNearestDiv_add_signedNearestMod {d : ℤ} (x y : ℤ√d) :
    y * signedNearestDiv x y + signedNearestMod x y = x := by
  simp [signedNearestMod_def]

/-- Coordinate expansion of `signedNearestMod x y * star y` in $\mathbb{Z}[\sqrt{d}]$. -/
theorem signedNearestMod_mul_star_eq {d : ℤ} (x y : ℤ√d) :
    signedNearestMod x y * star y =
      ⟨(x * star y).re - y.norm * (signedNearestDiv x y).re,
        (x * star y).im - y.norm * (signedNearestDiv x y).im⟩ := by
  have hys : y * signedNearestDiv x y * star y = (y * star y) * signedNearestDiv x y := by ring
  rw [signedNearestMod_def, sub_mul, hys, ← Zsqrtd.norm_eq_mul_conj]
  ext <;> simp

/-- For $2 \le d \le 3$, `signedNearestMod x y` has strictly smaller absolute norm than any
nonzero divisor $y \in \mathbb{Z}[\sqrt{d}]$. -/
theorem natAbs_norm_signedNearestMod_lt {d : ℤ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) (x : ℤ√d)
    {y : ℤ√d} (hy : y ≠ 0) : (signedNearestMod x y).norm.natAbs < y.norm.natAbs := by
  have hn : y.norm ≠ 0 :=
    norm_ne_zero_of_not_isSquare (not_isSquare_of_two_le_le_three hd2 hd3) hy
  let w := x * star y; let r := signedNearestMod x y * star y
  have hr : r =
      ⟨w.re - y.norm * (signedNearestDiv x y).re,
        w.im - y.norm * (signedNearestDiv x y).im⟩ :=
    signedNearestMod_mul_star_eq x y
  have hre_le : (2 * r.re) ^ 2 ≤ y.norm ^ 2 := by
    rw [hr, signedNearestDiv_of_ne_zero x hy]
    split_ifs with hnonneg
    · exact two_mul_sub_mul_ediv_pos_sq_le (by omega)
    · exact two_mul_sub_mul_ediv_neg_sq_le (by omega)
  have him_le : (2 * r.im) ^ 2 ≤ y.norm ^ 2 := by
    rw [hr, signedNearestDiv_of_ne_zero x hy]
    split_ifs with hnonneg
    · exact two_mul_sub_mul_ediv_pos_sq_le (by omega)
    · exact two_mul_sub_mul_ediv_neg_sq_le (by omega)
  have hnorm_r : r.norm = (signedNearestMod x y).norm * y.norm := by
    simp [r, Zsqrtd.norm_mul, Zsqrtd.norm_conj]
  have h4 : 4 * r.norm = (2 * r.re) ^ 2 - d * (2 * r.im) ^ 2 := by rw [Zsqrtd.norm_def]; ring
  have hbound : -y.norm ^ 2 < r.norm ∧ r.norm < y.norm ^ 2 := by
    have hnsq : 0 < y.norm ^ 2 := sq_pos_of_ne_zero hn
    have him_nonneg : 0 ≤ (2 * r.im) ^ 2 := sq_nonneg _
    have hre_nonneg : 0 ≤ (2 * r.re) ^ 2 := sq_nonneg _
    constructor <;> nlinarith
  rw [hnorm_r] at hbound
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have h1 : y.norm < (signedNearestMod x y).norm := by nlinarith
    have h2 : (signedNearestMod x y).norm < -y.norm := by nlinarith
    omega
  · have h1 : -y.norm < (signedNearestMod x y).norm := by nlinarith
    have h2 : (signedNearestMod x y).norm < y.norm := by nlinarith
    omega

/-- For $2 \le d \le 3$ ($d \in \{2, 3\}$), $\mathbb{Z}[\sqrt{d}]$ is a Euclidean domain with
respect to the absolute algebraic norm. -/
@[instance_reducible]
def euclideanDomainOfTwoLeLeThree {d : ℤ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    EuclideanDomain (ℤ√d) where
  quotient := signedNearestDiv
  quotient_zero := signedNearestDiv_zero
  remainder := signedNearestMod
  quotient_mul_add_remainder_eq := mul_signedNearestDiv_add_signedNearestMod
  r a b := a.norm.natAbs < b.norm.natAbs
  r_wellFounded := InvImage.wf (fun a : ℤ√d ↦ a.norm.natAbs) WellFoundedRelation.wf
  remainder_lt a _ hb := natAbs_norm_signedNearestMod_lt hd2 hd3 a hb
  mul_left_not_lt a b hb := by
    have hsq : ¬ IsSquare d := not_isSquare_of_two_le_le_three hd2 hd3
    have hbn : 0 < b.norm.natAbs := Int.natAbs_pos.mpr (norm_ne_zero_of_not_isSquare hsq hb)
    rw [Zsqrtd.norm_mul, Int.natAbs_mul, not_lt]
    exact Nat.le_mul_of_pos_right _ hbn

/-- For $2 \le d \le 3$ ($d \in \{2, 3\}$), $\mathbb{Z}[\sqrt{d}]$ is a unique factorization
domain. -/
theorem uniqueFactorizationMonoid_of_two_le_le_three {d : ℤ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    UniqueFactorizationMonoid (ℤ√d) :=
  let _ : EuclideanDomain (ℤ√d) := euclideanDomainOfTwoLeLeThree hd2 hd3
  inferInstance

/-- For $2 \le d \le 3$ ($d \in \{2, 3\}$), $\mathbb{Z}[\sqrt{d}]$ is a principal ideal domain. -/
theorem isPrincipalIdealRing_of_two_le_le_three {d : ℤ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    IsPrincipalIdealRing (ℤ√d) :=
  let _ : EuclideanDomain (ℤ√d) := euclideanDomainOfTwoLeLeThree hd2 hd3
  inferInstance

end Zsqrtd
