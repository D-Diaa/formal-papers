module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Parahoric Haar Indices and Prasad's Tamagawa Volume Formula for Unitary Groups

This module formalizes Gopal Prasad's local Tamagawa volume formula (Prasad 1989, *Publ. Math.
Inst. Hautes Études Sci.* **69**, 91–114, Theorem 3.7) for Bruhat–Tits parahoric subgroups of
special unitary groups $\mathrm{SU}(V)(F_v)$ and Hermitian lattice stabilizers in
$\mathrm{U}(V)(F_v)$ of rank $n \ge 2$ over non-archimedean local fields with residue cardinality
$q_v \ge 2$, together with topological-group Haar measure index reciprocity.
-/

@[expose] public section

namespace RepresentationTheory.PadicGroups.ParahoricHaarIndex

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Hermitian Matrix Subgroups and Fundamental Degrees -/

/-- The $\sigma$-conjugate transpose $(A^{*_\sigma})_{i,j} = \sigma(A_{j,i})$ on $M_n(R)$. -/
def conjTransposeMap {n : ℕ} {R : Type*} [CommRing R] (σ : R →+* R)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := (σ.mapMatrix A).transpose

/-- The $\sigma$-conjugate transpose preserves the identity matrix. -/
@[scoped simp]
theorem conjTransposeMap_one {n : ℕ} {R : Type*} [CommRing R] (σ : R →+* R) :
    conjTransposeMap σ (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  unfold conjTransposeMap
  rw [map_one]
  exact Matrix.transpose_one

/-- The $\sigma$-conjugate transpose reverses matrix multiplication. -/
theorem conjTransposeMap_mul {n : ℕ} {R : Type*} [CommRing R] (σ : R →+* R)
    (A B : Matrix (Fin n) (Fin n) R) :
    conjTransposeMap σ (A * B) = conjTransposeMap σ B * conjTransposeMap σ A := by
  unfold conjTransposeMap
  rw [map_mul]
  exact Matrix.transpose_mul (σ.mapMatrix A) (σ.mapMatrix B)

/-- The determinant of the $\sigma$-conjugate transpose equals $\sigma(\det A)$. -/
@[scoped simp]
theorem conjTransposeMap_det {n : ℕ} {R : Type*} [CommRing R] (σ : R →+* R)
    (A : Matrix (Fin n) (Fin n) R) : (conjTransposeMap σ A).det = σ A.det := by
  unfold conjTransposeMap
  rw [Matrix.det_transpose]
  exact (RingHom.map_det σ A).symm

/-- When $\sigma$ is involutive, `conjTransposeMap σ` is an involution on $M_n(R)$. -/
theorem conjTransposeMap_involutive {n : ℕ} {R : Type*} [CommRing R] (σ : R →+* R)
    (hσ : Function.Involutive σ) (A : Matrix (Fin n) (Fin n) R) :
    conjTransposeMap σ (conjTransposeMap σ A) = A :=
  Matrix.ext fun i j => hσ (A i j)

/-- The $J$-unitary subgroup $\mathrm{U}(J, \sigma) \le \mathrm{GL}_n(R)$ defined by
$g^{*_\sigma} J g = J$. -/
def hermitianUnitarySubgroup (n : ℕ) (R : Type*) [CommRing R] (σ : R →+* R)
    (J : Matrix (Fin n) (Fin n) R) : Subgroup (Matrix.GeneralLinearGroup (Fin n) R) :=
  ⟨⟨⟨{g | conjTransposeMap σ g.val * J * g.val = J}, by
      intro a b ha hb
      change conjTransposeMap σ (a.val * b.val) * J * (a.val * b.val) = J
      rw [conjTransposeMap_mul]
      calc
        (conjTransposeMap σ b.val * conjTransposeMap σ a.val) * J * (a.val * b.val)
          = conjTransposeMap σ b.val * (conjTransposeMap σ a.val * J * a.val) * b.val := by
              simp only [Matrix.mul_assoc]
        _ = conjTransposeMap σ b.val * J * b.val := by rw [ha]
        _ = J := hb⟩, by
      change conjTransposeMap σ (1 : Matrix (Fin n) (Fin n) R) * J * 1 = J
      rw [conjTransposeMap_one, one_mul, mul_one]⟩, by
    intro g hg
    change conjTransposeMap σ g⁻¹.val * J * g⁻¹.val = J
    have hmul : g.val * g⁻¹.val = 1 := Units.mul_inv g
    have hct : conjTransposeMap σ g⁻¹.val * conjTransposeMap σ g.val = 1 := by
      rw [← conjTransposeMap_mul, hmul, conjTransposeMap_one]
    calc
      conjTransposeMap σ g⁻¹.val * J * g⁻¹.val
        = conjTransposeMap σ g⁻¹.val * (conjTransposeMap σ g.val * J * g.val) * g⁻¹.val := by
            nth_rw 1 [← hg]
      _ = (conjTransposeMap σ g⁻¹.val * conjTransposeMap σ g.val) * J * (g.val * g⁻¹.val) := by
            simp only [Matrix.mul_assoc]
      _ = 1 * J * 1 := by rw [hct, hmul]
      _ = J := by rw [one_mul, mul_one]⟩

/-- Membership criterion for `hermitianUnitarySubgroup`. -/
@[scoped simp]
theorem mem_hermitianUnitarySubgroup_iff {n : ℕ} {R : Type*} [CommRing R] (σ : R →+* R)
    (J : Matrix (Fin n) (Fin n) R) (g : Matrix.GeneralLinearGroup (Fin n) R) :
    g ∈ hermitianUnitarySubgroup n R σ J ↔ conjTransposeMap σ g.val * J * g.val = J := Iff.rfl

/-- The special $J$-unitary subgroup $\mathrm{SU}(J, \sigma) \le \mathrm{GL}_n(R)$ defined by
$g^{*_\sigma} J g = J$ and $\det g = 1$. -/
def hermitianSpecialUnitarySubgroup (n : ℕ) (R : Type*) [CommRing R] (σ : R →+* R)
    (J : Matrix (Fin n) (Fin n) R) : Subgroup (Matrix.GeneralLinearGroup (Fin n) R) :=
  ⟨⟨⟨{g | conjTransposeMap σ g.val * J * g.val = J ∧ g.val.det = 1}, by
      intro a b ha hb
      refine ⟨(hermitianUnitarySubgroup n R σ J).mul_mem ha.1 hb.1, ?_⟩
      change (a.val * b.val).det = 1
      rw [Matrix.det_mul, ha.2, hb.2, mul_one]⟩,
    ⟨(hermitianUnitarySubgroup n R σ J).one_mem, Matrix.det_one⟩⟩, by
    intro g hg
    refine ⟨(hermitianUnitarySubgroup n R σ J).inv_mem hg.1, ?_⟩
    have hmul : (g.val * g⁻¹.val).det = (1 : Matrix (Fin n) (Fin n) R).det :=
      congrArg Matrix.det (Units.mul_inv g)
    rw [Matrix.det_mul, Matrix.det_one, hg.2, one_mul] at hmul
    exact hmul⟩

/-- Membership criterion for `hermitianSpecialUnitarySubgroup`. -/
@[scoped simp]
theorem mem_hermitianSpecialUnitarySubgroup_iff {n : ℕ} {R : Type*} [CommRing R] (σ : R →+* R)
    (J : Matrix (Fin n) (Fin n) R) (g : Matrix.GeneralLinearGroup (Fin n) R) :
    g ∈ hermitianSpecialUnitarySubgroup n R σ J ↔
      conjTransposeMap σ g.val * J * g.val = J ∧ g.val.det = 1 := Iff.rfl

/-- Subgroup inclusion $\mathrm{SU}(J, \sigma) \le \mathrm{U}(J, \sigma)$. -/
theorem hermitianSpecialUnitarySubgroup_le (n : ℕ) (R : Type*) [CommRing R] (σ : R →+* R)
    (J : Matrix (Fin n) (Fin n) R) :
    hermitianSpecialUnitarySubgroup n R σ J ≤ hermitianUnitarySubgroup n R σ J := fun _ hg => hg.1

/-- Norm-one determinant law: if $\det J \in R^\times$, then $\sigma(\det g) \cdot \det g = 1$ for
every $g \in \mathrm{U}(J, \sigma)$. -/
theorem det_norm_one_of_mem_hermitianUnitarySubgroup {n : ℕ} {R : Type*} [CommRing R]
    (σ : R →+* R) (J : Matrix (Fin n) (Fin n) R) (hJ : IsUnit J.det)
    {g : Matrix.GeneralLinearGroup (Fin n) R} (hg : g ∈ hermitianUnitarySubgroup n R σ J) :
    σ g.val.det * g.val.det = 1 := by
  have hdet : (conjTransposeMap σ g.val * J * g.val).det = J.det := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, conjTransposeMap_det] at hdet
  have hmul : (σ g.val.det * g.val.det) * J.det = 1 * J.det := by linear_combination hdet
  exact hJ.mul_right_cancel hmul

/-- Restricted determinant homomorphism $\det : \mathrm{U}(J, \sigma) \to R^\times$. -/
def hermitianUnitaryDetHom (n : ℕ) (R : Type*) [CommRing R] (σ : R →+* R)
    (J : Matrix (Fin n) (Fin n) R) : hermitianUnitarySubgroup n R σ J →* Rˣ :=
  Matrix.GeneralLinearGroup.det.comp (hermitianUnitarySubgroup n R σ J).subtype

/-- Exact kernel identity $\ker(\det|_{\mathrm{U}(J, \sigma)}) = \mathrm{SU}(J, \sigma)$. -/
theorem mem_ker_hermitianUnitaryDetHom_iff {n : ℕ} {R : Type*} [CommRing R] (σ : R →+* R)
    (J : Matrix (Fin n) (Fin n) R) (u : hermitianUnitarySubgroup n R σ J) :
    u ∈ (hermitianUnitaryDetHom n R σ J).ker ↔
      (u : Matrix.GeneralLinearGroup (Fin n) R) ∈ hermitianSpecialUnitarySubgroup n R σ J := by
  rw [MonoidHom.mem_ker, mem_hermitianSpecialUnitarySubgroup_iff]
  exact ⟨fun hker => ⟨u.2, congrArg Units.val hker⟩, fun hmem => Units.ext hmem.2⟩

/-- The $j$-th fundamental invariant degree $m_j = j$ of the rank-$n$ unitary group. -/
def unitaryFundamentalDegree (j : ℕ) : ℕ := j

/-- Simp evaluation of `unitaryFundamentalDegree`. -/
@[scoped simp]
theorem unitaryFundamentalDegree_apply (j : ℕ) : unitaryFundamentalDegree j = j := rfl

/-- Twice the sum of fundamental degrees $1, \dots, n$ equals $n(n + 1)$. -/
theorem two_mul_sum_unitaryFundamentalDegree (n : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 n, unitaryFundamentalDegree j = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih, unitaryFundamentalDegree_apply]
    ring

/-- Sum of fundamental degrees $\sum_{j=1}^n m_j = n(n + 1) / 2$. -/
theorem sum_unitaryFundamentalDegree_eq (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, unitaryFundamentalDegree j = n * (n + 1) / 2 := by
  have htwice := two_mul_sum_unitaryFundamentalDegree n
  omega

/-- Kostant $\mathfrak{sl}_2$-dimension identity $\sum_{j=1}^n (2 m_j - 1) = n^2$ for
$\mathrm{U}(n)$. -/
theorem sum_odd_weights_unitary_dim (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (2 * unitaryFundamentalDegree j - 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, unitaryFundamentalDegree_apply]
    have hexp : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    omega

/-- Kostant $\mathfrak{sl}_2$-dimension identity $\sum_{j=2}^n (2 m_j - 1) = n^2 - 1$ for
$\mathrm{SU}(n)$ ($n \ge 1$). -/
theorem sum_odd_weights_specialUnitary_dim (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 2 n, (2 * unitaryFundamentalDegree j - 1) = n ^ 2 - 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, unitaryFundamentalDegree_apply]
    have hk2 : 1 ≤ k ^ 2 := by nlinarith
    have hexp : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    omega

/-- Triangular recurrence $d + d(d - 1)/2 = (d + 1)d / 2$ for positive-root counts. -/
theorem triangle_add_pred (d : ℕ) : d + d * (d - 1) / 2 = (d + 1) * d / 2 := by
  induction d with
  | zero => simp
  | succ k _ =>
    have hsplit : (k + 2) * (k + 1) = (k + 1) * k + (k + 1) * 2 := by ring
    rw [Nat.add_sub_cancel, hsplit, Nat.add_mul_div_right _ _ (by positivity)]
    omega

/-- Unipotent-plus-degrees identity $n(n - 1)/2 + \sum_{j=2}^n m_j = n^2 - 1$ ($n \ge 1$). -/
theorem triangle_add_sum_degrees_specialUnitary (n : ℕ) (hn : 1 ≤ n) :
    n * (n - 1) / 2 + ∑ j ∈ Finset.Icc 2 n, unitaryFundamentalDegree j = n ^ 2 - 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), unitaryFundamentalDegree_apply]
    simp only [Nat.add_sub_cancel]
    have htri : (k + 1) * k / 2 = k + k * (k - 1) / 2 := (triangle_add_pred k).symm
    have hk2 : 1 ≤ k ^ 2 := by nlinarith
    have hexp : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    omega

/-- Unipotent-plus-degrees identity $n(n - 1)/2 + \sum_{j=1}^n m_j = n^2$ for $\mathrm{U}(n)$. -/
theorem triangle_add_sum_degrees_unitary (n : ℕ) :
    n * (n - 1) / 2 + ∑ j ∈ Finset.Icc 1 n, unitaryFundamentalDegree j = n ^ 2 := by
  cases n with
  | zero => simp
  | succ k =>
    have hins : insert 1 (Finset.Icc 2 (k + 1)) = Finset.Icc 1 (k + 1) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hsu := triangle_add_sum_degrees_specialUnitary (k + 1) (by omega)
    have hsq : 0 < (k + 1) ^ 2 := by positivity
    rw [← hins, Finset.sum_insert (by simp), unitaryFundamentalDegree_apply]
    omega

/-- Kostant–Prasad odd-rank decomposition of $\dim \mathrm{SU}_{2m+1} = 4m^2 + 4m$ into
$\sum_{k=1}^m (4k - 1) = m(2m + 1)$ and $\sum_{k=1}^m (4k + 1) = m(2m + 3)$. -/
theorem kostant_prasad_oddRank_dim_split (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, (4 * k - 1) = m * (2 * m + 1)) ∧
      (∑ k ∈ Finset.Icc 1 m, (4 * k + 1) = m * (2 * m + 3)) ∧
      m * (2 * m + 1) + m * (2 * m + 3) = (2 * m + 1) ^ 2 - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · induction m with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_Icc_succ_top (by omega), ihr]
      have hexp : (r + 1) * (2 * (r + 1) + 1) = r * (2 * r + 1) + 4 * r + 3 := by ring
      omega
  · induction m with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_Icc_succ_top (by omega), ihr]
      ring
  · have hexp : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
    have hsum : m * (2 * m + 1) + m * (2 * m + 3) = 4 * m ^ 2 + 4 * m := by ring
    omega

/-! ### 2. Reductive Special-Fiber Group Order Polynomials -/

/-- Exact order $q^{d(d-1)/2} \prod_{j=1}^d (q^j - 1)$ of $\mathrm{GL}_d(\mathbb{F}_q)$. -/
def glOrderNat (d q : ℕ) : ℕ := q ^ (d * (d - 1) / 2) * ∏ j ∈ Finset.Icc 1 d, (q ^ j - 1)

/-- Exact order $q^{d(d-1)/2} \prod_{j=2}^d (q^j - 1)$ of $\mathrm{SL}_d(\mathbb{F}_q)$. -/
def slOrderNat (d q : ℕ) : ℕ := q ^ (d * (d - 1) / 2) * ∏ j ∈ Finset.Icc 2 d, (q ^ j - 1)

/-- The $j$-th Ennola cyclotomic factor $q^j - (-1)^j$ over $\mathbb{N}$. -/
def unitaryCyclotomicFactorNat (j q : ℕ) : ℕ := if Even j then q ^ j - 1 else q ^ j + 1

/-- Exact order $q^{d(d-1)/2} \prod_{j=1}^d (q^j - (-1)^j)$ of $\mathrm{U}_d(\mathbb{F}_q)$. -/
def unitaryOrderNat (d q : ℕ) : ℕ :=
  q ^ (d * (d - 1) / 2) * ∏ j ∈ Finset.Icc 1 d, unitaryCyclotomicFactorNat j q

/-- Exact order $q^{d(d-1)/2} \prod_{j=2}^d (q^j - (-1)^j)$ of $\mathrm{SU}_d(\mathbb{F}_q)$. -/
def specialUnitaryOrderNat (d q : ℕ) : ℕ :=
  q ^ (d * (d - 1) / 2) * ∏ j ∈ Finset.Icc 2 d, unitaryCyclotomicFactorNat j q

/-- Exact order $q^{m^2} \prod_{j=1}^m (q^{2j} - 1)$ of $\mathrm{SO}_{2m+1}(\mathbb{F}_q)$. -/
def symplecticOddOrthogonalOrderNat (m q : ℕ) : ℕ :=
  q ^ (m ^ 2) * ∏ j ∈ Finset.Icc 1 m, (q ^ (2 * j) - 1)

/-- Rational signed order $q^{d(d-1)/2} \prod_{j=1}^d (q^j - \varepsilon^j)$. -/
def signedUnitaryOrderQ (ε : ℤ) (d q : ℕ) : ℚ :=
  (q : ℚ) ^ (d * (d - 1) / 2) * ∏ j ∈ Finset.Icc 1 d, ((q : ℚ) ^ j - (ε : ℚ) ^ j)

/-- Rational signed order $q^{d(d-1)/2} \prod_{j=2}^d (q^j - \varepsilon^j)$. -/
def signedSpecialUnitaryOrderQ (ε : ℤ) (d q : ℕ) : ℚ :=
  (q : ℚ) ^ (d * (d - 1) / 2) * ∏ j ∈ Finset.Icc 2 d, ((q : ℚ) ^ j - (ε : ℚ) ^ j)

/-- Rational order polynomial $q^{m^2} \prod_{j=1}^m (q^{2j} - 1)$ of $\mathrm{SO}_{2m+1}$. -/
def symplecticOddOrthogonalOrderQ (m q : ℕ) : ℚ :=
  (q : ℚ) ^ (m ^ 2) * ∏ j ∈ Finset.Icc 1 m, ((q : ℚ) ^ (2 * j) - 1)

/-- Rational cast of `unitaryCyclotomicFactorNat` for $q \ge 1$. -/
theorem unitaryCyclotomicFactorNat_cast_rat (j q : ℕ) (hq : 1 ≤ q) :
    (unitaryCyclotomicFactorNat j q : ℚ) = (q : ℚ) ^ j - (-1 : ℚ) ^ j := by
  unfold unitaryCyclotomicFactorNat
  split_ifs with hev
  · rw [Nat.cast_sub (Nat.one_le_pow j q hq), Nat.cast_pow, Nat.cast_one, hev.neg_one_pow]
  · have hodd : Odd j := Nat.not_even_iff_odd.mp hev
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, hodd.neg_one_pow]
    ring

/-- Compatibility of all five natural-number reductive order polynomials with their rational
signed/orthogonal counterparts for $q \ge 1$. -/
theorem reductiveOrderNat_cast_rat_eq (d m q : ℕ) (hq : 1 ≤ q) :
    (glOrderNat d q : ℚ) = signedUnitaryOrderQ 1 d q ∧
      (slOrderNat d q : ℚ) = signedSpecialUnitaryOrderQ 1 d q ∧
      (unitaryOrderNat d q : ℚ) = signedUnitaryOrderQ (-1) d q ∧
      (specialUnitaryOrderNat d q : ℚ) = signedSpecialUnitaryOrderQ (-1) d q ∧
      (symplecticOddOrthogonalOrderNat m q : ℚ) = symplecticOddOrthogonalOrderQ m q := by
  have hsub : ∀ k : ℕ, ((q ^ k - 1 : ℕ) : ℚ) = (q : ℚ) ^ k - 1 := fun k => by
    rw [Nat.cast_sub (Nat.one_le_pow k q hq), Nat.cast_pow, Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold glOrderNat signedUnitaryOrderQ
    push_cast
    exact congrArg _ (Finset.prod_congr rfl fun j _ => by simpa using hsub j)
  · unfold slOrderNat signedSpecialUnitaryOrderQ
    push_cast
    exact congrArg _ (Finset.prod_congr rfl fun j _ => by simpa using hsub j)
  · unfold unitaryOrderNat signedUnitaryOrderQ
    push_cast
    exact congrArg _ (Finset.prod_congr rfl fun j _ => unitaryCyclotomicFactorNat_cast_rat j q hq)
  · unfold specialUnitaryOrderNat signedSpecialUnitaryOrderQ
    push_cast
    exact congrArg _ (Finset.prod_congr rfl fun j _ => unitaryCyclotomicFactorNat_cast_rat j q hq)
  · unfold symplecticOddOrthogonalOrderNat symplecticOddOrthogonalOrderQ
    push_cast
    exact congrArg _ (Finset.prod_congr rfl fun j _ => hsub (2 * j))

/-- Strict positivity of all five reductive special-fiber group orders for $q \ge 2$. -/
theorem reductiveOrdersNat_pos (d m q : ℕ) (hq : 2 ≤ q) :
    0 < glOrderNat d q ∧ 0 < slOrderNat d q ∧ 0 < unitaryOrderNat d q ∧
      0 < specialUnitaryOrderNat d q ∧ 0 < symplecticOddOrthogonalOrderNat m q := by
  have hq_pos : 0 < q := by omega
  have hpow_gt : ∀ j : ℕ, 1 ≤ j → 0 < q ^ j - 1 := fun j hj => by
    have hge : 2 ≤ q ^ j := (Nat.pow_le_pow_left hq 1).trans (Nat.pow_le_pow_right hq_pos hj)
    omega
  have hcyc_pos : ∀ j : ℕ, 1 ≤ j → 0 < unitaryCyclotomicFactorNat j q := fun j hj => by
    unfold unitaryCyclotomicFactorNat
    split_ifs
    · exact hpow_gt j hj
    · positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.pow_pos hq_pos)
      (Finset.prod_pos fun j hj => hpow_gt j (Finset.mem_Icc.mp hj).1)
  · exact Nat.mul_pos (Nat.pow_pos hq_pos)
      (Finset.prod_pos fun j hj => hpow_gt j (le_trans (by omega) (Finset.mem_Icc.mp hj).1))
  · exact Nat.mul_pos (Nat.pow_pos hq_pos)
      (Finset.prod_pos fun j hj => hcyc_pos j (Finset.mem_Icc.mp hj).1)
  · exact Nat.mul_pos (Nat.pow_pos hq_pos)
      (Finset.prod_pos fun j hj => hcyc_pos j (le_trans (by omega) (Finset.mem_Icc.mp hj).1))
  · refine Nat.mul_pos (Nat.pow_pos hq_pos) (Finset.prod_pos fun j hj => ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact hpow_gt (2 * j) (by omega)

/-- Exact determinant-torus factorization identities for rank $d \ge 1$. -/
theorem reductiveOrder_detTorus_factorizations (ε : ℤ) (d q : ℕ) (hd : 1 ≤ d) :
    (q - 1) * slOrderNat d q = glOrderNat d q ∧
      (q + 1) * specialUnitaryOrderNat d q = unitaryOrderNat d q ∧
      ((q : ℚ) - (ε : ℚ)) * signedSpecialUnitaryOrderQ ε d q = signedUnitaryOrderQ ε d q := by
  have hins : insert 1 (Finset.Icc 2 d) = Finset.Icc 1 d := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold glOrderNat slOrderNat
    rw [← hins, Finset.prod_insert (by simp), pow_one]
    ring
  · unfold unitaryOrderNat specialUnitaryOrderNat
    rw [← hins, Finset.prod_insert (by simp)]
    have hf1 : unitaryCyclotomicFactorNat 1 q = q + 1 := by simp [unitaryCyclotomicFactorNat]
    rw [hf1]
    ring
  · unfold signedUnitaryOrderQ signedSpecialUnitaryOrderQ
    rw [← hins, Finset.prod_insert (by simp)]
    simp only [pow_one]
    ring

/-- Cardinality theorem `Nat.card (GL (Fin d) F) = glOrderNat d (Fintype.card F)`. -/
theorem natCard_generalLinearGroup_eq_glOrderNat (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin d) F) = glOrderNat d (Fintype.card F) := by
  rw [Matrix.card_GL_field]
  set q := Fintype.card F
  induction d with
  | zero => simp [glOrderNat]
  | succ d ih =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    have hfactor : ∀ x : Fin d,
        q ^ (d + 1) - q ^ ((x : ℕ) + 1) = q * (q ^ d - q ^ (x : ℕ)) := fun x => by
      rw [pow_succ', pow_succ', ← Nat.mul_sub_left_distrib]
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ih]
    unfold glOrderNat
    have hprod : (q ^ (d + 1) - 1) * ∏ j ∈ Finset.Icc 1 d, (q ^ j - 1) =
        ∏ j ∈ Finset.Icc 1 (d + 1), (q ^ j - 1) := by
      rw [Finset.prod_Icc_succ_top (by omega), mul_comm]
    calc
      (q ^ (d + 1) - 1) * (q ^ d * (q ^ (d * (d - 1) / 2) * ∏ j ∈ Finset.Icc 1 d, (q ^ j - 1)))
        = (q ^ d * q ^ (d * (d - 1) / 2)) *
            ((q ^ (d + 1) - 1) * ∏ j ∈ Finset.Icc 1 d, (q ^ j - 1)) := by ring
      _ = q ^ (d + d * (d - 1) / 2) * ∏ j ∈ Finset.Icc 1 (d + 1), (q ^ j - 1) := by
            rw [← pow_add, hprod]
      _ = q ^ ((d + 1) * d / 2) * ∏ j ∈ Finset.Icc 1 (d + 1), (q ^ j - 1) := by
            rw [triangle_add_pred]

/-- Multiplicative isomorphism identifying $\mathrm{SL}_d(R)$ with $\ker(\det : \mathrm{GL}_d(R)
\to R^\times)$. -/
theorem specialLinearGroup_equiv_ker_det (d : ℕ) (R : Type*) [CommRing R] :
    Nonempty (Matrix.SpecialLinearGroup (Fin d) R ≃*
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin d) R →* Rˣ).ker) :=
  ⟨{ toFun := fun g => ⟨Matrix.SpecialLinearGroup.toGL g, by
       rw [MonoidHom.mem_ker]
       ext
       simp [Matrix.SpecialLinearGroup.toGL]⟩
     invFun := fun h => ⟨h.1.val, congrArg Units.val h.2⟩
     left_inv := fun _ => Subtype.ext rfl
     right_inv := fun _ => Subtype.ext (Units.ext rfl)
     map_mul' := fun _ _ => Subtype.ext (Units.ext rfl) }⟩

/-- Cardinality theorem `Nat.card (SL (Fin d) F) = slOrderNat d (Fintype.card F)` ($d \ge 1$). -/
theorem natCard_specialLinearGroup_eq_slOrderNat (F : Type*) [Field F] [Fintype F]
    (d : ℕ) (hd : 1 ≤ d) :
    Nat.card (Matrix.SpecialLinearGroup (Fin d) F) = slOrderNat d (Fintype.card F) := by
  classical
  let φ : Matrix.GeneralLinearGroup (Fin d) F →* Fˣ := Matrix.GeneralLinearGroup.det
  have hsurj : Function.Surjective φ := by
    intro u
    let i0 : Fin d := ⟨0, by omega⟩
    let D : Fin d → Fˣ := Function.update 1 i0 u
    refine ⟨⟨Matrix.diagonal (fun i => (D i : F)),
      Matrix.diagonal (fun i => (((D i)⁻¹ : Fˣ) : F)),
      by
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one using 2
        exact funext fun i => Units.mul_inv (D i),
      by
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one using 2
        exact funext fun i => Units.inv_mul (D i)⟩, ?_⟩
    ext
    change (Matrix.diagonal (fun i => (D i : F))).det = (u : F)
    rw [Matrix.det_diagonal, Finset.prod_eq_single i0]
    · simp [D]
    · intro b _ hb
      simp [D, hb]
    · intro hi0
      exact False.elim (hi0 (Finset.mem_univ i0))
  obtain ⟨e⟩ := specialLinearGroup_equiv_ker_det d F
  let eq_q := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have hu : Nat.card Fˣ = Fintype.card F - 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hmul : (Fintype.card F - 1) * Nat.card (Matrix.SpecialLinearGroup (Fin d) F) =
      (Fintype.card F - 1) * slOrderNat d (Fintype.card F) := by
    calc
      (Fintype.card F - 1) * Nat.card (Matrix.SpecialLinearGroup (Fin d) F)
        = Nat.card (Matrix.GeneralLinearGroup (Fin d) F ⧸ φ.ker) * Nat.card φ.ker := by
            rw [Nat.card_congr e.toEquiv, Nat.card_congr eq_q.toEquiv, hu]
      _ = glOrderNat d (Fintype.card F) :=
            hlag.symm.trans (natCard_generalLinearGroup_eq_glOrderNat F d)
      _ = (Fintype.card F - 1) * slOrderNat d (Fintype.card F) :=
            ((reductiveOrder_detTorus_factorizations 1 d (Fintype.card F) hd).1).symm
  have hcard_ge : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

/-! ### 3. Bruhat–Tits Parahoric Facets and Prasad's Volume Formula -/

/-- Local splitting behavior of a quadratic étale algebra $E_v / F_v$. -/
inductive PlaceSplittingKind where
  | splitPlace : PlaceSplittingKind
  | inertPlace : PlaceSplittingKind
  | ramifiedPlace : PlaceSplittingKind

/-- Local quadratic Dirichlet character value $\varepsilon_v \in \{1, -1, 0\}$. -/
def splittingSign : PlaceSplittingKind → ℤ
  | PlaceSplittingKind.splitPlace => 1
  | PlaceSplittingKind.inertPlace => -1
  | PlaceSplittingKind.ramifiedPlace => 0

/-- Simp evaluation of `splittingSign` at a split place. -/
@[scoped simp]
theorem splittingSign_splitPlace : splittingSign PlaceSplittingKind.splitPlace = 1 := rfl

/-- Simp evaluation of `splittingSign` at an inert place. -/
@[scoped simp]
theorem splittingSign_inertPlace : splittingSign PlaceSplittingKind.inertPlace = -1 := rfl

/-- Simp evaluation of `splittingSign` at a ramified place. -/
@[scoped simp]
theorem splittingSign_ramifiedPlace : splittingSign PlaceSplittingKind.ramifiedPlace = 0 := rfl

/-- Bruhat–Tits parahoric facet invariants for an inner form of $\mathrm{SU}_n$ ($n \ge 2$) over
$F_v$ with residue cardinality $q_v$, recording Prasad's Theorem 3.7 invariants. -/
structure ParahoricFacet where
  /-- Ambient unitary rank parameter $n \ge 2$ ($\dim \mathrm{SU}_n = n^2 - 1$). -/
  rank : ℕ
  /-- Residue field cardinality $q_v = |k_v| \ge 2$. -/
  residueCard : ℕ
  /-- Local splitting class of the quadratic extension $E_v / F_v$. -/
  splitting : PlaceSplittingKind
  /-- Valuation $d_v = v_{F_v}(\mathfrak{D}_{E_v/F_v})$ of the local discriminant ideal. -/
  discValuation : ℕ
  /-- Dimension $\dim \overline{\mathscr{M}}_v$ of the quasi-split special parahoric fiber. -/
  quasiSplitSpecialDim : ℕ
  /-- Prasad's cohomological invariant $s(\mathscr{G})$. -/
  prasadInvariant : ℕ
  /-- Dimension $\dim \overline{\mathsf{M}}_v$ of the parahoric's reductive special fiber. -/
  reductiveDim : ℕ
  /-- Cardinality $|\overline{\mathsf{M}}_v(k_v)|$ of rational points of the reductive quotient. -/
  reductiveOrder : ℕ

/-- Hyperspecial parahoric facet $P_{v,0} \subset \mathrm{SL}_n(F_v)$ at a split place. -/
def splitHyperspecialFacet (n q : ℕ) : ParahoricFacet :=
  { rank := n, residueCard := q, splitting := PlaceSplittingKind.splitPlace, discValuation := 0
    quasiSplitSpecialDim := n ^ 2 - 1, prasadInvariant := 0
    reductiveDim := n ^ 2 - 1, reductiveOrder := slOrderNat n q }

/-- Hyperspecial parahoric facet $P_{v,0} \subset \mathrm{SU}_n(F_v)$ at an inert place. -/
def inertHyperspecialFacet (n q : ℕ) : ParahoricFacet :=
  { rank := n, residueCard := q, splitting := PlaceSplittingKind.inertPlace, discValuation := 0
    quasiSplitSpecialDim := n ^ 2 - 1, prasadInvariant := 0
    reductiveDim := n ^ 2 - 1, reductiveOrder := specialUnitaryOrderNat n q }

/-- Iwahori facet $I_v \subset \mathrm{SL}_n(F_v)$ at a split place. -/
def splitIwahoriFacet (n q : ℕ) : ParahoricFacet :=
  { rank := n, residueCard := q, splitting := PlaceSplittingKind.splitPlace, discValuation := 0
    quasiSplitSpecialDim := n ^ 2 - 1, prasadInvariant := 0
    reductiveDim := n - 1, reductiveOrder := (q - 1) ^ (n - 1) }

/-- Iwahori facet $I_v \subset \mathrm{SU}_{2m+1}(F_v)$ at an inert place in odd rank $2m + 1$. -/
def inertIwahoriOddFacet (m q : ℕ) : ParahoricFacet :=
  { rank := 2 * m + 1, residueCard := q, splitting := PlaceSplittingKind.inertPlace
    discValuation := 0, quasiSplitSpecialDim := (2 * m + 1) ^ 2 - 1, prasadInvariant := 0
    reductiveDim := 2 * m, reductiveOrder := (q ^ 2 - 1) ^ m }

/-- Iwahori facet $I_v \subset \mathrm{SU}_{2m}(F_v)$ at an inert place in even rank $2m$. -/
def inertIwahoriEvenFacet (m q : ℕ) : ParahoricFacet :=
  { rank := 2 * m, residueCard := q, splitting := PlaceSplittingKind.inertPlace
    discValuation := 0, quasiSplitSpecialDim := (2 * m) ^ 2 - 1, prasadInvariant := 0
    reductiveDim := 2 * m - 1, reductiveOrder := (q - 1) * (q ^ 2 - 1) ^ (m - 1) }

/-- Special parahoric facet $P_v \subset \mathrm{SU}_{2m+1}(F_v)$ at a ramified quadratic place of
discriminant valuation $d \ge 1$ ($\overline{\mathsf{M}}_v = \mathrm{SO}_{2m+1}$). -/
def ramifiedSpecialOddFacet (m q d : ℕ) : ParahoricFacet :=
  { rank := 2 * m + 1, residueCard := q, splitting := PlaceSplittingKind.ramifiedPlace
    discValuation := d, quasiSplitSpecialDim := m * (2 * m + 1)
    prasadInvariant := m * (2 * m + 3), reductiveDim := m * (2 * m + 1)
    reductiveOrder := symplecticOddOrthogonalOrderNat m q }

/-- Iwahori facet $I_v \subset \mathrm{SU}_{2m+1}(F_v)$ at a ramified place ($d \ge 1$). -/
def ramifiedIwahoriOddFacet (m q d : ℕ) : ParahoricFacet :=
  { rank := 2 * m + 1, residueCard := q, splitting := PlaceSplittingKind.ramifiedPlace
    discValuation := d, quasiSplitSpecialDim := m * (2 * m + 1)
    prasadInvariant := m * (2 * m + 3), reductiveDim := m, reductiveOrder := (q - 1) ^ m }

/-- Closed ground facet: inert hyperspecial parahoric of $\mathrm{SU}_3$ at $q_v = 2$. -/
def inertHyperspecialSU3 : ParahoricFacet :=
  { rank := 3, residueCard := 2, splitting := PlaceSplittingKind.inertPlace, discValuation := 0
    quasiSplitSpecialDim := 8, prasadInvariant := 0, reductiveDim := 8, reductiveOrder := 216 }

/-- Closed ground facet: split hyperspecial parahoric of $\mathrm{SL}_4$ at $q_v = 2$. -/
def splitHyperspecialSU4 : ParahoricFacet :=
  { rank := 4, residueCard := 2, splitting := PlaceSplittingKind.splitPlace, discValuation := 0
    quasiSplitSpecialDim := 15, prasadInvariant := 0, reductiveDim := 15, reductiveOrder := 20160 }

/-- Closed ground facet: inert Iwahori subgroup of $\mathrm{SU}_3$ at $q_v = 2$. -/
def inertIwahoriSU3 : ParahoricFacet :=
  { rank := 3, residueCard := 2, splitting := PlaceSplittingKind.inertPlace, discValuation := 0
    quasiSplitSpecialDim := 8, prasadInvariant := 0, reductiveDim := 2, reductiveOrder := 3 }

/-- Closed ground facet: split Iwahori subgroup of $\mathrm{SL}_4$ at $q_v = 2$. -/
def splitIwahoriSU4 : ParahoricFacet :=
  { rank := 4, residueCard := 2, splitting := PlaceSplittingKind.splitPlace, discValuation := 0
    quasiSplitSpecialDim := 15, prasadInvariant := 0, reductiveDim := 3, reductiveOrder := 1 }

/-- Closed ground facet: tamely ramified special parahoric of $\mathrm{SU}_3$ at $q_v = 3$. -/
def ramifiedSpecialSU3 : ParahoricFacet :=
  { rank := 3, residueCard := 3, splitting := PlaceSplittingKind.ramifiedPlace, discValuation := 1
    quasiSplitSpecialDim := 3, prasadInvariant := 5, reductiveDim := 3, reductiveOrder := 24 }

/-- Scoped inhabited instance on `ParahoricFacet`. -/
scoped instance instInhabitedParahoricFacet : Inhabited ParahoricFacet :=
  ⟨inertHyperspecialSU3⟩

/-- Unbundled structural conditions characterizing a Bruhat–Tits parahoric facet of an inner form
of $\mathrm{SU}_n$ ($n \ge 2$) over $F_v$ ($q_v \ge 2$). -/
def IsBruhatTitsFacet (P : ParahoricFacet) : Prop :=
  2 ≤ P.rank ∧ 2 ≤ P.residueCard ∧ 0 < P.reductiveOrder ∧
    P.reductiveDim ≤ P.quasiSplitSpecialDim ∧
    P.quasiSplitSpecialDim + P.prasadInvariant = P.rank ^ 2 - 1 ∧
    Even (P.reductiveDim + P.quasiSplitSpecialDim)

/-- Parity lemma: $(n - 1) + (n^2 - 1)$ is even for every $n \ge 1$. -/
theorem even_rank_pred_add_sq_pred (n : ℕ) (hn : 1 ≤ n) :
    Even ((n - 1) + (n ^ 2 - 1)) := by
  have hprod : (n - 1) + (n ^ 2 - 1) = (n - 1) * (n + 2) := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hexp : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      have hrhs : k * (k + 1 + 2) = k ^ 2 + 3 * k := by ring
      omega
  rw [hprod]
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine ⟨(n - 1) * (r + 1), ?_⟩
    rw [hr]
    ring
  · have hsub : n - 1 = 2 * r := by omega
    refine ⟨r * (n + 2), ?_⟩
    rw [hsub]
    ring

/-- Every parametric unramified parahoric family satisfies `IsBruhatTitsFacet` for
$n \ge 2, m \ge 1, q \ge 2$. -/
theorem isBruhatTitsFacet_unramifiedFamilies (n m q : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hq : 2 ≤ q) :
    IsBruhatTitsFacet (splitHyperspecialFacet n q) ∧
      IsBruhatTitsFacet (inertHyperspecialFacet n q) ∧
      IsBruhatTitsFacet (splitIwahoriFacet n q) ∧
      IsBruhatTitsFacet (inertIwahoriOddFacet m q) ∧
      IsBruhatTitsFacet (inertIwahoriEvenFacet m q) := by
  have hpos := reductiveOrdersNat_pos n m q hq
  have hn_le : n - 1 ≤ n ^ 2 - 1 := by
    have hsq : n ≤ n ^ 2 := by nlinarith
    omega
  have hq2_pos : 0 < q ^ 2 - 1 := by
    have hq2 : 4 ≤ q ^ 2 := by nlinarith
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hn, hq, hpos.2.1, le_rfl, by simp [splitHyperspecialFacet],
      ⟨n ^ 2 - 1, by simp [splitHyperspecialFacet]⟩⟩
  · exact ⟨hn, hq, hpos.2.2.2.1, le_rfl, by simp [inertHyperspecialFacet],
      ⟨n ^ 2 - 1, by simp [inertHyperspecialFacet]⟩⟩
  · exact ⟨hn, hq, Nat.pow_pos (by omega), hn_le, by simp [splitIwahoriFacet],
      even_rank_pred_add_sq_pred n (by omega)⟩
  · dsimp only [IsBruhatTitsFacet, inertIwahoriOddFacet]
    have hsq : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
    have hm2 : 0 ≤ m ^ 2 := Nat.zero_le _
    exact ⟨by omega, hq, Nat.pow_pos hq2_pos, by omega, by omega,
      by simpa using even_rank_pred_add_sq_pred (2 * m + 1) (by omega)⟩
  · dsimp only [IsBruhatTitsFacet, inertIwahoriEvenFacet]
    have hle : 2 * m ≤ (2 * m) ^ 2 := by nlinarith
    exact ⟨by omega, hq, Nat.mul_pos (by omega) (Nat.pow_pos hq2_pos), by omega, by omega,
      even_rank_pred_add_sq_pred (2 * m) (by omega)⟩

/-- Every parametric ramified odd-rank parahoric family satisfies `IsBruhatTitsFacet` for
$m \ge 1, q \ge 2$. -/
theorem isBruhatTitsFacet_ramifiedOddFamilies (m q d : ℕ) (hm : 1 ≤ m) (hq : 2 ≤ q) :
    IsBruhatTitsFacet (ramifiedSpecialOddFacet m q d) ∧
      IsBruhatTitsFacet (ramifiedIwahoriOddFacet m q d) := by
  have hpos := reductiveOrdersNat_pos (2 * m + 1) m q hq
  have hkp := (kostant_prasad_oddRank_dim_split m).2.2
  refine ⟨?_, ?_⟩
  · dsimp only [IsBruhatTitsFacet, ramifiedSpecialOddFacet]
    exact ⟨by omega, hq, hpos.2.2.2.2, le_rfl, hkp, ⟨m * (2 * m + 1), by ring⟩⟩
  · dsimp only [IsBruhatTitsFacet, ramifiedIwahoriOddFacet]
    exact ⟨by omega, hq, Nat.pow_pos (by omega), by nlinarith, hkp, ⟨m * (m + 1), by ring⟩⟩

/-- All five closed ground `ParahoricFacet` producers satisfy `IsBruhatTitsFacet`. -/
theorem isBruhatTitsFacet_groundExamples :
    IsBruhatTitsFacet inertHyperspecialSU3 ∧ IsBruhatTitsFacet splitHyperspecialSU4 ∧
      IsBruhatTitsFacet inertIwahoriSU3 ∧ IsBruhatTitsFacet splitIwahoriSU4 ∧
      IsBruhatTitsFacet ramifiedSpecialSU3 :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, ⟨8, rfl⟩⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, ⟨15, rfl⟩⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, ⟨5, rfl⟩⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, ⟨9, rfl⟩⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, ⟨3, rfl⟩⟩⟩

/-- Exact agreement of all five closed ground `ParahoricFacet` producers with the parametric
Bruhat–Tits facet families. -/
theorem groundFacets_eq_parametricFamilies :
    inertHyperspecialSU3 = inertHyperspecialFacet 3 2 ∧
      splitHyperspecialSU4 = splitHyperspecialFacet 4 2 ∧
      inertIwahoriSU3 = inertIwahoriOddFacet 1 2 ∧
      splitIwahoriSU4 = splitIwahoriFacet 4 2 ∧
      ramifiedSpecialSU3 = ramifiedSpecialOddFacet 1 3 1 := by
  have hsu3 : specialUnitaryOrderNat 3 2 = 216 := by
    unfold specialUnitaryOrderNat unitaryCyclotomicFactorNat
    have h23 : Finset.Icc 2 3 = {2, 3} := by decide
    rw [h23, Finset.prod_pair (by decide)]
    decide
  have hsl4 : slOrderNat 4 2 = 20160 := by
    unfold slOrderNat
    have h24 : Finset.Icc 2 4 = insert 2 {3, 4} := by decide
    rw [h24, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    decide
  have hso3 : symplecticOddOrthogonalOrderNat 1 3 = 24 := by
    unfold symplecticOddOrthogonalOrderNat
    have h11 : Finset.Icc 1 1 = {1} := by decide
    rw [h11, Finset.prod_singleton]
    decide
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · unfold inertHyperspecialSU3 inertHyperspecialFacet
    rw [hsu3]
    rfl
  · unfold splitHyperspecialSU4 splitHyperspecialFacet
    rw [hsl4]
    rfl
  · unfold ramifiedSpecialSU3 ramifiedSpecialOddFacet
    rw [hso3]

/-- Integral exponent $(\dim \overline{\mathsf{M}}_v + \dim \overline{\mathscr{M}}_v) / 2$ in
Prasad's rational canonical parahoric volume. -/
def canonicalExponentNat (P : ParahoricFacet) : ℕ :=
  (P.reductiveDim + P.quasiSplitSpecialDim) / 2

/-- Twice `canonicalExponentNat P` equals `P.reductiveDim + P.quasiSplitSpecialDim` without
remainder whenever `IsBruhatTitsFacet P` holds. -/
theorem two_mul_canonicalExponentNat (P : ParahoricFacet) (hP : IsBruhatTitsFacet P) :
    2 * canonicalExponentNat P = P.reductiveDim + P.quasiSplitSpecialDim := by
  unfold canonicalExponentNat
  rcases hP.2.2.2.2.2 with ⟨k, hk⟩
  omega

/-- Prasad's rational canonical (Gross motive) parahoric volume
$q_v^{-(\dim \overline{\mathsf{M}}_v + \dim \overline{\mathscr{M}}_v)/2}
|\overline{\mathsf{M}}_v(k_v)| \in \mathbb{Q}$. -/
def prasadCanonicalVolumeRat (P : ParahoricFacet) : ℚ :=
  (P.reductiveOrder : ℚ) / (P.residueCard : ℚ) ^ canonicalExponentNat P

/-- Numerator $\dim \overline{\mathsf{M}}_v + \dim \overline{\mathscr{M}}_v + d_v s(\mathscr{G})$
of twice the $q_v^{-1}$-exponent in Prasad's Theorem 3.7 Tamagawa volume formula. -/
def prasadTamagawaHalfExpNat (P : ParahoricFacet) : ℕ :=
  P.reductiveDim + P.quasiSplitSpecialDim + P.discValuation * P.prasadInvariant

/-- Prasad's local Tamagawa parahoric volume over $\mathbb{R}$ (Prasad 1989, Theorem 3.7). -/
noncomputable def prasadTamagawaVolumeReal (P : ParahoricFacet) : ℝ :=
  (P.residueCard : ℝ) ^ (-((prasadTamagawaHalfExpNat P : ℝ) / 2)) * (P.reductiveOrder : ℝ)

/-- Positivity and factorization of `prasadTamagawaVolumeReal` into the local discriminant power
$q_v^{-d_v s(\mathscr{G}) / 2}$ times `prasadCanonicalVolumeRat`. -/
theorem prasadTamagawaVolumeReal_eq_discFactor_mul_canonical (P : ParahoricFacet)
    (hP : IsBruhatTitsFacet P) :
    0 < prasadCanonicalVolumeRat P ∧ 0 < prasadTamagawaVolumeReal P ∧
      prasadTamagawaVolumeReal P =
        (P.residueCard : ℝ) ^ (-((P.discValuation * P.prasadInvariant : ℝ) / 2)) *
          (prasadCanonicalVolumeRat P : ℝ) := by
  have hq_nat : 2 ≤ P.residueCard := hP.2.1
  have hord_pos : 0 < P.reductiveOrder := hP.2.2.1
  have hq_rat : (0 : ℚ) < (P.residueCard : ℚ) := by positivity
  have hq_real : (0 : ℝ) < (P.residueCard : ℝ) := by positivity
  refine ⟨div_pos (by positivity) (pow_pos hq_rat _),
    mul_pos (Real.rpow_pos_of_pos hq_real _) (by positivity), ?_⟩
  have htwo := two_mul_canonicalExponentNat P hP
  have hexp_split : -((prasadTamagawaHalfExpNat P : ℝ) / 2) =
      -((P.discValuation * P.prasadInvariant : ℝ) / 2) + -(canonicalExponentNat P : ℝ) := by
    unfold prasadTamagawaHalfExpNat
    push_cast
    have htwo_real : (2 : ℝ) * (canonicalExponentNat P : ℝ) =
        (P.reductiveDim : ℝ) + (P.quasiSplitSpecialDim : ℝ) := by exact_mod_cast htwo
    linarith
  unfold prasadTamagawaVolumeReal prasadCanonicalVolumeRat
  rw [hexp_split, Real.rpow_add hq_real]
  simp only [Real.rpow_neg hq_real.le, Real.rpow_natCast]
  push_cast
  ring

/-- At any unramified facet ($d_v = 0$), `prasadTamagawaVolumeReal` agrees with
`prasadCanonicalVolumeRat` with exponent $((n^2 - 1) + \dim \overline{\mathsf{M}}_v) / 2$. -/
theorem prasadTamagawaVolumeReal_of_unramified (P : ParahoricFacet)
    (hP : IsBruhatTitsFacet P) (hunram : P.discValuation = 0) (hs : P.prasadInvariant = 0) :
    canonicalExponentNat P = ((P.rank ^ 2 - 1) + P.reductiveDim) / 2 ∧
      prasadTamagawaVolumeReal P = (prasadCanonicalVolumeRat P : ℝ) := by
  have hqs : P.quasiSplitSpecialDim = P.rank ^ 2 - 1 := by
    have hsum := hP.2.2.2.2.1
    omega
  refine ⟨?_, ?_⟩
  · unfold canonicalExponentNat
    rw [hqs, add_comm]
  · rw [(prasadTamagawaVolumeReal_eq_discFactor_mul_canonical P hP).2.2, hunram]
    simp

/-- Unified $\varepsilon$-twisted Prasad hyperspecial identity over $\mathbb{Q}$ for all
$n \ge 2, q \ge 2$:
$q^{-(n^2 - 1)} \mathrm{SU}^\varepsilon_n(q) = \prod_{j=2}^n (1 - \varepsilon^j q^{-j})$. -/
theorem prasad_hyperspecial_unified_rat (ε : ℤ) (n q : ℕ) (hn : 2 ≤ n) (hq : 2 ≤ q) :
    signedSpecialUnitaryOrderQ ε n q / (q : ℚ) ^ (n ^ 2 - 1) =
      ∏ j ∈ Finset.Icc 2 n, (1 - (ε : ℚ) ^ j / (q : ℚ) ^ j) := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  unfold signedSpecialUnitaryOrderQ
  have hterm : ∀ j ∈ Finset.Icc 2 n,
      (q : ℚ) ^ j - (ε : ℚ) ^ j = (q : ℚ) ^ j * (1 - (ε : ℚ) ^ j / (q : ℚ) ^ j) := by
    intro j _
    have hqj : (q : ℚ) ^ j ≠ 0 := pow_ne_zero j hq0
    field_simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hexp : n * (n - 1) / 2 + ∑ j ∈ Finset.Icc 2 n, j = n ^ 2 - 1 :=
    triangle_add_sum_degrees_specialUnitary n (by omega)
  have hpow_ne : (q : ℚ) ^ (n ^ 2 - 1) ≠ 0 := pow_ne_zero _ hq0
  have hmul_pow : (q : ℚ) ^ (n * (n - 1) / 2) *
      ((q : ℚ) ^ (∑ x ∈ Finset.Icc 2 n, x) *
        ∏ x ∈ Finset.Icc 2 n, (1 - (ε : ℚ) ^ x / (q : ℚ) ^ x)) =
      (q : ℚ) ^ (n ^ 2 - 1) * ∏ x ∈ Finset.Icc 2 n, (1 - (ε : ℚ) ^ x / (q : ℚ) ^ x) := by
    rw [← mul_assoc, ← pow_add, hexp]
  rw [hmul_pow]
  exact mul_div_cancel_left₀ _ hpow_ne

/-- **Unramified Hyperspecial Prasad Volume Theorem (Rational Form, All Ranks $n \ge 2$)**. -/
theorem prasadVolume_unramifiedHyperspecial_rat (n q : ℕ) (hn : 2 ≤ n) (hq : 2 ≤ q) :
    prasadCanonicalVolumeRat (splitHyperspecialFacet n q) =
        (∏ j ∈ Finset.Icc 2 n, (1 - (1 : ℚ) / (q : ℚ) ^ j)) ∧
      prasadCanonicalVolumeRat (inertHyperspecialFacet n q) =
        (∏ j ∈ Finset.Icc 2 n, (1 - (-1 : ℚ) ^ j / (q : ℚ) ^ j)) := by
  have hcast := reductiveOrderNat_cast_rat_eq n 1 q (by omega)
  have hhalf : ((n ^ 2 - 1) + (n ^ 2 - 1)) / 2 = n ^ 2 - 1 := by omega
  have hexp_split : canonicalExponentNat (splitHyperspecialFacet n q) = n ^ 2 - 1 := hhalf
  have hexp_inert : canonicalExponentNat (inertHyperspecialFacet n q) = n ^ 2 - 1 := hhalf
  refine ⟨?_, ?_⟩
  · unfold prasadCanonicalVolumeRat
    rw [hexp_split]
    change (slOrderNat n q : ℚ) / (q : ℚ) ^ (n ^ 2 - 1) = _
    rw [hcast.2.1]
    simpa using prasad_hyperspecial_unified_rat 1 n q hn hq
  · unfold prasadCanonicalVolumeRat
    rw [hexp_inert]
    change (specialUnitaryOrderNat n q : ℚ) / (q : ℚ) ^ (n ^ 2 - 1) = _
    rw [hcast.2.2.2.1]
    exact prasad_hyperspecial_unified_rat (-1) n q hn hq

/-- **Unramified Hyperspecial Prasad Volume Theorem (Real Tamagawa Form, All Ranks $n \ge 2$)**. -/
theorem prasadVolume_unramifiedHyperspecial_real (n q : ℕ) (hn : 2 ≤ n) (hq : 2 ≤ q) :
    prasadTamagawaVolumeReal (splitHyperspecialFacet n q) =
        (∏ j ∈ Finset.Icc 2 n, (1 - (1 : ℝ) / (q : ℝ) ^ j)) ∧
      prasadTamagawaVolumeReal (inertHyperspecialFacet n q) =
        (∏ j ∈ Finset.Icc 2 n, (1 - (-1 : ℝ) ^ j / (q : ℝ) ^ j)) := by
  have hbf := isBruhatTitsFacet_unramifiedFamilies n 1 q hn (by omega) hq
  have hrat := prasadVolume_unramifiedHyperspecial_rat n q hn hq
  have hun_s := prasadTamagawaVolumeReal_of_unramified (splitHyperspecialFacet n q) hbf.1 rfl rfl
  have hun_i :=
    prasadTamagawaVolumeReal_of_unramified (inertHyperspecialFacet n q) hbf.2.1 rfl rfl
  refine ⟨?_, ?_⟩
  · rw [hun_s.2, hrat.1]
    push_cast
    rfl
  · rw [hun_i.2, hrat.2]
    push_cast
    rfl

/-- Orthogonal even-degree sum $\sum_{j=1}^m 2j = m(m + 1)$ and dimension identity
$m^2 + m(m + 1) = m(2m + 1) = \dim \mathrm{SO}_{2m+1}$. -/
theorem orthogonal_even_degrees_sum (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, 2 * j = m * (m + 1) ∧
      m ^ 2 + ∑ j ∈ Finset.Icc 1 m, 2 * j = m * (2 * m + 1) := by
  have hsum : ∑ j ∈ Finset.Icc 1 m, 2 * j = m * (m + 1) := by
    rw [← Finset.mul_sum]
    exact two_mul_sum_unitaryFundamentalDegree m
  refine ⟨hsum, ?_⟩
  rw [hsum]
  ring

/-- **Ramified Special Parahoric Prasad Volume Formula (Odd Rank $n = 2m + 1 \ge 3$)**
(Prasad 1989, §2.5 and Theorem 3.7). -/
theorem prasadVolume_ramifiedSpecialOdd (m q d : ℕ) (hm : 1 ≤ m) (hq : 2 ≤ q) :
    prasadCanonicalVolumeRat (ramifiedSpecialOddFacet m q d) =
        (∏ j ∈ Finset.Icc 1 m, (1 - (1 : ℚ) / (q : ℚ) ^ (2 * j))) ∧
      prasadTamagawaVolumeReal (ramifiedSpecialOddFacet m q d) =
        (q : ℝ) ^ (-((d * (m * (2 * m + 3)) : ℝ) / 2)) *
          ∏ j ∈ Finset.Icc 1 m, (1 - (1 : ℝ) / (q : ℝ) ^ (2 * j)) := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hcast := (reductiveOrderNat_cast_rat_eq (2 * m + 1) m q (by omega)).2.2.2.2
  have hexp : canonicalExponentNat (ramifiedSpecialOddFacet m q d) = m * (2 * m + 1) := by
    dsimp only [canonicalExponentNat, ramifiedSpecialOddFacet]
    omega
  have hcan : prasadCanonicalVolumeRat (ramifiedSpecialOddFacet m q d) =
      ∏ j ∈ Finset.Icc 1 m, (1 - (1 : ℚ) / (q : ℚ) ^ (2 * j)) := by
    unfold prasadCanonicalVolumeRat
    rw [hexp]
    change (symplecticOddOrthogonalOrderNat m q : ℚ) / (q : ℚ) ^ (m * (2 * m + 1)) = _
    rw [hcast]
    unfold symplecticOddOrthogonalOrderQ
    have hterm : ∀ j ∈ Finset.Icc 1 m,
        (q : ℚ) ^ (2 * j) - 1 = (q : ℚ) ^ (2 * j) * (1 - (1 : ℚ) / (q : ℚ) ^ (2 * j)) := by
      intro j _
      have hqj : (q : ℚ) ^ (2 * j) ≠ 0 := pow_ne_zero (2 * j) hq0
      field_simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hdeg := (orthogonal_even_degrees_sum m).2
    have hpow_ne : (q : ℚ) ^ (m * (2 * m + 1)) ≠ 0 := pow_ne_zero _ hq0
    have hmul_pow : (q : ℚ) ^ (m ^ 2) *
        ((q : ℚ) ^ (∑ x ∈ Finset.Icc 1 m, 2 * x) *
          ∏ x ∈ Finset.Icc 1 m, (1 - (1 : ℚ) / (q : ℚ) ^ (2 * x))) =
        (q : ℚ) ^ (m * (2 * m + 1)) *
          ∏ x ∈ Finset.Icc 1 m, (1 - (1 : ℚ) / (q : ℚ) ^ (2 * x)) := by
      rw [← mul_assoc, ← pow_add, hdeg]
    rw [hmul_pow]
    exact mul_div_cancel_left₀ _ hpow_ne
  refine ⟨hcan, ?_⟩
  have hbf := (isBruhatTitsFacet_ramifiedOddFamilies m q d hm hq).1
  have hfac :=
    (prasadTamagawaVolumeReal_eq_discFactor_mul_canonical (ramifiedSpecialOddFacet m q d) hbf).2.2
  rw [hfac, hcan]
  simp only [ramifiedSpecialOddFacet]
  push_cast
  rfl

/-- Tame ramification specialization ($d_v = 1$) in odd rank $n = 2m + 1$: twice the Tamagawa
exponent equals $((2m + 1)^2 - 1) + \dim \mathrm{SO}_{2m+1} = m(6m + 5)$. -/
theorem prasadTamagawaHalfExpNat_tameRamifiedOdd (m q : ℕ) :
    prasadTamagawaHalfExpNat (ramifiedSpecialOddFacet m q 1) =
        ((2 * m + 1) ^ 2 - 1) + m * (2 * m + 1) ∧
      ((2 * m + 1) ^ 2 - 1) + m * (2 * m + 1) = m * (6 * m + 5) := by
  have hkp := (kostant_prasad_oddRank_dim_split m).2.2
  refine ⟨?_, ?_⟩
  · dsimp only [prasadTamagawaHalfExpNat, ramifiedSpecialOddFacet]
    omega
  · have hsq : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
    have hrhs : m * (6 * m + 5) = 6 * m ^ 2 + 5 * m := by ring
    have hlhs : 4 * m ^ 2 + 4 * m + m * (2 * m + 1) = 6 * m ^ 2 + 5 * m := by ring
    omega

/-! ### 4. Parahoric Index Reciprocity, Haar Scaling, and Full Unitary Stabilizers -/

/-- Relation expressing that two parahoric facets belong to the same ambient local unitary group. -/
def SameAmbientUnitaryGroup (I P : ParahoricFacet) : Prop :=
  I.rank = P.rank ∧ I.residueCard = P.residueCard ∧ I.splitting = P.splitting ∧
    I.discValuation = P.discValuation ∧ I.quasiSplitSpecialDim = P.quasiSplitSpecialDim ∧
    I.prasadInvariant = P.prasadInvariant

/-- Closed higher-rank ground realizations of `SameAmbientUnitaryGroup` on distinct
Iwahori–hyperspecial facet pairs in ranks $3$ and $4$. -/
theorem sameAmbientUnitaryGroup_groundPairs :
    SameAmbientUnitaryGroup inertIwahoriSU3 inertHyperspecialSU3 ∧
      inertIwahoriSU3 ≠ inertHyperspecialSU3 ∧
      SameAmbientUnitaryGroup splitIwahoriSU4 splitHyperspecialSU4 ∧
      splitIwahoriSU4 ≠ splitHyperspecialSU4 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
   fun h => absurd (congrArg ParahoricFacet.reductiveDim h) (by decide),
   ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
   fun h => absurd (congrArg ParahoricFacet.reductiveDim h) (by decide)⟩

/-- Producer theorem instantiating `SameAmbientUnitaryGroup` across all four nested Iwahori–maximal
parahoric pairs. -/
theorem sameAmbientUnitaryGroup_iwahoriPairs (n m q d : ℕ) :
    SameAmbientUnitaryGroup (splitIwahoriFacet n q) (splitHyperspecialFacet n q) ∧
      SameAmbientUnitaryGroup (inertIwahoriOddFacet m q) (inertHyperspecialFacet (2 * m + 1) q) ∧
      SameAmbientUnitaryGroup (inertIwahoriEvenFacet m q) (inertHyperspecialFacet (2 * m) q) ∧
      SameAmbientUnitaryGroup (ramifiedIwahoriOddFacet m q d) (ramifiedSpecialOddFacet m q d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [SameAmbientUnitaryGroup, splitIwahoriFacet, splitHyperspecialFacet]
  · simp [SameAmbientUnitaryGroup, inertIwahoriOddFacet, inertHyperspecialFacet]
  · simp [SameAmbientUnitaryGroup, inertIwahoriEvenFacet, inertHyperspecialFacet]
  · simp [SameAmbientUnitaryGroup, ramifiedIwahoriOddFacet, ramifiedSpecialOddFacet]

/-- **Discriminant-Free Parahoric Volume Ratio Reciprocity**.
For nested parahoric facets of the same ambient local unitary group, the discriminant factor
$q_v^{-d_v s(\mathscr{G}) / 2}$ cancels identically from the Tamagawa volume ratio. -/
theorem prasadTamagawaVolume_ratio_reciprocity (I P : ParahoricFacet)
    (hI : IsBruhatTitsFacet I) (hP : IsBruhatTitsFacet P)
    (hsame : SameAmbientUnitaryGroup I P) (hdim : I.reductiveDim ≤ P.reductiveDim) :
    Even (P.reductiveDim - I.reductiveDim) ∧
      prasadTamagawaVolumeReal P / prasadTamagawaVolumeReal I =
        (prasadCanonicalVolumeRat P : ℝ) / (prasadCanonicalVolumeRat I : ℝ) ∧
      prasadCanonicalVolumeRat P / prasadCanonicalVolumeRat I =
        ((P.reductiveOrder : ℚ) / (I.reductiveOrder : ℚ)) /
          (P.residueCard : ℚ) ^ ((P.reductiveDim - I.reductiveDim) / 2) := by
  have htwoI := two_mul_canonicalExponentNat I hI
  have htwoP := two_mul_canonicalExponentNat P hP
  have hqs_eq : I.quasiSplitSpecialDim = P.quasiSplitSpecialDim := hsame.2.2.2.2.1
  have hq_eq : I.residueCard = P.residueCard := hsame.2.1
  have hd_eq : I.discValuation = P.discValuation := hsame.2.2.2.1
  have hs_eq : I.prasadInvariant = P.prasadInvariant := hsame.2.2.2.2.2
  have hev_diff : Even (P.reductiveDim - I.reductiveDim) :=
    ⟨canonicalExponentNat P - canonicalExponentNat I, by omega⟩
  have hfacI := prasadTamagawaVolumeReal_eq_discFactor_mul_canonical I hI
  have hfacP := prasadTamagawaVolumeReal_eq_discFactor_mul_canonical P hP
  have hq_real_pos : (0 : ℝ) < (P.residueCard : ℝ) := by
    have hq2 := hP.2.1
    positivity
  have hdisc_ne : (P.residueCard : ℝ) ^ (-((P.discValuation * P.prasadInvariant : ℝ) / 2)) ≠ 0 :=
    (Real.rpow_pos_of_pos hq_real_pos _).ne'
  have hratio_real : prasadTamagawaVolumeReal P / prasadTamagawaVolumeReal I =
      (prasadCanonicalVolumeRat P : ℝ) / (prasadCanonicalVolumeRat I : ℝ) := by
    rw [hfacP.2.2, hfacI.2.2, hq_eq, hd_eq, hs_eq, mul_div_mul_left _ _ hdisc_ne]
  refine ⟨hev_diff, hratio_real, ?_⟩
  have hexp_diff : canonicalExponentNat P =
      canonicalExponentNat I + (P.reductiveDim - I.reductiveDim) / 2 := by omega
  have hq_rat_ne : (P.residueCard : ℚ) ≠ 0 := by
    have hq2 := hP.2.1
    positivity
  have hI_ord_ne : (I.reductiveOrder : ℚ) ≠ 0 := by
    have ho := hI.2.2.1
    positivity
  unfold prasadCanonicalVolumeRat
  rw [hq_eq, hexp_diff, pow_add]
  have hpowI_ne : (P.residueCard : ℚ) ^ canonicalExponentNat I ≠ 0 := pow_ne_zero _ hq_rat_ne
  have hpowD_ne : (P.residueCard : ℚ) ^ ((P.reductiveDim - I.reductiveDim) / 2) ≠ 0 :=
    pow_ne_zero _ hq_rat_ne
  field_simp

/-- **Split All-Rank Parahoric Flag-Variety Index Formula** ($n \ge 2, q \ge 2$). -/
theorem parahoricIndex_split_allRank (n q : ℕ) (hn : 2 ≤ n) (hq : 2 ≤ q) :
    prasadCanonicalVolumeRat (splitHyperspecialFacet n q) /
        prasadCanonicalVolumeRat (splitIwahoriFacet n q) =
        (∏ j ∈ Finset.Icc 1 n, (((q : ℚ) ^ j - 1) / ((q : ℚ) - 1))) ∧
      prasadCanonicalVolumeRat (splitHyperspecialFacet 2 q) /
        prasadCanonicalVolumeRat (splitIwahoriFacet 2 q) = (q : ℚ) + 1 ∧
      prasadCanonicalVolumeRat (splitHyperspecialFacet 3 q) /
        prasadCanonicalVolumeRat (splitIwahoriFacet 3 q) =
          ((q : ℚ) + 1) * ((q : ℚ) ^ 2 + (q : ℚ) + 1) := by
  have hq1_ne : (q : ℚ) - 1 ≠ 0 := by
    have hq_rat : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    linarith
  have hall : ∀ k : ℕ, 2 ≤ k →
      prasadCanonicalVolumeRat (splitHyperspecialFacet k q) /
        prasadCanonicalVolumeRat (splitIwahoriFacet k q) =
        ∏ j ∈ Finset.Icc 1 k, (((q : ℚ) ^ j - 1) / ((q : ℚ) - 1)) := by
    intro k hk
    have hbf := isBruhatTitsFacet_unramifiedFamilies k 1 q hk (by omega) hq
    have hsame := (sameAmbientUnitaryGroup_iwahoriPairs k 1 q 0).1
    have hk_dim : (splitIwahoriFacet k q).reductiveDim ≤
        (splitHyperspecialFacet k q).reductiveDim := by
      dsimp only [splitIwahoriFacet, splitHyperspecialFacet]
      have hsq : k ≤ k ^ 2 := by nlinarith
      omega
    rw [(prasadTamagawaVolume_ratio_reciprocity _ _ hbf.2.2.1 hbf.1 hsame hk_dim).2.2]
    simp only [splitHyperspecialFacet, splitIwahoriFacet]
    have hdiff_half : ((k ^ 2 - 1) - (k - 1)) / 2 = k * (k - 1) / 2 := by
      have heq : (k ^ 2 - 1) - (k - 1) = k * (k - 1) := by
        cases k with
        | zero => omega
        | succ r =>
          simp only [Nat.add_sub_cancel]
          have hr2 : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
          have hmul : (r + 1) * r = r ^ 2 + r := by ring
          omega
      rw [heq]
    rw [hdiff_half, (reductiveOrderNat_cast_rat_eq k 1 q (by omega)).2.1]
    have hpow_sub : (((q - 1 : ℕ) ^ (k - 1) : ℕ) : ℚ) = ((q : ℚ) - 1) ^ (k - 1) := by
      rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hpow_sub]
    unfold signedSpecialUnitaryOrderQ
    simp only [Int.cast_one, one_pow]
    have hq0 : (q : ℚ) ≠ 0 := by positivity
    have hq_tri_ne : (q : ℚ) ^ (k * (k - 1) / 2) ≠ 0 := pow_ne_zero _ hq0
    have hq1_pow_ne : ((q : ℚ) - 1) ^ (k - 1) ≠ 0 := pow_ne_zero _ hq1_ne
    have hcard_Icc : (Finset.Icc 2 k).card = k - 1 := by
      rw [Nat.card_Icc]
      omega
    have hprod1 : ∏ j ∈ Finset.Icc 1 k, (((q : ℚ) ^ j - 1) / ((q : ℚ) - 1)) =
        (∏ j ∈ Finset.Icc 2 k, ((q : ℚ) ^ j - 1)) / ((q : ℚ) - 1) ^ (k - 1) := by
      have hins : insert 1 (Finset.Icc 2 k) = Finset.Icc 1 k := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [← hins, Finset.prod_insert (by simp)]
      simp only [pow_one, div_self hq1_ne, one_mul]
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard_Icc]
    rw [hprod1]
    field_simp
  refine ⟨hall n hn, ?_, ?_⟩
  · rw [hall 2 (by omega)]
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc2, Finset.prod_pair (by decide)]
    field_simp
    ring
  · rw [hall 3 (by omega)]
    have hIcc3 : Finset.Icc 1 3 = insert 1 {2, 3} := by decide
    rw [hIcc3, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    field_simp
    ring

/-- **Inert Unitary Parahoric Index Formula** (Prasad 1989, §2.6). -/
theorem parahoricIndex_inert_formulas (m q : ℕ) (hm : 1 ≤ m) (hq : 2 ≤ q) :
    prasadCanonicalVolumeRat (inertHyperspecialFacet (2 * m + 1) q) /
        prasadCanonicalVolumeRat (inertIwahoriOddFacet m q) =
        (∏ j ∈ Finset.Icc 2 (2 * m + 1), ((q : ℚ) ^ j - (-1 : ℚ) ^ j)) / ((q : ℚ) ^ 2 - 1) ^ m ∧
      prasadCanonicalVolumeRat (inertHyperspecialFacet 2 q) /
        prasadCanonicalVolumeRat (inertIwahoriEvenFacet 1 q) = (q : ℚ) + 1 ∧
      prasadCanonicalVolumeRat (inertHyperspecialFacet 3 q) /
        prasadCanonicalVolumeRat (inertIwahoriOddFacet 1 q) = (q : ℚ) ^ 3 + 1 := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hq_rat : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hq1_ne : (q : ℚ) - 1 ≠ 0 := by linarith
  have hq2_ne : (q : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hodd : ∀ r : ℕ, 1 ≤ r →
      prasadCanonicalVolumeRat (inertHyperspecialFacet (2 * r + 1) q) /
        prasadCanonicalVolumeRat (inertIwahoriOddFacet r q) =
        (∏ j ∈ Finset.Icc 2 (2 * r + 1), ((q : ℚ) ^ j - (-1 : ℚ) ^ j)) / ((q : ℚ) ^ 2 - 1) ^ r := by
    intro r hr
    have hbf := isBruhatTitsFacet_unramifiedFamilies (2 * r + 1) r q (by omega) hr hq
    have hsame := (sameAmbientUnitaryGroup_iwahoriPairs (2 * r + 1) r q 0).2.1
    have hdim : (inertIwahoriOddFacet r q).reductiveDim ≤
        (inertHyperspecialFacet (2 * r + 1) q).reductiveDim := by
      dsimp only [inertIwahoriOddFacet, inertHyperspecialFacet]
      have hsq : (2 * r + 1) ^ 2 = 4 * r ^ 2 + 4 * r + 1 := by ring
      have hr2 : 0 ≤ r ^ 2 := Nat.zero_le _
      omega
    rw [(prasadTamagawaVolume_ratio_reciprocity _ _ hbf.2.2.2.1 hbf.2.1 hsame hdim).2.2]
    simp only [inertHyperspecialFacet, inertIwahoriOddFacet]
    rw [(reductiveOrderNat_cast_rat_eq (2 * r + 1) 1 q (by omega)).2.2.2.1]
    have hpow_q2 : (((q ^ 2 - 1 : ℕ) ^ r : ℕ) : ℚ) = ((q : ℚ) ^ 2 - 1) ^ r := by
      rw [Nat.cast_pow, Nat.cast_sub (by nlinarith), Nat.cast_pow, Nat.cast_one]
    rw [hpow_q2]
    unfold signedSpecialUnitaryOrderQ
    have htri1 : (((2 * r + 1) ^ 2 - 1) - 2 * r) / 2 = r * (2 * r + 1) := by
      have hsq : (2 * r + 1) ^ 2 = 4 * r ^ 2 + 4 * r + 1 := by ring
      have hmul : r * (2 * r + 1) = 2 * r ^ 2 + r := by ring
      omega
    have htri2 : (2 * r + 1) * ((2 * r + 1) - 1) / 2 = r * (2 * r + 1) := by
      simp only [Nat.add_sub_cancel]
      have hcomm : (2 * r + 1) * (2 * r) = (r * (2 * r + 1)) * 2 := by ring
      rw [hcomm]
      exact Nat.mul_div_cancel _ (by positivity)
    rw [htri1, htri2]
    have hq_pow_ne : (q : ℚ) ^ (r * (2 * r + 1)) ≠ 0 := pow_ne_zero _ hq0
    have hq2_pow_ne : ((q : ℚ) ^ 2 - 1) ^ r ≠ 0 := pow_ne_zero _ hq2_ne
    push_cast
    field_simp
  refine ⟨hodd m hm, ?_, ?_⟩
  · have hbf2 := isBruhatTitsFacet_unramifiedFamilies 2 1 q (by omega) (by omega) hq
    have hsame2 := (sameAmbientUnitaryGroup_iwahoriPairs 2 1 q 0).2.2.1
    have hdim2 : (inertIwahoriEvenFacet 1 q).reductiveDim ≤
        (inertHyperspecialFacet 2 q).reductiveDim := by
      simp [inertIwahoriEvenFacet, inertHyperspecialFacet]
    rw [(prasadTamagawaVolume_ratio_reciprocity _ _ hbf2.2.2.2.2 hbf2.2.1 hsame2 hdim2).2.2]
    simp only [inertHyperspecialFacet, inertIwahoriEvenFacet]
    rw [(reductiveOrderNat_cast_rat_eq 2 1 q (by omega)).2.2.2.1]
    unfold signedSpecialUnitaryOrderQ
    have hIcc22 : Finset.Icc 2 2 = {2} := by decide
    rw [hIcc22, Finset.prod_singleton]
    have hsub1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    push_cast
    simp only [pow_zero, mul_one, pow_one, even_two, Even.neg_pow, one_pow]
    rw [hsub1]
    field_simp
    ring
  · simpa only [Nat.mul_one] using (hodd 1 (by omega)).trans (by
      have hIcc23 : Finset.Icc 2 3 = {2, 3} := by decide
      rw [hIcc23, Finset.prod_pair (by decide)]
      simp only [pow_one]
      field_simp
      ring)

/-- **Ramified Odd-Rank Special-to-Iwahori Parahoric Index Formula** ($n = 2m + 1 \ge 3$). -/
theorem parahoricIndex_ramified_oddRank (m q d : ℕ) (hm : 1 ≤ m) (hq : 2 ≤ q) :
    prasadTamagawaVolumeReal (ramifiedSpecialOddFacet m q d) /
        prasadTamagawaVolumeReal (ramifiedIwahoriOddFacet m q d) =
        (∏ j ∈ Finset.Icc 1 m, (((q : ℝ) ^ (2 * j) - 1) / ((q : ℝ) - 1))) ∧
      prasadTamagawaVolumeReal (ramifiedSpecialOddFacet 1 q d) /
        prasadTamagawaVolumeReal (ramifiedIwahoriOddFacet 1 q d) = (q : ℝ) + 1 := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hq_rat : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hq1_ne : (q : ℚ) - 1 ≠ 0 := by linarith
  have hall : ∀ r : ℕ, 1 ≤ r →
      prasadTamagawaVolumeReal (ramifiedSpecialOddFacet r q d) /
        prasadTamagawaVolumeReal (ramifiedIwahoriOddFacet r q d) =
        ∏ j ∈ Finset.Icc 1 r, (((q : ℝ) ^ (2 * j) - 1) / ((q : ℝ) - 1)) := by
    intro r hr
    have hbf := isBruhatTitsFacet_ramifiedOddFamilies r q d hr hq
    have hsame := (sameAmbientUnitaryGroup_iwahoriPairs (2 * r + 1) r q d).2.2.2
    have hdim : (ramifiedIwahoriOddFacet r q d).reductiveDim ≤
        (ramifiedSpecialOddFacet r q d).reductiveDim := by
      dsimp only [ramifiedIwahoriOddFacet, ramifiedSpecialOddFacet]
      nlinarith
    have hrec := prasadTamagawaVolume_ratio_reciprocity _ _ hbf.2 hbf.1 hsame hdim
    have hrat_ratio : prasadCanonicalVolumeRat (ramifiedSpecialOddFacet r q d) /
        prasadCanonicalVolumeRat (ramifiedIwahoriOddFacet r q d) =
        ∏ j ∈ Finset.Icc 1 r, (((q : ℚ) ^ (2 * j) - 1) / ((q : ℚ) - 1)) := by
      rw [hrec.2.2]
      simp only [ramifiedSpecialOddFacet, ramifiedIwahoriOddFacet]
      rw [(reductiveOrderNat_cast_rat_eq (2 * r + 1) r q (by omega)).2.2.2.2]
      have hpow_sub : (((q - 1 : ℕ) ^ r : ℕ) : ℚ) = ((q : ℚ) - 1) ^ r := by
        rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
      have hdiff_half : (r * (2 * r + 1) - r) / 2 = r ^ 2 := by
        have hsub : r * (2 * r + 1) - r = r ^ 2 * 2 := by
          have hmul : r * (2 * r + 1) = 2 * r ^ 2 + r := by ring
          omega
        rw [hsub]
        exact Nat.mul_div_cancel _ (by positivity)
      rw [hpow_sub, hdiff_half]
      unfold symplecticOddOrthogonalOrderQ
      have hqr_ne : (q : ℚ) ^ (r ^ 2) ≠ 0 := pow_ne_zero _ hq0
      have hq1r_ne : ((q : ℚ) - 1) ^ r ≠ 0 := pow_ne_zero _ hq1_ne
      have hcard : (Finset.Icc 1 r).card = r := by
        rw [Nat.card_Icc]
        omega
      have hprod_div : (∏ j ∈ Finset.Icc 1 r, ((q : ℚ) ^ (2 * j) - 1)) / ((q : ℚ) - 1) ^ r =
          ∏ j ∈ Finset.Icc 1 r, (((q : ℚ) ^ (2 * j) - 1) / ((q : ℚ) - 1)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, hcard]
      rw [← hprod_div]
      field_simp
    exact hrec.2.1.trans (by exact_mod_cast hrat_ratio)
  refine ⟨hall m hm, ?_⟩
  rw [hall 1 (by omega)]
  have hIcc11 : Finset.Icc 1 1 = {1} := by decide
  rw [hIcc11, Finset.prod_singleton]
  have hq1_real_ne : (q : ℝ) - 1 ≠ 0 := by
    have hqr : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  field_simp
  ring

/-- Open subgroup inside a compact subgroup in a topological group has finite relative quotient. -/
theorem finite_quotient_of_isOpen_of_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {I P : Subgroup G} (hI : IsOpen (I : Set G))
    (hP : IsCompact (P : Set G)) : Finite (P ⧸ I.subgroupOf P) := by
  let Q := P ⧸ I.subgroupOf P
  let U : Q → Set G := fun q => (fun x : G => ((Quotient.out q : P) : G)⁻¹ * x) ⁻¹' (I : Set G)
  have hU_open : ∀ q : Q, IsOpen (U q) := fun q =>
    hI.preimage (continuous_const.mul continuous_id)
  have hcover : (P : Set G) ⊆ ⋃ q : Q, U q := fun x hx => by
    let p : P := ⟨x, hx⟩
    let q : Q := QuotientGroup.mk p
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    have hmem : (Quotient.out q)⁻¹ * p ∈ I.subgroupOf P :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    exact hmem
  obtain ⟨t, ht⟩ := hP.elim_finite_subcover U hU_open hcover
  have hsurj : ∀ q : Q, q ∈ t := fun q => by
    rcases Set.mem_iUnion₂.mp (ht (Quotient.out q).2) with ⟨q', hq't, hxq'⟩
    have hmem : (Quotient.out q')⁻¹ * Quotient.out q ∈ I.subgroupOf P := hxq'
    have heq : (QuotientGroup.mk (Quotient.out q') : Q) = QuotientGroup.mk (Quotient.out q) :=
      QuotientGroup.eq.mpr hmem
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at heq
    exact heq ▸ hq't
  exact Finite.of_surjective (fun a : {q : Q // q ∈ t} => a.1) (fun q => ⟨⟨q, hsurj q⟩, rfl⟩)

/-- **Topological-Group Haar Measure Relative-Index Formula**. -/
theorem haar_real_div_eq_relIndex {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {I P : Subgroup G} (hIP : I ≤ P) (hI : IsOpen (I : Set G)) (hP : IsCompact (P : Set G)) :
    0 < I.relIndex P ∧ μ (P : Set G) = (I.relIndex P : ENNReal) * μ (I : Set G) ∧
      0 < μ.real (I : Set G) ∧ 0 < μ.real (P : Set G) ∧
      μ.real (P : Set G) / μ.real (I : Set G) = (I.relIndex P : ℝ) := by
  have hfin : Finite (P ⧸ I.subgroupOf P) := finite_quotient_of_isOpen_of_isCompact hI hP
  let Q := P ⧸ I.subgroupOf P
  have hcnt : Countable Q := Finite.to_countable
  let U : Q → Set G := fun q => (fun x : G => ((Quotient.out q : P) : G)⁻¹ * x) ⁻¹' (I : Set G)
  have hU_meas : ∀ q : Q, MeasurableSet (U q) := fun q =>
    (hI.preimage (continuous_const.mul continuous_id)).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint U) := fun q₁ q₂ hne => by
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    apply hne
    have hdiv : (((Quotient.out q₁ : P) : G)⁻¹ * x) * (((Quotient.out q₂ : P) : G)⁻¹ * x)⁻¹ ∈ I :=
      I.mul_mem hx1 (I.inv_mem hx2)
    have hsimp : (((Quotient.out q₁ : P) : G)⁻¹ * x) * (((Quotient.out q₂ : P) : G)⁻¹ * x)⁻¹ =
        ((Quotient.out q₁ : P) : G)⁻¹ * ((Quotient.out q₂ : P) : G) := by group
    rw [hsimp] at hdiv
    have hsub : (Quotient.out q₁)⁻¹ * (Quotient.out q₂) ∈ I.subgroupOf P := hdiv
    simpa only [QuotientGroup.out_eq'] using (QuotientGroup.eq.mpr hsub :
      (QuotientGroup.mk (Quotient.out q₁) : Q) = QuotientGroup.mk (Quotient.out q₂))
  have hunion : (⋃ q : Q, U q) = (P : Set G) := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases Set.mem_iUnion.mp hx with ⟨q, hxq⟩
      simpa using P.mul_mem (Quotient.out q).2 (hIP hxq)
    · let p : P := ⟨x, hx⟩
      let q : Q := QuotientGroup.mk p
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      have hmem : (Quotient.out q)⁻¹ * p ∈ I.subgroupOf P :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
      exact hmem
  let fvq : Fintype Q := Fintype.ofFinite Q
  have hcard : Fintype.card Q = I.relIndex P := (Nat.card_eq_fintype_card (α := Q)).symm
  have hmu_eq : μ (P : Set G) = (I.relIndex P : ENNReal) * μ (I : Set G) := by
    rw [← hunion, measure_iUnion hdisj hU_meas]
    have hU_mu : ∀ q : Q, μ (U q) = μ (I : Set G) := fun q =>
      measure_preimage_mul μ ((Quotient.out q : P) : G)⁻¹ (I : Set G)
    simp_rw [hU_mu]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  have hI_pos : 0 < μ (I : Set G) := hI.measure_pos μ ⟨1, I.one_mem⟩
  have hP_lt_top : μ (P : Set G) < ⊤ := hP.measure_lt_top
  have hI_lt_top : μ (I : Set G) < ⊤ := lt_of_le_of_lt (measure_mono hIP) hP_lt_top
  have hI_real_pos : 0 < μ.real (I : Set G) := ENNReal.toReal_pos hI_pos.ne' hI_lt_top.ne
  have hP_real_pos : 0 < μ.real (P : Set G) :=
    ENNReal.toReal_pos (lt_of_lt_of_le hI_pos (measure_mono hIP)).ne' hP_lt_top.ne
  have hreal_eq : μ.real (P : Set G) = (I.relIndex P : ℝ) * μ.real (I : Set G) := by
    simp only [Measure.real, hmu_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  refine ⟨hcard ▸ Fintype.card_pos, hmu_eq, hI_real_pos, hP_real_pos, ?_⟩
  rw [hreal_eq]
  exact mul_div_cancel_right₀ _ hI_real_pos.ne'

/-- **Haar-to-Prasad Parahoric Index Identity**. -/
theorem haar_relIndex_eq_prasadCanonicalRatio {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {I P : Subgroup G} (hIP : I ≤ P) (hI : IsOpen (I : Set G)) (hP : IsCompact (P : Set G))
    (FI FP : ParahoricFacet) (hFI : IsBruhatTitsFacet FI) (hFP : IsBruhatTitsFacet FP)
    (hsame : SameAmbientUnitaryGroup FI FP) (hdim : FI.reductiveDim ≤ FP.reductiveDim)
    (c : ℝ) (hc : 0 < c)
    (hmuP : μ.real (P : Set G) = c * prasadTamagawaVolumeReal FP)
    (hmuI : μ.real (I : Set G) = c * prasadTamagawaVolumeReal FI) :
    (I.relIndex P : ℝ) = (prasadCanonicalVolumeRat FP : ℝ) / (prasadCanonicalVolumeRat FI : ℝ) := by
  rw [← (haar_real_div_eq_relIndex μ hIP hI hP).2.2.2.2, hmuP, hmuI, mul_div_mul_left _ _ hc.ne']
  exact (prasadTamagawaVolume_ratio_reciprocity FI FP hFI hFP hsame hdim).2.1

/-- Local volume $1 - \varepsilon q^{-1}$ of the maximal compact subgroup of $\mathrm{U}(1)$. -/
def normOneTorusVolumeRat (ε : ℤ) (q : ℕ) : ℚ := 1 - (ε : ℚ) / (q : ℚ)

/-- Local volume of a self-dual Hermitian lattice stabilizer $K_v \subset
\mathrm{U}_{E/F}(n)(F_v)$ at an unramified place with splitting sign $\varepsilon$. -/
def unitaryLatticeStabilizerVolumeRat (ε : ℤ) (n q : ℕ) : ℚ :=
  normOneTorusVolumeRat ε q * (signedSpecialUnitaryOrderQ ε n q / (q : ℚ) ^ (n ^ 2 - 1))

/-- **Full Unitary Lattice Stabilizer Volume Formula ($n \ge 2$)**. -/
theorem unitaryLatticeStabilizerVolume_eq_prod_fundamentalDegrees (ε : ℤ) (n q : ℕ)
    (hn : 2 ≤ n) (hq : 2 ≤ q) :
    unitaryLatticeStabilizerVolumeRat ε n q =
        signedUnitaryOrderQ ε n q / (q : ℚ) ^ (n ^ 2) ∧
      unitaryLatticeStabilizerVolumeRat ε n q =
        (∏ j ∈ Finset.Icc 1 n,
          (1 - (ε : ℚ) ^ unitaryFundamentalDegree j / (q : ℚ) ^ unitaryFundamentalDegree j)) ∧
      unitaryLatticeStabilizerVolumeRat (-1) n q =
        (unitaryOrderNat n q : ℚ) / (q : ℚ) ^ (n ^ 2) := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hpow_succ : (q : ℚ) ^ (n ^ 2) = (q : ℚ) * (q : ℚ) ^ (n ^ 2 - 1) := by
    have hnsq : 1 ≤ n ^ 2 := by nlinarith
    conv_lhs => rw [← Nat.sub_add_cancel hnsq]
    rw [pow_succ']
  have hfirst : ∀ δ : ℤ, unitaryLatticeStabilizerVolumeRat δ n q =
      signedUnitaryOrderQ δ n q / (q : ℚ) ^ (n ^ 2) := fun δ => by
    have hdet_fac := (reductiveOrder_detTorus_factorizations δ n q (by omega)).2.2
    unfold unitaryLatticeStabilizerVolumeRat normOneTorusVolumeRat
    have h1 : (1 - (δ : ℚ) / (q : ℚ)) = ((q : ℚ) - (δ : ℚ)) / (q : ℚ) := by field_simp
    rw [h1, div_mul_div_comm, hdet_fac, hpow_succ]
  refine ⟨hfirst ε, ?_, ?_⟩
  · unfold unitaryLatticeStabilizerVolumeRat normOneTorusVolumeRat
    rw [prasad_hyperspecial_unified_rat ε n q hn hq]
    have hins : insert 1 (Finset.Icc 2 n) = Finset.Icc 1 n := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    simp only [unitaryFundamentalDegree_apply]
    rw [← hins, Finset.prod_insert (by simp)]
    simp only [pow_one]
  · rw [hfirst (-1), (reductiveOrderNat_cast_rat_eq n 1 q (by omega)).2.2.1]

/-! ### 5. Sharpness and Boundary Phenomena -/

/-- **Sharpness of the Ramified Discriminant Factor** (Prasad 1989, Theorem 3.7). -/
theorem ramified_discriminant_omission_strictly_inflates (m q d : ℕ)
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hd : 1 ≤ d) :
    (prasadCanonicalVolumeRat (ramifiedSpecialOddFacet m q d) : ℝ) /
        prasadTamagawaVolumeReal (ramifiedSpecialOddFacet m q d) =
        (q : ℝ) ^ ((d * (m * (2 * m + 3)) : ℝ) / 2) ∧
      1 < (q : ℝ) ^ ((d * (m * (2 * m + 3)) : ℝ) / 2) ∧
      prasadTamagawaVolumeReal (ramifiedSpecialOddFacet m q d) <
        (prasadCanonicalVolumeRat (ramifiedSpecialOddFacet m q d) : ℝ) := by
  have hbf := (isBruhatTitsFacet_ramifiedOddFamilies m q d hm hq).1
  have hfac := prasadTamagawaVolumeReal_eq_discFactor_mul_canonical _ hbf
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by
    have hqr : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hexp_pos : (0 : ℝ) < (d * (m * (2 * m + 3)) : ℝ) / 2 := by
    have hnat_pos : 0 < d * (m * (2 * m + 3)) := by positivity
    have hreal_pos : (0 : ℝ) < (d * (m * (2 * m + 3)) : ℝ) := by exact_mod_cast hnat_pos
    linarith
  have hrpow_gt_one : 1 < (q : ℝ) ^ ((d * (m * (2 * m + 3)) : ℝ) / 2) :=
    Real.one_lt_rpow hq_gt_one hexp_pos
  have hcan_real_pos : (0 : ℝ) < (prasadCanonicalVolumeRat (ramifiedSpecialOddFacet m q d) : ℝ) :=
    by exact_mod_cast hfac.1
  have hdisc_eq : ((ramifiedSpecialOddFacet m q d).residueCard : ℝ) ^
      (-(((ramifiedSpecialOddFacet m q d).discValuation *
        (ramifiedSpecialOddFacet m q d).prasadInvariant : ℝ) / 2)) =
      ((q : ℝ) ^ ((d * (m * (2 * m + 3)) : ℝ) / 2))⁻¹ := by
    dsimp only [ramifiedSpecialOddFacet]
    push_cast
    exact Real.rpow_neg hq_nonneg _
  have hratio : (prasadCanonicalVolumeRat (ramifiedSpecialOddFacet m q d) : ℝ) /
      prasadTamagawaVolumeReal (ramifiedSpecialOddFacet m q d) =
      (q : ℝ) ^ ((d * (m * (2 * m + 3)) : ℝ) / 2) := by
    rw [hfac.2.2, hdisc_eq, inv_mul_eq_div, div_div_cancel₀ hcan_real_pos.ne']
  exact ⟨hratio, hrpow_gt_one, (one_lt_div hfac.2.1).mp (hratio ▸ hrpow_gt_one)⟩

/-- **Sharpness of the Rank Guard $2 \le n$**: at $n = 1$ both products collapse to $1$, whereas
for $n \ge 2, q \ge 2$ the split parahoric index is at least $q + 1 \ge 3 > 1$. -/
theorem rank_two_sharp_for_nontrivial_parahoric_index (ε : ℤ) (n q : ℕ)
    (hn : 2 ≤ n) (hq : 2 ≤ q) :
    (∏ j ∈ Finset.Icc 2 1, (1 - (ε : ℚ) ^ j / (q : ℚ) ^ j)) = 1 ∧
      (∏ j ∈ Finset.Icc 1 1, (((q : ℚ) ^ j - 1) / ((q : ℚ) - 1))) = 1 ∧
      (q : ℚ) + 1 ≤
        prasadCanonicalVolumeRat (splitHyperspecialFacet n q) /
          prasadCanonicalVolumeRat (splitIwahoriFacet n q) ∧
      1 < prasadCanonicalVolumeRat (splitHyperspecialFacet n q) /
        prasadCanonicalVolumeRat (splitIwahoriFacet n q) := by
  have hq_rat : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have hge : (q : ℚ) + 1 ≤ prasadCanonicalVolumeRat (splitHyperspecialFacet n q) /
      prasadCanonicalVolumeRat (splitIwahoriFacet n q) := by
    rw [(parahoricIndex_split_allRank n q hn hq).1]
    induction n, hn using Nat.le_induction with
    | base =>
      have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc2, Finset.prod_pair (by decide)]
      have hq1_ne : (q : ℚ) - 1 ≠ 0 := hq1_pos.ne'
      have hcalc : (((q : ℚ) ^ 1 - 1) / ((q : ℚ) - 1)) * (((q : ℚ) ^ 2 - 1) / ((q : ℚ) - 1)) =
          (q : ℚ) + 1 := by
        field_simp
        ring
      rw [hcalc]
    | succ k hk ih =>
      rw [Finset.prod_Icc_succ_top (by omega)]
      have hnat : q ^ 1 ≤ q ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_one] at hnat
      have hpow_ge : (q : ℚ) ≤ (q : ℚ) ^ (k + 1) := by exact_mod_cast hnat
      exact le_trans ih (le_mul_of_one_le_right (by linarith)
        ((le_div_iff₀ hq1_pos).mpr (by linarith)))
  refine ⟨by simp, ?_, hge, by linarith⟩
  have hIcc11 : Finset.Icc 1 1 = {1} := by decide
  rw [hIcc11, Finset.prod_singleton, pow_one]
  exact div_self hq1_pos.ne'

/-- **Strict Separation Between Inert and Split Hyperspecial Volumes in Rank $3$**. -/
theorem split_lt_inert_hyperspecial_rank3 (q : ℕ) (hq : 2 ≤ q) :
    prasadCanonicalVolumeRat (inertHyperspecialFacet 3 q) -
        prasadCanonicalVolumeRat (splitHyperspecialFacet 3 q) =
        2 * ((q : ℚ) ^ 2 - 1) / (q : ℚ) ^ 5 ∧
      prasadCanonicalVolumeRat (splitHyperspecialFacet 3 q) <
        prasadCanonicalVolumeRat (inertHyperspecialFacet 3 q) ∧
      prasadTamagawaVolumeReal (splitHyperspecialFacet 3 q) <
        prasadTamagawaVolumeReal (inertHyperspecialFacet 3 q) := by
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hq_rat : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hrat := prasadVolume_unramifiedHyperspecial_rat 3 q (by omega) hq
  have hIcc23 : Finset.Icc 2 3 = {2, 3} := by decide
  have hgap : prasadCanonicalVolumeRat (inertHyperspecialFacet 3 q) -
      prasadCanonicalVolumeRat (splitHyperspecialFacet 3 q) =
      2 * ((q : ℚ) ^ 2 - 1) / (q : ℚ) ^ 5 := by
    rw [hrat.2, hrat.1, hIcc23, Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    field_simp
    ring
  have hgap_pos : (0 : ℚ) < 2 * ((q : ℚ) ^ 2 - 1) / (q : ℚ) ^ 5 :=
    div_pos (by nlinarith) (pow_pos (by positivity) 5)
  have hlt_rat : prasadCanonicalVolumeRat (splitHyperspecialFacet 3 q) <
      prasadCanonicalVolumeRat (inertHyperspecialFacet 3 q) := by linarith
  refine ⟨hgap, hlt_rat, ?_⟩
  have hbf := isBruhatTitsFacet_unramifiedFamilies 3 1 q (by omega) (by omega) hq
  rw [(prasadTamagawaVolumeReal_of_unramified _ hbf.1 rfl rfl).2,
    (prasadTamagawaVolumeReal_of_unramified _ hbf.2.1 rfl rfl).2]
  exact_mod_cast hlt_rat

end RepresentationTheory.PadicGroups.ParahoricHaarIndex

end
