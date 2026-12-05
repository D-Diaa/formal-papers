module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.PotentialRing

/-!
# Classical Cubic Prepotentials and Quantum Cohomology of the Projective Line

This module instantiates the Gromov–Witten prepotential and WDVV framework from
`PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.PotentialRing` on classical cubic
prepotentials and on the big and small quantum cohomology algebras of the projective line
$\mathbb{P}^1$.

First, we define the univariate formal exponential series `PaperLib.MvPowerSeries.expVar i`
($\exp(t_i)$) in a `ℚ`-algebra `R` and prove its formal partial derivative rules. Next, we
construct the classical cubic prepotential `classicalCubicPotential η A₀` attached to a Poincaré
metric `η` and classical structure constants `A₀`, proving that its third derivatives, quantum
structure constants, WDVV associativity, and flat-identity equations reflect commutativity,
Frobenius invariance, associativity, and unitality of `A₀`. Finally, we formalize the
anti-diagonal Poincaré metric `p1PoincareMetric`, the big quantum prepotential
`p1BigPrepotential q` ($\frac{1}{2} t_0^2 t_1 + q \exp(t_1)$) satisfying WDVV and flat identity
with $e_1 \star e_1 = q \exp(t_1) e_0$, and the small quantum cohomology algebra
`SmallQuantumP1 R q` together with its symmetric Frobenius trace functional, explicit polynomial
quotient isomorphism $R[X]/(X^2 - q) \simeq_R \mathrm{SmallQuantumP1}\,R\,q$, and the
reducedness / orthogonal-idempotent contrast between $q = 0$ and $q = 1$ over `ℚ`.

## Main declarations

* `PaperLib.MvPowerSeries.expVar`, `PaperLib.MvPowerSeries.coeff_expVar`,
  `PaperLib.MvPowerSeries.pderiv_expVar_self`, `PaperLib.MvPowerSeries.pderiv_expVar_of_ne`:
  formal exponential series $\exp(t_i)$ in `MvPowerSeries B R` over a `ℚ`-algebra `R` and its
  formal partial derivatives.
* `PaperLib.AlgebraicGeometry.classicalCubicPotential`,
  `PaperLib.AlgebraicGeometry.gwThirdDeriv_classicalCubicPotential`,
  `PaperLib.AlgebraicGeometry.gwStructureConst_classicalCubicPotential`,
  `PaperLib.AlgebraicGeometry.satisfiesWDVV_classicalCubicPotential`,
  `PaperLib.AlgebraicGeometry.satisfiesFlatIdentity_classicalCubicPotential`: classical cubic
  prepotential and recovery of classical Frobenius-algebra structure constants, WDVV, and flat
  identity.
* `PaperLib.AlgebraicGeometry.p1PoincareMetric`,
  `PaperLib.AlgebraicGeometry.isPoincareMetric_p1PoincareMetric`,
  `PaperLib.AlgebraicGeometry.p1BigPrepotential`,
  `PaperLib.AlgebraicGeometry.satisfiesFlatIdentity_p1BigPrepotential`,
  `PaperLib.AlgebraicGeometry.quantumMul_p1BigPrepotential_one_one`,
  `PaperLib.AlgebraicGeometry.satisfiesWDVV_p1BigPrepotential`: anti-diagonal Poincaré metric and
  big quantum prepotential of $\mathbb{P}^1$ over a `ℚ`-algebra `R`.
* `PaperLib.AlgebraicGeometry.SmallQuantumP1`,
  `PaperLib.AlgebraicGeometry.SmallQuantumP1.nontrivial`,
  `PaperLib.AlgebraicGeometry.SmallQuantumP1.isSymmetricFrobeniusFunctional_traceFunctional`,
  `PaperLib.AlgebraicGeometry.SmallQuantumP1.quotientAlgEquiv`,
  `PaperLib.AlgebraicGeometry.SmallQuantumP1.not_isReduced_rat_zero`,
  `PaperLib.AlgebraicGeometry.SmallQuantumP1.isReduced_rat_one`,
  `PaperLib.AlgebraicGeometry.SmallQuantumP1.idempotentPos`,
  `PaperLib.AlgebraicGeometry.SmallQuantumP1.idempotentNeg`: small quantum cohomology algebra of
  $\mathbb{P}^1$, nontriviality witness, symmetric Frobenius trace, polynomial quotient
  presentation $R[X]/(X^2 - q) \simeq_R (R^2, \star_q)$, and reducedness / idempotent contrast at
  $q = 0$ vs. $q = 1$.
-/

public section

open scoped BigOperators

/-! ### 1. Univariate Formal Exponential Series in `MvPowerSeries` -/

namespace PaperLib.MvPowerSeries

section ExpVar

variable {B R : Type*} [CommSemiring R] [Algebra ℚ R]

/-- The formal exponential power series $\exp(t_i) = \sum_{n=0}^\infty t_i^n / n!$ in variable `i`
over a `ℚ`-algebra `R`, defined directly by its multi-index coefficients. -/
@[expose] noncomputable def expVar (i : B) : _root_.MvPowerSeries B R :=
  fun n ↦
    @ite _ (n.support ⊆ {i}) (Classical.propDecidable _)
      (algebraMap ℚ R (((n i).factorial : ℚ)⁻¹)) 0

/-- Definitional formula for `expVar i` by its multi-index coefficients. -/
theorem expVar_def (i : B) :
    (expVar i : _root_.MvPowerSeries B R) = fun n ↦
      @ite _ (n.support ⊆ {i}) (Classical.propDecidable _)
        (algebraMap ℚ R (((n i).factorial : ℚ)⁻¹)) 0 :=
  rfl

/-- Multi-index coefficient formula for `expVar i`: `((n i)! : ℚ)⁻¹` when `n.support ⊆ {i}`,
and `0` otherwise. -/
@[simp, grind =]
theorem coeff_expVar [DecidableEq B] (i : B) (n : B →₀ ℕ) :
    _root_.MvPowerSeries.coeff n (expVar i : _root_.MvPowerSeries B R) =
      if n.support ⊆ {i} then algebraMap ℚ R (((n i).factorial : ℚ)⁻¹) else 0 := by
  change @ite _ (n.support ⊆ {i}) (Classical.propDecidable _)
    (algebraMap ℚ R (((n i).factorial : ℚ)⁻¹)) 0 = _
  congr 1

/-- The constant coefficient of `expVar i` is `1`. -/
@[simp]
theorem constantCoeff_expVar (i : B) :
    _root_.MvPowerSeries.constantCoeff (expVar i : _root_.MvPowerSeries B R) = 1 := by
  classical
  rw [← _root_.MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_expVar]; simp

/-- Differentiating `expVar i` with respect to variable `i` reproduces `expVar i`. -/
@[simp]
theorem pderiv_expVar_self (i : B) :
    _root_.MvPowerSeries.pderiv i (expVar i : _root_.MvPowerSeries B R) = expVar i := by
  classical
  ext n
  rw [_root_.MvPowerSeries.coeff_pderiv, coeff_expVar, coeff_expVar]
  have hsupp : (n + Finsupp.single i 1).support ⊆ {i} ↔ n.support ⊆ {i} := by
    constructor <;> intro h x hx
    · exact h (Finsupp.mem_support_iff.mpr (by
        have hx' := Finsupp.mem_support_iff.mp hx
        simp only [Finsupp.add_apply]; omega))
    · have hx' := Finsupp.mem_support_iff.mp hx
      simp only [Finsupp.add_apply, Finsupp.single_apply] at hx'
      by_cases hxi : x = i
      · exact Finset.mem_singleton.mpr hxi
      · simp only [Ne.symm hxi, ↓reduceIte, add_zero] at hx'
        exact h (Finsupp.mem_support_iff.mpr hx')
  rw [if_congr hsupp rfl rfl]
  split_ifs with hs
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
    have hsucc : ((n i : ℚ) + 1) ≠ 0 := by positivity
    have hq : ((((n i + 1) * (n i).factorial : ℕ) : ℚ)⁻¹) * ((n i : ℚ) + 1) =
        ((n i).factorial : ℚ)⁻¹ := by
      push_cast
      rw [mul_inv, mul_comm ((n i : ℚ) + 1)⁻¹, mul_assoc, inv_mul_cancel₀ hsucc, mul_one]
    simpa [map_mul, map_add, map_natCast, map_one] using congrArg (algebraMap ℚ R) hq
  · simp

/-- Differentiating `expVar i` with respect to any variable `j ≠ i` yields `0`. -/
@[simp]
theorem pderiv_expVar_of_ne {i j : B} (h : j ≠ i) :
    _root_.MvPowerSeries.pderiv j (expVar i : _root_.MvPowerSeries B R) = 0 := by
  classical
  ext n
  rw [_root_.MvPowerSeries.coeff_pderiv, coeff_expVar, _root_.MvPowerSeries.coeff_zero]
  have hns : ¬ (n + Finsupp.single j 1).support ⊆ {i} := fun hs ↦
    h <| Finset.mem_singleton.mp <| hs <| Finsupp.mem_support_iff.mpr <| by simp
  rw [ite_eq_right hns, zero_mul]

end ExpVar

end PaperLib.MvPowerSeries

namespace PaperLib.AlgebraicGeometry

/-! ### 2. Classical Cubic Prepotentials -/

section ClassicalCubic

variable {B R : Type*} [Fintype B]

private lemma triple_sum_ite [CommSemiring R]
    (T : B → B → B → R) (p : B → B → B → Prop) [∀ i j k, Decidable (p i j k)]
    (i₀ j₀ k₀ : B) (hp : ∀ i j k, p i j k ↔ i = i₀ ∧ j = j₀ ∧ k = k₀) :
    (∑ i, ∑ j, ∑ k, MvPowerSeries.C (T i j k) *
      (if p i j k then (1 : MvPowerSeries B R) else 0)) = MvPowerSeries.C (T i₀ j₀ k₀) := by
  classical
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)]
  · rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ j₀)]
    · rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_univ k₀)]
      · rw [ite_eq_left ((hp i₀ j₀ k₀).mpr ⟨rfl, rfl, rfl⟩), mul_one]
      · intro k _ hk; rw [ite_eq_right (fun h ↦ hk ((hp i₀ j₀ k).mp h).2.2), mul_zero]
    · intro j _ hj; exact Finset.sum_eq_zero fun k _ ↦ by
        rw [ite_eq_right (fun h ↦ hj ((hp i₀ j k).mp h).2.1), mul_zero]
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [ite_eq_right (fun h ↦ hi ((hp i j k).mp h).1), mul_zero]

variable [CommRing R] [Algebra ℚ R]

/-- Classical cubic prepotential
$\Phi_{\mathrm{cl}}(t) = \frac{1}{6} \sum_{i, j, k} (\sum_m A_0(i, j)_m \eta_{mk}) t_i t_j t_k$
attached to `η` and structure constants `A₀ : B → B → B → R`. -/
@[expose] noncomputable def classicalCubicPotential (η : Matrix B B R) (A₀ : B → B → B → R) :
    MvPowerSeries B R :=
  algebraMap ℚ R (6⁻¹ : ℚ) •
    ∑ i, ∑ j, ∑ k, MvPowerSeries.C (∑ m, A₀ i j m * η m k) *
      (MvPowerSeries.X i * MvPowerSeries.X j * MvPowerSeries.X k)

/-- Definitional expansion of `classicalCubicPotential η A₀` as a cubic sum. -/
theorem classicalCubicPotential_def (η : Matrix B B R) (A₀ : B → B → B → R) :
    classicalCubicPotential η A₀ =
      algebraMap ℚ R (6⁻¹ : ℚ) •
        ∑ i, ∑ j, ∑ k, MvPowerSeries.C (∑ m, A₀ i j m * η m k) *
          (MvPowerSeries.X i * MvPowerSeries.X j * MvPowerSeries.X k) := rfl

/-- When `A₀` is commutative and `η` is Frobenius-invariant for `A₀`, the third derivatives of
`classicalCubicPotential η A₀` are the constant series `C (∑ m, A₀ a b m * η m c)`. -/
theorem gwThirdDeriv_classicalCubicPotential {η : Matrix B B R} {A₀ : B → B → B → R}
    (hComm : ∀ i j m, A₀ i j m = A₀ j i m)
    (hFrob : ∀ i j k, ∑ m, A₀ i j m * η m k = ∑ m, A₀ j k m * η m i) (a b c : B) :
    gwThirdDeriv (classicalCubicPotential η A₀) a b c =
      MvPowerSeries.C (∑ m, A₀ a b m * η m c) := by
  classical
  let T : B → B → B → R := fun i j k ↦ ∑ m, A₀ i j m * η m k
  have hT12 : ∀ i j k, T i j k = T j i k := fun i j k ↦
    Finset.sum_congr rfl fun m _ ↦ by rw [hComm]
  have hTrot : ∀ i j k, T i j k = T j k i := hFrob
  have hT23 : ∀ i j k, T i j k = T i k j := fun i j k ↦ by rw [hTrot, hT12, ← hTrot, ← hTrot]
  rw [classicalCubicPotential_def, gwThirdDeriv_smul]
  simp_rw [gwThirdDeriv_sum, gwThirdDeriv_C_mul]
  change algebraMap ℚ R 6⁻¹ •
      ∑ i, ∑ j, ∑ k, MvPowerSeries.C (T i j k) * gwThirdDeriv
        (MvPowerSeries.X i * MvPowerSeries.X j * MvPowerSeries.X k) a b c =
    MvPowerSeries.C (T a b c)
  simp_rw [gwThirdDeriv_X_mul_X_mul_X, mul_add, Finset.sum_add_distrib]
  rw [triple_sum_ite T _ a b c (fun _ _ _ ↦ by tauto),
    triple_sum_ite T _ b a c (fun _ _ _ ↦ by tauto),
    triple_sum_ite T _ a c b (fun _ _ _ ↦ by tauto),
    triple_sum_ite T _ b c a (fun _ _ _ ↦ by tauto),
    triple_sum_ite T _ c a b (fun _ _ _ ↦ by tauto),
    triple_sum_ite T _ c b a (fun _ _ _ ↦ by tauto)]
  have h5 : T c b a = T a b c := by rw [hT12 c b a, hT23 b c a, hT12 b a c]
  rw [hT12 b a c, hT23 a c b, (hTrot a b c).symm, hTrot c a b, h5]
  have h6 : (algebraMap ℚ R 6⁻¹ : R) * (algebraMap ℚ R 6 : R) = 1 := by rw [← map_mul]; norm_num
  have h6R : (algebraMap ℚ R 6 : R) = 1 + 1 + 1 + 1 + 1 + 1 := by
    have hq : (6 : ℚ) = 1 + 1 + 1 + 1 + 1 + 1 := by norm_num
    simpa [map_add, map_one] using congrArg (algebraMap ℚ R) hq
  rw [MvPowerSeries.smul_eq_C_mul]
  calc
    MvPowerSeries.C (algebraMap ℚ R 6⁻¹) *
        (MvPowerSeries.C (T a b c) + MvPowerSeries.C (T a b c) + MvPowerSeries.C (T a b c) +
          MvPowerSeries.C (T a b c) + MvPowerSeries.C (T a b c) + MvPowerSeries.C (T a b c))
        = MvPowerSeries.C (algebraMap ℚ R 6⁻¹) *
            (MvPowerSeries.C (algebraMap ℚ R 6) * MvPowerSeries.C (T a b c)) := by
          congr 1; rw [h6R]; simp only [map_add, map_one]; ring
    _ = MvPowerSeries.C ((algebraMap ℚ R 6⁻¹ * algebraMap ℚ R 6) * T a b c) := by
          rw [← mul_assoc, ← map_mul, ← map_mul]
    _ = MvPowerSeries.C (T a b c) := by rw [h6, one_mul]

/-- Under `IsPoincareMetric η`, the quantum structure constants of `classicalCubicPotential η A₀`
recover the constant structure constants `C (A₀ i j m)`. -/
theorem gwStructureConst_classicalCubicPotential [DecidableEq B]
    {η : Matrix B B R} (hη : IsPoincareMetric η) {A₀ : B → B → B → R}
    (hComm : ∀ i j m, A₀ i j m = A₀ j i m)
    (hFrob : ∀ i j k, ∑ m, A₀ i j m * η m k = ∑ m, A₀ j k m * η m i) (i j m : B) :
    gwStructureConst (classicalCubicPotential η A₀) η i j m = MvPowerSeries.C (A₀ i j m) := by
  rw [gwStructureConst_def]
  simp_rw [gwThirdDeriv_classicalCubicPotential hComm hFrob, ← map_mul, ← map_sum]
  congr 1
  calc
    ∑ k, (∑ p, A₀ i j p * η p k) * η⁻¹ k m
        = ∑ p, A₀ i j p * ∑ k, η p k * η⁻¹ k m := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ p, A₀ i j p * (η * η⁻¹) p m :=
          Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.mul_apply]
    _ = ∑ p, A₀ i j p * (1 : Matrix B B R) p m := by rw [hη.mul_nonsing_inv]
    _ = A₀ i j m := by
          rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
          · simp
          · intro p _ hpm; simp [Matrix.one_apply_ne hpm]

/-- Associativity of the classical structure constants `A₀` implies that
`classicalCubicPotential η A₀` satisfies the WDVV equations with respect to `η`. -/
theorem satisfiesWDVV_classicalCubicPotential [DecidableEq B]
    {η : Matrix B B R} (hη : IsPoincareMetric η) {A₀ : B → B → B → R}
    (hComm : ∀ i j m, A₀ i j m = A₀ j i m)
    (hAssoc : ∀ i j k m, ∑ p, A₀ i j p * A₀ p k m = ∑ p, A₀ j k p * A₀ i p m)
    (hFrob : ∀ i j k, ∑ m, A₀ i j m * η m k = ∑ m, A₀ j k m * η m i) :
    SatisfiesWDVV (classicalCubicPotential η A₀) η := by
  have hstep : ∀ a b c d : B,
      ∑ p, ∑ q, gwThirdDeriv (classicalCubicPotential η A₀) a b p *
        MvPowerSeries.C (η⁻¹ p q) * gwThirdDeriv (classicalCubicPotential η A₀) q c d =
      MvPowerSeries.C (∑ m, (∑ q, A₀ a b q * A₀ q c m) * η m d) := fun a b c d ↦ by
    rw [Finset.sum_comm]
    calc
      ∑ q, ∑ p, gwThirdDeriv (classicalCubicPotential η A₀) a b p *
          MvPowerSeries.C (η⁻¹ p q) * gwThirdDeriv (classicalCubicPotential η A₀) q c d
          = ∑ q, gwStructureConst (classicalCubicPotential η A₀) η a b q *
              gwThirdDeriv (classicalCubicPotential η A₀) q c d :=
            Finset.sum_congr rfl fun q _ ↦ by rw [gwStructureConst_def, Finset.sum_mul]
      _ = MvPowerSeries.C (∑ q, ∑ m, A₀ a b q * A₀ q c m * η m d) := by
            simp_rw [gwStructureConst_classicalCubicPotential hη hComm hFrob,
              gwThirdDeriv_classicalCubicPotential hComm hFrob, ← map_mul, ← map_sum]
            exact congrArg MvPowerSeries.C (Finset.sum_congr rfl fun q _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring)
      _ = MvPowerSeries.C (∑ m, (∑ q, A₀ a b q * A₀ q c m) * η m d) := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul _ _ _).symm
  rw [satisfiesWDVV_iff]; intro i j k l; rw [hstep, hstep]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ congrArg (· * η m l) ?_
  rw [hAssoc i j k m]; exact Finset.sum_congr rfl fun q _ ↦ by rw [hComm q i m]

/-- When `b₀` is a left identity for `A₀`, `classicalCubicPotential η A₀` satisfies the
flat-identity equation at `b₀` with respect to `η`. -/
theorem satisfiesFlatIdentity_classicalCubicPotential [DecidableEq B]
    {η : Matrix B B R} {A₀ : B → B → B → R} {b₀ : B}
    (hComm : ∀ i j m, A₀ i j m = A₀ j i m)
    (hUnit : ∀ j m, A₀ b₀ j m = if j = m then 1 else 0)
    (hFrob : ∀ i j k, ∑ m, A₀ i j m * η m k = ∑ m, A₀ j k m * η m i) :
    SatisfiesFlatIdentity (classicalCubicPotential η A₀) η b₀ := by
  rw [satisfiesFlatIdentity_iff]; intro j k
  rw [gwThirdDeriv_classicalCubicPotential hComm hFrob]; congr 1
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [hUnit]
  · intro m _ hmj; simp [hUnit, hmj.symm]

end ClassicalCubic

/-! ### 3. Big Quantum Cohomology of $\mathbb{P}^1$ -/

section BigQuantumP1

/-- The anti-diagonal $2 \times 2$ Poincaré pairing matrix
$\eta = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ of $\mathbb{P}^1$. -/
@[expose] def p1PoincareMetric (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional formula for `p1PoincareMetric R` as an anti-diagonal `2 × 2` matrix. -/
theorem p1PoincareMetric_def (R : Type*) [Zero R] [One R] :
    p1PoincareMetric R = Matrix.of fun i j ↦ if i = j then 0 else 1 := rfl

/-- Entry `(i, j)` of `p1PoincareMetric R` is `0` if `i = j` and `1` otherwise. -/
@[simp, grind =]
theorem p1PoincareMetric_apply {R : Type*} [Zero R] [One R] (i j : Fin 2) :
    p1PoincareMetric R i j = if i = j then 0 else 1 := rfl

/-- The anti-diagonal matrix `p1PoincareMetric R` is symmetric. -/
theorem isSymm_p1PoincareMetric (R : Type*) [Zero R] [One R] :
    (p1PoincareMetric R).IsSymm := by ext i j; simp [p1PoincareMetric_apply, eq_comm]

/-- The anti-diagonal matrix `p1PoincareMetric R` is an involution over any commutative ring
`R`. -/
@[simp]
theorem p1PoincareMetric_mul_self (R : Type*) [CommRing R] :
    p1PoincareMetric R * p1PoincareMetric R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, p1PoincareMetric_apply]

/-- The determinant of `p1PoincareMetric R` equals `-1` over any commutative ring `R`. -/
@[simp]
theorem det_p1PoincareMetric (R : Type*) [CommRing R] :
    (p1PoincareMetric R).det = -1 := by simp [Matrix.det_fin_two, p1PoincareMetric_apply]

/-- The anti-diagonal matrix `p1PoincareMetric R` is a Poincaré metric matrix over any commutative
ring `R`. -/
theorem isPoincareMetric_p1PoincareMetric (R : Type*) [CommRing R] :
    IsPoincareMetric (p1PoincareMetric R) :=
  ⟨isSymm_p1PoincareMetric R, by rw [det_p1PoincareMetric]; exact isUnit_one.neg⟩

/-- The nonsingular inverse of `p1PoincareMetric R` is itself over any commutative ring `R`. -/
@[simp]
theorem inv_p1PoincareMetric (R : Type*) [CommRing R] :
    (p1PoincareMetric R)⁻¹ = p1PoincareMetric R := by
  calc
    (p1PoincareMetric R)⁻¹
        = (p1PoincareMetric R)⁻¹ * (p1PoincareMetric R * p1PoincareMetric R) := by
          rw [p1PoincareMetric_mul_self, Matrix.mul_one]
    _ = ((p1PoincareMetric R)⁻¹ * p1PoincareMetric R) * p1PoincareMetric R :=
          (Matrix.mul_assoc _ _ _).symm
    _ = p1PoincareMetric R := by
          rw [(isPoincareMetric_p1PoincareMetric R).nonsing_inv_mul, Matrix.one_mul]

/-- Big quantum prepotential $\frac{1}{2} t_0^2 t_1 + q \exp(t_1)$ of $\mathbb{P}^1$ over a
`ℚ`-algebra `R` at parameter `q : R`. -/
@[expose] noncomputable def p1BigPrepotential {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) :
    MvPowerSeries (Fin 2) R :=
  algebraMap ℚ R (2⁻¹ : ℚ) •
      (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X 0 * MvPowerSeries.X 1) +
    q • PaperLib.MvPowerSeries.expVar (1 : Fin 2)

/-- Definitional formula for `p1BigPrepotential q` as $\frac{1}{2} t_0^2 t_1 + q \exp(t_1)$. -/
theorem p1BigPrepotential_def {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) :
    p1BigPrepotential q =
      algebraMap ℚ R (2⁻¹ : ℚ) •
          (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X 0 * MvPowerSeries.X 1) +
        q • PaperLib.MvPowerSeries.expVar (1 : Fin 2) := rfl

/-- Third derivatives of `p1BigPrepotential q` involving index `0` match `p1PoincareMetric R`. -/
theorem gwThirdDeriv_p1BigPrepotential_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (q : R) (j k : Fin 2) :
    gwThirdDeriv (p1BigPrepotential q) 0 j k = MvPowerSeries.C (p1PoincareMetric R j k) := by
  have h0exp :
      gwThirdDeriv (PaperLib.MvPowerSeries.expVar (1 : Fin 2) : MvPowerSeries (Fin 2) R)
        0 j k = 0 := by
    rw [gwThirdDeriv_comm_outer, gwThirdDeriv_def,
      PaperLib.MvPowerSeries.pderiv_expVar_of_ne (by decide : (0 : Fin 2) ≠ 1),
      map_zero, map_zero]
  have h2 : MvPowerSeries.C (algebraMap ℚ R 2⁻¹) * ((1 : MvPowerSeries (Fin 2) R) + 1) = 1 := by
    have hq : (2⁻¹ : ℚ) * (1 + 1) = 1 := by norm_num
    simpa [map_mul, map_add, map_one] using
      congrArg (MvPowerSeries.C (σ := Fin 2) ∘ algebraMap ℚ R) hq
  rw [p1BigPrepotential_def, gwThirdDeriv_add, gwThirdDeriv_smul, gwThirdDeriv_smul, h0exp,
    smul_zero, add_zero, gwThirdDeriv_X_mul_X_mul_X, MvPowerSeries.smul_eq_C_mul]
  have hne : (0 : Fin 2) ≠ 1 := by decide
  fin_cases j <;> fin_cases k
  · simp
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, hne, hne.symm, and_self, and_false,
      ↓reduceIte, add_zero, p1PoincareMetric_apply, map_one]
    exact h2
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, hne, hne.symm, and_self, and_false,
      false_and, ↓reduceIte, add_zero, zero_add, p1PoincareMetric_apply, map_one]
    exact h2
  · simp

/-- The pure quantum third derivative $C_{111}(\Phi_{\mathbb{P}^1, q})$ equals $q \exp(t_1)$. -/
theorem gwThirdDeriv_p1BigPrepotential_one_one_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (q : R) :
    gwThirdDeriv (p1BigPrepotential q) 1 1 1 = q • PaperLib.MvPowerSeries.expVar (1 : Fin 2) := by
  rw [p1BigPrepotential_def, gwThirdDeriv_add, gwThirdDeriv_smul, gwThirdDeriv_smul,
    gwThirdDeriv_X_mul_X_mul_X]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.isValue, hne, false_and, and_false, ↓reduceIte, add_zero, smul_zero,
    zero_add, gwThirdDeriv_def, PaperLib.MvPowerSeries.pderiv_expVar_self]

/-- The big quantum prepotential of $\mathbb{P}^1$ satisfies the flat-identity equation at `b₀ = 0`
with respect to `p1PoincareMetric R`. -/
theorem satisfiesFlatIdentity_p1BigPrepotential {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) :
    SatisfiesFlatIdentity (p1BigPrepotential q) (p1PoincareMetric R) 0 :=
  gwThirdDeriv_p1BigPrepotential_zero q

/-- In the big quantum cohomology of $\mathbb{P}^1$, the hyperplane class `e₁ = Pi.single 1 1`
satisfies $e_1 \star e_1 = q \exp(t_1) e_0$. -/
theorem quantumMul_p1BigPrepotential_one_one {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) :
    quantumMul (p1BigPrepotential q) (p1PoincareMetric R)
      (Pi.single 1 1) (Pi.single 1 1) =
      (q • (PaperLib.MvPowerSeries.expVar (1 : Fin 2) : MvPowerSeries (Fin 2) R)) •
        (Pi.single (M := fun _ : Fin 2 ↦ MvPowerSeries (Fin 2) R) 0 1) := by
  have h110 : gwThirdDeriv (p1BigPrepotential q) 1 1 0 = 0 := by
    rw [gwThirdDeriv_comm_outer, gwThirdDeriv_p1BigPrepotential_zero q 1 1]
    simp [p1PoincareMetric_apply]
  rw [quantumMul_single_single]
  refine funext fun m ↦ ?_
  rw [gwStructureConst_def, Fin.sum_univ_two, inv_p1PoincareMetric,
    h110, zero_mul, zero_add, gwThirdDeriv_p1BigPrepotential_one_one_one]
  fin_cases m <;> simp [p1PoincareMetric_apply]

/-- The big quantum prepotential of $\mathbb{P}^1$ satisfies the WDVV equations with respect to
`p1PoincareMetric R` for every `q : R`. -/
theorem satisfiesWDVV_p1BigPrepotential {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) :
    SatisfiesWDVV (p1BigPrepotential q) (p1PoincareMetric R) := by
  have hη := isPoincareMetric_p1PoincareMetric R
  have hid := (quantumMul_id_iff_satisfiesFlatIdentity (p1BigPrepotential q) hη 0).mpr
    (satisfiesFlatIdentity_p1BigPrepotential q)
  have hL : ∀ u, quantumMul (p1BigPrepotential q) (p1PoincareMetric R) (Pi.single 0 1) u = u :=
    fun u ↦ (hid u).1
  have hR : ∀ u, quantumMul (p1BigPrepotential q) (p1PoincareMetric R) u (Pi.single 0 1) = u :=
    fun u ↦ (hid u).2
  rw [← quantumMul_assoc_iff_satisfiesWDVV _ hη, quantumMul_assoc_iff_single]
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, hL, hR]
  exact quantumMul_comm _ _ _ _

end BigQuantumP1

/-! ### 4. Small Quantum Cohomology of $\mathbb{P}^1$ and Polynomial Quotient Presentation -/

/-- The small quantum cohomology algebra $(R^2, \star_q)$ of $\mathbb{P}^1$ over an arbitrary
commutative ring `R` at parameter `q : R`, with multiplication
$(u_0, u_1) \star_q (v_0, v_1) = (u_0 v_0 + q u_1 v_1, u_0 v_1 + u_1 v_0)$. -/
@[ext]
structure SmallQuantumP1 (R : Type*) (q : R) where
  /-- Degree-zero (`1`) coordinate. -/
  u₀ : R
  /-- Hyperplane (`H`) coordinate. -/
  u₁ : R

namespace SmallQuantumP1

section AlgebraStructure

variable {R : Type*} [CommRing R] {q : R}

/-- Zero element `(0, 0)` of `SmallQuantumP1 R q`. -/
instance instZero : Zero (SmallQuantumP1 R q) := ⟨⟨0, 0⟩⟩

/-- Multiplicative identity `e₀ = (1, 0)` of `SmallQuantumP1 R q`. -/
instance instOne : One (SmallQuantumP1 R q) := ⟨⟨1, 0⟩⟩

/-- Coordinatewise addition on `SmallQuantumP1 R q`. -/
instance instAdd : Add (SmallQuantumP1 R q) := ⟨fun u v ↦ ⟨u.u₀ + v.u₀, u.u₁ + v.u₁⟩⟩

/-- Coordinatewise negation on `SmallQuantumP1 R q`. -/
instance instNeg : Neg (SmallQuantumP1 R q) := ⟨fun u ↦ ⟨-u.u₀, -u.u₁⟩⟩

/-- Coordinatewise subtraction on `SmallQuantumP1 R q`. -/
instance instSub : Sub (SmallQuantumP1 R q) := ⟨fun u v ↦ ⟨u.u₀ - v.u₀, u.u₁ - v.u₁⟩⟩

/-- Small quantum multiplication
$(u_0, u_1) \star_q (v_0, v_1) = (u_0 v_0 + q u_1 v_1, u_0 v_1 + u_1 v_0)$. -/
instance instMul : Mul (SmallQuantumP1 R q) :=
  ⟨fun u v ↦ ⟨u.u₀ * v.u₀ + q * u.u₁ * v.u₁, u.u₀ * v.u₁ + u.u₁ * v.u₀⟩⟩

/-- Scalar multiplication by `R` on `SmallQuantumP1 R q`. -/
instance instSMul : SMul R (SmallQuantumP1 R q) := ⟨fun r u ↦ ⟨r * u.u₀, r * u.u₁⟩⟩

/-- The `u₀`-coordinate of `0 : SmallQuantumP1 R q` is `0`. -/
@[simp, grind =] theorem zero_u₀ : (0 : SmallQuantumP1 R q).u₀ = 0 := rfl

/-- The `u₁`-coordinate of `0 : SmallQuantumP1 R q` is `0`. -/
@[simp, grind =] theorem zero_u₁ : (0 : SmallQuantumP1 R q).u₁ = 0 := rfl

/-- The `u₀`-coordinate of `1 : SmallQuantumP1 R q` is `1`. -/
@[simp, grind =] theorem one_u₀ : (1 : SmallQuantumP1 R q).u₀ = 1 := rfl

/-- The `u₁`-coordinate of `1 : SmallQuantumP1 R q` is `0`. -/
@[simp, grind =] theorem one_u₁ : (1 : SmallQuantumP1 R q).u₁ = 0 := rfl

/-- The `u₀`-coordinate of `u + v` is `u.u₀ + v.u₀`. -/
@[simp, grind =] theorem add_u₀ (u v : SmallQuantumP1 R q) : (u + v).u₀ = u.u₀ + v.u₀ := rfl

/-- The `u₁`-coordinate of `u + v` is `u.u₁ + v.u₁`. -/
@[simp, grind =] theorem add_u₁ (u v : SmallQuantumP1 R q) : (u + v).u₁ = u.u₁ + v.u₁ := rfl

/-- The `u₀`-coordinate of `-u` is `-u.u₀`. -/
@[simp, grind =] theorem neg_u₀ (u : SmallQuantumP1 R q) : (-u).u₀ = -u.u₀ := rfl

/-- The `u₁`-coordinate of `-u` is `-u.u₁`. -/
@[simp, grind =] theorem neg_u₁ (u : SmallQuantumP1 R q) : (-u).u₁ = -u.u₁ := rfl

/-- The `u₀`-coordinate of `u - v` is `u.u₀ - v.u₀`. -/
@[simp, grind =] theorem sub_u₀ (u v : SmallQuantumP1 R q) : (u - v).u₀ = u.u₀ - v.u₀ := rfl

/-- The `u₁`-coordinate of `u - v` is `u.u₁ - v.u₁`. -/
@[simp, grind =] theorem sub_u₁ (u v : SmallQuantumP1 R q) : (u - v).u₁ = u.u₁ - v.u₁ := rfl

/-- The `u₀`-coordinate of `u * v` is `u.u₀ * v.u₀ + q * u.u₁ * v.u₁`. -/
@[simp, grind =] theorem mul_u₀ (u v : SmallQuantumP1 R q) :
    (u * v).u₀ = u.u₀ * v.u₀ + q * u.u₁ * v.u₁ := rfl

/-- The `u₁`-coordinate of `u * v` is `u.u₀ * v.u₁ + u.u₁ * v.u₀`. -/
@[simp, grind =] theorem mul_u₁ (u v : SmallQuantumP1 R q) :
    (u * v).u₁ = u.u₀ * v.u₁ + u.u₁ * v.u₀ := rfl

/-- The `u₀`-coordinate of `r • u` is `r * u.u₀`. -/
@[simp, grind =] theorem smul_u₀ (r : R) (u : SmallQuantumP1 R q) : (r • u).u₀ = r * u.u₀ := rfl

/-- The `u₁`-coordinate of `r • u` is `r * u.u₁`. -/
@[simp, grind =] theorem smul_u₁ (r : R) (u : SmallQuantumP1 R q) : (r • u).u₁ = r * u.u₁ := rfl

/-- Commutative ring structure on `SmallQuantumP1 R q`. -/
instance instCommRing : CommRing (SmallQuantumP1 R q) where
  add_assoc u v w := by ext <;> simp [add_assoc]
  zero_add u := by ext <;> simp
  add_zero u := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext <;> simp
  add_comm u v := by ext <;> simp [add_comm]
  sub_eq_add_neg u v := by ext <;> simp [sub_eq_add_neg]
  left_distrib u v w := by ext <;> simp <;> ring
  right_distrib u v w := by ext <;> simp <;> ring
  zero_mul u := by ext <;> simp
  mul_zero u := by ext <;> simp
  mul_assoc u v w := by ext <;> simp <;> ring
  one_mul u := by ext <;> simp
  mul_one u := by ext <;> simp
  mul_comm u v := by ext <;> simp <;> ring

/-- `R`-algebra structure on `SmallQuantumP1 R q`. -/
instance instAlgebra : Algebra R (SmallQuantumP1 R q) where
  algebraMap :=
    { toFun := fun r ↦ ⟨r, 0⟩
      map_one' := rfl
      map_mul' := fun r s ↦ by ext <;> simp
      map_zero' := rfl
      map_add' := fun r s ↦ by ext <;> simp }
  commutes' r u := by ext <;> simp [mul_comm]
  smul_def' r u := by ext <;> simp

/-- The structure map `algebraMap R (SmallQuantumP1 R q)` sends `r` to `⟨r, 0⟩`. -/
@[grind =]
theorem algebraMap_apply (r : R) : algebraMap R (SmallQuantumP1 R q) r = ⟨r, 0⟩ := rfl

/-- The `u₀`-coordinate of `algebraMap R (SmallQuantumP1 R q) r` is `r`. -/
@[simp, grind =]
theorem algebraMap_u₀ (r : R) : (algebraMap R (SmallQuantumP1 R q) r).u₀ = r := rfl

/-- The `u₁`-coordinate of `algebraMap R (SmallQuantumP1 R q) r` is `0`. -/
@[simp, grind =]
theorem algebraMap_u₁ (r : R) : (algebraMap R (SmallQuantumP1 R q) r).u₁ = 0 := rfl

variable (R q) in
/-- The hyperplane generator $e_1 = (0, 1)$ in `SmallQuantumP1 R q`. -/
@[expose] def gen : SmallQuantumP1 R q := ⟨0, 1⟩

/-- Definitional formula for the hyperplane generator `gen R q = ⟨0, 1⟩`. -/
theorem gen_def : gen R q = ⟨0, 1⟩ := rfl

/-- The `u₀`-coordinate of `gen R q` is `0`. -/
@[simp, grind =] theorem gen_u₀ : (gen R q).u₀ = 0 := rfl

/-- The `u₁`-coordinate of `gen R q` is `1`. -/
@[simp, grind =] theorem gen_u₁ : (gen R q).u₁ = 1 := rfl

/-- The hyperplane generator satisfies the quantum relation $e_1^2 = q \cdot 1$. -/
@[simp]
theorem gen_sq : (gen R q) ^ 2 = algebraMap R (SmallQuantumP1 R q) q := by ext <;> simp [sq]

/-- Over a nontrivial ring `R`, the hyperplane generator `gen R q` is nonzero. -/
theorem gen_ne_zero [Nontrivial R] : gen R q ≠ 0 := fun h ↦
  one_ne_zero (by simpa using congrArg SmallQuantumP1.u₁ h : (1 : R) = 0)

/-- `SmallQuantumP1 R q` is nontrivial whenever `R` is nontrivial, witnessed by
`gen R q ≠ 0`. -/
theorem nontrivial [Nontrivial R] : Nontrivial (SmallQuantumP1 R q) :=
  ⟨⟨gen R q, 0, gen_ne_zero⟩⟩

variable (R q) in
/-- The Poincaré trace functional $\varphi_0(u_0, u_1) = u_1$ on `SmallQuantumP1 R q`. -/
@[expose] def traceFunctional : SmallQuantumP1 R q →ₗ[R] R where
  toFun u := u.u₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `traceFunctional R q` on `u` extracts its hyperplane coordinate `u.u₁`. -/
@[simp, grind =]
theorem traceFunctional_apply (u : SmallQuantumP1 R q) : traceFunctional R q u = u.u₁ := rfl

/-- Over any commutative ring `R`, `traceFunctional R q` is a symmetric Frobenius functional on
`SmallQuantumP1 R q`. -/
theorem isSymmetricFrobeniusFunctional_traceFunctional :
    (traceFunctional R q).IsSymmetricFrobeniusFunctional where
  isFrobeniusFunctional := LinearMap.isFrobeniusFunctional_iff.mpr
    ⟨fun u hu ↦ by
        have h0 := hu ⟨0, 1⟩; have h1 := hu ⟨1, 0⟩
        simp only [traceFunctional_apply, mul_u₁, mul_one, mul_zero, add_zero, zero_add] at h0 h1
        ext <;> assumption,
      fun v hv ↦ by
        have h0 := hv ⟨0, 1⟩; have h1 := hv ⟨1, 0⟩
        simp only [traceFunctional_apply, mul_u₁, one_mul, zero_mul, add_zero, zero_add] at h0 h1
        ext <;> assumption⟩
  apply_mul_comm u v := by rw [mul_comm]

variable (R q) in
/-- Forward `R`-algebra homomorphism $R[X]/(X^2 - q) \to \mathrm{SmallQuantumP1}\,R\,q$ sending
$\overline{X} \mapsto e_1$. -/
@[expose] noncomputable def fromQuotientAlgHom :
    (Polynomial R ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C q}) →ₐ[R] SmallQuantumP1 R q :=
  Ideal.Quotient.liftₐ (Ideal.span {Polynomial.X ^ 2 - Polynomial.C q})
    (Polynomial.aeval (gen R q)) fun p hp ↦ by
      rw [Ideal.mem_span_singleton] at hp; rcases hp with ⟨g, rfl⟩
      simp [map_mul, map_sub, map_pow, Polynomial.aeval_C, gen_sq]

/-- Evaluating `fromQuotientAlgHom R q` on a coset `Ideal.Quotient.mk _ p` evaluates `p` at
`gen R q`. -/
@[simp]
theorem fromQuotientAlgHom_mk (p : Polynomial R) :
    fromQuotientAlgHom R q
      (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ 2 - Polynomial.C q}) p) =
      Polynomial.aeval (gen R q) p := rfl

variable (R q) in
/-- Inverse `R`-algebra homomorphism $\mathrm{SmallQuantumP1}\,R\,q \to R[X]/(X^2 - q)$ sending
$(u_0, u_1) \mapsto \overline{u_0 + u_1 X}$. -/
@[expose] noncomputable def toQuotientAlgHom :
    SmallQuantumP1 R q →ₐ[R] (Polynomial R ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C q}) where
  toFun u := Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ 2 - Polynomial.C q})
      (Polynomial.C u.u₀ + Polynomial.C u.u₁ * Polynomial.X)
  map_one' := by simp
  map_mul' u v := by
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨-(Polynomial.C u.u₁ * Polynomial.C v.u₁), ?_⟩
    simp only [mul_u₀, mul_u₁, Polynomial.C_add, Polynomial.C_mul]; ring
  map_zero' := by simp
  map_add' u v := by
    rw [← map_add]; congr 1; simp only [add_u₀, add_u₁, Polynomial.C_add]; ring
  commutes' _ := by simp only [algebraMap_apply, map_zero, zero_mul, add_zero]; rfl

/-- Evaluating `toQuotientAlgHom R q` on `u` gives the coset of `C u.u₀ + C u.u₁ * X`. -/
@[simp]
theorem toQuotientAlgHom_apply (u : SmallQuantumP1 R q) :
    toQuotientAlgHom R q u =
      Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ 2 - Polynomial.C q})
        (Polynomial.C u.u₀ + Polynomial.C u.u₁ * Polynomial.X) := rfl

variable (R q) in
/-- Explicit `R`-algebra isomorphism
$R[X] / (X^2 - q) \simeq_R \mathrm{SmallQuantumP1}\,R\,q$ sending $\overline{X} \mapsto e_1$. -/
@[expose] noncomputable def quotientAlgEquiv :
    (Polynomial R ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C q}) ≃ₐ[R] SmallQuantumP1 R q :=
  AlgEquiv.ofAlgHom (fromQuotientAlgHom R q) (toQuotientAlgHom R q)
    (AlgHom.ext fun u ↦ by ext <;> simp)
    (AlgHom.ext fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hp : ((toQuotientAlgHom R q).comp (fromQuotientAlgHom R q)).comp
          (Ideal.Quotient.mkₐ R (Ideal.span {Polynomial.X ^ 2 - Polynomial.C q})) =
          Ideal.Quotient.mkₐ R (Ideal.span {Polynomial.X ^ 2 - Polynomial.C q}) := by
        apply Polynomial.algHom_ext; simp
      exact DFunLike.congr_fun hp p)

/-- Evaluating `quotientAlgEquiv R q` on a coset `Ideal.Quotient.mk _ p` evaluates `p` at
`gen R q`. -/
@[simp, grind =]
theorem quotientAlgEquiv_mk (p : Polynomial R) :
    quotientAlgEquiv R q (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ 2 - Polynomial.C q}) p) =
      Polynomial.aeval (gen R q) p := rfl

/-- Evaluating `(quotientAlgEquiv R q).symm` on `u` gives the coset of
`C u.u₀ + C u.u₁ * X`. -/
@[simp, grind =]
theorem quotientAlgEquiv_symm_apply (u : SmallQuantumP1 R q) :
    (quotientAlgEquiv R q).symm u =
      Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ 2 - Polynomial.C q})
        (Polynomial.C u.u₀ + Polynomial.C u.u₁ * Polynomial.X) := rfl

end AlgebraStructure

section RatContrast

/-- At $q = 0$ (classical cohomology of $\mathbb{P}^1$), the generator `gen ℚ 0` is nilpotent. -/
theorem isNilpotent_gen_zero : IsNilpotent (gen ℚ 0) := ⟨2, by ext <;> simp [sq]⟩

/-- Classical cohomology `SmallQuantumP1 ℚ 0` is not reduced. -/
theorem not_isReduced_rat_zero : ¬ IsReduced (SmallQuantumP1 ℚ 0) :=
  fun hred ↦ gen_ne_zero (hred.eq_zero _ isNilpotent_gen_zero)

/-- At $q = 1$, small quantum cohomology `SmallQuantumP1 ℚ 1` is a reduced ring. -/
theorem isReduced_rat_one : IsReduced (SmallQuantumP1 ℚ 1) := by
  refine ⟨fun u ⟨n, hn⟩ ↦ ?_⟩
  let fPos : SmallQuantumP1 ℚ 1 →+* ℚ :=
    { toFun := fun x ↦ x.u₀ + x.u₁, map_one' := by simp, map_mul' := fun x y ↦ by simp; ring,
      map_zero' := by simp, map_add' := fun x y ↦ by simp; ring }
  let fNeg : SmallQuantumP1 ℚ 1 →+* ℚ :=
    { toFun := fun x ↦ x.u₀ - x.u₁, map_one' := by simp, map_mul' := fun x y ↦ by simp; ring,
      map_zero' := by simp, map_add' := fun x y ↦ by simp; ring }
  have hp0 : u.u₀ + u.u₁ = 0 := (pow_eq_zero_iff'.mp <| by
    have hp := congrArg fPos hn; rwa [map_pow, map_zero] at hp).1
  have hm0 : u.u₀ - u.u₁ = 0 := (pow_eq_zero_iff'.mp <| by
    have hm := congrArg fNeg hn; rwa [map_pow, map_zero] at hm).1
  have hu0 : u.u₀ = 0 := by linarith
  have hu1 : u.u₁ = 0 := by linarith
  ext
  · exact hu0
  · exact hu1

/-- Positive orthogonal idempotent $\frac{1}{2}(1 + e_1)$ in `SmallQuantumP1 ℚ 1`. -/
@[expose] def idempotentPos : SmallQuantumP1 ℚ 1 := ⟨2⁻¹, 2⁻¹⟩

/-- Negative orthogonal idempotent $\frac{1}{2}(1 - e_1)$ in `SmallQuantumP1 ℚ 1`. -/
@[expose] def idempotentNeg : SmallQuantumP1 ℚ 1 := ⟨2⁻¹, -2⁻¹⟩

/-- Definitional formula for `idempotentPos` as `⟨2⁻¹, 2⁻¹⟩`. -/
theorem idempotentPos_def : idempotentPos = ⟨2⁻¹, 2⁻¹⟩ := rfl

/-- Definitional formula for `idempotentNeg` as `⟨2⁻¹, -2⁻¹⟩`. -/
theorem idempotentNeg_def : idempotentNeg = ⟨2⁻¹, -2⁻¹⟩ := rfl

/-- `idempotentPos` is nonzero in `SmallQuantumP1 ℚ 1`. -/
theorem idempotentPos_ne_zero : idempotentPos ≠ 0 := fun h ↦ by
  have h0 : (2⁻¹ : ℚ) = 0 := by simpa [idempotentPos_def] using congrArg SmallQuantumP1.u₀ h
  norm_num at h0

/-- `idempotentNeg` is nonzero in `SmallQuantumP1 ℚ 1`. -/
theorem idempotentNeg_ne_zero : idempotentNeg ≠ 0 := fun h ↦ by
  have h0 : (2⁻¹ : ℚ) = 0 := by simpa [idempotentNeg_def] using congrArg SmallQuantumP1.u₀ h
  norm_num at h0

/-- `idempotentPos` is idempotent in `SmallQuantumP1 ℚ 1`. -/
theorem isIdempotentElem_idempotentPos : IsIdempotentElem idempotentPos := by
  ext <;> simp [idempotentPos_def] <;> norm_num

/-- `idempotentNeg` is idempotent in `SmallQuantumP1 ℚ 1`. -/
theorem isIdempotentElem_idempotentNeg : IsIdempotentElem idempotentNeg := by
  ext <;> simp [idempotentNeg_def] <;> norm_num

/-- `idempotentPos` and `idempotentNeg` are orthogonal in `SmallQuantumP1 ℚ 1`. -/
theorem idempotentPos_mul_idempotentNeg : idempotentPos * idempotentNeg = 0 := by
  ext <;> simp [idempotentPos_def, idempotentNeg_def]

/-- `idempotentPos` and `idempotentNeg` sum to `1` in `SmallQuantumP1 ℚ 1`. -/
theorem idempotentPos_add_idempotentNeg : idempotentPos + idempotentNeg = 1 := by
  ext
  · simp [idempotentPos_def, idempotentNeg_def]; norm_num
  · simp [idempotentPos_def, idempotentNeg_def]

end RatContrast

end SmallQuantumP1

end PaperLib.AlgebraicGeometry
