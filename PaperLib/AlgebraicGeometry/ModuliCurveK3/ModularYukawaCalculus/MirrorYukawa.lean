module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Formal Multivariable Power-Series Mirror-Map and Yukawa Calculus

Under standard Lean axioms, multivariable power-series mirror-map and Yukawa calculus on
`MvPowerSeries (Fin p) A`:

* `aModelYukawaSeries`, `mirrorCoordSeries`, `logJacobianEntry`, `bModelYukawaPullback`,
  `directionalKappaCube`, `directionalLogDeriv`, and `directionalAModelYukawaSeries`.
* Logarithmic derivative identity `mirrorCoordSeries_mul_logJacobianEntry`, classical intersection
  recovery `classicalKappa_eq_constCoeff_of_yukawa_eq`, directional contraction
  `directionalYukawa_eq_of_yukawa_eq`, and rank-$3$ fiberwise boundary specialization
  `killCompl_directionalYukawa_fin_three_of_yukawa_eq`.

## Main declarations

* `AlgebraicGeometry.aModelYukawaSeries`, `AlgebraicGeometry.mirrorCoordSeries`,
  `AlgebraicGeometry.logJacobianEntry`, `AlgebraicGeometry.bModelYukawaPullback`,
  `AlgebraicGeometry.directionalKappaCube`, `AlgebraicGeometry.directionalLogDeriv`,
  `AlgebraicGeometry.directionalAModelYukawaSeries`,
  `AlgebraicGeometry.constantCoeff_mirrorCoordSeries`,
  `AlgebraicGeometry.constantCoeff_aModelYukawaSeries`,
  `AlgebraicGeometry.constantCoeff_directionalAModelYukawaSeries`,
  `AlgebraicGeometry.mirrorCoordSeries_mul_logJacobianEntry`,
  `AlgebraicGeometry.classicalKappa_eq_constCoeff_of_yukawa_eq`,
  `AlgebraicGeometry.directionalYukawa_eq_of_yukawa_eq`,
  `AlgebraicGeometry.killCompl_directionalYukawa_fin_three_of_yukawa_eq`,
  `AlgebraicGeometry.mirrorYukawa_finTwo_rat_witness`.
-/

@[expose] public section

namespace AlgebraicGeometry

/-! ### 2. Formal multivariable power-series mirror-map and Yukawa calculus -/

section MirrorYukawaRing

variable {p : ℕ} {A : Type*} [CommRing A]

/-- Multiplicative mirror coordinate series $M_a(x) = x_a(1 + s_a(x))$. -/
noncomputable def mirrorCoordSeries (s : Fin p → MvPowerSeries (Fin p) A) (a : Fin p) :
    MvPowerSeries (Fin p) A := MvPowerSeries.X a * (1 + s a)

/-- Definitional formula for `mirrorCoordSeries`. -/
theorem mirrorCoordSeries_def (s : Fin p → MvPowerSeries (Fin p) A) (a : Fin p) :
    mirrorCoordSeries s a = MvPowerSeries.X a * (1 + s a) := rfl

/-- With zero mirror tail $s = 0$, the mirror coordinate series reduces to the variable $X_a$. -/
@[simp, grind =]
theorem mirrorCoordSeries_zero (a : Fin p) :
    mirrorCoordSeries (0 : Fin p → MvPowerSeries (Fin p) A) a = MvPowerSeries.X a := by
  simp [mirrorCoordSeries]

/-- Every multiplicative mirror coordinate series has zero constant term. -/
@[simp, grind =]
theorem constantCoeff_mirrorCoordSeries (s : Fin p → MvPowerSeries (Fin p) A) (a : Fin p) :
    MvPowerSeries.constantCoeff (mirrorCoordSeries s a) = 0 := by simp [mirrorCoordSeries]

/-- Every multiplicative mirror coordinate tuple satisfies `MvPowerSeries.HasSubst`. -/
theorem hasSubst_mirrorCoordSeries (s : Fin p → MvPowerSeries (Fin p) A) :
    MvPowerSeries.HasSubst (mirrorCoordSeries s) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (constantCoeff_mirrorCoordSeries s)

/-- Substituting a multiplicative mirror coordinate tuple preserves constant coefficients. -/
@[simp, grind =]
theorem constantCoeff_subst_mirrorCoordSeries (s : Fin p → MvPowerSeries (Fin p) A)
    (f : MvPowerSeries (Fin p) A) :
    MvPowerSeries.constantCoeff (f.subst (mirrorCoordSeries s)) =
      MvPowerSeries.constantCoeff f := by
  have hdecomp : f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) +
      (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) := by ring
  conv_lhs => rw [hdecomp]
  rw [MvPowerSeries.subst_add (hasSubst_mirrorCoordSeries s), MvPowerSeries.subst_C, map_add,
    MvPowerSeries.constantCoeff_C,
    MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_mirrorCoordSeries s)
      (constantCoeff_mirrorCoordSeries s) (by simp),
    add_zero]

/-- Formal logarithmic Jacobian entry
$\widetilde{J}_{a, i}(Q) = \delta_{a, i} + (1 + \widetilde{u}_a(Q))^{-1} Q_i
\frac{\partial \widetilde{u}_a}{\partial Q_i}$. -/
noncomputable def logJacobianEntry (uTail : Fin p → MvPowerSeries (Fin p) A) (a i : Fin p) :
    MvPowerSeries (Fin p) A :=
  (if a = i then 1 else 0) +
    (1 + uTail a).invOfUnit 1 * (MvPowerSeries.X i * MvPowerSeries.pderiv i (uTail a))

/-- Definitional formula for `logJacobianEntry`. -/
theorem logJacobianEntry_def (uTail : Fin p → MvPowerSeries (Fin p) A) (a i : Fin p) :
    logJacobianEntry uTail a i = (if a = i then 1 else 0) +
      (1 + uTail a).invOfUnit 1 * (MvPowerSeries.X i * MvPowerSeries.pderiv i (uTail a)) := rfl

/-- For the zero mirror tail $\widetilde{u} = 0$, the logarithmic Jacobian is the Kronecker delta
$\delta_{a, i}$. -/
@[simp, grind =]
theorem logJacobianEntry_zero (a i : Fin p) :
    logJacobianEntry (0 : Fin p → MvPowerSeries (Fin p) A) a i = if a = i then 1 else 0 := by
  simp [logJacobianEntry]

/-- The constant term of `logJacobianEntry uTail a i` equals the Kronecker delta
$\delta_{a, i}$. -/
@[simp, grind =]
theorem constantCoeff_logJacobianEntry (uTail : Fin p → MvPowerSeries (Fin p) A) (a i : Fin p) :
    MvPowerSeries.constantCoeff (logJacobianEntry uTail a i) = if a = i then 1 else 0 := by
  simp only [logJacobianEntry, map_add, map_mul, MvPowerSeries.constantCoeff_X, zero_mul, mul_zero,
    add_zero]
  split_ifs <;> simp

/-- Exact logarithmic derivative identity $u_a(Q) \cdot \widetilde{J}_{a, i}(Q) = Q_i
\frac{\partial u_a}{\partial Q_i}$ whenever $\widetilde{u}_a(0) = 0$. -/
theorem mirrorCoordSeries_mul_logJacobianEntry (uTail : Fin p → MvPowerSeries (Fin p) A)
    (a i : Fin p) (h0 : MvPowerSeries.constantCoeff (uTail a) = 0) :
    mirrorCoordSeries uTail a * logJacobianEntry uTail a i =
      MvPowerSeries.X i * MvPowerSeries.pderiv i (mirrorCoordSeries uTail a) := by
  have hc1 : MvPowerSeries.constantCoeff ((1 : MvPowerSeries (Fin p) A) + uTail a) =
      ((1 : Aˣ) : A) := by simp [h0]
  have hinv : (1 + uTail a) * (1 + uTail a).invOfUnit 1 = 1 :=
    MvPowerSeries.mul_invOfUnit (1 + uTail a) 1 hc1
  rw [mirrorCoordSeries_def, logJacobianEntry_def, mul_add]
  have hsec : MvPowerSeries.X a * (1 + uTail a) *
      ((1 + uTail a).invOfUnit 1 * (MvPowerSeries.X i * MvPowerSeries.pderiv i (uTail a))) =
      MvPowerSeries.X a * MvPowerSeries.X i * MvPowerSeries.pderiv i (uTail a) := by
    calc MvPowerSeries.X a * (1 + uTail a) *
          ((1 + uTail a).invOfUnit 1 * (MvPowerSeries.X i * MvPowerSeries.pderiv i (uTail a)))
        = MvPowerSeries.X a * ((1 + uTail a) * (1 + uTail a).invOfUnit 1) *
            (MvPowerSeries.X i * MvPowerSeries.pderiv i (uTail a)) := by ring
      _ = MvPowerSeries.X a * MvPowerSeries.X i * MvPowerSeries.pderiv i (uTail a) := by
            rw [hinv]; ring
  rw [hsec, Derivation.leibniz, map_add, MvPowerSeries.pderiv_one, zero_add]
  by_cases hai : a = i
  · subst hai; simp [MvPowerSeries.pderiv_X_self]; ring
  · rw [MvPowerSeries.pderiv_X_of_ne hai]; simp [hai]; ring

/-- Period-normalized logarithmic B-model Yukawa pullback
$\varpi_0(u(Q))^{-2} \sum_{a, b, c} \widetilde{J}_{a, i} \widetilde{J}_{b, j}
\widetilde{J}_{c, k} Y^{\mathrm{log}}_{a b c}(u(Q))$. -/
noncomputable def bModelYukawaPullback (invPeriodSq : MvPowerSeries (Fin p) A)
    (uTail : Fin p → MvPowerSeries (Fin p) A)
    (Y : Fin p → Fin p → Fin p → MvPowerSeries (Fin p) A) (i j k : Fin p) :
    MvPowerSeries (Fin p) A :=
  invPeriodSq * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
    logJacobianEntry uTail a i * logJacobianEntry uTail b j * logJacobianEntry uTail c k *
      (Y a b c).subst (mirrorCoordSeries uTail)

/-- Definitional formula for `bModelYukawaPullback`. -/
theorem bModelYukawaPullback_def (invPeriodSq : MvPowerSeries (Fin p) A)
    (uTail : Fin p → MvPowerSeries (Fin p) A)
    (Y : Fin p → Fin p → Fin p → MvPowerSeries (Fin p) A) (i j k : Fin p) :
    bModelYukawaPullback invPeriodSq uTail Y i j k =
      invPeriodSq * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
        logJacobianEntry uTail a i * logJacobianEntry uTail b j * logJacobianEntry uTail c k *
          (Y a b c).subst (mirrorCoordSeries uTail) := rfl

/-- The B-model Yukawa pullback vanishes when the inverse squared period factor is $0$. -/
@[simp, grind =]
theorem bModelYukawaPullback_zero_left (uTail : Fin p → MvPowerSeries (Fin p) A)
    (Y : Fin p → Fin p → Fin p → MvPowerSeries (Fin p) A) (i j k : Fin p) :
    bModelYukawaPullback 0 uTail Y i j k = 0 := by simp [bModelYukawaPullback]

/-- The B-model Yukawa pullback vanishes when the B-model coupling tensor $Y$ is $0$. -/
@[simp, grind =]
theorem bModelYukawaPullback_zero_right (invPeriodSq : MvPowerSeries (Fin p) A)
    (uTail : Fin p → MvPowerSeries (Fin p) A) (i j k : Fin p) :
    bModelYukawaPullback invPeriodSq uTail 0 i j k = 0 := by
  have hz : MvPowerSeries.subst (mirrorCoordSeries uTail) (0 : MvPowerSeries (Fin p) A) = 0 := by
    rw [← MvPowerSeries.substAlgHom_apply (hasSubst_mirrorCoordSeries uTail), map_zero]
  simp [bModelYukawaPullback, hz]

private lemma sum_triple_kronecker {R : Type*} [Semiring R]
    (F : Fin p → Fin p → Fin p → R) (i j k : Fin p) :
    (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
      (if a = i then (1 : R) else 0) * (if b = j then 1 else 0) * (if c = k then 1 else 0) *
        F a b c) = F i j k := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro c _ hck; simp [hck]
      · exact fun hk ↦ False.elim (hk (Finset.mem_univ k))
    · intro b _ hbj; exact Finset.sum_eq_zero fun c _ ↦ by simp [hbj]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  · intro a _ hai
    exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hai]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- For the zero mirror tail $\widetilde{u} = 0$, the B-model Yukawa pullback reduces to
`invPeriodSq * Y i j k`. -/
@[simp, grind =]
theorem bModelYukawaPullback_zero_tail (invPeriodSq : MvPowerSeries (Fin p) A)
    (Y : Fin p → Fin p → Fin p → MvPowerSeries (Fin p) A) (i j k : Fin p) :
    bModelYukawaPullback invPeriodSq 0 Y i j k = invPeriodSq * Y i j k := by
  rw [bModelYukawaPullback_def]; congr 1
  have hsub : mirrorCoordSeries (0 : Fin p → MvPowerSeries (Fin p) A) = MvPowerSeries.X := by
    ext a; simp
  simp only [logJacobianEntry_zero, sum_triple_kronecker, hsub, MvPowerSeries.subst_self, id_eq]

/-- The constant term of `bModelYukawaPullback invPeriodSq uTail Y i j k` equals the product of
the constant terms of `invPeriodSq` and `Y i j k`. -/
@[simp, grind =]
theorem constantCoeff_bModelYukawaPullback (invPeriodSq : MvPowerSeries (Fin p) A)
    (uTail : Fin p → MvPowerSeries (Fin p) A)
    (Y : Fin p → Fin p → Fin p → MvPowerSeries (Fin p) A) (i j k : Fin p) :
    MvPowerSeries.constantCoeff (bModelYukawaPullback invPeriodSq uTail Y i j k) =
      MvPowerSeries.constantCoeff invPeriodSq * MvPowerSeries.constantCoeff (Y i j k) := by
  rw [bModelYukawaPullback_def, map_mul]; congr 1
  simp only [map_sum, map_mul, constantCoeff_logJacobianEntry, sum_triple_kronecker,
    constantCoeff_subst_mirrorCoordSeries]

/-- Directional cubic intersection number
$\kappa(w, w, w) = \sum_{i, j, k = 1}^p w_i w_j w_k \kappa_{i j k} \in A$. -/
def directionalKappaCube (κ : Fin p → Fin p → Fin p → A) (w : Fin p → ℤ) : A :=
  ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, (w i * w j * w k : ℤ) • κ i j k

/-- Definitional formula for `directionalKappaCube`. -/
theorem directionalKappaCube_def (κ : Fin p → Fin p → Fin p → A) (w : Fin p → ℤ) :
    directionalKappaCube κ w =
      ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, (w i * w j * w k : ℤ) • κ i j k := rfl

/-- The directional cubic intersection number vanishes along the zero direction $w = 0$. -/
@[simp, grind =]
theorem directionalKappaCube_zero_right (κ : Fin p → Fin p → Fin p → A) :
    directionalKappaCube κ 0 = 0 := by simp [directionalKappaCube]

/-- Directional logarithmic derivative
$\widetilde{D}_w u_a(Q) = \sum_{i = 1}^p w_i \widetilde{J}_{a, i}(Q)$. -/
noncomputable def directionalLogDeriv (uTail : Fin p → MvPowerSeries (Fin p) A)
    (w : Fin p → ℤ) (a : Fin p) : MvPowerSeries (Fin p) A :=
  ∑ i : Fin p, w i • logJacobianEntry uTail a i

/-- Definitional formula for `directionalLogDeriv`. -/
theorem directionalLogDeriv_def (uTail : Fin p → MvPowerSeries (Fin p) A)
    (w : Fin p → ℤ) (a : Fin p) :
    directionalLogDeriv uTail w a = ∑ i : Fin p, w i • logJacobianEntry uTail a i := rfl

/-- The directional logarithmic derivative vanishes along the zero direction $w = 0$. -/
@[simp, grind =]
theorem directionalLogDeriv_zero_right (uTail : Fin p → MvPowerSeries (Fin p) A) (a : Fin p) :
    directionalLogDeriv uTail 0 a = 0 := by simp [directionalLogDeriv]

/-- The constant term of `directionalLogDeriv uTail w a` equals the casted coordinate `(w a : A)`.
-/
@[simp, grind =]
theorem constantCoeff_directionalLogDeriv (uTail : Fin p → MvPowerSeries (Fin p) A)
    (w : Fin p → ℤ) (a : Fin p) :
    MvPowerSeries.constantCoeff (directionalLogDeriv uTail w a) = (w a : A) := by
  rw [directionalLogDeriv_def, map_sum]
  simp only [zsmul_eq_mul, map_mul, map_intCast, constantCoeff_logJacobianEntry]
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hia; simp [hia.symm]
  · exact fun ha ↦ False.elim (ha (Finset.mem_univ a))

end MirrorYukawaRing

section MirrorYukawaAlgebra

variable {p : ℕ} {A : Type*} [CommRing A] [Algebra ℚ A]

/-- A-model quantum Yukawa formal power series
$Y^{\mathrm{A}}_{i j k}(Q) = \kappa_{i j k} + \sum_{\beta \ne 0} \beta_i \beta_j \beta_k
N^X_{0, \beta} Q^\beta$. -/
noncomputable def aModelYukawaSeries
    (κ : Fin p → Fin p → Fin p → A) (N₀ : (Fin p →₀ ℕ) → ℚ) (i j k : Fin p) :
    MvPowerSeries (Fin p) A :=
  fun β ↦ if β = 0 then κ i j k
    else ((β i * β j * β k : ℕ) : A) * algebraMap ℚ A (N₀ β)

/-- Definitional formula for `aModelYukawaSeries`. -/
theorem aModelYukawaSeries_def
    (κ : Fin p → Fin p → Fin p → A) (N₀ : (Fin p →₀ ℕ) → ℚ) (i j k : Fin p) :
    aModelYukawaSeries κ N₀ i j k = fun β ↦ if β = 0 then κ i j k
      else ((β i * β j * β k : ℕ) : A) * algebraMap ℚ A (N₀ β) := rfl

/-- The $Q^\beta$-coefficient of `aModelYukawaSeries κ N₀ i j k`. -/
@[simp, grind =]
theorem coeff_aModelYukawaSeries
    (κ : Fin p → Fin p → Fin p → A) (N₀ : (Fin p →₀ ℕ) → ℚ) (i j k : Fin p) (β : Fin p →₀ ℕ) :
    MvPowerSeries.coeff β (aModelYukawaSeries κ N₀ i j k) = if β = 0 then κ i j k
      else ((β i * β j * β k : ℕ) : A) * algebraMap ℚ A (N₀ β) := rfl

/-- The constant term (`MvPowerSeries.constantCoeff`) of `aModelYukawaSeries κ N₀ i j k` equals
$\kappa_{i j k}$. -/
@[simp, grind =]
theorem constantCoeff_aModelYukawaSeries
    (κ : Fin p → Fin p → Fin p → A) (N₀ : (Fin p →₀ ℕ) → ℚ) (i j k : Fin p) :
    MvPowerSeries.constantCoeff (aModelYukawaSeries κ N₀ i j k) = κ i j k := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_aModelYukawaSeries, ite_eq_left rfl]

/-- The degree-$0$ coefficient of `aModelYukawaSeries κ N₀ i j k` equals $\kappa_{i j k}$. -/
@[grind =]
theorem coeff_zero_aModelYukawaSeries
    (κ : Fin p → Fin p → Fin p → A) (N₀ : (Fin p →₀ ℕ) → ℚ) (i j k : Fin p) :
    MvPowerSeries.coeff 0 (aModelYukawaSeries κ N₀ i j k) = κ i j k := by simp

/-- For any nonzero curve class $\beta \ne 0$, the $Q^\beta$-coefficient of
`aModelYukawaSeries κ N₀ i j k` equals $\beta_i \beta_j \beta_k N^X_{0, \beta}$. -/
@[grind =]
theorem coeff_ne_zero_aModelYukawaSeries
    (κ : Fin p → Fin p → Fin p → A) (N₀ : (Fin p →₀ ℕ) → ℚ) (i j k : Fin p)
    {β : Fin p →₀ ℕ} (hβ : β ≠ 0) :
    MvPowerSeries.coeff β (aModelYukawaSeries κ N₀ i j k) =
      ((β i * β j * β k : ℕ) : A) * algebraMap ℚ A (N₀ β) := by simp [hβ]

/-- Directional A-model Yukawa series $\kappa(w, w, w) + \sum_{\beta \ne 0}
(\sum_i w_i \beta_i)^3 N^X_{0, \beta} Q^\beta$. -/
noncomputable def directionalAModelYukawaSeries
    (κ : Fin p → Fin p → Fin p → A) (N₀ : (Fin p →₀ ℕ) → ℚ) (w : Fin p → ℤ) :
    MvPowerSeries (Fin p) A :=
  fun β ↦ if β = 0 then directionalKappaCube κ w
    else (((∑ i : Fin p, w i * (β i : ℤ)) ^ 3 : ℤ) : A) * algebraMap ℚ A (N₀ β)

/-- Definitional formula for `directionalAModelYukawaSeries`. -/
theorem directionalAModelYukawaSeries_def
    (κ : Fin p → Fin p → Fin p → A) (N₀ : (Fin p →₀ ℕ) → ℚ) (w : Fin p → ℤ) :
    directionalAModelYukawaSeries κ N₀ w = fun β ↦ if β = 0 then directionalKappaCube κ w
      else (((∑ i : Fin p, w i * (β i : ℤ)) ^ 3 : ℤ) : A) * algebraMap ℚ A (N₀ β) := rfl

/-- The $Q^\beta$-coefficient of `directionalAModelYukawaSeries κ N₀ w`. -/
@[simp, grind =]
theorem coeff_directionalAModelYukawaSeries
    (κ : Fin p → Fin p → Fin p → A) (N₀ : (Fin p →₀ ℕ) → ℚ) (w : Fin p → ℤ) (β : Fin p →₀ ℕ) :
    MvPowerSeries.coeff β (directionalAModelYukawaSeries κ N₀ w) =
      if β = 0 then directionalKappaCube κ w
      else (((∑ i : Fin p, w i * (β i : ℤ)) ^ 3 : ℤ) : A) * algebraMap ℚ A (N₀ β) := rfl

/-- The constant term (`MvPowerSeries.constantCoeff`) of `directionalAModelYukawaSeries κ N₀ w`
equals `directionalKappaCube κ w`. -/
@[simp, grind =]
theorem constantCoeff_directionalAModelYukawaSeries
    (κ : Fin p → Fin p → Fin p → A) (N₀ : (Fin p →₀ ℕ) → ℚ) (w : Fin p → ℤ) :
    MvPowerSeries.constantCoeff (directionalAModelYukawaSeries κ N₀ w) =
      directionalKappaCube κ w := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_directionalAModelYukawaSeries,
    ite_eq_left rfl]

/-- The degree-$0$ coefficient of `directionalAModelYukawaSeries κ N₀ w` equals
`directionalKappaCube κ w`. -/
@[grind =]
theorem coeff_zero_directionalAModelYukawaSeries
    (κ : Fin p → Fin p → Fin p → A) (N₀ : (Fin p →₀ ℕ) → ℚ) (w : Fin p → ℤ) :
    MvPowerSeries.coeff 0 (directionalAModelYukawaSeries κ N₀ w) =
      directionalKappaCube κ w := rfl

/-- For any nonzero curve class $\beta \ne 0$, the $Q^\beta$-coefficient of
`directionalAModelYukawaSeries κ N₀ w` equals $(\sum_i w_i \beta_i)^3 N^X_{0, \beta}$. -/
@[grind =]
theorem coeff_ne_zero_directionalAModelYukawaSeries
    (κ : Fin p → Fin p → Fin p → A) (N₀ : (Fin p →₀ ℕ) → ℚ) (w : Fin p → ℤ)
    {β : Fin p →₀ ℕ} (hβ : β ≠ 0) :
    MvPowerSeries.coeff β (directionalAModelYukawaSeries κ N₀ w) =
      (((∑ i : Fin p, w i * (β i : ℤ)) ^ 3 : ℤ) : A) * algebraMap ℚ A (N₀ β) := by simp [hβ]

/-- Classical intersection recovery: whenever the A-model Yukawa series equals the B-model
pullback with normalized period factor `constantCoeff invPeriodSq = 1`, each classical triple
intersection $\kappa_{i j k}$ equals the constant term of $Y^{\mathrm{log}}_{i j k}$. -/
theorem classicalKappa_eq_constCoeff_of_yukawa_eq
    {κ : Fin p → Fin p → Fin p → A} {N₀ : (Fin p →₀ ℕ) → ℚ}
    {invPeriodSq : MvPowerSeries (Fin p) A} {uTail : Fin p → MvPowerSeries (Fin p) A}
    {Y : Fin p → Fin p → Fin p → MvPowerSeries (Fin p) A}
    (hinv : MvPowerSeries.constantCoeff invPeriodSq = 1) (i j k : Fin p)
    (hyuk : aModelYukawaSeries κ N₀ i j k = bModelYukawaPullback invPeriodSq uTail Y i j k) :
    κ i j k = MvPowerSeries.constantCoeff (Y i j k) := by
  have hc := congrArg MvPowerSeries.constantCoeff hyuk
  rwa [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_aModelYukawaSeries,
    constantCoeff_bModelYukawaPullback, hinv, one_mul] at hc

private lemma sum_six_swap {M : Type*} [AddCommMonoid M]
    (f : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → M) :
    (∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, f i j k a b c) =
      (∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, f i j k a b c) := by
  trans (∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ k, f i j k a b c)
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · trans (∑ i, ∑ a, ∑ b, ∑ c, ∑ j, ∑ k, f i j k a b c)
    · exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_mul_sum_mul_sum_mul {R : Type*} [Semiring R]
    (x y z : Fin p → R) (u : R) :
    (∑ i : Fin p, x i) * (∑ j : Fin p, y j) * (∑ k : Fin p, z k) * u =
      ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, x i * y j * z k * u := by
  have hxy : (∑ i : Fin p, x i) * (∑ j : Fin p, y j) =
      ∑ i : Fin p, ∑ j : Fin p, x i * y j := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hxyz : (∑ i : Fin p, x i) * (∑ j : Fin p, y j) * (∑ k : Fin p, z k) =
      ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, x i * y j * z k := by
    rw [hxy, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [hxyz, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _

/-- Directional third-derivative Yukawa identity: contracting the componentwise A/B-model Yukawa
identity against $w \in \mathbb{Z}^p$ identifies `directionalAModelYukawaSeries` with the triple
contraction against `directionalLogDeriv`. -/
theorem directionalYukawa_eq_of_yukawa_eq
    {κ : Fin p → Fin p → Fin p → A} {N₀ : (Fin p →₀ ℕ) → ℚ}
    {invPeriodSq : MvPowerSeries (Fin p) A} {uTail : Fin p → MvPowerSeries (Fin p) A}
    {Y : Fin p → Fin p → Fin p → MvPowerSeries (Fin p) A}
    (hyuk : ∀ i j k : Fin p,
      aModelYukawaSeries κ N₀ i j k = bModelYukawaPullback invPeriodSq uTail Y i j k)
    (w : Fin p → ℤ) :
    directionalAModelYukawaSeries κ N₀ w =
      invPeriodSq *
        ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
          directionalLogDeriv uTail w a *
            directionalLogDeriv uTail w b *
            directionalLogDeriv uTail w c *
            (Y a b c).subst (mirrorCoordSeries uTail) := by
  have hlhs : directionalAModelYukawaSeries κ N₀ w =
      ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p,
        (w i * w j * w k : ℤ) • aModelYukawaSeries κ N₀ i j k := by
    ext β
    simp only [map_sum, map_zsmul]
    by_cases hβ : β = 0
    · subst hβ
      rw [coeff_zero_directionalAModelYukawaSeries, directionalKappaCube_def]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by rw [coeff_zero_aModelYukawaSeries]
    · rw [coeff_ne_zero_directionalAModelYukawaSeries _ _ _ hβ]
      simp only [coeff_ne_zero_aModelYukawaSeries _ _ _ _ _ hβ, zsmul_eq_mul]
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      congr 1; push_cast
      have hcube : (∑ i : Fin p, (w i : A) * (β i : A)) ^ 3 =
          (∑ i : Fin p, (w i : A) * (β i : A)) *
          (∑ j : Fin p, (w j : A) * (β j : A)) *
          (∑ k : Fin p, (w k : A) * (β k : A)) := by ring
      rw [hcube, Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs]
  have hstep : (∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p,
      (w i * w j * w k : ℤ) • aModelYukawaSeries κ N₀ i j k) =
      invPeriodSq *
        ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p,
          (w i * w j * w k : ℤ) •
            ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
              logJacobianEntry uTail a i * logJacobianEntry uTail b j *
                logJacobianEntry uTail c k *
                (Y a b c).subst (mirrorCoordSeries uTail) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hyuk i j k, bModelYukawaPullback_def, mul_smul_comm]
  rw [hstep]; congr 1
  simp_rw [Finset.smul_sum]; rw [sum_six_swap]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  symm
  simp only [directionalLogDeriv_def, zsmul_eq_mul, Int.cast_mul]
  rw [sum_mul_sum_mul_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Rank-$3$ fiberwise boundary specialization ($Q_3 = 0$): applying `MvPowerSeries.killCompl`
along `Fin 2 ↪ Fin 3` to the directional Yukawa series for $w = ![w_1, w_2, 0]$ isolates vertical
fiber contributions $N^X_{0, (\beta_1, \beta_2, 0)}$. -/
theorem killCompl_directionalYukawa_fin_three_of_yukawa_eq
    {κ : Fin 3 → Fin 3 → Fin 3 → A} {N₀ : (Fin 3 →₀ ℕ) → ℚ}
    {invPeriodSq : MvPowerSeries (Fin 3) A} {uTail : Fin 3 → MvPowerSeries (Fin 3) A}
    {Y : Fin 3 → Fin 3 → Fin 3 → MvPowerSeries (Fin 3) A}
    (hyuk : ∀ i j k : Fin 3,
      aModelYukawaSeries κ N₀ i j k = bModelYukawaPullback invPeriodSq uTail Y i j k)
    (w₁ w₂ : ℤ) (β : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff β
      (MvPowerSeries.killCompl (Fin.castLEEmb (by decide : 2 ≤ 3))
        (invPeriodSq *
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            directionalLogDeriv uTail ![w₁, w₂, 0] a *
              directionalLogDeriv uTail ![w₁, w₂, 0] b *
              directionalLogDeriv uTail ![w₁, w₂, 0] c *
              (Y a b c).subst (mirrorCoordSeries uTail))) =
      if β = 0 then directionalKappaCube κ ![w₁, w₂, 0]
      else (((w₁ * (β 0 : ℤ) + w₂ * (β 1 : ℤ)) ^ 3 : ℤ) : A) *
        algebraMap ℚ A (N₀ (Finsupp.embDomain (Fin.castLEEmb (by decide : 2 ≤ 3)) β)) := by
  set emb := Fin.castLEEmb (by decide : 2 ≤ 3)
  rw [← directionalYukawa_eq_of_yukawa_eq hyuk ![w₁, w₂, 0], MvPowerSeries.coeff_killCompl]
  by_cases hβ : β = 0
  · subst hβ
    rw [Finsupp.embDomain_zero, coeff_zero_directionalAModelYukawaSeries, ite_eq_left rfl]
  · have hemb_ne : Finsupp.embDomain emb β ≠ 0 := mt Finsupp.embDomain_eq_zero.mp hβ
    rw [ite_eq_right hβ, coeff_ne_zero_directionalAModelYukawaSeries _ _ _ hemb_ne,
      Fin.sum_univ_three]
    have h0 : Finsupp.embDomain emb β 0 = β 0 := Finsupp.embDomain_apply_self emb β (0 : Fin 2)
    have h1 : Finsupp.embDomain emb β 1 = β 1 := Finsupp.embDomain_apply_self emb β (1 : Fin 2)
    rw [h0, h1]; simp

end MirrorYukawaAlgebra

section MirrorYukawaWitnesses

/-- Concrete `[Nontrivial]` witness on `Fin 2` over `ℚ` with nonzero classical couplings
`κ 0 0 0 = 2`, `κ 1 1 1 = 3`, nonzero genus-$0$ invariant `N₀(e₀) = 7`, and nontrivial
zero-constant-term mirror tail `uTail = (X 1, X 0)`: verifies explicit nonzero evaluations of
`mirrorCoordSeries` (linear and cross-term coefficients), `aModelYukawaSeries`, and
`directionalAModelYukawaSeries` along `w = ![2, 1]`. -/
theorem mirrorYukawa_finTwo_rat_witness :
    let κ : Fin 2 → Fin 2 → Fin 2 → ℚ :=
      fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 0 then 2 else if i = 1 ∧ j = 1 ∧ k = 1 then 3 else 0
    let N₀ : (Fin 2 →₀ ℕ) → ℚ := fun β ↦ if β = Finsupp.single 0 1 then 7 else 0
    let uTail : Fin 2 → MvPowerSeries (Fin 2) ℚ :=
      fun a ↦ if a = 0 then MvPowerSeries.X 1 else MvPowerSeries.X 0
    let e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
    let e₀₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    (∀ a : Fin 2, MvPowerSeries.constantCoeff (uTail a) = 0) ∧
      MvPowerSeries.coeff e₀ (mirrorCoordSeries uTail 0) = 1 ∧
      MvPowerSeries.coeff e₀₁ (mirrorCoordSeries uTail 0) = 1 ∧
      MvPowerSeries.coeff 0 (aModelYukawaSeries κ N₀ 0 0 0) = 2 ∧
      MvPowerSeries.coeff e₀ (aModelYukawaSeries κ N₀ 0 0 0) = 7 ∧
      MvPowerSeries.coeff 0 (directionalAModelYukawaSeries κ N₀ ![2, 1]) = 19 ∧
      MvPowerSeries.coeff e₀ (directionalAModelYukawaSeries κ N₀ ![2, 1]) = 56 := by
  intro κ N₀ uTail e₀ e₀₁
  have he₀_ne : e₀ ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have he₀_ne_e₀₁ : e₀ ≠ e₀₁ := fun h ↦ by
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
    simp [e₀, e₀₁] at h1
  have hm0 : mirrorCoordSeries uTail 0 =
      MvPowerSeries.monomial e₀ (1 : ℚ) + MvPowerSeries.monomial e₀₁ (1 : ℚ) := by
    rw [mirrorCoordSeries_def]
    simp only [uTail, ↓reduceIte, mul_add, mul_one, MvPowerSeries.X_def,
      MvPowerSeries.monomial_mul_monomial, e₀, e₀₁]
  refine ⟨fun a ↦ by fin_cases a <;> simp [uTail], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm0, map_add, MvPowerSeries.coeff_monomial_same,
      MvPowerSeries.coeff_monomial_ne he₀_ne_e₀₁, add_zero]
  · rw [hm0, map_add, MvPowerSeries.coeff_monomial_ne he₀_ne_e₀₁.symm,
      MvPowerSeries.coeff_monomial_same, zero_add]
  · simp [κ]
  · rw [coeff_ne_zero_aModelYukawaSeries _ _ _ _ _ he₀_ne]
    simp [e₀, N₀]
  · rw [coeff_zero_directionalAModelYukawaSeries, directionalKappaCube_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, κ]
    norm_num
  · rw [coeff_ne_zero_directionalAModelYukawaSeries _ _ _ he₀_ne]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      e₀, N₀, ↓reduceIte, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    norm_num

end MirrorYukawaWitnesses

end AlgebraicGeometry
