module

public import PaperLib.Geometry.Contact.CompatibleMetric
public import PaperLib.Geometry.MetricLieGroup.Milnor

/-!
# Almost Contact Metric Lie Algebras, $(\kappa, \mu)$-Nullity Geometry, and Homothety Invariants

Reusable algebraic theory of left-invariant almost contact metric structures $(\varphi, \xi, \eta)$
on real inner product Lie algebras (`LieAlgebra.InnerProductLieAlgebra ℝ L`): scalar
$\mathcal{D}$-homothety invariants ($I_M$, $C_M$, $E_M$, $F_M$, and the unified invariant),
nullity conditions ($(\kappa, \mu)$, $\kappa$-nullity, Dileo--Pastore $(\kappa, \mu)'$),
the BKP, Olszak, and Dacko--Olszak tensor systems, eigenvalue/bound theorems
($\kappa \le 1$, $\kappa \le 0$, $\kappa \le -1$), and the 3D bridge to `IsMilnorBasis` / `Milnor3`.

## Main declarations
* `boeckxInvariant`, `dackoOlszakInvariant`, `dHomothetyInvariant`, `paracontactInvariant`,
  `paracosymplecticInvariant`, `AlmostContactMetric`, `IsKappaMuSpace`, `IsKappaNullitySpace`,
  `IsKappaMuPrimeSpace`, `SatisfiesBKPCovDeriv`, `HasOlszakKahlerLeaves`, `milnorAlmostContact`,
  `SatisfiesDackoOlszakSystem`, `IsContactMetric.kappa_le_one_of_isKappaMuSpace`,
  `IsAlmostCosymplectic.kappa_le_zero_of_isKappaMuSpace`,
  `IsAlmostKenmotsu.kappa_le_neg_one_of_isKappaMuSpace`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace LieAlgebra

/-! ### Canonical Scalar $\mathcal{D}$-Homothety Invariants -/

section Invariants

/-- The Boeckx invariant $I_{\mathcal{M}} = (1 - \mu / 2) / \sqrt{1 - \kappa}$ ($\kappa < 1$). -/
def boeckxInvariant (κ μ : ℝ) : ℝ := (1 - μ / 2) / Real.sqrt (1 - κ)

theorem boeckxInvariant_def (κ μ : ℝ) :
    boeckxInvariant κ μ = (1 - μ / 2) / Real.sqrt (1 - κ) := rfl

/-- $\mathcal{D}$-homothety invariance of `boeckxInvariant` for $\alpha > 0$ and $\kappa < 1$. -/
theorem boeckxInvariant_dHomothety {α κ μ : ℝ} (hα : 0 < α) (hκ : κ < 1) :
    boeckxInvariant ((κ + α ^ 2 - 1) / α ^ 2) (2 + (μ - 2) / α) = boeckxInvariant κ μ := by
  have hα0 : α ≠ 0 := hα.ne'
  have h1 : 1 - (κ + α ^ 2 - 1) / α ^ 2 = (1 - κ) / α ^ 2 := by field_simp; ring
  have hsq : Real.sqrt ((1 - κ) / α ^ 2) = Real.sqrt (1 - κ) / α := by
    rw [Real.sqrt_div (by linarith), Real.sqrt_sq hα.le]
  have hspos : Real.sqrt (1 - κ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [boeckxInvariant_def, boeckxInvariant_def, h1, hsq]; field_simp; ring

theorem boeckxInvariant_sq {κ μ : ℝ} (hκ : κ < 1) :
    boeckxInvariant κ μ ^ 2 = (1 - μ / 2) ^ 2 / (1 - κ) := by
  rw [boeckxInvariant_def, div_pow, Real.sq_sqrt (by linarith)]

theorem boeckxInvariant_eq_zero_iff {κ μ : ℝ} (hκ : κ < 1) :
    boeckxInvariant κ μ = 0 ↔ μ = 2 := by
  have hs : Real.sqrt (1 - κ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [boeckxInvariant_def, div_eq_zero_iff]
  exact ⟨fun h ↦ h.elim (fun _ ↦ by linarith) (absurd · hs),
    fun _ ↦ Or.inl (by linarith)⟩

/-- The Dacko--Olszak invariant $C_{\mathcal{M}} = (-\mu / 2) / \sqrt{-\kappa}$ ($\kappa < 0$). -/
def dackoOlszakInvariant (κ μ : ℝ) : ℝ := (-μ / 2) / Real.sqrt (-κ)

theorem dackoOlszakInvariant_def (κ μ : ℝ) :
    dackoOlszakInvariant κ μ = (-μ / 2) / Real.sqrt (-κ) := rfl

/-- $\mathcal{D}$-homothety invariance of `dackoOlszakInvariant` ($\alpha > 0$, $\kappa < 0$). -/
theorem dackoOlszakInvariant_dHomothety {α κ μ : ℝ} (hα : 0 < α) (hκ : κ < 0) :
    dackoOlszakInvariant (κ / α ^ 2) (μ / α) = dackoOlszakInvariant κ μ := by
  have hα0 : α ≠ 0 := hα.ne'
  have h1 : -(κ / α ^ 2) = (-κ) / α ^ 2 := by ring
  have hsq : Real.sqrt ((-κ) / α ^ 2) = Real.sqrt (-κ) / α := by
    rw [Real.sqrt_div (by linarith), Real.sqrt_sq hα.le]
  have hspos : Real.sqrt (-κ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [dackoOlszakInvariant_def, dackoOlszakInvariant_def, h1, hsq]; field_simp

theorem dackoOlszakInvariant_sq {κ μ : ℝ} (hκ : κ < 0) :
    dackoOlszakInvariant κ μ ^ 2 = (-μ / 2) ^ 2 / (-κ) := by
  rw [dackoOlszakInvariant_def, div_pow, Real.sq_sqrt (by linarith)]

theorem dackoOlszakInvariant_eq_zero_iff {κ μ : ℝ} (hκ : κ < 0) :
    dackoOlszakInvariant κ μ = 0 ↔ μ = 0 := by
  have hs : Real.sqrt (-κ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [dackoOlszakInvariant_def, div_eq_zero_iff]
  exact ⟨fun h ↦ h.elim (fun _ ↦ by linarith) (absurd · hs),
    fun _ ↦ Or.inl (by linarith)⟩

/-- Unified $\mathcal{D}$-homothety invariant $(u - \mu / 2)^2 / (u^2 + \kappa)$. -/
def dHomothetyInvariant (u κ μ : ℝ) : ℝ := (u - μ / 2) ^ 2 / (u ^ 2 + κ)

theorem dHomothetyInvariant_def (u κ μ : ℝ) :
    dHomothetyInvariant u κ μ = (u - μ / 2) ^ 2 / (u ^ 2 + κ) := rfl

/-- $\mathcal{D}$-homothety invariance of `dHomothetyInvariant` for $\alpha \neq 0$. -/
theorem dHomothetyInvariant_dHomothety {u α κ μ : ℝ} (hα : α ≠ 0) :
    dHomothetyInvariant u ((κ + u ^ 2) / α ^ 2 - u ^ 2) (2 * u + (μ - 2 * u) / α) =
      dHomothetyInvariant u κ μ := by
  have hnum : (u - (2 * u + (μ - 2 * u) / α) / 2) ^ 2 = (u - μ / 2) ^ 2 / α ^ 2 := by
    field_simp; ring
  have hden : u ^ 2 + ((κ + u ^ 2) / α ^ 2 - u ^ 2) = (u ^ 2 + κ) / α ^ 2 := by
    field_simp; ring
  rw [dHomothetyInvariant_def, dHomothetyInvariant_def, hnum, hden,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hα)]

theorem dHomothetyInvariant_dHomothety_of_ne_zero {u α κ μ : ℝ} (hα : α ≠ 0)
    (hκ : u ^ 2 + κ ≠ 0) :
    u ^ 2 + ((κ + u ^ 2) / α ^ 2 - u ^ 2) ≠ 0 ∧
      dHomothetyInvariant u ((κ + u ^ 2) / α ^ 2 - u ^ 2) (2 * u + (μ - 2 * u) / α) =
        dHomothetyInvariant u κ μ := by
  refine ⟨?_, dHomothetyInvariant_dHomothety hα⟩
  rw [show u ^ 2 + ((κ + u ^ 2) / α ^ 2 - u ^ 2) = (u ^ 2 + κ) / α ^ 2 by field_simp; ring]
  exact div_ne_zero hκ (pow_ne_zero 2 hα)

/-- The paracontact invariant $E_{\mathcal{M}} = (1 - \mu / 2)^2 / (1 + \kappa)$. -/
def paracontactInvariant (κ μ : ℝ) : ℝ := (1 - μ / 2) ^ 2 / (1 + κ)

theorem paracontactInvariant_def (κ μ : ℝ) :
    paracontactInvariant κ μ = (1 - μ / 2) ^ 2 / (1 + κ) := rfl

theorem paracontactInvariant_eq_dHomothetyInvariant (κ μ : ℝ) :
    paracontactInvariant κ μ = dHomothetyInvariant 1 κ μ := by
  rw [paracontactInvariant_def, dHomothetyInvariant_def, one_pow]

/-- $\mathcal{D}$-homothety invariance of `paracontactInvariant` for $\alpha \neq 0$. -/
theorem paracontactInvariant_dHomothety {α κ μ : ℝ} (hα : α ≠ 0) :
    paracontactInvariant ((κ + 1) / α ^ 2 - 1) (2 + (μ - 2) / α) =
      paracontactInvariant κ μ := by
  simpa only [paracontactInvariant_eq_dHomothetyInvariant, one_pow, mul_one] using
    dHomothetyInvariant_dHomothety (u := 1) (α := α) (κ := κ) (μ := μ) hα

theorem paracontactInvariant_dHomothety_of_ne_zero {α κ μ : ℝ}
    (hα : α ≠ 0) (hκ : 1 + κ ≠ 0) :
    1 + ((κ + 1) / α ^ 2 - 1) ≠ 0 ∧
      paracontactInvariant ((κ + 1) / α ^ 2 - 1) (2 + (μ - 2) / α) =
        paracontactInvariant κ μ := by
  simpa only [paracontactInvariant_eq_dHomothetyInvariant, one_pow, mul_one] using
    dHomothetyInvariant_dHomothety_of_ne_zero (u := 1) (α := α) (κ := κ) (μ := μ) hα
      (by simpa only [one_pow] using hκ)

theorem boeckxInvariant_sq_eq_paracontactInvariant {κ μ : ℝ} (hκ : κ < 1) :
    boeckxInvariant κ μ ^ 2 = paracontactInvariant (-κ) μ := by
  rw [boeckxInvariant_sq hκ, paracontactInvariant_def, ← sub_eq_add_neg]

/-- The almost paracosymplectic invariant $F_{\mathcal{M}} = (-\mu / 2)^2 / \kappa$. -/
def paracosymplecticInvariant (κ μ : ℝ) : ℝ := (-μ / 2) ^ 2 / κ

theorem paracosymplecticInvariant_def (κ μ : ℝ) :
    paracosymplecticInvariant κ μ = (-μ / 2) ^ 2 / κ := rfl

theorem paracosymplecticInvariant_eq_dHomothetyInvariant (κ μ : ℝ) :
    paracosymplecticInvariant κ μ = dHomothetyInvariant 0 κ μ := by
  rw [paracosymplecticInvariant_def, dHomothetyInvariant_def]; ring

/-- $\mathcal{D}$-homothety invariance of `paracosymplecticInvariant` for $\alpha \neq 0$. -/
theorem paracosymplecticInvariant_dHomothety {α κ μ : ℝ} (hα : α ≠ 0) :
    paracosymplecticInvariant (κ / α ^ 2) (μ / α) = paracosymplecticInvariant κ μ := by
  simpa only [paracosymplecticInvariant_eq_dHomothetyInvariant, sq, mul_zero, add_zero, sub_zero,
    zero_add] using dHomothetyInvariant_dHomothety (u := 0) (α := α) (κ := κ) (μ := μ) hα

theorem paracosymplecticInvariant_dHomothety_of_ne_zero {α κ μ : ℝ}
    (hα : α ≠ 0) (hκ : κ ≠ 0) :
    κ / α ^ 2 ≠ 0 ∧
      paracosymplecticInvariant (κ / α ^ 2) (μ / α) = paracosymplecticInvariant κ μ :=
  ⟨div_ne_zero hκ (pow_ne_zero 2 hα), paracosymplecticInvariant_dHomothety hα⟩

theorem dackoOlszakInvariant_sq_eq_paracosymplecticInvariant {κ μ : ℝ} (hκ : κ < 0) :
    dackoOlszakInvariant κ μ ^ 2 = paracosymplecticInvariant (-κ) μ := by
  rw [dackoOlszakInvariant_sq hκ, paracosymplecticInvariant_def]

end Invariants

/-! ### Algebraic Endomorphism Operators -/

section EndomorphismOperators

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

/-- Algebraic Nijenhuis torsion:
$N_T(X, Y) = T^2 [X, Y] + [T X, T Y] - T([T X, Y] + [X, T Y])$. -/
def nijenhuisTorsion (T : L →ₗ[ℝ] L) (X Y : L) : L :=
  T (T ⁅X, Y⁆) + ⁅T X, T Y⁆ - T (⁅T X, Y⁆ + ⁅X, T Y⁆)

theorem nijenhuisTorsion_def (T : L →ₗ[ℝ] L) (X Y : L) :
    nijenhuisTorsion T X Y =
      T (T ⁅X, Y⁆) + ⁅T X, T Y⁆ - T (⁅T X, Y⁆ + ⁅X, T Y⁆) := rfl

theorem nijenhuisTorsion_swap (T : L →ₗ[ℝ] L) (X Y : L) :
    nijenhuisTorsion T X Y = -nijenhuisTorsion T Y X := by
  simp only [nijenhuisTorsion_def, ← lie_skew X Y, ← lie_skew (T X) (T Y),
    ← lie_skew (T X) Y, ← lie_skew X (T Y), map_add, map_neg]; abel

@[simp, grind =]
theorem nijenhuisTorsion_self (T : L →ₗ[ℝ] L) (X : L) : nijenhuisTorsion T X X = 0 := by
  simp only [nijenhuisTorsion_def, lie_self, map_zero, zero_add, ← lie_skew X (T X),
    add_neg_cancel, sub_self]

theorem nijenhuisTorsion_add_left (T : L →ₗ[ℝ] L) (X₁ X₂ Y : L) :
    nijenhuisTorsion T (X₁ + X₂) Y = nijenhuisTorsion T X₁ Y + nijenhuisTorsion T X₂ Y := by
  simp only [nijenhuisTorsion_def, add_lie, map_add]; abel

theorem nijenhuisTorsion_add_right (T : L →ₗ[ℝ] L) (X Y₁ Y₂ : L) :
    nijenhuisTorsion T X (Y₁ + Y₂) = nijenhuisTorsion T X Y₁ + nijenhuisTorsion T X Y₂ := by
  simp only [nijenhuisTorsion_def, lie_add, map_add]; abel

theorem nijenhuisTorsion_smul_left (T : L →ₗ[ℝ] L) (c : ℝ) (X Y : L) :
    nijenhuisTorsion T (c • X) Y = c • nijenhuisTorsion T X Y := by
  simp only [nijenhuisTorsion_def, smul_lie, map_add, map_smul, smul_add, smul_sub]

theorem nijenhuisTorsion_smul_right (T : L →ₗ[ℝ] L) (c : ℝ) (X Y : L) :
    nijenhuisTorsion T X (c • Y) = c • nijenhuisTorsion T X Y := by
  simp only [nijenhuisTorsion_def, lie_smul, map_add, map_smul, smul_add, smul_sub]

/-- Algebraic Lie derivative $(\mathcal{L}_X T)(Y) = [X, T Y] - T [X, Y]$. -/
def lieDerivEnd (X : L) (T : L →ₗ[ℝ] L) : L →ₗ[ℝ] L where
  toFun Y := ⁅X, T Y⁆ - T ⁅X, Y⁆
  map_add' Y₁ Y₂ := by simp only [map_add, lie_add]; abel
  map_smul' c Y := by simp only [map_smul, lie_smul, RingHom.id_apply, smul_sub]

@[simp, grind =]
theorem lieDerivEnd_apply (X : L) (T : L →ₗ[ℝ] L) (Y : L) :
    lieDerivEnd X T Y = ⁅X, T Y⁆ - T ⁅X, Y⁆ := rfl

section FiniteDim
variable [FiniteDimensional ℝ L]

/-- Algebraic covariant derivative $(\nabla_X T)(Y) = \nabla_X (T Y) - T (\nabla_X Y)$. -/
def covDerivEnd (T : L →ₗ[ℝ] L) (X : L) : L →ₗ[ℝ] L where
  toFun Y := metricLeviCivita X (T Y) - T (metricLeviCivita X Y)
  map_add' Y₁ Y₂ := by simp only [map_add, metricLeviCivita_add_right]; abel
  map_smul' c Y := by simp only [map_smul, metricLeviCivita_smul_right, RingHom.id_apply, smul_sub]

@[simp, grind =]
theorem covDerivEnd_apply (T : L →ₗ[ℝ] L) (X Y : L) :
    covDerivEnd T X Y = metricLeviCivita X (T Y) - T (metricLeviCivita X Y) := rfl

theorem covDerivEnd_add_left (T : L →ₗ[ℝ] L) (X₁ X₂ Y : L) :
    covDerivEnd T (X₁ + X₂) Y = covDerivEnd T X₁ Y + covDerivEnd T X₂ Y := by
  simp only [covDerivEnd_apply, metricLeviCivita_add_left, map_add]; abel

theorem covDerivEnd_smul_left (T : L →ₗ[ℝ] L) (c : ℝ) (X Y : L) :
    covDerivEnd T (c • X) Y = c • covDerivEnd T X Y := by
  simp only [covDerivEnd_apply, metricLeviCivita_smul_left, map_smul, smul_sub]

end FiniteDim
end EndomorphismOperators

/-! ### Left-Invariant Almost Contact Metric Structures -/

/-- A left-invariant almost contact metric structure $(\varphi, \xi, \eta)$ on `L`, extending
`TauCeti.AlmostContactStructure L` with
$\langle \varphi u, \varphi v \rangle = \langle u, v \rangle - \eta(u)\eta(v)$. -/
structure AlmostContactMetric (L : Type*) [PaperLib.NormedLieRing L]
    [InnerProductLieAlgebra ℝ L] extends TauCeti.AlmostContactStructure L where
  inner_φ_φ : ∀ u v : L, ⟪φ u, φ v⟫ = ⟪u, v⟫ - η u * η v

namespace AlmostContactMetric

section Basic

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

@[ext]
theorem ext {S₁ S₂ : AlmostContactMetric L} (hφ : ∀ v, S₁.φ v = S₂.φ v)
    (hξ : S₁.ξ = S₂.ξ) (hη : ∀ v, S₁.η v = S₂.η v) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]; exact TauCeti.AlmostContactStructure.ext hφ hξ hη

@[simp, grind =]
theorem inner_ξ_right (S : AlmostContactMetric L) (u : L) : ⟪u, S.ξ⟫ = S.η u := by
  have h := S.inner_φ_φ u S.ξ
  rw [S.φ_ξ, inner_zero_right, S.η_ξ, mul_one] at h; linarith

@[simp, grind =]
theorem inner_ξ_left (S : AlmostContactMetric L) (u : L) : ⟪S.ξ, u⟫ = S.η u := by
  rw [real_inner_comm, S.inner_ξ_right]

@[grind =]
theorem inner_ξ_ξ (S : AlmostContactMetric L) : ⟪S.ξ, S.ξ⟫ = 1 := by
  rw [S.inner_ξ_right, S.η_ξ]

@[simp, grind =]
theorem norm_ξ (S : AlmostContactMetric L) : ‖S.ξ‖ = 1 := by
  have h : ‖S.ξ‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, S.inner_ξ_ξ]
  nlinarith [norm_nonneg S.ξ]

theorem inner_φ_left (S : AlmostContactMetric L) (u v : L) :
    ⟪S.φ u, v⟫ = -⟪u, S.φ v⟫ := by
  have h := S.inner_φ_φ u (S.φ v)
  rw [S.φ_apply_φ, S.η_φ, mul_zero, sub_zero, inner_add_right, inner_neg_right,
    real_inner_smul_right, S.inner_ξ_right, S.η_φ, mul_zero, add_zero] at h
  linarith

theorem inner_φ_right (S : AlmostContactMetric L) (u v : L) :
    ⟪u, S.φ v⟫ = -⟪S.φ u, v⟫ := by
  rw [S.inner_φ_left, neg_neg]

@[simp, grind =]
theorem inner_φ_self (S : AlmostContactMetric L) (u : L) : ⟪S.φ u, u⟫ = 0 := by
  have h := S.inner_φ_left u u; rw [real_inner_comm] at h ⊢; linarith

@[simp, grind =]
theorem inner_self_φ (S : AlmostContactMetric L) (u : L) : ⟪u, S.φ u⟫ = 0 := by
  rw [real_inner_comm, S.inner_φ_self]

/-- The fundamental $2$-form $\Phi(X, Y) = \langle X, \varphi Y \rangle$. -/
def fundamentalForm (S : AlmostContactMetric L) (X Y : L) : ℝ := ⟪X, S.φ Y⟫
theorem fundamentalForm_def (S : AlmostContactMetric L) (X Y : L) :
    S.fundamentalForm X Y = ⟪X, S.φ Y⟫ := rfl
theorem fundamentalForm_swap (S : AlmostContactMetric L) (X Y : L) :
    S.fundamentalForm X Y = -S.fundamentalForm Y X := by
  rw [fundamentalForm_def, fundamentalForm_def, S.inner_φ_right, real_inner_comm]
@[simp, grind =] theorem fundamentalForm_self (S : AlmostContactMetric L) (X : L) :
    S.fundamentalForm X X = 0 := S.inner_self_φ X
@[simp, grind =] theorem fundamentalForm_ξ_left (S : AlmostContactMetric L) (X : L) :
    S.fundamentalForm S.ξ X = 0 := by rw [fundamentalForm_def, S.inner_ξ_left, S.η_φ]
@[simp, grind =] theorem fundamentalForm_ξ_right (S : AlmostContactMetric L) (X : L) :
    S.fundamentalForm X S.ξ = 0 := by rw [fundamentalForm_def, S.φ_ξ, inner_zero_right]
theorem fundamentalForm_φ_φ (S : AlmostContactMetric L) (X Y : L) :
    S.fundamentalForm (S.φ X) (S.φ Y) = S.fundamentalForm X Y := by
  rw [fundamentalForm_def, fundamentalForm_def, S.inner_φ_φ, S.η_φ, mul_zero, sub_zero]
@[simp] theorem fundamentalForm_add_left (S : AlmostContactMetric L) (X₁ X₂ Y : L) :
    S.fundamentalForm (X₁ + X₂) Y = S.fundamentalForm X₁ Y + S.fundamentalForm X₂ Y :=
  inner_add_left X₁ X₂ (S.φ Y)
@[simp] theorem fundamentalForm_add_right (S : AlmostContactMetric L) (X Y₁ Y₂ : L) :
    S.fundamentalForm X (Y₁ + Y₂) = S.fundamentalForm X Y₁ + S.fundamentalForm X Y₂ := by
  rw [fundamentalForm_def, map_add, inner_add_right]; rfl
@[simp] theorem fundamentalForm_smul_left (S : AlmostContactMetric L) (c : ℝ) (X Y : L) :
    S.fundamentalForm (c • X) Y = c * S.fundamentalForm X Y :=
  real_inner_smul_left X (S.φ Y) c
@[simp] theorem fundamentalForm_smul_right (S : AlmostContactMetric L) (c : ℝ) (X Y : L) :
    S.fundamentalForm X (c • Y) = c * S.fundamentalForm X Y := by
  rw [fundamentalForm_def, map_smul, real_inner_smul_right]; rfl

/-- Left-invariant $d\eta(X, Y) = -\frac{1}{2} \eta([X, Y])$ (Kobayashi--Nomizu convention). -/
def dEta (S : AlmostContactMetric L) (X Y : L) : ℝ := -(1 / 2 : ℝ) * S.η ⁅X, Y⁆
theorem dEta_def (S : AlmostContactMetric L) (X Y : L) :
    S.dEta X Y = -(1 / 2 : ℝ) * S.η ⁅X, Y⁆ := rfl
theorem two_mul_dEta (S : AlmostContactMetric L) (X Y : L) :
    2 * S.dEta X Y = -S.η ⁅X, Y⁆ := by rw [dEta_def]; ring
theorem dEta_swap (S : AlmostContactMetric L) (X Y : L) : S.dEta X Y = -S.dEta Y X := by
  rw [dEta_def, dEta_def, ← lie_skew X Y, map_neg]; ring
@[simp, grind =] theorem dEta_self (S : AlmostContactMetric L) (X : L) : S.dEta X X = 0 := by
  rw [dEta_def, lie_self, map_zero, mul_zero]
@[simp] theorem dEta_add_left (S : AlmostContactMetric L) (X₁ X₂ Y : L) :
    S.dEta (X₁ + X₂) Y = S.dEta X₁ Y + S.dEta X₂ Y := by
  simp only [dEta_def, add_lie, map_add]; ring
@[simp] theorem dEta_add_right (S : AlmostContactMetric L) (X Y₁ Y₂ : L) :
    S.dEta X (Y₁ + Y₂) = S.dEta X Y₁ + S.dEta X Y₂ := by
  simp only [dEta_def, lie_add, map_add]; ring
@[simp] theorem dEta_smul_left (S : AlmostContactMetric L) (c : ℝ) (X Y : L) :
    S.dEta (c • X) Y = c * S.dEta X Y := by
  simp only [dEta_def, smul_lie, map_smul, smul_eq_mul]; ring
@[simp] theorem dEta_smul_right (S : AlmostContactMetric L) (c : ℝ) (X Y : L) :
    S.dEta X (c • Y) = c * S.dEta X Y := by
  simp only [dEta_def, lie_smul, map_smul, smul_eq_mul]; ring

/-- Left-invariant $d\Phi(X, Y, Z) = -\frac{1}{3}(\Phi([X, Y], Z) + \Phi([Y, Z], X) +
\Phi([Z, X], Y))$. -/
def dPhi (S : AlmostContactMetric L) (X Y Z : L) : ℝ :=
  -(1 / 3 : ℝ) * (S.fundamentalForm ⁅X, Y⁆ Z + S.fundamentalForm ⁅Y, Z⁆ X +
    S.fundamentalForm ⁅Z, X⁆ Y)
theorem dPhi_def (S : AlmostContactMetric L) (X Y Z : L) :
    S.dPhi X Y Z = -(1 / 3 : ℝ) * (S.fundamentalForm ⁅X, Y⁆ Z +
      S.fundamentalForm ⁅Y, Z⁆ X + S.fundamentalForm ⁅Z, X⁆ Y) := rfl

/-- Wedge $(\eta \wedge \Phi)(X, Y, Z) = \frac{1}{3}(\eta(X)\Phi(Y, Z) + \eta(Y)\Phi(Z, X) +
\eta(Z)\Phi(X, Y))$. -/
def etaWedgePhi (S : AlmostContactMetric L) (X Y Z : L) : ℝ :=
  (1 / 3 : ℝ) * (S.η X * S.fundamentalForm Y Z + S.η Y * S.fundamentalForm Z X +
    S.η Z * S.fundamentalForm X Y)
theorem etaWedgePhi_def (S : AlmostContactMetric L) (X Y Z : L) :
    S.etaWedgePhi X Y Z = (1 / 3 : ℝ) * (S.η X * S.fundamentalForm Y Z +
      S.η Y * S.fundamentalForm Z X + S.η Z * S.fundamentalForm X Y) := rfl

/-- The normality tensor $N^{(1)}(X, Y) = N_\varphi(X, Y) + 2\,d\eta(X, Y)\,\xi$. -/
def normalityTensor (S : AlmostContactMetric L) (X Y : L) : L :=
  nijenhuisTorsion S.φ X Y + (2 * S.dEta X Y) • S.ξ
theorem normalityTensor_def (S : AlmostContactMetric L) (X Y : L) :
    S.normalityTensor X Y = nijenhuisTorsion S.φ X Y + (2 * S.dEta X Y) • S.ξ := rfl
theorem normalityTensor_swap (S : AlmostContactMetric L) (X Y : L) :
    S.normalityTensor X Y = -S.normalityTensor Y X := by
  rw [normalityTensor_def, normalityTensor_def, nijenhuisTorsion_swap, dEta_swap]
  simp only [mul_neg, neg_smul, neg_add]
@[simp, grind =] theorem normalityTensor_self (S : AlmostContactMetric L) (X : L) :
    S.normalityTensor X X = 0 := by
  rw [normalityTensor_def, nijenhuisTorsion_self, dEta_self, mul_zero, zero_smul, add_zero]
theorem normalityTensor_add_left (S : AlmostContactMetric L) (X₁ X₂ Y : L) :
    S.normalityTensor (X₁ + X₂) Y = S.normalityTensor X₁ Y + S.normalityTensor X₂ Y := by
  simp only [normalityTensor_def, nijenhuisTorsion_add_left, dEta_add_left, mul_add, add_smul]; abel
theorem normalityTensor_add_right (S : AlmostContactMetric L) (X Y₁ Y₂ : L) :
    S.normalityTensor X (Y₁ + Y₂) = S.normalityTensor X Y₁ + S.normalityTensor X Y₂ := by
  simp only [normalityTensor_def, nijenhuisTorsion_add_right, dEta_add_right, mul_add, add_smul]
  abel
theorem normalityTensor_smul_left (S : AlmostContactMetric L) (c : ℝ) (X Y : L) :
    S.normalityTensor (c • X) Y = c • S.normalityTensor X Y := by
  simp only [normalityTensor_def, nijenhuisTorsion_smul_left, dEta_smul_left, smul_add, smul_smul]
  ring_nf
theorem normalityTensor_smul_right (S : AlmostContactMetric L) (c : ℝ) (X Y : L) :
    S.normalityTensor X (c • Y) = c • S.normalityTensor X Y := by
  simp only [normalityTensor_def, nijenhuisTorsion_smul_right, dEta_smul_right, smul_add, smul_smul]
  ring_nf

/-! #### The Operator $h = \frac{1}{2} \mathcal{L}_\xi \varphi$ and Subclasses -/

/-- The canonical $(1, 1)$-tensor $h = \frac{1}{2} \mathcal{L}_\xi \varphi$. -/
def hOp (S : AlmostContactMetric L) : L →ₗ[ℝ] L := (1 / 2 : ℝ) • lieDerivEnd S.ξ S.φ
theorem hOp_def (S : AlmostContactMetric L) : S.hOp = (1 / 2 : ℝ) • lieDerivEnd S.ξ S.φ := rfl
theorem hOp_apply (S : AlmostContactMetric L) (X : L) :
    S.hOp X = (1 / 2 : ℝ) • (⁅S.ξ, S.φ X⁆ - S.φ ⁅S.ξ, X⁆) := rfl
theorem lieDerivEnd_ξ_φ (S : AlmostContactMetric L) :
    lieDerivEnd S.ξ S.φ = (2 : ℝ) • S.hOp := by
  ext X; simp only [LinearMap.smul_apply, hOp_apply, smul_smul]; norm_num
@[simp, grind =] theorem hOp_ξ (S : AlmostContactMetric L) : S.hOp S.ξ = 0 := by
  simp only [hOp_apply, S.φ_ξ, lie_zero, lie_self, map_zero, sub_zero, smul_zero]

/-- General identity $h(\varphi X) + \varphi(h X) = d\eta(\xi, X)\,\xi$. -/
theorem hOp_φ_add_φ_hOp (S : AlmostContactMetric L) (X : L) :
    S.hOp (S.φ X) + S.φ (S.hOp X) = (S.dEta S.ξ X) • S.ξ := by
  simp only [hOp_apply, S.φ_apply_φ, lie_add, lie_neg, lie_smul, lie_self, smul_zero, add_zero,
    map_smul, map_sub]
  rw [← smul_add]
  have h1 : -⁅S.ξ, X⁆ - S.φ ⁅S.ξ, S.φ X⁆ + (S.φ ⁅S.ξ, S.φ X⁆ -
      (-⁅S.ξ, X⁆ + S.η ⁅S.ξ, X⁆ • S.ξ)) = -(S.η ⁅S.ξ, X⁆) • S.ξ := by module
  rw [h1, smul_smul, dEta_def]; congr 1; ring

theorem hOp_anticomm_iff (S : AlmostContactMetric L) :
    (∀ X : L, S.hOp (S.φ X) + S.φ (S.hOp X) = 0) ↔ ∀ X : L, S.dEta S.ξ X = 0 := by
  refine ⟨fun h X ↦ ?_, fun h X ↦ by rw [S.hOp_φ_add_φ_hOp, h X, zero_smul]⟩
  have hx := h X; rw [S.hOp_φ_add_φ_hOp] at hx
  exact (smul_eq_zero.mp hx).resolve_right S.ξ_ne_zero

theorem η_hOp_eq (S : AlmostContactMetric L) (X : L) : S.η (S.hOp X) = -S.dEta S.ξ (S.φ X) := by
  rw [hOp_apply, map_smul, map_sub, S.η_φ, sub_zero, smul_eq_mul, dEta_def]; ring

theorem η_hOp_of_dEta_ξ {S : AlmostContactMetric L} (hd : ∀ Y : L, S.dEta S.ξ Y = 0) (X : L) :
    S.η (S.hOp X) = 0 := by rw [S.η_hOp_eq, hd, neg_zero]

/-- Trace of $h$ vanishes whenever $h$ anticommutes with $\varphi$. -/
theorem trace_hOp_eq_zero (S : AlmostContactMetric L)
    (hanti : ∀ X : L, S.hOp (S.φ X) + S.φ (S.hOp X) = 0) :
    LinearMap.trace ℝ L S.hOp = 0 := by
  have hd : ∀ Y : L, S.dEta S.ξ Y = 0 := S.hOp_anticomm_iff.mp hanti
  have h1 : (S.φ.comp S.hOp).comp S.φ = -S.φ.comp (S.φ.comp S.hOp) := by
    ext X; simp only [LinearMap.comp_apply, LinearMap.neg_apply]
    rw [eq_neg_of_add_eq_zero_left (hanti X), map_neg]
  have h2 : S.φ.comp (S.φ.comp S.hOp) = -S.hOp := by
    ext X; simp only [LinearMap.comp_apply, LinearMap.neg_apply, S.φ_apply_φ,
      S.η_hOp_of_dEta_ξ hd X, zero_smul, add_zero]
  have h3 : S.hOp.comp (S.φ.comp S.φ) = -S.hOp := by
    ext X; simp only [LinearMap.comp_apply, LinearMap.neg_apply, S.φ_apply_φ, map_add, map_neg,
      map_smul, S.hOp_ξ, smul_zero, add_zero]
  have htr : LinearMap.trace ℝ L ((S.φ.comp S.hOp) * S.φ : Module.End ℝ L) =
      LinearMap.trace ℝ L (S.hOp * (S.φ.comp S.φ) : Module.End ℝ L) := by
    rw [LinearMap.trace_mul_comm]
    have hmul : S.φ * (S.φ.comp S.hOp) = (S.φ.comp S.φ) * S.hOp := rfl
    rw [hmul, LinearMap.trace_mul_comm]
  change LinearMap.trace ℝ L ((S.φ.comp S.hOp).comp S.φ) =
    LinearMap.trace ℝ L (S.hOp.comp (S.φ.comp S.φ)) at htr
  rw [h1, h2, neg_neg, h3, map_neg] at htr; linarith

theorem exists_φ_ne_zero_of_one_lt_finrank (S : AlmostContactMetric L)
    (hdim : 1 < Module.finrank ℝ L) : ∃ X : L, S.φ X ≠ 0 := by
  by_contra h; push Not at h
  have hsp : (ℝ ∙ S.ξ) = ⊤ := S.ker_φ.symm.trans (Submodule.eq_top_iff'.mpr fun x ↦ h x)
  have hle : Module.finrank ℝ L ≤ 1 := by
    have ht : Module.finrank ℝ L = Module.finrank ℝ (⊤ : Submodule ℝ L) :=
      (_root_.finrank_top ℝ L).symm
    rw [ht, ← hsp, finrank_span_singleton S.ξ_ne_zero]
  omega

/-- Normality: $N^{(1)} = 0$. -/
def IsNormal (S : AlmostContactMetric L) : Prop := ∀ X Y : L, S.normalityTensor X Y = 0
theorem isNormal_iff (S : AlmostContactMetric L) :
    S.IsNormal ↔ ∀ X Y : L, S.normalityTensor X Y = 0 := Iff.rfl

/-- Contact metric condition: $d\eta = \Phi$. -/
def IsContactMetric (S : AlmostContactMetric L) : Prop :=
  ∀ X Y : L, S.dEta X Y = S.fundamentalForm X Y
theorem isContactMetric_iff (S : AlmostContactMetric L) :
    S.IsContactMetric ↔ ∀ X Y : L, S.dEta X Y = S.fundamentalForm X Y := Iff.rfl

/-- Almost cosymplectic condition: $d\eta = 0$ and $d\Phi = 0$. -/
def IsAlmostCosymplectic (S : AlmostContactMetric L) : Prop :=
  (∀ X Y : L, S.dEta X Y = 0) ∧ (∀ X Y Z : L, S.dPhi X Y Z = 0)
theorem isAlmostCosymplectic_iff (S : AlmostContactMetric L) :
    S.IsAlmostCosymplectic ↔
      (∀ X Y : L, S.dEta X Y = 0) ∧ (∀ X Y Z : L, S.dPhi X Y Z = 0) := Iff.rfl

/-- Almost Kenmotsu condition: $d\eta = 0$ and $d\Phi = 2\,\eta \wedge \Phi$. -/
def IsAlmostKenmotsu (S : AlmostContactMetric L) : Prop :=
  (∀ X Y : L, S.dEta X Y = 0) ∧ (∀ X Y Z : L, S.dPhi X Y Z = 2 * S.etaWedgePhi X Y Z)
theorem isAlmostKenmotsu_iff (S : AlmostContactMetric L) :
    S.IsAlmostKenmotsu ↔
      (∀ X Y : L, S.dEta X Y = 0) ∧ (∀ X Y Z : L, S.dPhi X Y Z = 2 * S.etaWedgePhi X Y Z) :=
  Iff.rfl

/-- Sasakian condition: contact metric and normal. -/
def IsSasakian (S : AlmostContactMetric L) : Prop := S.IsContactMetric ∧ S.IsNormal
theorem isSasakian_iff (S : AlmostContactMetric L) :
    S.IsSasakian ↔ S.IsContactMetric ∧ S.IsNormal := Iff.rfl

/-- Cosymplectic condition: almost cosymplectic and normal. -/
def IsCosymplectic (S : AlmostContactMetric L) : Prop := S.IsAlmostCosymplectic ∧ S.IsNormal
theorem isCosymplectic_iff (S : AlmostContactMetric L) :
    S.IsCosymplectic ↔ S.IsAlmostCosymplectic ∧ S.IsNormal := Iff.rfl

/-- Kenmotsu condition: almost Kenmotsu and normal. -/
def IsKenmotsu (S : AlmostContactMetric L) : Prop := S.IsAlmostKenmotsu ∧ S.IsNormal
theorem isKenmotsu_iff (S : AlmostContactMetric L) :
    S.IsKenmotsu ↔ S.IsAlmostKenmotsu ∧ S.IsNormal := Iff.rfl

/-- Dacko--Olszak Lie-derivative system for almost cosymplectic `(κ, μ)`-spaces. -/
def SatisfiesDackoOlszakSystem (S : AlmostContactMetric L) (κ μ : ℝ) : Prop :=
  lieDerivEnd S.ξ S.φ = (2 : ℝ) • S.hOp ∧
    lieDerivEnd S.ξ S.hOp = (-2 * κ) • S.φ - μ • (S.φ.comp S.hOp) ∧
    lieDerivEnd S.ξ (S.φ.comp S.hOp) = μ • S.hOp

theorem satisfiesDackoOlszakSystem_iff (S : AlmostContactMetric L) (κ μ : ℝ) :
    S.SatisfiesDackoOlszakSystem κ μ ↔
      lieDerivEnd S.ξ S.φ = (2 : ℝ) • S.hOp ∧
        lieDerivEnd S.ξ S.hOp = (-2 * κ) • S.φ - μ • (S.φ.comp S.hOp) ∧
        lieDerivEnd S.ξ (S.φ.comp S.hOp) = μ • S.hOp := Iff.rfl

theorem IsContactMetric.dEta_ξ {S : AlmostContactMetric L} (h : S.IsContactMetric) (Y : L) :
    S.dEta S.ξ Y = 0 := by rw [h S.ξ Y, S.fundamentalForm_ξ_left]

theorem IsContactMetric.dPhi_eq_zero {S : AlmostContactMetric L} (h : S.IsContactMetric)
    (X Y Z : L) : S.dPhi X Y Z = 0 := by
  have hjac : ⁅⁅X, Y⁆, Z⁆ + ⁅⁅Y, Z⁆, X⁆ + ⁅⁅Z, X⁆, Y⁆ = 0 := by
    have h1 := lie_jacobi X Y Z
    rw [← lie_skew X ⁅Y, Z⁆, ← lie_skew Y ⁅Z, X⁆, ← lie_skew Z ⁅X, Y⁆] at h1
    have h2 : -(⁅⁅Y, Z⁆, X⁆ + ⁅⁅Z, X⁆, Y⁆ + ⁅⁅X, Y⁆, Z⁆) = 0 := by
      have : -⁅⁅Y, Z⁆, X⁆ + -⁅⁅Z, X⁆, Y⁆ + -⁅⁅X, Y⁆, Z⁆ = 0 := h1
      rw [← this]; abel
    rw [← neg_eq_zero.mp h2]; abel
  rw [dPhi_def, ← h ⁅X, Y⁆ Z, ← h ⁅Y, Z⁆ X, ← h ⁅Z, X⁆ Y]
  simp only [dEta_def]
  have hm := congrArg S.η hjac; rw [map_add, map_add, map_zero] at hm; linarith

theorem IsContactMetric.hOp_anticomm {S : AlmostContactMetric L} (h : S.IsContactMetric) (X : L) :
    S.hOp (S.φ X) + S.φ (S.hOp X) = 0 := S.hOp_anticomm_iff.mpr h.dEta_ξ X
theorem IsContactMetric.hOp_φ {S : AlmostContactMetric L} (h : S.IsContactMetric) (X : L) :
    S.hOp (S.φ X) = -S.φ (S.hOp X) := eq_neg_of_add_eq_zero_left (h.hOp_anticomm X)
theorem IsContactMetric.η_hOp {S : AlmostContactMetric L} (h : S.IsContactMetric) (X : L) :
    S.η (S.hOp X) = 0 := S.η_hOp_of_dEta_ξ h.dEta_ξ X

theorem IsAlmostCosymplectic.dEta_ξ {S : AlmostContactMetric L} (h : S.IsAlmostCosymplectic)
    (Y : L) : S.dEta S.ξ Y = 0 := h.1 S.ξ Y
theorem IsAlmostCosymplectic.hOp_anticomm {S : AlmostContactMetric L} (h : S.IsAlmostCosymplectic)
    (X : L) : S.hOp (S.φ X) + S.φ (S.hOp X) = 0 := S.hOp_anticomm_iff.mpr h.dEta_ξ X
theorem IsAlmostCosymplectic.hOp_φ {S : AlmostContactMetric L} (h : S.IsAlmostCosymplectic)
    (X : L) : S.hOp (S.φ X) = -S.φ (S.hOp X) := eq_neg_of_add_eq_zero_left (h.hOp_anticomm X)
theorem IsAlmostCosymplectic.η_hOp {S : AlmostContactMetric L} (h : S.IsAlmostCosymplectic)
    (X : L) : S.η (S.hOp X) = 0 := S.η_hOp_of_dEta_ξ h.dEta_ξ X

theorem IsAlmostKenmotsu.dEta_ξ {S : AlmostContactMetric L} (h : S.IsAlmostKenmotsu) (Y : L) :
    S.dEta S.ξ Y = 0 := h.1 S.ξ Y
theorem IsAlmostKenmotsu.hOp_anticomm {S : AlmostContactMetric L} (h : S.IsAlmostKenmotsu)
    (X : L) : S.hOp (S.φ X) + S.φ (S.hOp X) = 0 := S.hOp_anticomm_iff.mpr h.dEta_ξ X
theorem IsAlmostKenmotsu.hOp_φ {S : AlmostContactMetric L} (h : S.IsAlmostKenmotsu) (X : L) :
    S.hOp (S.φ X) = -S.φ (S.hOp X) := eq_neg_of_add_eq_zero_left (h.hOp_anticomm X)
theorem IsAlmostKenmotsu.η_hOp {S : AlmostContactMetric L} (h : S.IsAlmostKenmotsu) (X : L) :
    S.η (S.hOp X) = 0 := S.η_hOp_of_dEta_ξ h.dEta_ξ X

private theorem three_dPhi_ξ (S : AlmostContactMetric L) (X Y : L) :
    -3 * S.dPhi S.ξ X Y = ⟪⁅S.ξ, X⁆, S.φ Y⟫ - ⟪⁅S.ξ, Y⁆, S.φ X⟫ := by
  rw [dPhi_def, fundamentalForm_def, fundamentalForm_def, fundamentalForm_def,
    S.φ_ξ, inner_zero_right, ← lie_skew Y S.ξ, inner_neg_left]; ring

private theorem koszul_hOp_symm_aux (S : AlmostContactMetric L) (X Y : L) :
    2 * ⟪S.hOp X, Y⟫ = ⟪⁅S.ξ, S.φ X⁆, Y⟫ + ⟪⁅S.ξ, X⁆, S.φ Y⟫ := by
  rw [hOp_apply, real_inner_smul_left, inner_sub_left, S.inner_φ_left]; ring

private theorem nonneg_of_isSymmetric_hOp_sq {S : AlmostContactMetric L} {c : ℝ}
    (hsymm : S.hOp.IsSymmetric) (hsq : ∀ X : L, S.hOp (S.hOp X) = c • (X - S.η X • S.ξ))
    (hne : ∃ X : L, S.φ X ≠ 0) : 0 ≤ c := by
  obtain ⟨X, hX⟩ := hne
  have hinner : 0 ≤ ⟪S.hOp (S.φ X), S.hOp (S.φ X)⟫ := real_inner_self_nonneg
  rw [← hsymm (S.hOp (S.φ X)) (S.φ X), hsq (S.φ X), S.η_φ, zero_smul, sub_zero,
    real_inner_smul_left] at hinner
  exact nonneg_of_mul_nonneg_left hinner (real_inner_self_pos.mpr hX)

private theorem eq_zero_iff_hOp_sq {S : AlmostContactMetric L} {c : ℝ}
    (hsymm : S.hOp.IsSymmetric) (hsq : ∀ X : L, S.hOp (S.hOp X) = c • (X - S.η X • S.ξ))
    (hne : ∃ X : L, S.φ X ≠ 0) : c = 0 ↔ S.hOp = 0 := by
  refine ⟨fun hc ↦ ?_, fun hh ↦ ?_⟩
  · ext X; have h := hsq X; rw [hc, zero_smul] at h
    exact inner_self_eq_zero.mp (by rw [← hsymm (S.hOp X) X, h, inner_zero_left])
  · obtain ⟨X, hX⟩ := hne; have h := hsq (S.φ X)
    rw [hh] at h; simp only [LinearMap.zero_apply, S.η_φ, zero_smul, sub_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_right hX

end Basic

/-! ### Curvature, Nullity Conditions, and Structural Theorems -/

section Curvature

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- Covariant derivative $(\nabla_X \varphi)(Y)$. -/
def covDerivPhi (S : AlmostContactMetric L) (X Y : L) : L := covDerivEnd S.φ X Y
theorem covDerivPhi_def (S : AlmostContactMetric L) (X Y : L) :
    S.covDerivPhi X Y = metricLeviCivita X (S.φ Y) - S.φ (metricLeviCivita X Y) := rfl

/-- Covariant derivative $(\nabla_X h)(Y)$. -/
def covDerivH (S : AlmostContactMetric L) (X Y : L) : L := covDerivEnd S.hOp X Y
theorem covDerivH_def (S : AlmostContactMetric L) (X Y : L) :
    S.covDerivH X Y = metricLeviCivita X (S.hOp Y) - S.hOp (metricLeviCivita X Y) := rfl

/-- The shape operator $A = -\nabla\xi : L \to_{\mathbb{R}} L$. -/
def shapeOp (S : AlmostContactMetric L) : L →ₗ[ℝ] L where
  toFun X := -metricLeviCivita X S.ξ
  map_add' X₁ X₂ := by simp only [metricLeviCivita_add_left, neg_add]
  map_smul' c X := by simp only [metricLeviCivita_smul_left, smul_neg, RingHom.id_apply]

@[simp, grind =] theorem shapeOp_apply (S : AlmostContactMetric L) (X : L) :
    S.shapeOp X = -metricLeviCivita X S.ξ := rfl

/-- The Jacobi operator $R_\xi(X) = R(X, \xi)\xi : L \to_{\mathbb{R}} L$. -/
def jacobiOp (S : AlmostContactMetric L) : L →ₗ[ℝ] L where
  toFun X := metricCurvature X S.ξ S.ξ
  map_add' X₁ X₂ := metricCurvature_add_first X₁ X₂ S.ξ S.ξ
  map_smul' c X := metricCurvature_smul_first c X S.ξ S.ξ

theorem jacobiOp_apply (S : AlmostContactMetric L) (X : L) :
    S.jacobiOp X = metricCurvature X S.ξ S.ξ := rfl
@[simp, grind =] theorem jacobiOp_ξ (S : AlmostContactMetric L) : S.jacobiOp S.ξ = 0 :=
  metricCurvature_self S.ξ S.ξ

theorem inner_jacobiOp_symm (S : AlmostContactMetric L) (X Y : L) :
    ⟪S.jacobiOp X, Y⟫ = ⟪X, S.jacobiOp Y⟫ := by
  calc ⟪metricCurvature X S.ξ S.ξ, Y⟫
      = ⟪metricCurvature S.ξ Y X, S.ξ⟫ := inner_metricCurvature_swap_pairs X S.ξ S.ξ Y
    _ = -⟪metricCurvature Y S.ξ X, S.ξ⟫ := by rw [metricCurvature_swap S.ξ Y, inner_neg_left]
    _ = ⟪metricCurvature Y S.ξ S.ξ, X⟫ := by
      rw [inner_metricCurvature_swap_right Y S.ξ X S.ξ, neg_neg]
    _ = ⟪X, metricCurvature Y S.ξ S.ξ⟫ := real_inner_comm _ _

theorem isSymmetric_jacobiOp (S : AlmostContactMetric L) : S.jacobiOp.IsSymmetric :=
  S.inner_jacobiOp_symm
@[simp, grind =] theorem η_jacobiOp (S : AlmostContactMetric L) (X : L) :
    S.η (S.jacobiOp X) = 0 := by
  rw [← S.inner_ξ_right, S.inner_jacobiOp_symm, S.jacobiOp_ξ, inner_zero_right]
theorem trace_jacobiOp (S : AlmostContactMetric L) :
    LinearMap.trace ℝ L S.jacobiOp = metricRicci S.ξ S.ξ := rfl

/-! #### Nullity Conditions and Survey Tensor Systems -/

/-- $(\kappa, \mu)$-nullity:
$R(X, Y)\xi = \kappa(\eta(Y)X - \eta(X)Y) + \mu(\eta(Y)h X - \eta(X)h Y)$. -/
def IsKappaMuSpace (S : AlmostContactMetric L) (κ μ : ℝ) : Prop :=
  ∀ X Y : L, metricCurvature X Y S.ξ =
    κ • (S.η Y • X - S.η X • Y) + μ • (S.η Y • S.hOp X - S.η X • S.hOp Y)
theorem isKappaMuSpace_iff (S : AlmostContactMetric L) (κ μ : ℝ) :
    S.IsKappaMuSpace κ μ ↔
      ∀ X Y : L, metricCurvature X Y S.ξ = κ • (S.η Y • X - S.η X • Y) +
        μ • (S.η Y • S.hOp X - S.η X • S.hOp Y) := Iff.rfl

/-- $\kappa$-nullity: $R(X, Y)\xi = \kappa(\eta(Y)X - \eta(X)Y)$. -/
def IsKappaNullitySpace (S : AlmostContactMetric L) (κ : ℝ) : Prop :=
  ∀ X Y : L, metricCurvature X Y S.ξ = κ • (S.η Y • X - S.η X • Y)
theorem isKappaNullitySpace_iff (S : AlmostContactMetric L) (κ : ℝ) :
    S.IsKappaNullitySpace κ ↔
      ∀ X Y : L, metricCurvature X Y S.ξ = κ • (S.η Y • X - S.η X • Y) := Iff.rfl

theorem isKappaNullitySpace_iff_isKappaMuSpace_zero (S : AlmostContactMetric L) (κ : ℝ) :
    S.IsKappaNullitySpace κ ↔ S.IsKappaMuSpace κ 0 := by
  simp only [isKappaNullitySpace_iff, isKappaMuSpace_iff, zero_smul, add_zero]

theorem isKappaMuSpace_of_hOp_eq_zero {S : AlmostContactMetric L} {κ : ℝ}
    (hh : S.hOp = 0) (hk : S.IsKappaNullitySpace κ) (μ : ℝ) : S.IsKappaMuSpace κ μ := by
  intro X Y; rw [hk X Y, hh, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, smul_zero,
    sub_self, smul_zero, add_zero]

theorem isKappaMuSpace_iff_of_hOp_eq_zero {S : AlmostContactMetric L} (hh : S.hOp = 0)
    (κ μ : ℝ) : S.IsKappaMuSpace κ μ ↔ S.IsKappaNullitySpace κ :=
  ⟨fun h X Y ↦ by
    have hxy := h X Y; rwa [hh, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, smul_zero,
      sub_self, smul_zero, add_zero] at hxy,
    fun hk ↦ isKappaMuSpace_of_hOp_eq_zero hh hk μ⟩

theorem IsKappaMuSpace.jacobiOp_apply {S : AlmostContactMetric L} {κ μ : ℝ}
    (h : S.IsKappaMuSpace κ μ) (X : L) :
    S.jacobiOp X = κ • (X - S.η X • S.ξ) + μ • S.hOp X := by
  simpa only [AlmostContactMetric.jacobiOp_apply, S.η_ξ, one_smul, S.hOp_ξ, smul_zero, sub_zero]
    using h X S.ξ

/-- Dileo--Pastore $(\kappa, \mu)'$-nullity condition. -/
def IsKappaMuPrimeSpace (S : AlmostContactMetric L) (κ μ : ℝ) : Prop :=
  ∀ X Y : L, metricCurvature X Y S.ξ = κ • (S.η Y • X - S.η X • Y) +
    μ • (S.η Y • S.hOp (S.φ X) - S.η X • S.hOp (S.φ Y))
theorem isKappaMuPrimeSpace_iff (S : AlmostContactMetric L) (κ μ : ℝ) :
    S.IsKappaMuPrimeSpace κ μ ↔
      ∀ X Y : L, metricCurvature X Y S.ξ = κ • (S.η Y • X - S.η X • Y) +
        μ • (S.η Y • S.hOp (S.φ X) - S.η X • S.hOp (S.φ Y)) := Iff.rfl

/-- BKP covariant derivative system for contact metric `(κ, μ)`-spaces. -/
def SatisfiesBKPCovDeriv (S : AlmostContactMetric L) (κ μ : ℝ) : Prop :=
  (∀ X Y : L, S.covDerivPhi X Y = ⟪X, Y + S.hOp Y⟫ • S.ξ - S.η Y • (X + S.hOp X)) ∧
    (∀ X Y : L, S.covDerivH X Y =
      ((1 - κ) * ⟪X, S.φ Y⟫ - ⟪X, S.φ (S.hOp Y)⟫) • S.ξ -
        S.η Y • ((1 - κ) • S.φ X + S.φ (S.hOp X)) - (μ * S.η X) • S.φ (S.hOp Y))
theorem satisfiesBKPCovDeriv_iff (S : AlmostContactMetric L) (κ μ : ℝ) :
    S.SatisfiesBKPCovDeriv κ μ ↔
      (∀ X Y : L,
        S.covDerivPhi X Y = ⟪X, Y + S.hOp Y⟫ • S.ξ - S.η Y • (X + S.hOp X)) ∧
      (∀ X Y : L, S.covDerivH X Y =
        ((1 - κ) * ⟪X, S.φ Y⟫ - ⟪X, S.φ (S.hOp Y)⟫) • S.ξ -
          S.η Y • ((1 - κ) • S.φ X + S.φ (S.hOp X)) -
          (μ * S.η X) • S.φ (S.hOp Y)) := Iff.rfl

/-- Olszak's Kähler-leaves condition (with repaired `• S.ξ` factor on the first term). -/
def HasOlszakKahlerLeaves (S : AlmostContactMetric L) : Prop :=
  ∀ X Y : L, S.covDerivPhi X Y =
    -⟪S.φ (S.shapeOp X), Y⟫ • S.ξ + S.η Y • S.φ (S.shapeOp X)
theorem hasOlszakKahlerLeaves_iff (S : AlmostContactMetric L) :
    S.HasOlszakKahlerLeaves ↔
      ∀ X Y : L, S.covDerivPhi X Y =
        -⟪S.φ (S.shapeOp X), Y⟫ • S.ξ + S.η Y • S.φ (S.shapeOp X) := Iff.rfl

/-! #### Ricci and Koszul-Curvature Structural Theorems -/

/-- Exact formula for $\mathrm{Ric}(\xi, \xi)$ on a $(\kappa, \mu)$-space. -/
theorem metricRicci_ξ_ξ_eq_of_isKappaMuSpace {S : AlmostContactMetric L} {κ μ : ℝ}
    (h : S.IsKappaMuSpace κ μ) :
    metricRicci S.ξ S.ξ =
      κ * ((Module.finrank ℝ L : ℝ) - 1) + μ * LinearMap.trace ℝ L S.hOp := by
  have heq : S.jacobiOp = κ • (LinearMap.id - S.η.smulRight S.ξ) + μ • S.hOp := by
    ext X; simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply, h.jacobiOp_apply]
  have hrank1 : LinearMap.trace ℝ L (S.η.smulRight S.ξ) = 1 := by
    let b := stdOrthonormalBasis ℝ L
    rw [LinearMap.trace_eq_sum_inner _ b]
    have hsum : ∑ i, ⟪b i, (S.η.smulRight S.ξ) (b i)⟫ =
        ∑ i, ⟪S.ξ, b i⟫ * ⟪b i, S.ξ⟫ := Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.smulRight_apply, real_inner_smul_right, S.inner_ξ_left]
    rw [hsum]
    simpa only [real_inner_comm (b _) S.ξ, S.inner_ξ_ξ] using b.sum_inner_mul_inner S.ξ S.ξ
  rw [← S.trace_jacobiOp, heq, map_add, map_smul, map_smul, map_sub, LinearMap.trace_id, hrank1]
  simp only [smul_eq_mul]

/-- When $\mathrm{tr}(h) = 0$, $\mathrm{Ric}(\xi, \xi) = \kappa(\dim L - 1)$. -/
theorem metricRicci_ξ_ξ_of_isKappaMuSpace {S : AlmostContactMetric L} {κ μ : ℝ}
    (h : S.IsKappaMuSpace κ μ) (htr : LinearMap.trace ℝ L S.hOp = 0) :
    metricRicci S.ξ S.ξ = κ * ((Module.finrank ℝ L : ℝ) - 1) := by
  rw [metricRicci_ξ_ξ_eq_of_isKappaMuSpace h, htr, mul_zero, add_zero]

theorem inner_metricLeviCivita_ξ_sub_swap (S : AlmostContactMetric L) (X Y : L) :
    ⟪metricLeviCivita X S.ξ, Y⟫ - ⟪metricLeviCivita Y S.ξ, X⟫ = 2 * S.dEta X Y := by
  have h1 := two_mul_inner_metricLeviCivita X S.ξ Y
  have h2 := two_mul_inner_metricLeviCivita Y S.ξ X
  rw [← lie_skew X S.ξ, ← lie_skew Y X, inner_neg_left, inner_neg_left, S.inner_ξ_right] at h1
  rw [← lie_skew Y S.ξ, inner_neg_left, S.inner_ξ_right] at h2
  have hde : -S.η ⁅X, Y⁆ = 2 * S.dEta X Y := (S.two_mul_dEta X Y).symm
  linarith

private theorem structural_of_dEta_dPhi {S : AlmostContactMetric L} {c : ℝ}
    (hd : ∀ X : L, S.dEta S.ξ X = 0)
    (hdp : ∀ X Y : L, -3 * S.dPhi S.ξ X Y = c * ⟪X, S.φ Y⟫) :
    S.hOp.IsSymmetric ∧
      (∀ X Y : L, ⟪metricLeviCivita X S.ξ, Y⟫ =
        ⟪(-c / 2) • (X - S.η X • S.ξ) - S.φ (S.hOp X), Y⟫ + S.dEta X Y) ∧
      (∀ X Y : L, 2 * ⟪S.covDerivPhi S.ξ X, Y⟫ =
        2 * (S.dEta (S.φ X) Y + S.dEta X (S.φ Y))) := by
  have hηbr (Z : L) : ⟪⁅S.ξ, Z⁆, S.ξ⟫ = 0 := by
    have h0 := S.two_mul_dEta S.ξ Z; rw [hd Z, mul_zero] at h0; rw [S.inner_ξ_right]; linarith
  have hpair (X Y : L) :
      ⟪⁅S.ξ, X⁆, S.φ Y⟫ - ⟪⁅S.ξ, Y⁆, S.φ X⟫ = c * ⟪X, S.φ Y⟫ := by
    rw [← S.three_dPhi_ξ, hdp]
  have hpair_φφ (X Y : L) :
      ⟪⁅S.ξ, S.φ X⁆, Y⟫ - ⟪⁅S.ξ, S.φ Y⁆, X⟫ = -c * ⟪X, S.φ Y⟫ := by
    have h := hpair (S.φ X) (S.φ Y)
    rw [S.φ_apply_φ, S.φ_apply_φ, inner_add_right, inner_neg_right, real_inner_smul_right,
      hηbr, mul_zero, add_zero, inner_add_right, inner_neg_right, real_inner_smul_right,
      hηbr, mul_zero, add_zero, inner_add_right, inner_neg_right, real_inner_smul_right,
      S.inner_ξ_right, S.η_φ, mul_zero, add_zero, S.inner_φ_left] at h
    linarith
  refine ⟨fun X Y ↦ ?_, fun X Y ↦ ?_, fun X Y ↦ ?_⟩
  · have h1 := S.koszul_hOp_symm_aux X Y; have h2 := S.koszul_hOp_symm_aux Y X
    have h3 := hpair X Y; have h4 := hpair_φφ X Y; rw [real_inner_comm] at h2; linarith
  · have hk := two_mul_inner_metricLeviCivita X S.ξ Y
    rw [← lie_skew X S.ξ, inner_neg_left, ← lie_skew Y X, inner_neg_left,
      S.inner_ξ_right] at hk
    have hde : -S.η ⁅X, Y⁆ = 2 * S.dEta X Y := (S.two_mul_dEta X Y).symm
    have hφh : 2 * ⟪S.φ (S.hOp X), Y⟫ =
        -(⟪⁅S.ξ, S.φ X⁆, S.φ Y⟫ - ⟪⁅S.ξ, X⁆, Y⟫) := by
      have h := S.koszul_hOp_symm_aux X (S.φ Y)
      rw [S.φ_apply_φ, inner_add_right, inner_neg_right, real_inner_smul_right, hηbr, mul_zero,
        add_zero] at h
      rw [S.inner_φ_left]; linarith
    have hbr : ⟪⁅S.ξ, S.φ X⁆, S.φ Y⟫ + ⟪⁅S.ξ, Y⁆, X⟫ =
        c * (⟪X, Y⟫ - S.η X * S.η Y) := by
      have h := hpair (S.φ X) Y
      rw [S.φ_apply_φ, inner_add_right, inner_neg_right, real_inner_smul_right, hηbr, mul_zero,
        add_zero, S.inner_φ_φ] at h
      linarith
    have hproj : ⟪(-c / 2) • (X - S.η X • S.ξ), Y⟫ =
        (-c / 2) * (⟪X, Y⟫ - S.η X * S.η Y) := by
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, S.inner_ξ_left]
    rw [inner_sub_left, hproj]; linarith
  · rw [covDerivPhi_def, inner_sub_left, S.inner_φ_left]
    have h1 := two_mul_inner_metricLeviCivita S.ξ (S.φ X) Y
    have h2 := two_mul_inner_metricLeviCivita S.ξ X (S.φ Y)
    rw [← lie_skew Y S.ξ, inner_neg_left] at h1
    rw [← lie_skew (S.φ Y) S.ξ, inner_neg_left] at h2
    have hd1 : -⟪⁅S.φ X, Y⁆, S.ξ⟫ = 2 * S.dEta (S.φ X) Y := by
      rw [S.inner_ξ_right, S.two_mul_dEta]
    have hd2 : -⟪⁅X, S.φ Y⁆, S.ξ⟫ = 2 * S.dEta X (S.φ Y) := by
      rw [S.inner_ξ_right, S.two_mul_dEta]
    have h3 := hpair X Y; have h4 := hpair_φφ X Y; linarith

private theorem of_dEta_zero_dPhi_ξ {S : AlmostContactMetric L} {c : ℝ}
    (hd : ∀ X Y : L, S.dEta X Y = 0)
    (hdp : ∀ X Y : L, -3 * S.dPhi S.ξ X Y = c * ⟪X, S.φ Y⟫) :
    S.hOp.IsSymmetric ∧
      (∀ X : L, metricLeviCivita X S.ξ = (-c / 2) • (X - S.η X • S.ξ) - S.φ (S.hOp X)) ∧
      (∀ X : L, S.covDerivPhi S.ξ X = 0) := by
  have haux := structural_of_dEta_dPhi (hd S.ξ) hdp
  refine ⟨haux.1, fun X ↦ ext_inner_right ℝ fun Y ↦ ?_,
    fun X ↦ ext_inner_right ℝ fun Y ↦ ?_⟩
  · rw [haux.2.1 X Y, hd X Y, add_zero]
  · have h0 := haux.2.2 X Y; rw [hd, hd, add_zero, mul_zero] at h0; rw [inner_zero_left]; linarith

theorem IsContactMetric.isSymmetric_hOp {S : AlmostContactMetric L} (h : S.IsContactMetric) :
    S.hOp.IsSymmetric :=
  (structural_of_dEta_dPhi (c := 0) h.dEta_ξ fun X Y ↦ by rw [h.dPhi_eq_zero]; ring).1

theorem IsContactMetric.metricLeviCivita_ξ {S : AlmostContactMetric L} (h : S.IsContactMetric)
    (X : L) : metricLeviCivita X S.ξ = -S.φ X - S.φ (S.hOp X) := by
  have haux := (structural_of_dEta_dPhi (c := 0) h.dEta_ξ fun A B ↦ by
    rw [h.dPhi_eq_zero]; ring).2.1
  refine ext_inner_right ℝ fun Y ↦ ?_
  rw [haux X Y, h X Y, fundamentalForm_def, S.inner_φ_right]
  simp only [neg_zero, zero_div, zero_smul, zero_sub, inner_sub_left, inner_neg_left]; ring

theorem IsContactMetric.covDerivPhi_ξ {S : AlmostContactMetric L} (h : S.IsContactMetric)
    (X : L) : S.covDerivPhi S.ξ X = 0 := by
  have haux := (structural_of_dEta_dPhi (c := 0) h.dEta_ξ fun A B ↦ by
    rw [h.dPhi_eq_zero]; ring).2.2
  refine ext_inner_right ℝ fun Y ↦ ?_
  have h0 := haux X Y
  rw [h (S.φ X) Y, h X (S.φ Y), fundamentalForm_def, fundamentalForm_def, S.inner_φ_φ,
    S.φ_apply_φ, inner_add_right, inner_neg_right, real_inner_smul_right, S.inner_ξ_right] at h0
  rw [inner_zero_left]; linarith

theorem IsAlmostCosymplectic.isSymmetric_hOp {S : AlmostContactMetric L}
    (h : S.IsAlmostCosymplectic) : S.hOp.IsSymmetric :=
  (of_dEta_zero_dPhi_ξ (c := 0) h.1 fun X Y ↦ by rw [h.2]; ring).1

theorem IsAlmostCosymplectic.metricLeviCivita_ξ {S : AlmostContactMetric L}
    (h : S.IsAlmostCosymplectic) (X : L) : metricLeviCivita X S.ξ = -S.φ (S.hOp X) := by
  have h0 := (of_dEta_zero_dPhi_ξ (c := 0) h.1 fun X Y ↦ by rw [h.2]; ring).2.1 X
  simpa only [neg_zero, zero_div, zero_smul, zero_sub] using h0

theorem IsAlmostCosymplectic.covDerivPhi_ξ {S : AlmostContactMetric L}
    (h : S.IsAlmostCosymplectic) (X : L) : S.covDerivPhi S.ξ X = 0 :=
  (of_dEta_zero_dPhi_ξ (c := 0) h.1 fun X Y ↦ by rw [h.2]; ring).2.2 X

omit [FiniteDimensional ℝ L] in
private theorem almostKenmotsu_dPhi_ξ {S : AlmostContactMetric L} (h : S.IsAlmostKenmotsu)
    (X Y : L) : -3 * S.dPhi S.ξ X Y = -2 * ⟪X, S.φ Y⟫ := by
  rw [h.2, etaWedgePhi_def, S.η_ξ, one_mul, S.fundamentalForm_ξ_right, S.fundamentalForm_ξ_left,
    mul_zero, mul_zero, add_zero, add_zero, fundamentalForm_def]; ring

theorem IsAlmostKenmotsu.isSymmetric_hOp {S : AlmostContactMetric L} (h : S.IsAlmostKenmotsu) :
    S.hOp.IsSymmetric := (of_dEta_zero_dPhi_ξ (c := -2) h.1 (almostKenmotsu_dPhi_ξ h)).1

theorem IsAlmostKenmotsu.metricLeviCivita_ξ {S : AlmostContactMetric L} (h : S.IsAlmostKenmotsu)
    (X : L) : metricLeviCivita X S.ξ = (X - S.η X • S.ξ) - S.φ (S.hOp X) := by
  have h0 := (of_dEta_zero_dPhi_ξ (c := -2) h.1 (almostKenmotsu_dPhi_ξ h)).2.1 X
  rwa [show -(-2 : ℝ) / 2 = 1 by norm_num, one_smul] at h0

theorem IsAlmostKenmotsu.covDerivPhi_ξ {S : AlmostContactMetric L} (h : S.IsAlmostKenmotsu)
    (X : L) : S.covDerivPhi S.ξ X = 0 :=
  (of_dEta_zero_dPhi_ξ (c := -2) h.1 (almostKenmotsu_dPhi_ξ h)).2.2 X

theorem jacobiOp_eq_covDerivEnd_shapeOp {S : AlmostContactMetric L}
    (hgeo : metricLeviCivita S.ξ S.ξ = 0) (X : L) :
    S.jacobiOp X = covDerivEnd S.shapeOp S.ξ X - S.shapeOp (S.shapeOp X) := by
  rw [jacobiOp_apply, metricCurvature_def, hgeo, metricLeviCivita_zero_right, zero_sub,
    ← lie_skew X S.ξ, metricLeviCivita_neg_left, sub_neg_eq_add,
    ← metricLeviCivita_sub_swap S.ξ X, metricLeviCivita_sub_left, covDerivEnd_apply,
    shapeOp_apply, shapeOp_apply, shapeOp_apply, metricLeviCivita_neg_right,
    metricLeviCivita_neg_left]; abel

theorem lieDerivEnd_ξ_eq_covDerivEnd (S : AlmostContactMetric L) (T : L →ₗ[ℝ] L) (X : L) :
    lieDerivEnd S.ξ T X = covDerivEnd T S.ξ X + S.shapeOp (T X) - T (S.shapeOp X) := by
  rw [lieDerivEnd_apply, ← metricLeviCivita_sub_swap S.ξ (T X),
    ← metricLeviCivita_sub_swap S.ξ X, map_sub, covDerivEnd_apply, shapeOp_apply,
    shapeOp_apply, map_neg]; abel

private theorem φ_covDerivEnd_φ_hOp_φ {S : AlmostContactMetric L}
    (hanti : ∀ X : L, S.hOp (S.φ X) = -S.φ (S.hOp X))
    (hηh : ∀ X : L, S.η (S.hOp X) = 0)
    (hcovφ : ∀ X : L, S.covDerivPhi S.ξ X = 0) (X : L) :
    covDerivEnd (S.φ.comp S.hOp) S.ξ (S.φ X) = covDerivEnd S.hOp S.ξ X ∧
      S.φ (covDerivEnd (S.φ.comp S.hOp) S.ξ (S.φ X)) =
        covDerivEnd (S.φ.comp S.hOp) S.ξ X := by
  have hcomm (Y : L) : metricLeviCivita S.ξ (S.φ Y) = S.φ (metricLeviCivita S.ξ Y) :=
    sub_eq_zero.mp (hcovφ Y)
  have hφhφ (Y : L) : S.φ (S.hOp (S.φ Y)) = S.hOp Y := by
    rw [hanti Y, map_neg, S.φ_apply_φ, hηh Y, zero_smul, add_zero, neg_neg]
  have h1 : covDerivEnd (S.φ.comp S.hOp) S.ξ (S.φ X) = covDerivEnd S.hOp S.ξ X := by
    simp only [covDerivEnd_apply, LinearMap.comp_apply, hφhφ, hcomm]
  refine ⟨h1, ?_⟩
  rw [h1, covDerivEnd_apply, covDerivEnd_apply, LinearMap.comp_apply, map_sub, hcomm]; rfl

private theorem isKappaMuSpace_jacobiOp_identities {S : AlmostContactMetric L} {κ μ : ℝ}
    (hkm : S.IsKappaMuSpace κ μ) (hanti : ∀ X : L, S.hOp (S.φ X) = -S.φ (S.hOp X))
    (hηh : ∀ X : L, S.η (S.hOp X) = 0) (X : L) :
    S.jacobiOp X - S.φ (S.jacobiOp (S.φ X)) = (2 * κ) • (X - S.η X • S.ξ) ∧
      S.jacobiOp X + S.φ (S.jacobiOp (S.φ X)) = (2 * μ) • S.hOp X := by
  have hφh : S.φ (S.hOp (S.φ X)) = S.hOp X := by
    rw [hanti X, map_neg, S.φ_apply_φ, hηh X, zero_smul, add_zero, neg_neg]
  have hφj : S.φ (S.jacobiOp (S.φ X)) = (-κ) • (X - S.η X • S.ξ) + μ • S.hOp X := by
    rw [hkm.jacobiOp_apply (S.φ X), S.η_φ, zero_smul, sub_zero, map_add, map_smul, map_smul,
      S.φ_apply_φ, hφh, neg_smul,
      show -X + S.η X • S.ξ = -(X - S.η X • S.ξ) by abel, smul_neg]
  rw [hkm.jacobiOp_apply X, hφj]
  refine ⟨?_, ?_⟩ <;> [rw [show 2 * κ = κ + κ by ring, add_smul, neg_smul];
    rw [show 2 * μ = μ + μ by ring, add_smul, neg_smul]] <;> abel

private theorem hOp_sq_of_jacobiOp {S : AlmostContactMetric L} {κ μ d e : ℝ}
    (hkm : S.IsKappaMuSpace κ μ) (hanti : ∀ X : L, S.hOp (S.φ X) = -S.φ (S.hOp X))
    (hηh : ∀ X : L, S.η (S.hOp X) = 0) (hcovφ : ∀ X : L, S.covDerivPhi S.ξ X = 0)
    (hj : ∀ Y : L, S.jacobiOp Y = covDerivEnd (S.φ.comp S.hOp) S.ξ Y +
      d • (Y - S.η Y • S.ξ) + e • S.φ (S.hOp Y) - S.hOp (S.hOp Y))
    (X : L) : S.hOp (S.hOp X) = (d - κ) • (X - S.η X • S.ξ) := by
  have hφhφ : S.φ (S.hOp (S.φ X)) = S.hOp X := by
    rw [hanti X, map_neg, S.φ_apply_φ, hηh X, zero_smul, add_zero, neg_neg]
  have hφh2 : S.φ (S.hOp (S.hOp (S.φ X))) = -S.hOp (S.hOp X) := by
    rw [hanti X, map_neg, hanti (S.hOp X), neg_neg, S.φ_apply_φ,
      hηh (S.hOp X), zero_smul, add_zero]
  have hφj : S.φ (S.jacobiOp (S.φ X)) = covDerivEnd (S.φ.comp S.hOp) S.ξ X -
      d • (X - S.η X • S.ξ) + e • S.φ (S.hOp X) + S.hOp (S.hOp X) := by
    rw [hj (S.φ X), S.η_φ, zero_smul, sub_zero, map_sub, map_add, map_add, map_smul, map_smul,
      (φ_covDerivEnd_φ_hOp_φ hanti hηh hcovφ X).2, S.φ_apply_φ, hφhφ, hφh2,
      show -X + S.η X • S.ξ = -(X - S.η X • S.ξ) by abel, smul_neg]
    abel
  have hsub2 := (isKappaMuSpace_jacobiOp_identities hkm hanti hηh X).1
  rw [show S.jacobiOp X - S.φ (S.jacobiOp (S.φ X)) =
    (2 : ℝ) • (d • (X - S.η X • S.ξ) - S.hOp (S.hOp X)) by
      rw [hj X, hφj, two_smul]; abel] at hsub2
  have h2 : (2 : ℝ) • S.hOp (S.hOp X) = (2 : ℝ) • ((d - κ) • (X - S.η X • S.ξ)) := by
    rw [smul_sub, smul_smul] at hsub2
    rw [smul_smul, show 2 * (d - κ) = 2 * d - 2 * κ by ring, sub_smul]
    exact eq_sub_of_add_eq' (eq_of_sub_eq_zero (by rw [← hsub2]; abel))
  exact smul_right_injective L (by norm_num : (2 : ℝ) ≠ 0) h2

/-- On a contact metric $(\kappa, \mu)$-Lie algebra, $h^2(X) = (1 - \kappa)(X - \eta(X)\xi)$. -/
theorem IsContactMetric.hOp_sq_of_isKappaMuSpace {S : AlmostContactMetric L} {κ μ : ℝ}
    (hc : S.IsContactMetric) (hkm : S.IsKappaMuSpace κ μ) (X : L) :
    S.hOp (S.hOp X) = (1 - κ) • (X - S.η X • S.ξ) := by
  have hgeo : metricLeviCivita S.ξ S.ξ = 0 := by
    rw [hc.metricLeviCivita_ξ, S.φ_ξ, S.hOp_ξ, map_zero, neg_zero, sub_zero]
  have hA : S.shapeOp = S.φ + S.φ.comp S.hOp := by
    ext Y; simp only [shapeOp_apply, hc.metricLeviCivita_ξ, LinearMap.add_apply,
      LinearMap.comp_apply]; abel
  refine hOp_sq_of_jacobiOp (d := 1) (e := 0) hkm hc.hOp_φ hc.η_hOp hc.covDerivPhi_ξ
    (fun Y ↦ ?_) X
  rw [jacobiOp_eq_covDerivEnd_shapeOp hgeo Y]
  have hcovA : covDerivEnd S.shapeOp S.ξ Y = covDerivEnd (S.φ.comp S.hOp) S.ξ Y := by
    simp only [covDerivEnd_apply, hA, LinearMap.add_apply, metricLeviCivita_add_right]
    rw [sub_eq_zero.mp (hc.covDerivPhi_ξ Y)]; abel
  have hAsq : S.shapeOp (S.shapeOp Y) = -(Y - S.η Y • S.ξ) + S.hOp (S.hOp Y) := by
    rw [hA]; simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, hc.hOp_φ, map_neg,
      S.φ_apply_φ, hc.η_hOp, zero_smul, add_zero]; abel
  rw [hcovA, hAsq, one_smul, zero_smul, add_zero]; abel

/-- **Blair--Koufogiorgos--Papantoniou bound**: $\kappa \le 1$ on contact metric $(\kappa, \mu)$
with $\dim L > 1$. -/
theorem IsContactMetric.kappa_le_one_of_isKappaMuSpace {S : AlmostContactMetric L} {κ μ : ℝ}
    (hc : S.IsContactMetric) (hkm : S.IsKappaMuSpace κ μ)
    (hdim : 1 < Module.finrank ℝ L) : κ ≤ 1 := by
  linarith [nonneg_of_isSymmetric_hOp_sq hc.isSymmetric_hOp
    (hc.hOp_sq_of_isKappaMuSpace hkm) (S.exists_φ_ne_zero_of_one_lt_finrank hdim)]

theorem IsContactMetric.kappa_eq_one_iff_hOp_eq_zero {S : AlmostContactMetric L} {κ μ : ℝ}
    (hc : S.IsContactMetric) (hkm : S.IsKappaMuSpace κ μ)
    (hdim : 1 < Module.finrank ℝ L) : κ = 1 ↔ S.hOp = 0 := by
  rw [← eq_zero_iff_hOp_sq hc.isSymmetric_hOp (hc.hOp_sq_of_isKappaMuSpace hkm)
    (S.exists_φ_ne_zero_of_one_lt_finrank hdim), sub_eq_zero, eq_comm]

private theorem almostCosymplectic_jacobiOp {S : AlmostContactMetric L}
    (hac : S.IsAlmostCosymplectic) (Y : L) :
    S.jacobiOp Y = covDerivEnd (S.φ.comp S.hOp) S.ξ Y - S.hOp (S.hOp Y) := by
  have hgeo : metricLeviCivita S.ξ S.ξ = 0 := by
    rw [hac.metricLeviCivita_ξ, S.hOp_ξ, map_zero, neg_zero]
  have hA : S.shapeOp = S.φ.comp S.hOp := by
    ext Z; simp only [shapeOp_apply, hac.metricLeviCivita_ξ, neg_neg, LinearMap.comp_apply]
  rw [jacobiOp_eq_covDerivEnd_shapeOp hgeo Y, hA]
  simp only [LinearMap.comp_apply, hac.hOp_φ, map_neg, S.φ_apply_φ, hac.η_hOp,
    zero_smul, add_zero, neg_neg]

/-- On an almost cosymplectic $(\kappa, \mu)$-Lie algebra, $h^2(X) = -\kappa(X - \eta(X)\xi)$. -/
theorem IsAlmostCosymplectic.hOp_sq_of_isKappaMuSpace {S : AlmostContactMetric L} {κ μ : ℝ}
    (hac : S.IsAlmostCosymplectic) (hkm : S.IsKappaMuSpace κ μ) (X : L) :
    S.hOp (S.hOp X) = (-κ) • (X - S.η X • S.ξ) := by
  simpa only [zero_sub] using
    hOp_sq_of_jacobiOp (d := 0) (e := 0) hkm hac.hOp_φ hac.η_hOp hac.covDerivPhi_ξ (fun Y ↦ by
      rw [almostCosymplectic_jacobiOp hac Y, zero_smul, add_zero, zero_smul, add_zero]) X

/-- **Dacko--Olszak bound**: $\kappa \le 0$ on almost cosymplectic $(\kappa, \mu)$
with $\dim L > 1$. -/
theorem IsAlmostCosymplectic.kappa_le_zero_of_isKappaMuSpace {S : AlmostContactMetric L}
    {κ μ : ℝ} (hac : S.IsAlmostCosymplectic) (hkm : S.IsKappaMuSpace κ μ)
    (hdim : 1 < Module.finrank ℝ L) : κ ≤ 0 := by
  linarith [nonneg_of_isSymmetric_hOp_sq hac.isSymmetric_hOp
    (hac.hOp_sq_of_isKappaMuSpace hkm) (S.exists_φ_ne_zero_of_one_lt_finrank hdim)]

theorem IsAlmostCosymplectic.kappa_eq_zero_iff_hOp_eq_zero {S : AlmostContactMetric L}
    {κ μ : ℝ} (hac : S.IsAlmostCosymplectic) (hkm : S.IsKappaMuSpace κ μ)
    (hdim : 1 < Module.finrank ℝ L) : κ = 0 ↔ S.hOp = 0 := by
  rw [← eq_zero_iff_hOp_sq hac.isSymmetric_hOp (hac.hOp_sq_of_isKappaMuSpace hkm)
    (S.exists_φ_ne_zero_of_one_lt_finrank hdim), neg_eq_zero]

/-- **Dacko--Olszak system**: every almost cosymplectic $(\kappa, \mu)$-Lie algebra satisfies
$\mathcal{L}_\xi \varphi = 2h$, $\mathcal{L}_\xi h = -2\kappa\varphi - \mu\varphi h$,
$\mathcal{L}_\xi(\varphi h) = \mu h$. -/
theorem IsAlmostCosymplectic.satisfiesDackoOlszakSystem_of_isKappaMuSpace
    {S : AlmostContactMetric L} {κ μ : ℝ}
    (hac : S.IsAlmostCosymplectic) (hkm : S.IsKappaMuSpace κ μ) :
    S.SatisfiesDackoOlszakSystem κ μ := by
  have hA : S.shapeOp = S.φ.comp S.hOp := by
    ext Y; simp only [shapeOp_apply, hac.metricLeviCivita_ξ, neg_neg, LinearMap.comp_apply]
  have hcov_φh (X : L) : covDerivEnd (S.φ.comp S.hOp) S.ξ X = μ • S.hOp X := by
    have hj := almostCosymplectic_jacobiOp hac
    have hφj : S.φ (S.jacobiOp (S.φ X)) =
        covDerivEnd (S.φ.comp S.hOp) S.ξ X + S.hOp (S.hOp X) := by
      rw [hj (S.φ X), map_sub,
        (φ_covDerivEnd_φ_hOp_φ hac.hOp_φ hac.η_hOp hac.covDerivPhi_ξ X).2, hac.hOp_φ X,
        map_neg, hac.hOp_φ (S.hOp X), neg_neg, S.φ_apply_φ, hac.η_hOp, zero_smul, add_zero,
        sub_neg_eq_add]
    have hadd2 := (isKappaMuSpace_jacobiOp_identities hkm hac.hOp_φ hac.η_hOp X).2
    rw [show S.jacobiOp X + S.φ (S.jacobiOp (S.φ X)) =
      (2 : ℝ) • covDerivEnd (S.φ.comp S.hOp) S.ξ X by rw [hj X, hφj, two_smul]; abel,
      mul_smul] at hadd2
    exact smul_right_injective L (by norm_num : (2 : ℝ) ≠ 0) hadd2
  refine ⟨S.lieDerivEnd_ξ_φ, ?_, ?_⟩
  · ext X
    have hφc := (φ_covDerivEnd_φ_hOp_φ hac.hOp_φ hac.η_hOp hac.covDerivPhi_ξ X).1
    rw [S.lieDerivEnd_ξ_eq_covDerivEnd S.hOp X, ← hφc, hcov_φh (S.φ X), hac.hOp_φ X, hA,
      LinearMap.comp_apply, LinearMap.comp_apply, hac.hOp_φ (S.hOp X),
      hac.hOp_sq_of_isKappaMuSpace hkm X]
    have hφproj : S.φ (X - S.η X • S.ξ) = S.φ X := by
      rw [map_sub, map_smul, S.φ_ξ, smul_zero, sub_zero]
    rw [map_smul, hφproj]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply]; module
  · ext X
    rw [S.lieDerivEnd_ξ_eq_covDerivEnd (S.φ.comp S.hOp) X, hA, hcov_φh X, add_sub_cancel_right]
    rfl

/-- On an almost Kenmotsu $(\kappa, \mu)$-Lie algebra, $h^2(X) = -(1 + \kappa)(X - \eta(X)\xi)$. -/
theorem IsAlmostKenmotsu.hOp_sq_of_isKappaMuSpace {S : AlmostContactMetric L} {κ μ : ℝ}
    (hak : S.IsAlmostKenmotsu) (hkm : S.IsKappaMuSpace κ μ) (X : L) :
    S.hOp (S.hOp X) = (-(1 + κ)) • (X - S.η X • S.ξ) := by
  have hgeo : metricLeviCivita S.ξ S.ξ = 0 := by
    rw [hak.metricLeviCivita_ξ, S.η_ξ, one_smul, sub_self, S.hOp_ξ, map_zero, sub_zero]
  let P : L →ₗ[ℝ] L := LinearMap.id - S.η.smulRight S.ξ
  have hP (Y : L) : P Y = Y - S.η Y • S.ξ := rfl
  have hA : S.shapeOp = -P + S.φ.comp S.hOp := by
    ext Y; simp only [shapeOp_apply, hak.metricLeviCivita_ξ, LinearMap.add_apply,
      LinearMap.neg_apply, hP, LinearMap.comp_apply]; abel
  have hη_lc (Y : L) : S.η (metricLeviCivita S.ξ Y) = 0 := by
    rw [← S.inner_ξ_right]
    have h0 := inner_metricLeviCivita_add S.ξ Y S.ξ
    rw [hgeo, inner_zero_right, add_zero] at h0; exact h0
  rw [show -(1 + κ) = -1 - κ by ring]
  refine hOp_sq_of_jacobiOp (d := -1) (e := 2) hkm hak.hOp_φ hak.η_hOp hak.covDerivPhi_ξ
    (fun Y ↦ ?_) X
  have hcovA : covDerivEnd S.shapeOp S.ξ Y = covDerivEnd (S.φ.comp S.hOp) S.ξ Y := by
    have hp : metricLeviCivita S.ξ (P Y) - P (metricLeviCivita S.ξ Y) = 0 := by
      simp only [hP, metricLeviCivita_sub_right, metricLeviCivita_smul_right, hgeo, smul_zero,
        sub_zero, hη_lc, zero_smul, sub_self]
    simp only [covDerivEnd_apply, hA, LinearMap.add_apply, LinearMap.neg_apply,
      metricLeviCivita_add_right, metricLeviCivita_neg_right]
    rw [sub_eq_zero.mp hp]; abel
  have hPP : P (P Y) = P Y := by
    rw [hP, hP, map_sub, map_smul, S.η_ξ, smul_eq_mul, mul_one, sub_self, zero_smul, sub_zero]
  have hPφh : P (S.φ (S.hOp Y)) = S.φ (S.hOp Y) := by rw [hP, S.η_φ, zero_smul, sub_zero]
  have hφP : S.hOp (P Y) = S.hOp Y := by
    rw [hP, map_sub, map_smul, S.hOp_ξ, smul_zero, sub_zero]
  have hAsq :
      S.shapeOp (S.shapeOp Y) = P Y - (2 : ℝ) • S.φ (S.hOp Y) + S.hOp (S.hOp Y) := by
    rw [hA]
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, map_add, map_neg,
      hPP, hPφh, hφP, hak.hOp_φ, S.φ_apply_φ, hak.η_hOp, zero_smul, add_zero, neg_neg,
      two_smul]
    abel
  rw [jacobiOp_eq_covDerivEnd_shapeOp hgeo Y, hcovA, hAsq, neg_one_smul, hP Y]; abel

/-- On an almost Kenmotsu $(\kappa, \mu)$-Lie algebra of dimension $> 1$, $\kappa \le -1$. -/
theorem IsAlmostKenmotsu.kappa_le_neg_one_of_isKappaMuSpace {S : AlmostContactMetric L}
    {κ μ : ℝ} (hak : S.IsAlmostKenmotsu) (hkm : S.IsKappaMuSpace κ μ)
    (hdim : 1 < Module.finrank ℝ L) : κ ≤ -1 := by
  linarith [nonneg_of_isSymmetric_hOp_sq hak.isSymmetric_hOp
    (hak.hOp_sq_of_isKappaMuSpace hkm) (S.exists_φ_ne_zero_of_one_lt_finrank hdim)]

end Curvature

/-! ### Canonical 3D Bridge to `IsMilnorBasis` and `Milnor3` -/

section MilnorBridge

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

/-- Canonical almost contact metric structure induced by an orthonormal basis $(e_0, e_1, e_2)$:
$\xi = e_0$, $\eta(x) = \langle e_0, x \rangle$, $\varphi e_0 = 0$, $\varphi e_1 = e_2$,
$\varphi e_2 = -e_1$. -/
def ofOrthonormalBasis (e : OrthonormalBasis (Fin 3) ℝ L) : AlmostContactMetric L where
  φ :=
    { toFun := fun x ↦ ⟪e 1, x⟫ • e 2 - ⟪e 2, x⟫ • e 1
      map_add' := fun x y ↦ by simp only [inner_add_right, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul] }
  ξ := e 0
  η :=
    { toFun := fun x ↦ ⟪e 0, x⟫
      map_add' := fun x y ↦ inner_add_right (e 0) x y
      map_smul' := fun c x ↦ by simp only [real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  η_ξ := e.inner_eq_one 0
  φ_apply_φ x := by
    have hx : x = ⟪e 0, x⟫ • e 0 + ⟪e 1, x⟫ • e 1 + ⟪e 2, x⟫ • e 2 := by
      simpa only [Fin.sum_univ_three] using (e.sum_repr' x).symm
    have h1 : ⟪e 1, ⟪e 1, x⟫ • e 2 - ⟪e 2, x⟫ • e 1⟫ = -⟪e 2, x⟫ := by
      simp [inner_sub_right, real_inner_smul_right, e.inner_eq_ite]
    have h2 : ⟪e 2, ⟪e 1, x⟫ • e 2 - ⟪e 2, x⟫ • e 1⟫ = ⟪e 1, x⟫ := by
      simp [inner_sub_right, real_inner_smul_right, e.inner_eq_ite]
    change ⟪e 1, ⟪e 1, x⟫ • e 2 - ⟪e 2, x⟫ • e 1⟫ • e 2 -
        ⟪e 2, ⟪e 1, x⟫ • e 2 - ⟪e 2, x⟫ • e 1⟫ • e 1 = -x + ⟪e 0, x⟫ • e 0
    rw [h1, h2]
    have hrhs : -x + ⟪e 0, x⟫ • e 0 = -⟪e 2, x⟫ • e 2 - ⟪e 1, x⟫ • e 1 := by
      conv_lhs => arg 1; arg 1; rw [hx]
      module
    exact hrhs.symm
  inner_φ_φ u v := by
    have hinner := e.sum_inner_mul_inner u v
    rw [Fin.sum_univ_three] at hinner
    change ⟪⟪e 1, u⟫ • e 2 - ⟪e 2, u⟫ • e 1,
      ⟪e 1, v⟫ • e 2 - ⟪e 2, v⟫ • e 1⟫ = ⟪u, v⟫ - ⟪e 0, u⟫ * ⟪e 0, v⟫
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      e.inner_eq_ite]
    rw [← hinner]; simp only [real_inner_comm (e _)]; norm_num; ring

@[simp, grind =] theorem ofOrthonormalBasis_ξ (e : OrthonormalBasis (Fin 3) ℝ L) :
    (ofOrthonormalBasis e).ξ = e 0 := rfl
@[simp, grind =] theorem ofOrthonormalBasis_η_apply (e : OrthonormalBasis (Fin 3) ℝ L) (x : L) :
    (ofOrthonormalBasis e).η x = ⟪e 0, x⟫ := rfl
theorem ofOrthonormalBasis_φ_apply (e : OrthonormalBasis (Fin 3) ℝ L) (x : L) :
    (ofOrthonormalBasis e).φ x = ⟪e 1, x⟫ • e 2 - ⟪e 2, x⟫ • e 1 := rfl
@[simp] theorem ofOrthonormalBasis_φ_zero (e : OrthonormalBasis (Fin 3) ℝ L) :
    (ofOrthonormalBasis e).φ (e 0) = 0 := (ofOrthonormalBasis e).φ_ξ
@[simp] theorem ofOrthonormalBasis_φ_one (e : OrthonormalBasis (Fin 3) ℝ L) :
    (ofOrthonormalBasis e).φ (e 1) = e 2 := by simp [ofOrthonormalBasis_φ_apply, e.inner_eq_ite]
@[simp] theorem ofOrthonormalBasis_φ_two (e : OrthonormalBasis (Fin 3) ℝ L) :
    (ofOrthonormalBasis e).φ (e 2) = -e 1 := by simp [ofOrthonormalBasis_φ_apply, e.inner_eq_ite]

section IsMilnorBasisFormulas

variable {e : OrthonormalBasis (Fin 3) ℝ L} {l₁ l₂ l₃ : ℝ}

theorem ofOrthonormalBasis_dEta (h : IsMilnorBasis e l₁ l₂ l₃) (X Y : L) :
    (ofOrthonormalBasis e).dEta X Y =
      -(l₁ / 2) * (⟪e 1, X⟫ * ⟪e 2, Y⟫ - ⟪e 2, X⟫ * ⟪e 1, Y⟫) := by
  conv_lhs => rw [← e.sum_repr' X, ← e.sum_repr' Y]
  simp only [Fin.sum_univ_three, dEta_def, ofOrthonormalBasis_η_apply, add_lie, lie_add, smul_lie,
    lie_smul, lie_self, smul_zero, add_zero, zero_add, h.lie_zero_one, h.lie_zero_two,
    h.lie_one_zero, h.lie_one_two, h.lie_two_zero, h.lie_two_one, map_add, map_smul,
    e.inner_eq_ite]
  norm_num; ring

theorem ofOrthonormalBasis_fundamentalForm (e : OrthonormalBasis (Fin 3) ℝ L) (X Y : L) :
    (ofOrthonormalBasis e).fundamentalForm X Y =
      -(⟪e 1, X⟫ * ⟪e 2, Y⟫ - ⟪e 2, X⟫ * ⟪e 1, Y⟫) := by
  rw [fundamentalForm_def, ofOrthonormalBasis_φ_apply, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm X (e 2), real_inner_comm X (e 1)]; ring

theorem ofOrthonormalBasis_dPhi (h : IsMilnorBasis e l₁ l₂ l₃) (X Y Z : L) :
    (ofOrthonormalBasis e).dPhi X Y Z = 0 := by
  have hΦ (A B C : L) : (ofOrthonormalBasis e).fundamentalForm ⁅A, B⁆ C =
      -l₂ * (⟪e 2, A⟫ * ⟪e 0, B⟫ - ⟪e 0, A⟫ * ⟪e 2, B⟫) * ⟪e 2, C⟫ +
        l₃ * (⟪e 0, A⟫ * ⟪e 1, B⟫ - ⟪e 1, A⟫ * ⟪e 0, B⟫) * ⟪e 1, C⟫ := by
    rw [ofOrthonormalBasis_fundamentalForm]
    have hbr : ⁅A, B⁆ =
        (l₁ * (⟪e 1, A⟫ * ⟪e 2, B⟫ - ⟪e 2, A⟫ * ⟪e 1, B⟫)) • e 0 +
        (l₂ * (⟪e 2, A⟫ * ⟪e 0, B⟫ - ⟪e 0, A⟫ * ⟪e 2, B⟫)) • e 1 +
        (l₃ * (⟪e 0, A⟫ * ⟪e 1, B⟫ - ⟪e 1, A⟫ * ⟪e 0, B⟫)) • e 2 := by
      conv_lhs => rw [← e.sum_repr' A, ← e.sum_repr' B]
      simp only [Fin.sum_univ_three, add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero,
        add_zero, zero_add, h.lie_zero_one, h.lie_zero_two, h.lie_one_zero, h.lie_one_two,
        h.lie_two_zero, h.lie_two_one, smul_smul]; module
    rw [hbr]; simp only [inner_add_right, real_inner_smul_right, e.inner_eq_ite]; norm_num; ring
  rw [dPhi_def, hΦ X Y Z, hΦ Y Z X, hΦ Z X Y]; ring

theorem ofOrthonormalBasis_hOp_apply (h : IsMilnorBasis e l₁ l₂ l₃) (X : L) :
    (ofOrthonormalBasis e).hOp X =
      ((l₃ - l₂) / 2) • (⟪e 1, X⟫ • e 1 - ⟪e 2, X⟫ • e 2) := by
  conv_lhs => rw [← e.sum_repr' X]
  simp only [Fin.sum_univ_three, map_add, map_smul, hOp_apply, ofOrthonormalBasis_ξ,
    ofOrthonormalBasis_φ_zero, ofOrthonormalBasis_φ_one, ofOrthonormalBasis_φ_two, lie_self,
    lie_neg, lie_zero, h.lie_zero_one, h.lie_zero_two, map_neg, map_zero, sub_zero, smul_sub,
    smul_smul, neg_smul, sub_neg_eq_add, smul_zero, zero_add]; module

theorem ofOrthonormalBasis_hOp_one (h : IsMilnorBasis e l₁ l₂ l₃) :
    (ofOrthonormalBasis e).hOp (e 1) = ((l₃ - l₂) / 2) • e 1 := by
  rw [ofOrthonormalBasis_hOp_apply h]; simp [e.inner_eq_ite]

theorem ofOrthonormalBasis_hOp_two (h : IsMilnorBasis e l₁ l₂ l₃) :
    (ofOrthonormalBasis e).hOp (e 2) = ((l₂ - l₃) / 2) • e 2 := by
  rw [ofOrthonormalBasis_hOp_apply h]; simp [e.inner_eq_ite]; module

theorem ofOrthonormalBasis_normalityTensor (h : IsMilnorBasis e l₁ l₂ l₃) (X Y : L) :
    (ofOrthonormalBasis e).normalityTensor X Y =
      (l₂ - l₃) • ((⟪e 0, X⟫ * ⟪e 1, Y⟫ - ⟪e 1, X⟫ * ⟪e 0, Y⟫) • e 2 +
        (⟪e 0, X⟫ * ⟪e 2, Y⟫ - ⟪e 2, X⟫ * ⟪e 0, Y⟫) • e 1) := by
  have hn01 : (ofOrthonormalBasis e).normalityTensor (e 0) (e 1) = (l₂ - l₃) • e 2 := by
    rw [normalityTensor_def, nijenhuisTorsion_def, ofOrthonormalBasis_φ_zero,
      ofOrthonormalBasis_φ_one, zero_lie, zero_lie, zero_add, h.lie_zero_one, h.lie_zero_two]
    simp only [map_neg, map_smul, ofOrthonormalBasis_φ_two, ofOrthonormalBasis_φ_one,
      two_mul_dEta, h.lie_zero_one, ofOrthonormalBasis_η_apply,
      e.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2), add_zero]; module
  have hn02 : (ofOrthonormalBasis e).normalityTensor (e 0) (e 2) = (l₂ - l₃) • e 1 := by
    rw [normalityTensor_def, nijenhuisTorsion_def, ofOrthonormalBasis_φ_zero,
      ofOrthonormalBasis_φ_two, zero_lie, zero_lie, zero_add, h.lie_zero_two, lie_neg,
      h.lie_zero_one]
    simp only [map_neg, map_smul, ofOrthonormalBasis_φ_one, ofOrthonormalBasis_φ_two,
      two_mul_dEta, h.lie_zero_two, ofOrthonormalBasis_η_apply,
      e.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1), add_zero]; module
  have hn12 : (ofOrthonormalBasis e).normalityTensor (e 1) (e 2) = 0 := by
    rw [normalityTensor_def, nijenhuisTorsion_def, ofOrthonormalBasis_φ_one,
      ofOrthonormalBasis_φ_two, h.lie_one_two, lie_neg, h.lie_two_one, lie_self, lie_neg,
      lie_self]
    simp only [neg_zero, add_zero, map_zero, sub_zero, map_smul, ofOrthonormalBasis_φ_zero,
      smul_zero, zero_add, two_mul_dEta, h.lie_one_two, ofOrthonormalBasis_η_apply,
      ofOrthonormalBasis_ξ, e.inner_eq_one 0]; module
  have hn10 : (ofOrthonormalBasis e).normalityTensor (e 1) (e 0) = -(l₂ - l₃) • e 2 := by
    rw [normalityTensor_swap, hn01, neg_smul]
  have hn20 : (ofOrthonormalBasis e).normalityTensor (e 2) (e 0) = -(l₂ - l₃) • e 1 := by
    rw [normalityTensor_swap, hn02, neg_smul]
  have hn21 : (ofOrthonormalBasis e).normalityTensor (e 2) (e 1) = 0 := by
    rw [normalityTensor_swap, hn12, neg_zero]
  conv_lhs => rw [← e.sum_repr' X, ← e.sum_repr' Y]
  simp only [Fin.sum_univ_three, normalityTensor_add_left, normalityTensor_add_right,
    normalityTensor_smul_left, normalityTensor_smul_right, normalityTensor_self, smul_zero,
    add_zero, zero_add, hn01, hn02, hn12, hn10, hn20, hn21]; module

theorem ofOrthonormalBasis_isContactMetric_iff (h : IsMilnorBasis e l₁ l₂ l₃) :
    (ofOrthonormalBasis e).IsContactMetric ↔ l₁ = 2 := by
  refine ⟨fun hc ↦ ?_, fun hl X Y ↦ by
    rw [ofOrthonormalBasis_dEta h, ofOrthonormalBasis_fundamentalForm, hl]; ring⟩
  have h12 := hc (e 1) (e 2)
  rw [ofOrthonormalBasis_dEta h, ofOrthonormalBasis_fundamentalForm] at h12
  simp only [e.inner_eq_ite] at h12; norm_num at h12; linarith

theorem ofOrthonormalBasis_isAlmostCosymplectic_iff (h : IsMilnorBasis e l₁ l₂ l₃) :
    (ofOrthonormalBasis e).IsAlmostCosymplectic ↔ l₁ = 0 := by
  refine ⟨fun hac ↦ ?_, fun hl ↦ ⟨fun X Y ↦ by rw [ofOrthonormalBasis_dEta h, hl]; ring,
    ofOrthonormalBasis_dPhi h⟩⟩
  have h12 := hac.1 (e 1) (e 2)
  rw [ofOrthonormalBasis_dEta h] at h12; simp only [e.inner_eq_ite] at h12
  norm_num at h12; linarith

theorem ofOrthonormalBasis_isNormal_iff (h : IsMilnorBasis e l₁ l₂ l₃) :
    (ofOrthonormalBasis e).IsNormal ↔ l₂ = l₃ := by
  refine ⟨fun hn ↦ ?_, fun hl X Y ↦ by
    rw [ofOrthonormalBasis_normalityTensor h, hl, sub_self, zero_smul]⟩
  have h01 := hn (e 0) (e 1); rw [ofOrthonormalBasis_normalityTensor h] at h01
  simp only [e.inner_eq_ite] at h01; norm_num at h01
  exact sub_eq_zero.mp (h01.resolve_right fun hz ↦ by
    have := e.inner_eq_one 2; rw [hz, inner_zero_left] at this; linarith)

theorem ofOrthonormalBasis_not_isAlmostKenmotsu (h : IsMilnorBasis e l₁ l₂ l₃) :
    ¬ (ofOrthonormalBasis e).IsAlmostKenmotsu := by
  intro hak; have h012 := hak.2 (e 0) (e 1) (e 2)
  rw [ofOrthonormalBasis_dPhi h, etaWedgePhi_def, ofOrthonormalBasis_η_apply,
    ofOrthonormalBasis_η_apply, ofOrthonormalBasis_η_apply, ofOrthonormalBasis_fundamentalForm,
    ofOrthonormalBasis_fundamentalForm, ofOrthonormalBasis_fundamentalForm] at h012
  simp only [e.inner_eq_ite] at h012; norm_num at h012

/-- Every 3D unimodular metric Lie algebra equipped with `ofOrthonormalBasis e` is a
$(\kappa, \mu)$-space with $\kappa = (l_1^2 - (l_2 - l_3)^2) / 4$ and $\mu = l_1 - l_2 - l_3$. -/
theorem ofOrthonormalBasis_isKappaMuSpace [FiniteDimensional ℝ L]
    (h : IsMilnorBasis e l₁ l₂ l₃) :
    (ofOrthonormalBasis e).IsKappaMuSpace
      ((l₁ ^ 2 - (l₂ - l₃) ^ 2) / 4) (l₁ - l₂ - l₃) := by
  let c1 : ℝ := (l₁ ^ 2 - (l₂ - l₃) ^ 2) / 4 + (l₁ - l₂ - l₃) * ((l₃ - l₂) / 2)
  let c2 : ℝ := (l₁ ^ 2 - (l₂ - l₃) ^ 2) / 4 + (l₁ - l₂ - l₃) * ((l₂ - l₃) / 2)
  have hcheck1 : milnorMu l₁ l₂ l₃ 0 * milnorMu l₁ l₂ l₃ 2 +
      milnorMu l₁ l₂ l₃ 1 * milnorMu l₁ l₂ l₃ 2 -
      milnorMu l₁ l₂ l₃ 0 * milnorMu l₁ l₂ l₃ 1 = c1 := by
    simp only [c1, milnorMu_zero, milnorMu_one, milnorMu_two]; ring
  have hcheck2 : milnorMu l₁ l₂ l₃ 2 * milnorMu l₁ l₂ l₃ 1 +
      milnorMu l₁ l₂ l₃ 0 * milnorMu l₁ l₂ l₃ 1 -
      milnorMu l₁ l₂ l₃ 2 * milnorMu l₁ l₂ l₃ 0 = c2 := by
    simp only [c2, milnorMu_zero, milnorMu_one, milnorMu_two]; ring
  have hr10 : metricCurvature (e 1) (e 0) (e 0) = c1 • e 1 := by
    refine ext_inner_right ℝ fun z ↦ ?_; rw [← e.sum_repr' z, Fin.sum_univ_three]
    have hc (k : Fin 3) : ⟪metricCurvature (e 1) (e 0) (e 0), e k⟫ = ⟪c1 • e 1, e k⟫ := by
      fin_cases k
      · have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
        rw [h0, inner_metricCurvature_swap_right, real_inner_smul_left,
          e.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0), mul_zero]
        have := inner_metricCurvature_add (e 1) (e 0) (e 0) (e 0)
        rw [real_inner_comm (metricCurvature (e 1) (e 0) (e 0)) (e 0)] at this; linarith
      · have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
        rw [h1, real_inner_smul_left, e.inner_eq_one 1, mul_one, ← hcheck1]
        have hsec :
            ⟪metricCurvature (e 1) (e 0) (e 0), e 1⟫ = metricSectionalNum (e 0) (e 1) := by
          rw [← metricSectionalNum_comm (e 1) (e 0), metricSectionalNum_def]
        rw [hsec, h.metricSectionalNum_zero_one]
      · have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
        rw [h2, real_inner_smul_left, e.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2), mul_zero,
          inner_metricCurvature_swap_pairs,
          h.metricCurvature_eq_zero_of_distinct (by decide) (by decide) (by decide),
          inner_zero_left]
    simp only [inner_add_right, real_inner_smul_right, hc]
  have hr20 : metricCurvature (e 2) (e 0) (e 0) = c2 • e 2 := by
    rw [h.metricCurvature_two_zero_zero, hcheck2]
  have hr12 : metricCurvature (e 1) (e 2) (e 0) = 0 :=
    h.metricCurvature_eq_zero_of_distinct (by decide) (by decide) (by decide)
  have h00 : metricCurvature (e 0) (e 0) (e 0) = 0 := metricCurvature_self _ _
  have h11 : metricCurvature (e 1) (e 1) (e 0) = 0 := metricCurvature_self _ _
  have h22 : metricCurvature (e 2) (e 2) (e 0) = 0 := metricCurvature_self _ _
  have h01 : metricCurvature (e 0) (e 1) (e 0) = -metricCurvature (e 1) (e 0) (e 0) :=
    metricCurvature_swap (e 0) (e 1) (e 0)
  have h02 : metricCurvature (e 0) (e 2) (e 0) = -metricCurvature (e 2) (e 0) (e 0) :=
    metricCurvature_swap (e 0) (e 2) (e 0)
  have h21 : metricCurvature (e 2) (e 1) (e 0) = -metricCurvature (e 1) (e 2) (e 0) :=
    metricCurvature_swap (e 2) (e 1) (e 0)
  have hξ0 : (ofOrthonormalBasis e).hOp (e 0) = 0 := (ofOrthonormalBasis e).hOp_ξ
  have hbasis (i j : Fin 3) : metricCurvature (e i) (e j) (e 0) =
      ((l₁ ^ 2 - (l₂ - l₃) ^ 2) / 4) • (⟪e 0, e j⟫ • e i - ⟪e 0, e i⟫ • e j) +
      (l₁ - l₂ - l₃) • (⟪e 0, e j⟫ • (ofOrthonormalBasis e).hOp (e i) -
        ⟪e 0, e i⟫ • (ofOrthonormalBasis e).hOp (e j)) := by
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, h00, e.inner_eq_ite]; simp
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, h01, hr10, e.inner_eq_ite,
        ofOrthonormalBasis_hOp_one h, hξ0, c1]; norm_num; module
    · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, h02, hr20, e.inner_eq_ite,
        ofOrthonormalBasis_hOp_two h, hξ0, c2]; norm_num; module
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, hr10, e.inner_eq_ite,
        ofOrthonormalBasis_hOp_one h, hξ0, c1]; norm_num; module
    · simp only [Fin.mk_one, Fin.isValue, h11, e.inner_eq_ite]; simp
    · simp [hr12, e.inner_eq_ite]
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, hr20, e.inner_eq_ite,
        ofOrthonormalBasis_hOp_two h, hξ0, c2]; norm_num; module
    · simp [h21, hr12, e.inner_eq_ite]
    · simp only [Fin.reduceFinMk, Fin.isValue, h22, e.inner_eq_ite]; simp
  intro X Y
  have hbilin (A B₁ B₂ : L) : metricCurvature A (B₁ + B₂) (e 0) =
      metricCurvature A B₁ (e 0) + metricCurvature A B₂ (e 0) := by
    rw [metricCurvature_swap A (B₁ + B₂), metricCurvature_add_first, neg_add,
      ← metricCurvature_swap A B₁, ← metricCurvature_swap A B₂]
  have hsmul2 (c : ℝ) (A B : L) : metricCurvature A (c • B) (e 0) =
      c • metricCurvature A B (e 0) := by
    rw [metricCurvature_swap A (c • B), metricCurvature_smul_first, ← smul_neg,
      ← metricCurvature_swap A B]
  conv_lhs => rw [← e.sum_repr' X, ← e.sum_repr' Y]
  change metricCurvature (∑ i : Fin 3, ⟪e i, X⟫ • e i)
    (∑ j : Fin 3, ⟪e j, Y⟫ • e j) (e 0) = _
  simp only [Fin.sum_univ_three, metricCurvature_add_first, metricCurvature_smul_first, hbilin,
    hsmul2, hbasis]
  conv_rhs => rw [← e.sum_repr' X, ← e.sum_repr' Y]
  simp only [Fin.sum_univ_three, ofOrthonormalBasis_η_apply, e.inner_eq_ite, map_add, map_smul,
    ofOrthonormalBasis_hOp_one h, ofOrthonormalBasis_hOp_two h, hξ0, smul_zero, zero_add]
  module

end IsMilnorBasisFormulas
end MilnorBridge
end AlmostContactMetric

/-! ### Standard `Milnor3` Almost Contact Metric Structure and `[Nontrivial]` Witnesses -/

section Milnor3Witnesses

/-- Canonical almost contact metric structure on `Milnor3 l₁ l₂ l₃`. -/
def milnorAlmostContact (l₁ l₂ l₃ : ℝ) : AlmostContactMetric (Milnor3 l₁ l₂ l₃) :=
  AlmostContactMetric.ofOrthonormalBasis (Milnor3.orthonormalBasis l₁ l₂ l₃)

@[simp, grind =]
theorem Milnor3.inner_orthonormalBasis_left (l₁ l₂ l₃ : ℝ) (i : Fin 3)
    (x : Milnor3 l₁ l₂ l₃) :
    ⟪Milnor3.orthonormalBasis l₁ l₂ l₃ i, x⟫ = x.toEuclidean i := by
  change ⟪(Milnor3.orthonormalBasis l₁ l₂ l₃ i).toEuclidean, x.toEuclidean⟫ =
    x.toEuclidean i
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp

@[simp, grind =]
theorem milnorAlmostContact_η_apply (l₁ l₂ l₃ : ℝ) (x : Milnor3 l₁ l₂ l₃) :
    (milnorAlmostContact l₁ l₂ l₃).η x = x.toEuclidean 0 :=
  Milnor3.inner_orthonormalBasis_left l₁ l₂ l₃ 0 x

@[simp, grind =]
theorem milnorAlmostContact_ξ (l₁ l₂ l₃ : ℝ) :
    (milnorAlmostContact l₁ l₂ l₃).ξ = Milnor3.orthonormalBasis l₁ l₂ l₃ 0 := rfl

theorem milnorAlmostContact_isContactMetric_iff (l₁ l₂ l₃ : ℝ) :
    (milnorAlmostContact l₁ l₂ l₃).IsContactMetric ↔ l₁ = 2 :=
  AlmostContactMetric.ofOrthonormalBasis_isContactMetric_iff (Milnor3.isMilnorBasis l₁ l₂ l₃)

theorem milnorAlmostContact_isAlmostCosymplectic_iff (l₁ l₂ l₃ : ℝ) :
    (milnorAlmostContact l₁ l₂ l₃).IsAlmostCosymplectic ↔ l₁ = 0 :=
  AlmostContactMetric.ofOrthonormalBasis_isAlmostCosymplectic_iff
    (Milnor3.isMilnorBasis l₁ l₂ l₃)

theorem milnorAlmostContact_isNormal_iff (l₁ l₂ l₃ : ℝ) :
    (milnorAlmostContact l₁ l₂ l₃).IsNormal ↔ l₂ = l₃ :=
  AlmostContactMetric.ofOrthonormalBasis_isNormal_iff (Milnor3.isMilnorBasis l₁ l₂ l₃)

theorem milnorAlmostContact_isSasakian_iff (l₁ l₂ l₃ : ℝ) :
    (milnorAlmostContact l₁ l₂ l₃).IsSasakian ↔ l₁ = 2 ∧ l₂ = l₃ := by
  rw [AlmostContactMetric.isSasakian_iff, milnorAlmostContact_isContactMetric_iff,
    milnorAlmostContact_isNormal_iff]

theorem milnorAlmostContact_isCosymplectic_iff (l₁ l₂ l₃ : ℝ) :
    (milnorAlmostContact l₁ l₂ l₃).IsCosymplectic ↔ l₁ = 0 ∧ l₂ = l₃ := by
  rw [AlmostContactMetric.isCosymplectic_iff, milnorAlmostContact_isAlmostCosymplectic_iff,
    milnorAlmostContact_isNormal_iff]

theorem milnorAlmostContact_isKappaMuSpace (l₁ l₂ l₃ : ℝ) :
    (milnorAlmostContact l₁ l₂ l₃).IsKappaMuSpace
      ((l₁ ^ 2 - (l₂ - l₃) ^ 2) / 4) (l₁ - l₂ - l₃) :=
  AlmostContactMetric.ofOrthonormalBasis_isKappaMuSpace (Milnor3.isMilnorBasis l₁ l₂ l₃)

/-- `[Nontrivial]` witness: `Milnor3 2 0 0` ($\mathrm{Nil}_3$) is Sasakian ($1$-nullity). -/
theorem milnorAlmostContact_nil3_isSasakian :
    (milnorAlmostContact 2 0 0).IsSasakian ∧
      ¬ (milnorAlmostContact 2 0 0).IsAlmostCosymplectic ∧
      (milnorAlmostContact 2 0 0).IsKappaNullitySpace 1 := by
  refine ⟨(milnorAlmostContact_isSasakian_iff 2 0 0).mpr ⟨rfl, rfl⟩, fun h ↦ by
    have h0 := (milnorAlmostContact_isAlmostCosymplectic_iff 2 0 0).mp h; norm_num at h0, ?_⟩
  have hh : (milnorAlmostContact 2 0 0).hOp = 0 := by
    ext x; rw [milnorAlmostContact, AlmostContactMetric.ofOrthonormalBasis_hOp_apply
      (Milnor3.isMilnorBasis 2 0 0)]; norm_num
  have hkm : (milnorAlmostContact 2 0 0).IsKappaMuSpace 1 2 := by
    simpa only [show ((2 : ℝ) ^ 2 - (0 - 0) ^ 2) / 4 = 1 by norm_num,
      show (2 : ℝ) - 0 - 0 = 2 by norm_num] using milnorAlmostContact_isKappaMuSpace 2 0 0
  exact (AlmostContactMetric.isKappaMuSpace_iff_of_hOp_eq_zero hh 1 2).mp hkm

/-- `[Nontrivial]` witness: `Milnor3 0 0 0` ($\mathbb{R}^3$) is cosymplectic, not contact metric. -/
theorem milnorAlmostContact_flat_isCosymplectic :
    (milnorAlmostContact 0 0 0).IsCosymplectic ∧
      ¬ (milnorAlmostContact 0 0 0).IsContactMetric ∧
      ¬ (milnorAlmostContact 0 0 0).IsAlmostKenmotsu :=
  ⟨(milnorAlmostContact_isCosymplectic_iff 0 0 0).mpr ⟨rfl, rfl⟩, fun h ↦ by
    have h0 := (milnorAlmostContact_isContactMetric_iff 0 0 0).mp h; norm_num at h0,
    AlmostContactMetric.ofOrthonormalBasis_not_isAlmostKenmotsu (Milnor3.isMilnorBasis 0 0 0)⟩

/-- `[Nontrivial]` witness: `Milnor3 2 (-1) 1` is non-Sasakian contact metric $(0, 2)$-space. -/
theorem milnorAlmostContact_sl2_isContactMetric :
    (milnorAlmostContact 2 (-1) 1).IsContactMetric ∧
      ¬ (milnorAlmostContact 2 (-1) 1).IsNormal ∧
      ¬ (milnorAlmostContact 2 (-1) 1).IsAlmostCosymplectic ∧
      (milnorAlmostContact 2 (-1) 1).IsKappaMuSpace 0 2 ∧
      boeckxInvariant 0 2 = 0 := by
  refine ⟨(milnorAlmostContact_isContactMetric_iff 2 (-1) 1).mpr rfl,
    fun h ↦ by have h0 := (milnorAlmostContact_isNormal_iff 2 (-1) 1).mp h; norm_num at h0,
    fun h ↦ by
      have h0 := (milnorAlmostContact_isAlmostCosymplectic_iff 2 (-1) 1).mp h; norm_num at h0,
    ?_, (boeckxInvariant_eq_zero_iff (by norm_num : (0 : ℝ) < 1)).mpr rfl⟩
  simpa only [show ((2 : ℝ) ^ 2 - (-1 - 1) ^ 2) / 4 = 0 by norm_num,
    show (2 : ℝ) - (-1) - 1 = 2 by norm_num] using milnorAlmostContact_isKappaMuSpace 2 (-1) 1

/-- `[Nontrivial]` witness: `Milnor3 0 (-1) 1` is non-cosymplectic almost cosymplectic $(-1, 0)$. -/
theorem milnorAlmostContact_e11_isAlmostCosymplectic :
    (milnorAlmostContact 0 (-1) 1).IsAlmostCosymplectic ∧
      ¬ (milnorAlmostContact 0 (-1) 1).IsNormal ∧
      (milnorAlmostContact 0 (-1) 1).IsKappaMuSpace (-1) 0 ∧
      (milnorAlmostContact 0 (-1) 1).SatisfiesDackoOlszakSystem (-1) 0 ∧
      dackoOlszakInvariant (-1) 0 = 0 := by
  have hac : (milnorAlmostContact 0 (-1) 1).IsAlmostCosymplectic :=
    (milnorAlmostContact_isAlmostCosymplectic_iff 0 (-1) 1).mpr rfl
  have hkm : (milnorAlmostContact 0 (-1) 1).IsKappaMuSpace (-1) 0 := by
    simpa only [show ((0 : ℝ) ^ 2 - (-1 - 1) ^ 2) / 4 = -1 by norm_num,
      show (0 : ℝ) - (-1) - 1 = 0 by norm_num] using milnorAlmostContact_isKappaMuSpace 0 (-1) 1
  exact ⟨hac,
    fun h ↦ by have h0 := (milnorAlmostContact_isNormal_iff 0 (-1) 1).mp h; norm_num at h0,
    hkm, hac.satisfiesDackoOlszakSystem_of_isKappaMuSpace hkm,
    (dackoOlszakInvariant_eq_zero_iff (by norm_num : (-1 : ℝ) < 0)).mpr rfl⟩

end Milnor3Witnesses
end LieAlgebra
