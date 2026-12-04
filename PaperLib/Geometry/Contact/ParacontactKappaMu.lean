module

public import PaperLib.Geometry.Contact.LieRinehartMetric
public import PaperLib.Geometry.Contact.ParacontactEigen

/-!
# Almost Paracontact Metric Geometry on Lie–Rinehart Algebras

General almost paracontact metric geometry directly over real Lie–Rinehart
algebras `(ℝ, A, L)`, extending `LieRinehartAlgebra.PseudoRiemannianMetric A L` without proxy
carriers. Covers both left-invariant structures on real Lie algebras (`A = ℝ`, `L = Trivial ℝ g`)
and smooth manifold fields (`A = C^∞⟮I, M; ℝ⟯`, `IsReduced` via `isReduced_contMDiffMap`).

## Main declarations

- `LieRinehartAlgebra.AlmostParacontactMetric`: structure extending `PseudoRiemannianMetric A L`
  with `(φ, ξ, η)`, `@[ext]`, unconditional `η_φ_ξ_sq`, and `[IsReduced A]` normal forms.
- `fundamentalForm`, `covDerivPhi`, `dEta`, `dPhi`, `etaWedgePhi`, `normalityTensor` (`N^(1)`),
  `normalityTwo` (`N^(2)`), `hOp` (`(1 / 2) L_ξ φ`), `hOp_φ_add_φ_hOp`, and `hOp_anticomm_iff`.
- Subclasses `IsNormal`, `IsParacontactMetric`, `IsAlmostParacosymplectic`,
  `IsAlmostParaKenmotsu`, `IsParaSasakian`, `IsParacosymplectic`; `jacobiReeb`, `IsKappaMuSpace`,
  `IsKappaNullitySpace`.
- **Proposition 8** (`two_mul_g_covDerivPhi`) in full Lie–Rinehart generality, plus
  `two_mul_g_conn_ξ_φ`, `g_conn_ξ_φ_of_dPhi_eq` (repaired coefficient `f`, not `f / 2`),
  `g_hOp_symm_of_dEta_dPhi`, and `conn_ξ_of_dEta_dPhi` with subclass specializations.
- 3D Artin frames: `IsArtinFramePair`, hyperbolic gauge `IsArtinFramePair.gauge` (`f : Aˣ`),
  Koszul builder `ofArtinFrame`, `dPhiScalar`, `isNormal_iff_dEta_ξ_and_hOp`,
  horizontal vanishing, and **Corollary 3** (`g_conn_ξ_φ`, `g_covDerivPhi_eq`, `(∇_X φ) Y`).
- Pointwise bridge `toTauCeti : TauCeti.ParacontactMetric L` (`A = ℝ`), supplying
  `exists_isArtinFramePair` and unconditional 3D Corollary 3 (`finrank ℝ L = 3`).
- `[Nontrivial]` witnesses: `flatParacosymplecticModel`, `paraKenmotsuModel` (refuting Erratum 8),
  and `sl2ParaSasakianModel` (refuting Erratum 1).

-:
  general almost paracontact metric Lie–Rinehart geometry underlying Section 2.2 (`L299–388`),
  Proposition 8 (`\label{cov:div:pfi}`, `L784–795`), Corollary 3 (`\label{cov:div:3}`,
  `L798–823`), and Sections 4.2–4.3 (`L825–831`, `L930–937`).
-/

public section

open scoped LieRinehartAlgebra

namespace LieRinehartAlgebra

/-! ### Rational-scalar helpers -/

private lemma two_mul_half_smul {A : Type*} [CommRing A] [Algebra ℝ A] (a : A) :
    (2 : A) * ((1 / 2 : ℝ) • a) = a := by
  rw [show (2 : A) = algebraMap ℝ A 2 from (map_ofNat _ 2).symm, ← Algebra.smul_def, smul_smul]
  norm_num

private lemma three_mul_third_smul {A : Type*} [CommRing A] [Algebra ℝ A] (a : A) :
    (3 : A) * ((1 / 3 : ℝ) • a) = a := by
  rw [show (3 : A) = algebraMap ℝ A 3 from (map_ofNat _ 3).symm, ← Algebra.smul_def, smul_smul]
  norm_num
private lemma two_smul_eq_two_rsmul {A L : Type*} [CommRing A] [Algebra ℝ A]
    [AddCommGroup L] [Module ℝ L] [Module A L] [IsScalarTower ℝ A L] (x : L) :
    (2 : A) • x = (2 : ℝ) • x := by
  rw [show (2 : A) = algebraMap ℝ A 2 from (map_ofNat _ 2).symm, algebraMap_smul]
private lemma cancel_two_vec {L : Type*} [AddCommGroup L] [Module ℝ L] {x y : L}
    (h : (2 : ℝ) • x = (2 : ℝ) • y) : x = y := by
  have := congrArg ((1 / 2 : ℝ) • ·) h; simpa [smul_smul] using this
private lemma cancel_three {A : Type*} [CommRing A] [Algebra ℝ A] {a : A}
    (h : (3 : A) * a = 0) : a = 0 := by
  have h1 := congrArg ((1 / 3 : ℝ) • ·) h
  rw [show (3 : A) * a = (3 : ℝ) • a by
      rw [show (3 : A) = algebraMap ℝ A 3 from (map_ofNat _ 3).symm, ← Algebra.smul_def],
    smul_smul, smul_zero] at h1
  simpa using h1

/-! ### `AlmostParacontactMetric` structure and core algebraic API -/

/-- An almost paracontact metric structure `(φ, ξ, η, g)` on a real Lie–Rinehart algebra
`(ℝ, A, L)`, extending `PseudoRiemannianMetric A L` by `(φ, ξ, η)` with `η ξ = 1`,
`φ² X = X - η X • ξ`, and `g (φ X) (φ Y) = -(g X Y) + η X * η Y`. -/
structure AlmostParacontactMetric (A L : Type*)
    [CommRing A] [Algebra ℝ A] [LieRing L] [LieAlgebra ℝ L]
    [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra ℝ A L]
    extends PseudoRiemannianMetric A L where
  /-- The `(1, 1)`-tensor field `φ : L →ₗ[A] L`. -/
  φ : L →ₗ[A] L
  /-- The characteristic (Reeb) vector field `ξ : L`. -/
  ξ : L
  /-- The contact `1`-form `η : L →ₗ[A] A`. -/
  η : L →ₗ[A] A
  /-- Normalization `η ξ = 1`. -/
  η_ξ : η ξ = 1
  /-- Paracontact involution `φ (φ X) = X - η X • ξ`. -/
  φ_sq : ∀ X : L, φ (φ X) = X - η X • ξ
  /-- Metric anti-unitarity `g (φ X) (φ Y) = -(g X Y) + η X * η Y`. -/
  g_φ_φ : ∀ X Y : L, g (φ X) (φ Y) = -(g X Y) + η X * η Y

namespace AlmostParacontactMetric

attribute [simp, grind =] AlmostParacontactMetric.η_ξ AlmostParacontactMetric.φ_sq
  AlmostParacontactMetric.g_φ_φ

section BasicAPI
variable {A L : Type*} [CommRing A] [Algebra ℝ A] [LieRing L] [LieAlgebra ℝ L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra ℝ A L]

/-- Two `AlmostParacontactMetric` structures with the same `(g, φ, ξ, η)` are equal. -/
@[ext] theorem ext {M₁ M₂ : AlmostParacontactMetric A L}
    (hg : M₁.g = M₂.g) (hφ : M₁.φ = M₂.φ) (hξ : M₁.ξ = M₂.ξ) (hη : M₁.η = M₂.η) :
    M₁ = M₂ := by
  have hm := PseudoRiemannianMetric.ext hg
  cases M₁; cases M₂; simp only [mk.injEq]; exact ⟨hm, hφ, hξ, hη⟩

variable (M : AlmostParacontactMetric A L)
private lemma η_smul_φ_ξ (X : L) : M.η X • M.φ M.ξ = M.η (M.φ X) • M.ξ := by
  have h1 : M.φ (M.φ (M.φ X)) = M.φ X - M.η X • M.φ M.ξ := by rw [M.φ_sq X, map_sub, map_smul]
  have h2 : M.φ (M.φ (M.φ X)) = M.φ X - M.η (M.φ X) • M.ξ := M.φ_sq (M.φ X)
  exact sub_right_inj.mp (h1.symm.trans h2)

/-- Unconditional nilpotence identity: `(η (φ ξ)) ^ 2 = 0` over any commutative `ℝ`-algebra `A`. -/
theorem η_φ_ξ_sq : M.η (M.φ M.ξ) ^ 2 = 0 := by
  have hξ : M.φ M.ξ = M.η (M.φ M.ξ) • M.ξ := by simpa [M.η_ξ] using M.η_smul_φ_ξ M.ξ
  have h0 : M.φ (M.φ M.ξ) = 0 := by rw [M.φ_sq, M.η_ξ, one_smul, sub_self]
  have hsq : M.η (M.φ (M.φ M.ξ)) = M.η (M.φ M.ξ) * M.η (M.φ M.ξ) := by
    conv_lhs => rw [hξ, map_smul, hξ, map_smul, map_smul, smul_eq_mul, smul_eq_mul, M.η_ξ, mul_one]
  rw [h0, map_zero, ← sq] at hsq; exact hsq.symm

section Reduced
variable [IsReduced A]
theorem η_φ_ξ : M.η (M.φ M.ξ) = 0 := eq_zero_of_pow_eq_zero M.η_φ_ξ_sq
@[simp, grind =] theorem φ_ξ : M.φ M.ξ = 0 := by
  simpa [M.η_ξ, M.η_φ_ξ] using M.η_smul_φ_ξ M.ξ
@[simp, grind =] theorem η_φ (X : L) : M.η (M.φ X) = 0 := by
  have h := congrArg M.η (M.η_smul_φ_ξ X); simpa [M.φ_ξ, M.η_ξ] using h.symm
theorem φ_φ_φ (X : L) : M.φ (M.φ (M.φ X)) = M.φ X := by simp
@[simp, grind =] theorem g_ξ_left (X : L) : M.g M.ξ X = M.η X := by
  have h := M.g_φ_φ M.ξ X
  simp only [M.φ_ξ, map_zero, LinearMap.zero_apply, M.η_ξ, one_mul] at h; linear_combination h
@[simp, grind =] theorem g_ξ_right (X : L) : M.g X M.ξ = M.η X := by rw [M.g_symm, M.g_ξ_left]
@[grind =] theorem g_ξ_ξ : M.g M.ξ M.ξ = 1 := by rw [M.g_ξ_left, M.η_ξ]
theorem g_φ_left (X Y : L) : M.g (M.φ X) Y = -M.g X (M.φ Y) := by
  have h := M.g_φ_φ (M.φ X) Y
  simp only [M.φ_sq, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    M.g_ξ_left, M.η_φ, smul_zero, sub_zero, zero_mul, add_zero] at h
  linear_combination h
theorem g_φ_right (X Y : L) : M.g X (M.φ Y) = -M.g (M.φ X) Y := by rw [M.g_φ_left, neg_neg]
@[simp, grind =] theorem g_φ_self (X : L) : M.g X (M.φ X) = 0 :=
  cancel_two <| by
    have h := M.g_φ_right X X; rw [M.g_symm (M.φ X) X] at h; linear_combination h
@[simp, grind =] theorem g_φ_self_left (X : L) : M.g (M.φ X) X = 0 := by
  rw [M.g_symm, M.g_φ_self]
theorem g_conn_ξ_ξ (X : L) : M.g (M.conn X M.ξ) M.ξ = 0 :=
  cancel_two <| by
    have hm := M.metric_compat X M.ξ M.ξ
    rw [M.g_ξ_ξ, show (1 : A) = algebraMap ℝ A 1 from (map_one _).symm, lie_algebraMap,
      M.g_symm M.ξ (M.conn X M.ξ)] at hm
    linear_combination -hm
@[simp, grind =] theorem η_conn_ξ (X : L) : M.η (M.conn X M.ξ) = 0 := by
  rw [← M.g_ξ_right, M.g_conn_ξ_ξ]
end Reduced

/-! #### Fundamental 2-form `Φ` and covariant derivative `∇φ` -/

/-- The fundamental `2`-form `Φ(X, Y) = g X (φ Y)`. -/
def fundamentalForm : L →ₗ[A] L →ₗ[A] A := M.g.compl₂ M.φ
theorem fundamentalForm_def : M.fundamentalForm = M.g.compl₂ M.φ := (rfl)
@[simp, grind =] theorem fundamentalForm_apply (X Y : L) :
    M.fundamentalForm X Y = M.g X (M.φ Y) := (rfl)

/-- Covariant derivative `(∇_X φ) Y = ∇_X (φ Y) - φ (∇_X Y)` via `covDerivEnd`. -/
def covDerivPhi (X : L) : L →ₗ[A] L := M.covDerivEnd X M.φ
theorem covDerivPhi_def (X Y : L) :
    M.covDerivPhi X Y = M.conn X (M.φ Y) - M.φ (M.conn X Y) := M.covDerivEnd_apply X M.φ Y
theorem covDerivPhi_add_left (X₁ X₂ Y : L) :
    M.covDerivPhi (X₁ + X₂) Y = M.covDerivPhi X₁ Y + M.covDerivPhi X₂ Y := by
  simp [covDerivPhi, PseudoRiemannianMetric.covDerivEnd_add_left]
theorem covDerivPhi_smul_left (a : A) (X Y : L) :
    M.covDerivPhi (a • X) Y = a • M.covDerivPhi X Y := by
  simp [covDerivPhi, PseudoRiemannianMetric.covDerivEnd_smul_left]

section FormReduced
variable [IsReduced A]
theorem fundamentalForm_skew (X Y : L) : M.fundamentalForm Y X = -M.fundamentalForm X Y := by
  simp only [fundamentalForm_apply, M.g_φ_right Y X, M.g_symm (M.φ Y) X]
@[grind =] theorem fundamentalForm_self (X : L) : M.fundamentalForm X X = 0 := M.g_φ_self X
@[grind =] theorem fundamentalForm_ξ_left (Y : L) : M.fundamentalForm M.ξ Y = 0 := by simp
@[grind =] theorem fundamentalForm_ξ_right (X : L) : M.fundamentalForm X M.ξ = 0 := by simp
theorem fundamentalForm_φ_φ (X Y : L) :
    M.fundamentalForm (M.φ X) (M.φ Y) = -M.fundamentalForm X Y := by
  simp only [fundamentalForm_apply, M.g_φ_φ, M.η_φ, mul_zero, add_zero]
theorem covDerivPhi_ξ (X : L) : M.covDerivPhi X M.ξ = -M.φ (M.conn X M.ξ) := by
  simp [covDerivPhi_def]
theorem g_covDerivPhi_ξ_left (X Z : L) :
    M.g (M.covDerivPhi X M.ξ) Z = M.g (M.conn X M.ξ) (M.φ Z) := by
  rw [M.covDerivPhi_ξ, map_neg, LinearMap.neg_apply, M.g_φ_left, neg_neg]
theorem g_covDerivPhi_skew (X Y Z : L) :
    M.g (M.covDerivPhi X Z) Y = -M.g (M.covDerivPhi X Y) Z := by
  have h1 := M.metric_compat X (M.φ Y) Z; have h2 := M.metric_compat X Y (M.φ Z)
  rw [M.g_φ_left Y Z, lie_neg] at h1
  have hsum : M.g (M.covDerivPhi X Y) Z + M.g (M.covDerivPhi X Z) Y = 0 := by
    simp only [covDerivPhi_def, map_sub, LinearMap.sub_apply, M.g_φ_left, sub_neg_eq_add]
    rw [M.g_symm (M.conn X (M.φ Z)) Y, M.g_symm (M.conn X Z) (M.φ Y)]
    linear_combination -(h1 + h2)
  exact eq_neg_of_add_eq_zero_right hsum
@[simp, grind =] theorem g_covDerivPhi_self (X Y : L) : M.g (M.covDerivPhi X Y) Y = 0 :=
  cancel_two <| by
    rw [two_mul, mul_zero]; exact eq_neg_iff_add_eq_zero.mp (M.g_covDerivPhi_skew X Y Y)
theorem g_covDerivPhi_ξ_right (X Y : L) :
    M.g (M.covDerivPhi X Y) M.ξ = -M.g (M.conn X M.ξ) (M.φ Y) := by
  rw [M.g_covDerivPhi_skew X M.ξ Y, M.g_covDerivPhi_ξ_left]
end FormReduced

/-! ### Exterior derivatives, normality tensors, and `h = (1 / 2) L_ξ φ` -/

/-- Exterior derivative `dη(X, Y) = (1 / 2) • (⁅X, η Y⁆ - ⁅Y, η X⁆ - η ⁅X, Y⁆)`. -/
noncomputable def dEta (X Y : L) : A := extDerivOne M.η X Y
theorem dEta_def (X Y : L) : M.dEta X Y = extDerivOne M.η X Y := (rfl)
theorem two_mul_dEta (X Y : L) :
    (2 : A) * M.dEta X Y = ⁅X, M.η Y⁆ - ⁅Y, M.η X⁆ - M.η ⁅X, Y⁆ := by
  rw [dEta_def, extDerivOne_def, two_mul_half_smul]
@[simp, grind =] theorem dEta_self (X : L) : M.dEta X X = 0 := extDerivOne_self M.η X
theorem dEta_skew (X Y : L) : M.dEta Y X = -M.dEta X Y := extDerivOne_skew M.η X Y
theorem dEta_add_left (X₁ X₂ Y : L) : M.dEta (X₁ + X₂) Y = M.dEta X₁ Y + M.dEta X₂ Y :=
  extDerivOne_add_left M.η X₁ X₂ Y
theorem dEta_add_right (X Y₁ Y₂ : L) : M.dEta X (Y₁ + Y₂) = M.dEta X Y₁ + M.dEta X Y₂ :=
  extDerivOne_add_right M.η X Y₁ Y₂
theorem dEta_smul_left (a : A) (X Y : L) : M.dEta (a • X) Y = a * M.dEta X Y :=
  extDerivOne_smul_left M.η a X Y
theorem dEta_smul_right (a : A) (X Y : L) : M.dEta X (a • Y) = a * M.dEta X Y :=
  extDerivOne_smul_right M.η a X Y
theorem two_mul_dEta_ξ (X : L) : (2 : A) * M.dEta M.ξ X = lieDerivForm M.ξ M.η X := by
  rw [M.two_mul_dEta, lieDerivForm_apply, M.η_ξ,
    show (1 : A) = algebraMap ℝ A 1 from (map_one _).symm, lie_algebraMap, sub_zero]

/-- Exterior derivative `dΦ(X, Y, Z)` (Kobayashi–Nomizu `1 / 3` convention). -/
noncomputable def dPhi (X Y Z : L) : A := extDerivTwo M.fundamentalForm X Y Z
theorem dPhi_def (X Y Z : L) : M.dPhi X Y Z = extDerivTwo M.fundamentalForm X Y Z := (rfl)
theorem three_mul_dPhi (X Y Z : L) :
    (3 : A) * M.dPhi X Y Z =
      ⁅X, M.fundamentalForm Y Z⁆ + ⁅Y, M.fundamentalForm Z X⁆ + ⁅Z, M.fundamentalForm X Y⁆ -
        M.fundamentalForm ⁅X, Y⁆ Z - M.fundamentalForm ⁅Y, Z⁆ X - M.fundamentalForm ⁅Z, X⁆ Y := by
  rw [dPhi_def, extDerivTwo_def, three_mul_third_smul]
theorem dPhi_cycle (X Y Z : L) : M.dPhi Y Z X = M.dPhi X Y Z :=
  extDerivTwo_cycle M.fundamentalForm X Y Z
theorem dPhi_add_first (X₁ X₂ Y Z : L) :
    M.dPhi (X₁ + X₂) Y Z = M.dPhi X₁ Y Z + M.dPhi X₂ Y Z :=
  extDerivTwo_add_first M.fundamentalForm X₁ X₂ Y Z
theorem dPhi_skew_first_second [IsReduced A] (X Y Z : L) : M.dPhi Y X Z = -M.dPhi X Y Z :=
  extDerivTwo_skew_first_second M.fundamentalForm M.fundamentalForm_skew X Y Z
@[simp, grind =] theorem dPhi_self_first_second [IsReduced A] (X Z : L) : M.dPhi X X Z = 0 :=
  extDerivTwo_self_first_second M.fundamentalForm M.fundamentalForm_skew X Z
theorem dPhi_smul_first [IsReduced A] (a : A) (X Y Z : L) :
    M.dPhi (a • X) Y Z = a * M.dPhi X Y Z :=
  extDerivTwo_smul_first M.fundamentalForm M.fundamentalForm_skew a X Y Z
theorem dPhi_smul_second [IsReduced A] (a : A) (X Y Z : L) :
    M.dPhi X (a • Y) Z = a * M.dPhi X Y Z :=
  extDerivTwo_smul_second M.fundamentalForm M.fundamentalForm_skew a X Y Z

/-- Wedge product `(η ∧ Φ)(X, Y, Z) = (1 / 3) • (η X * Φ Y Z + η Y * Φ Z X + η Z * Φ X Y)`. -/
noncomputable def etaWedgePhi (X Y Z : L) : A := wedgeOneTwo M.η M.fundamentalForm X Y Z
theorem etaWedgePhi_def (X Y Z : L) :
    M.etaWedgePhi X Y Z = wedgeOneTwo M.η M.fundamentalForm X Y Z := (rfl)
theorem three_mul_etaWedgePhi (X Y Z : L) :
    (3 : A) * M.etaWedgePhi X Y Z =
      M.η X * M.fundamentalForm Y Z + M.η Y * M.fundamentalForm Z X +
        M.η Z * M.fundamentalForm X Y := by
  rw [etaWedgePhi_def, wedgeOneTwo_def, three_mul_third_smul]
theorem etaWedgePhi_cycle (X Y Z : L) : M.etaWedgePhi Y Z X = M.etaWedgePhi X Y Z :=
  wedgeOneTwo_cycle M.η M.fundamentalForm X Y Z
theorem etaWedgePhi_skew_first_second [IsReduced A] (X Y Z : L) :
    M.etaWedgePhi Y X Z = -M.etaWedgePhi X Y Z :=
  wedgeOneTwo_skew_first_second M.η M.fundamentalForm M.fundamentalForm_skew X Y Z
theorem etaWedgePhi_smul_first (a : A) (X Y Z : L) :
    M.etaWedgePhi (a • X) Y Z = a * M.etaWedgePhi X Y Z :=
  wedgeOneTwo_smul_first M.η M.fundamentalForm a X Y Z
theorem etaWedgePhi_add_first (X₁ X₂ Y Z : L) :
    M.etaWedgePhi (X₁ + X₂) Y Z = M.etaWedgePhi X₁ Y Z + M.etaWedgePhi X₂ Y Z :=
  wedgeOneTwo_add_first M.η M.fundamentalForm X₁ X₂ Y Z

/-- Paracontact normality tensor `N^(1)(X, Y) = [φ, φ](X, Y) - 2 dη(X, Y) • ξ`. -/
noncomputable def normalityTensor (X Y : L) : L :=
  nijenhuisTorsion M.φ X Y - ((2 : A) * M.dEta X Y) • M.ξ
theorem normalityTensor_def (X Y : L) :
    M.normalityTensor X Y = nijenhuisTorsion M.φ X Y - ((2 : A) * M.dEta X Y) • M.ξ := (rfl)
@[simp, grind =] theorem normalityTensor_self (X : L) : M.normalityTensor X X = 0 := by
  simp [normalityTensor_def]
theorem normalityTensor_skew (X Y : L) : M.normalityTensor Y X = -M.normalityTensor X Y := by
  rw [normalityTensor_def, normalityTensor_def, nijenhuisTorsion_skew M.φ X Y, M.dEta_skew X Y,
    mul_neg, neg_smul]; abel
theorem normalityTensor_add_left (X₁ X₂ Y : L) :
    M.normalityTensor (X₁ + X₂) Y = M.normalityTensor X₁ Y + M.normalityTensor X₂ Y := by
  rw [normalityTensor_def, normalityTensor_def, normalityTensor_def, nijenhuisTorsion_add_left,
    M.dEta_add_left, mul_add, add_smul]; abel
theorem normalityTensor_add_right (X Y₁ Y₂ : L) :
    M.normalityTensor X (Y₁ + Y₂) = M.normalityTensor X Y₁ + M.normalityTensor X Y₂ := by
  rw [normalityTensor_def, normalityTensor_def, normalityTensor_def, nijenhuisTorsion_add_right,
    M.dEta_add_right, mul_add, add_smul]; abel
theorem normalityTensor_smul_left (a : A) (X Y : L) :
    M.normalityTensor (a • X) Y = a • M.normalityTensor X Y := by
  rw [normalityTensor_def, normalityTensor_def, nijenhuisTorsion_smul_left, M.dEta_smul_left,
    show (2 : A) * (a * M.dEta X Y) = a * ((2 : A) * M.dEta X Y) by ring, mul_smul, smul_sub]
theorem normalityTensor_smul_right (a : A) (X Y : L) :
    M.normalityTensor X (a • Y) = a • M.normalityTensor X Y := by
  rw [normalityTensor_def, normalityTensor_def, nijenhuisTorsion_smul_right, M.dEta_smul_right,
    show (2 : A) * (a * M.dEta X Y) = a * ((2 : A) * M.dEta X Y) by ring, mul_smul, smul_sub]

/-- Second normality tensor `N^(2)(X, Y) = (L_{φ X} η)(Y) - (L_{φ Y} η)(X)`. -/
def normalityTwo (X Y : L) : A := lieDerivForm (M.φ X) M.η Y - lieDerivForm (M.φ Y) M.η X
theorem normalityTwo_def (X Y : L) :
    M.normalityTwo X Y = lieDerivForm (M.φ X) M.η Y - lieDerivForm (M.φ Y) M.η X := (rfl)
@[simp, grind =] theorem normalityTwo_self (X : L) : M.normalityTwo X X = 0 := by
  simp [normalityTwo_def]
theorem normalityTwo_skew (X Y : L) : M.normalityTwo Y X = -M.normalityTwo X Y := by
  rw [normalityTwo_def, normalityTwo_def]; ring
theorem normalityTwo_eq_dEta [IsReduced A] (X Y : L) :
    M.normalityTwo X Y = (2 : A) * M.dEta (M.φ X) Y - (2 : A) * M.dEta (M.φ Y) X := by
  simp only [normalityTwo_def, lieDerivForm_apply, two_mul_dEta, M.η_φ, lie_zero, sub_zero]
theorem normalityTwo_add_left [IsReduced A] (X₁ X₂ Y : L) :
    M.normalityTwo (X₁ + X₂) Y = M.normalityTwo X₁ Y + M.normalityTwo X₂ Y := by
  simp only [M.normalityTwo_eq_dEta, map_add, M.dEta_add_left, M.dEta_add_right]; ring
theorem normalityTwo_add_right [IsReduced A] (X Y₁ Y₂ : L) :
    M.normalityTwo X (Y₁ + Y₂) = M.normalityTwo X Y₁ + M.normalityTwo X Y₂ := by
  simp only [M.normalityTwo_eq_dEta, map_add, M.dEta_add_left, M.dEta_add_right]; ring
theorem normalityTwo_smul_left [IsReduced A] (a : A) (X Y : L) :
    M.normalityTwo (a • X) Y = a * M.normalityTwo X Y := by
  simp only [M.normalityTwo_eq_dEta, map_smul, M.dEta_smul_left, M.dEta_smul_right]; ring
theorem normalityTwo_smul_right [IsReduced A] (a : A) (X Y : L) :
    M.normalityTwo X (a • Y) = a * M.normalityTwo X Y := by
  simp only [M.normalityTwo_eq_dEta, map_smul, M.dEta_smul_left, M.dEta_smul_right]; ring

/-- The canonical operator `h = (1 / 2) L_ξ φ : L →ₗ[A] L`. -/
noncomputable def hOp : L →ₗ[A] L := algebraMap ℝ A (1 / 2 : ℝ) • lieDerivEnd M.ξ M.φ
theorem hOp_def (X : L) : M.hOp X = (1 / 2 : ℝ) • (⁅M.ξ, M.φ X⁆ - M.φ ⁅M.ξ, X⁆) := by
  simp only [hOp, LinearMap.smul_apply, lieDerivEnd_apply, algebraMap_smul]
theorem two_smul_hOp (X : L) : (2 : A) • M.hOp X = ⁅M.ξ, M.φ X⁆ - M.φ ⁅M.ξ, X⁆ := by
  rw [two_smul_eq_two_rsmul, M.hOp_def, smul_smul]; norm_num
@[simp, grind =] theorem hOp_ξ [IsReduced A] : M.hOp M.ξ = 0 := by
  rw [M.hOp_def, M.φ_ξ, lie_zero, lie_self, map_zero, sub_self, smul_zero]

/-- Exact Lie-derivative identity `(h φ + φ h) X = -(1 / 2) • ((L_ξ η) X • ξ)`. -/
theorem hOp_φ_add_φ_hOp_eq_lieDerivForm (X : L) :
    M.hOp (M.φ X) + M.φ (M.hOp X) = (-(1 / 2 : ℝ)) • (lieDerivForm M.ξ M.η X • M.ξ) := by
  refine cancel_two_vec ?_
  have h1 : (2 : ℝ) • (M.hOp (M.φ X) + M.φ (M.hOp X)) = lieDerivEnd M.ξ (M.φ ∘ₗ M.φ) X := by
    rw [lieDerivEnd_comp, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      smul_add, ← two_smul_eq_two_rsmul (A := A), ← two_smul_eq_two_rsmul (A := A),
      M.two_smul_hOp, ← map_smul, M.two_smul_hOp, lieDerivEnd_apply, lieDerivEnd_apply]
  have h2 : lieDerivEnd M.ξ (M.φ ∘ₗ M.φ) X = -(lieDerivForm M.ξ M.η X • M.ξ) := by
    simp only [lieDerivEnd_apply, LinearMap.comp_apply, M.φ_sq, lie_sub,
      LieRinehartRing.leibniz_smul_right, lie_self, smul_zero, lieDerivForm_apply, sub_smul]
    abel
  rw [h1, h2, smul_smul, show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, neg_one_smul]

/-- Exact Kobayashi–Nomizu form: `h(φ X) + φ(h X) = -dη(ξ, X) • ξ`. -/
theorem hOp_φ_add_φ_hOp (X : L) : M.hOp (M.φ X) + M.φ (M.hOp X) = -M.dEta M.ξ X • M.ξ := by
  rw [M.hOp_φ_add_φ_hOp_eq_lieDerivForm, ← M.two_mul_dEta_ξ]
  refine cancel_two_vec ?_
  rw [smul_smul, show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, neg_one_smul,
    ← two_smul_eq_two_rsmul (A := A), neg_smul, smul_neg, smul_smul]

/-- `h` and `φ` anticommute iff `ξ ⌟ dη = 0`. -/
theorem hOp_anticomm_iff :
    (∀ X : L, M.hOp (M.φ X) + M.φ (M.hOp X) = 0) ↔ ∀ X : L, M.dEta M.ξ X = 0 := by
  refine ⟨fun h X ↦ ?_, fun h X ↦ by rw [M.hOp_φ_add_φ_hOp, h X, neg_zero, zero_smul]⟩
  have hX := congrArg M.η (h X)
  simpa [M.hOp_φ_add_φ_hOp, neg_smul, M.η_ξ] using hX
theorem η_hOp [IsReduced A] (X : L) : M.η (M.hOp X) = -M.dEta M.ξ (M.φ X) :=
  cancel_two <| by
    rw [← smul_eq_mul, ← map_smul, M.two_smul_hOp, map_sub, M.η_φ, sub_zero,
      mul_neg, M.two_mul_dEta_ξ, lieDerivForm_apply, M.η_φ, lie_zero, zero_sub, neg_neg]
theorem η_hOp_of_dEta_ξ [IsReduced A] (hd : ∀ X : L, M.dEta M.ξ X = 0) (X : L) :
    M.η (M.hOp X) = 0 := by rw [M.η_hOp, hd, neg_zero]
theorem normalityTensor_ξ_left [IsReduced A] (Z : L) :
    M.normalityTensor M.ξ Z = -((2 : A) • M.φ (M.hOp Z)) - ((2 : A) * M.dEta M.ξ Z) • M.ξ := by
  rw [normalityTensor_def, nijenhuisTorsion_def, M.φ_ξ, zero_lie, zero_lie, zero_add, add_zero,
    ← map_smul, M.two_smul_hOp, map_sub]; abel
theorem normalityTwo_ξ_left [IsReduced A] (Z : L) :
    M.normalityTwo M.ξ Z = -((2 : A) * M.η (M.hOp Z)) := by
  rw [M.normalityTwo_eq_dEta, M.φ_ξ, show M.dEta 0 Z = 0 by simpa using M.dEta_smul_left 0 0 Z,
    mul_zero, zero_sub, M.dEta_skew M.ξ (M.φ Z), mul_neg, neg_neg, M.η_hOp, mul_neg, neg_neg]

/-! ### Classical subclasses and generalized curvature nullity -/

/-- Normality condition `N^{(1)} = 0`. -/
def IsNormal : Prop := ∀ X Y : L, M.normalityTensor X Y = 0
theorem isNormal_iff : M.IsNormal ↔ ∀ X Y : L, M.normalityTensor X Y = 0 := Iff.rfl
/-- Paracontact metric condition `dη = Φ`. -/
def IsParacontactMetric : Prop := ∀ X Y : L, M.dEta X Y = M.fundamentalForm X Y
theorem isParacontactMetric_iff :
    M.IsParacontactMetric ↔ ∀ X Y : L, M.dEta X Y = M.fundamentalForm X Y := Iff.rfl
/-- Almost paracosymplectic condition `dη = 0` and `dΦ = 0`. -/
def IsAlmostParacosymplectic : Prop := (∀ X Y : L, M.dEta X Y = 0) ∧ ∀ X Y Z : L, M.dPhi X Y Z = 0
theorem isAlmostParacosymplectic_iff :
    M.IsAlmostParacosymplectic ↔
      (∀ X Y : L, M.dEta X Y = 0) ∧ ∀ X Y Z : L, M.dPhi X Y Z = 0 := Iff.rfl
/-- Almost para-Kenmotsu condition `dη = 0` and `dΦ = 2 η ∧ Φ`. -/
def IsAlmostParaKenmotsu : Prop :=
  (∀ X Y : L, M.dEta X Y = 0) ∧ ∀ X Y Z : L, M.dPhi X Y Z = 2 * M.etaWedgePhi X Y Z
theorem isAlmostParaKenmotsu_iff :
    M.IsAlmostParaKenmotsu ↔
      (∀ X Y : L, M.dEta X Y = 0) ∧ ∀ X Y Z : L, M.dPhi X Y Z = 2 * M.etaWedgePhi X Y Z := Iff.rfl
/-- Para-Sasakian condition: paracontact metric and normal. -/
def IsParaSasakian : Prop := M.IsParacontactMetric ∧ M.IsNormal
theorem isParaSasakian_iff : M.IsParaSasakian ↔ M.IsParacontactMetric ∧ M.IsNormal := Iff.rfl
/-- Paracosymplectic condition: almost paracosymplectic and normal. -/
def IsParacosymplectic : Prop := M.IsAlmostParacosymplectic ∧ M.IsNormal
theorem isParacosymplectic_iff :
    M.IsParacosymplectic ↔ M.IsAlmostParacosymplectic ∧ M.IsNormal := Iff.rfl

section SubclassProps
variable {M}
theorem IsNormal.dEta_ξ_left [IsReduced A] (hN : M.IsNormal) (X : L) : M.dEta M.ξ X = 0 :=
  cancel_two <| by
    have h0 := congrArg M.η (hN M.ξ X)
    rw [M.normalityTensor_ξ_left, map_sub, map_neg, map_smul, map_smul, M.η_φ,
      smul_zero, neg_zero, zero_sub, smul_eq_mul, M.η_ξ, mul_one, map_zero, neg_eq_zero] at h0
    simpa using h0
theorem IsNormal.hOp_eq_zero [IsReduced A] (hN : M.IsNormal) (X : L) : M.hOp X = 0 := by
  have h1 := hN M.ξ X
  rw [M.normalityTensor_ξ_left, hN.dEta_ξ_left X, mul_zero, zero_smul, sub_zero, neg_eq_zero] at h1
  have h2 : M.φ (M.hOp X) = 0 :=
    cancel_two_vec (by rw [← two_smul_eq_two_rsmul (A := A), h1, smul_zero])
  have h3 := congrArg M.φ h2
  rw [map_zero, M.φ_sq, M.η_hOp_of_dEta_ξ hN.dEta_ξ_left X, zero_smul, sub_zero] at h3
  exact h3
theorem IsNormal.hOp_anticomm [IsReduced A] (hN : M.IsNormal) (X : L) :
    M.hOp (M.φ X) + M.φ (M.hOp X) = 0 := M.hOp_anticomm_iff.mpr hN.dEta_ξ_left X
theorem IsParacontactMetric.dEta_ξ_left [IsReduced A] (hP : M.IsParacontactMetric) (X : L) :
    M.dEta M.ξ X = 0 := by rw [hP M.ξ X, M.fundamentalForm_ξ_left]
theorem IsParacontactMetric.hOp_anticomm [IsReduced A] (hP : M.IsParacontactMetric) (X : L) :
    M.hOp (M.φ X) + M.φ (M.hOp X) = 0 := M.hOp_anticomm_iff.mpr hP.dEta_ξ_left X
theorem IsParacontactMetric.dPhi_eq_zero (hP : M.IsParacontactMetric) (X Y Z : L) :
    M.dPhi X Y Z = 0 := by
  have hΦ : M.fundamentalForm = extDerivOneBilinear M.η :=
    LinearMap.ext fun U ↦ LinearMap.ext fun V ↦ by rw [extDerivOneBilinear_apply, ← hP U V]; rfl
  rw [dPhi_def, hΦ]; exact extDerivTwo_extDerivOne M.η X Y Z
theorem IsAlmostParacosymplectic.hOp_anticomm (hC : M.IsAlmostParacosymplectic) (X : L) :
    M.hOp (M.φ X) + M.φ (M.hOp X) = 0 := M.hOp_anticomm_iff.mpr (fun Y ↦ hC.1 M.ξ Y) X
theorem IsAlmostParaKenmotsu.hOp_anticomm (hK : M.IsAlmostParaKenmotsu) (X : L) :
    M.hOp (M.φ X) + M.φ (M.hOp X) = 0 := M.hOp_anticomm_iff.mpr (fun Y ↦ hK.1 M.ξ Y) X
theorem IsParaSasakian.hOp_eq_zero [IsReduced A] (hS : M.IsParaSasakian) (X : L) :
    M.hOp X = 0 := hS.2.hOp_eq_zero X
theorem IsParacosymplectic.hOp_eq_zero [IsReduced A] (hC : M.IsParacosymplectic) (X : L) :
    M.hOp X = 0 := hC.2.hOp_eq_zero X
end SubclassProps

/-- Reeb Jacobi operator `J_ξ X = R(X, ξ) ξ`. -/
def jacobiReeb (X : L) : L := M.riemann X M.ξ M.ξ
theorem jacobiReeb_def (X : L) : M.jacobiReeb X = M.riemann X M.ξ M.ξ := (rfl)
@[simp, grind =] theorem jacobiReeb_ξ : M.jacobiReeb M.ξ = 0 := M.riemann_self_left M.ξ M.ξ
theorem g_jacobiReeb_symm (X Y : L) : M.g (M.jacobiReeb X) Y = M.g X (M.jacobiReeb Y) := by
  rw [jacobiReeb_def, jacobiReeb_def, M.g_symm X, M.g_riemann_swap_pairs X M.ξ M.ξ Y,
    M.g_riemann_skew_left Y M.ξ X M.ξ, M.g_riemann_skew_right' Y M.ξ M.ξ X, neg_neg]
theorem η_jacobiReeb [IsReduced A] (X : L) : M.η (M.jacobiReeb X) = 0 := by
  rw [← M.g_ξ_right, jacobiReeb_def, M.g_riemann_self_right]

/-- Generalized `(κ, μ)`-nullity space:
`R(X, Y) ξ = κ • (η Y • X - η X • Y) + μ • (η Y • h X - η X • h Y)`. -/
def IsKappaMuSpace (κ μ : A) : Prop :=
  ∀ X Y : L,
    M.riemann X Y M.ξ = κ • (M.η Y • X - M.η X • Y) + μ • (M.η Y • M.hOp X - M.η X • M.hOp Y)
theorem isKappaMuSpace_iff (κ μ : A) :
    M.IsKappaMuSpace κ μ ↔ ∀ X Y : L,
      M.riemann X Y M.ξ =
        κ • (M.η Y • X - M.η X • Y) + μ • (M.η Y • M.hOp X - M.η X • M.hOp Y) := Iff.rfl
/-- `κ`-nullity condition `R(X, Y) ξ = κ (η(Y) X - η(X) Y)`. -/
def IsKappaNullitySpace (κ : A) : Prop :=
  ∀ X Y : L, M.riemann X Y M.ξ = κ • (M.η Y • X - M.η X • Y)
theorem isKappaNullitySpace_iff (κ : A) :
    M.IsKappaNullitySpace κ ↔ ∀ X Y : L, M.riemann X Y M.ξ = κ • (M.η Y • X - M.η X • Y) :=
  Iff.rfl
theorem isKappaNullitySpace_iff_isKappaMuSpace_zero (κ : A) :
    M.IsKappaNullitySpace κ ↔ M.IsKappaMuSpace κ 0 := by
  simp only [isKappaNullitySpace_iff, isKappaMuSpace_iff, zero_smul, add_zero]
theorem IsKappaMuSpace.jacobiReeb_eq [IsReduced A] {M : AlmostParacontactMetric A L} {κ μ : A}
    (hKM : M.IsKappaMuSpace κ μ) (X : L) :
    M.jacobiReeb X = κ • (X - M.η X • M.ξ) + μ • M.hOp X := by
  simpa [jacobiReeb_def, M.η_ξ, M.hOp_ξ] using hKM X M.ξ

/-! ### Proposition 8 (`\label{cov:div:pfi}`) and general-dimension consequences -/

section Prop8
variable [IsReduced A]
theorem two_mul_dEta_eq_g_conn_ξ (X Z : L) :
    (2 : A) * M.dEta X Z = M.g (M.conn X M.ξ) Z - M.g (M.conn Z M.ξ) X := by
  rw [M.two_mul_dEta, ← M.g_ξ_right Z, ← M.g_ξ_right X, ← M.g_ξ_right ⁅X, Z⁆,
    ← M.torsion_free X Z, map_sub, LinearMap.sub_apply,
    M.metric_compat X Z M.ξ, M.metric_compat Z X M.ξ,
    M.g_symm Z (M.conn X M.ξ), M.g_symm X (M.conn Z M.ξ)]; ring
theorem conn_ξ_ξ_of_dEta_ξ (hd : ∀ X : L, M.dEta M.ξ X = 0) : M.conn M.ξ M.ξ = 0 := by
  refine M.ext_g_left fun Z ↦ ?_
  have h := M.two_mul_dEta_eq_g_conn_ξ M.ξ Z
  rw [hd Z, mul_zero, M.g_conn_ξ_ξ Z, sub_zero] at h
  rw [map_zero, LinearMap.zero_apply]; exact h.symm

/-- General Lie–Rinehart covariant derivative identity for `φ`:
`2 g((∇_X φ) Y, Z) = -3 dΦ(X, φ Y, φ Z) - 3 dΦ(X, Y, Z) - g(N^(1)(Y, Z), φ X)`
`+ N^(2)(Y, Z) η(X) + 2 dη(φ Y, X) η(Z) - 2 dη(φ Z, X) η(Y)`. -/
theorem two_mul_g_covDerivPhi (X Y Z : L) :
    (2 : A) * M.g (M.covDerivPhi X Y) Z =
      -((3 : A) * M.dPhi X (M.φ Y) (M.φ Z)) - (3 : A) * M.dPhi X Y Z -
        M.g (M.normalityTensor Y Z) (M.φ X) + M.normalityTwo Y Z * M.η X +
        (2 : A) * M.dEta (M.φ Y) X * M.η Z - (2 : A) * M.dEta (M.φ Z) X * M.η Y := by
  have hlhs : (2 : A) * M.g (M.covDerivPhi X Y) Z =
      koszulRHS M.g X (M.φ Y) Z + koszulRHS M.g X Y (M.φ Z) := by
    rw [covDerivPhi_def, map_sub, LinearMap.sub_apply, M.g_φ_left (M.conn X Y) Z,
      sub_neg_eq_add, mul_add, M.two_mul_g_conn_eq_koszul, M.two_mul_g_conn_eq_koszul]
  rw [hlhs, koszulRHS_def, koszulRHS_def, M.three_mul_dPhi X (M.φ Y) (M.φ Z),
    M.three_mul_dPhi X Y Z, normalityTensor_def, nijenhuisTorsion_def, normalityTwo_def,
    lieDerivForm_apply, lieDerivForm_apply, M.two_mul_dEta (M.φ Y) X, M.two_mul_dEta (M.φ Z) X]
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, M.g_ξ_left, M.η_φ, mul_zero, sub_zero, lie_zero]
  have h1 : M.fundamentalForm (M.φ Y) (M.φ Z) = -M.g Y (M.φ Z) := M.fundamentalForm_φ_φ Y Z
  have h2 : M.fundamentalForm (M.φ Z) X = -M.g Z X + M.η Z * M.η X := by
    rw [fundamentalForm_apply, M.g_φ_φ]
  have h3 : M.fundamentalForm X (M.φ Y) = M.g X Y - M.η X * M.η Y := by
    rw [fundamentalForm_apply, M.φ_sq, map_sub, map_smul, smul_eq_mul, M.g_ξ_right]; ring
  have h4 : M.fundamentalForm ⁅X, M.φ Y⁆ (M.φ Z) =
      M.g ⁅X, M.φ Y⁆ Z - M.η Z * M.η ⁅X, M.φ Y⁆ := by
    rw [fundamentalForm_apply, M.φ_sq, map_sub, map_smul, smul_eq_mul, M.g_ξ_right]
  have h5 : M.fundamentalForm ⁅M.φ Z, X⁆ (M.φ Y) =
      -M.g ⁅X, M.φ Z⁆ Y + M.η Y * M.η ⁅X, M.φ Z⁆ := by
    rw [fundamentalForm_apply, M.φ_sq, map_sub, map_smul, smul_eq_mul, M.g_ξ_right,
      ← lie_skew (M.φ Z) X, map_neg, map_neg, LinearMap.neg_apply]; ring
  have h6 : M.g (M.φ (M.φ ⁅Y, Z⁆)) (M.φ X) = M.g ⁅Y, Z⁆ (M.φ X) := by
    rw [M.φ_sq, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      M.g_ξ_left, M.η_φ, mul_zero, sub_zero]
  have h7 : M.g (M.φ ⁅M.φ Y, Z⁆) (M.φ X) = -M.g ⁅M.φ Y, Z⁆ X + M.η ⁅M.φ Y, Z⁆ * M.η X :=
    M.g_φ_φ _ _
  have h8 : M.g (M.φ ⁅Y, M.φ Z⁆) (M.φ X) = -M.g ⁅Y, M.φ Z⁆ X + M.η ⁅Y, M.φ Z⁆ * M.η X :=
    M.g_φ_φ _ _
  have h9 : M.η ⁅M.φ Y, X⁆ = -M.η ⁅X, M.φ Y⁆ := by rw [← lie_skew (M.φ Y) X, map_neg]
  have h10 : M.η ⁅M.φ Z, X⁆ = -M.η ⁅X, M.φ Z⁆ := by rw [← lie_skew (M.φ Z) X, map_neg]
  have h11 : M.η ⁅Y, M.φ Z⁆ = -M.η ⁅M.φ Z, Y⁆ := by rw [← lie_skew Y (M.φ Z), map_neg]
  have h12 : M.g (M.φ Y) Z = -M.g Y (M.φ Z) := M.g_φ_left Y Z
  have h13 : M.g (M.φ Z) X = -M.g Z (M.φ X) := M.g_φ_left Z X
  have h14 : M.g ⁅X, Z⁆ (M.φ Y) = -M.g ⁅Z, X⁆ (M.φ Y) := by
    rw [← lie_skew X Z, map_neg, LinearMap.neg_apply]
  have h15 : M.g Z X = M.g X Z := M.g_symm Z X
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  simp only [fundamentalForm_apply, lie_neg, lie_add, lie_sub, LieRinehartRing.leibniz_mul_right,
    h15]
  ring

/-- Specialization of `two_mul_g_covDerivPhi` at `Y = ξ`:
`2 g(∇_X ξ, φ Z) = -3 dΦ(X, ξ, Z) + 2 dη(X, φ Z) - 2 g(X, h Z)`. -/
theorem two_mul_g_conn_ξ_φ (X Z : L) :
    (2 : A) * M.g (M.conn X M.ξ) (M.φ Z) =
      -((3 : A) * M.dPhi X M.ξ Z) + (2 : A) * M.dEta X (M.φ Z) - (2 : A) * M.g X (M.hOp Z) := by
  have h := M.two_mul_g_covDerivPhi X M.ξ Z
  rw [M.g_covDerivPhi_ξ_left, M.φ_ξ,
    show M.dPhi X 0 (M.φ Z) = 0 by simpa using M.dPhi_smul_second 0 X 0 (M.φ Z),
    show M.dEta 0 X = 0 by simpa using M.dEta_smul_left 0 0 X,
    M.normalityTensor_ξ_left, M.normalityTwo_ξ_left, M.η_ξ, M.dEta_skew X (M.φ Z)] at h
  simp only [map_sub, map_neg, map_smul, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, smul_eq_mul, M.g_ξ_left, M.η_φ, M.g_φ_φ, M.g_symm (M.hOp Z) X,
    mul_zero, zero_mul, sub_zero, add_zero, mul_one] at h
  linear_combination h

/-- When `dΦ = 2 f (η ∧ Φ)`, the pairing of `∇_X ξ` with `φ Z` satisfies
`g(∇_X ξ, φ Z) = f * Φ(X, Z) + dη(X, φ Z) - g(X, h Z)`. -/
theorem g_conn_ξ_φ_of_dPhi_eq {f : A}
    (hdPhi : ∀ U V W : L, M.dPhi U V W = 2 * f * M.etaWedgePhi U V W) (X Z : L) :
    M.g (M.conn X M.ξ) (M.φ Z) =
      f * M.fundamentalForm X Z + M.dEta X (M.φ Z) - M.g X (M.hOp Z) :=
  cancel_two <| by
    have h := M.two_mul_g_conn_ξ_φ X Z
    have hw : (3 : A) * M.etaWedgePhi X M.ξ Z = -M.fundamentalForm X Z := by
      rw [M.three_mul_etaWedgePhi, M.fundamentalForm_ξ_left, M.fundamentalForm_ξ_right,
        M.η_ξ, M.fundamentalForm_skew X Z]; ring
    rw [hdPhi X M.ξ Z, show (3 : A) * (2 * f * M.etaWedgePhi X M.ξ Z) =
        2 * f * ((3 : A) * M.etaWedgePhi X M.ξ Z) by ring, hw] at h
    linear_combination h
private lemma g_conn_ξ_of_dEta_dPhi_aux {u f : A}
    (hdEta : ∀ U V : L, M.dEta U V = u * M.fundamentalForm U V)
    (hdPhi : ∀ U V W : L, M.dPhi U V W = 2 * f * M.etaWedgePhi U V W) (U V : L) :
    M.g (M.conn U M.ξ) V =
      f * (M.g U V - M.η U * M.η V) + u * M.g U (M.φ V) + M.g U (M.φ (M.hOp V)) := by
  have hdξ : ∀ W : L, M.dEta M.ξ W = 0 := fun W ↦ by rw [hdEta, M.fundamentalForm_ξ_left, mul_zero]
  have hanti : M.hOp (M.φ V) = -M.φ (M.hOp V) :=
    eq_neg_of_add_eq_zero_left (M.hOp_anticomm_iff.mpr hdξ V)
  have h := M.g_conn_ξ_φ_of_dPhi_eq hdPhi U (M.φ V)
  rw [hdEta U (M.φ (M.φ V)), fundamentalForm_apply, fundamentalForm_apply, M.φ_φ_φ V,
    M.φ_sq V, hanti] at h
  simp only [map_sub, map_smul, map_neg, smul_eq_mul, M.g_conn_ξ_ξ U, M.g_ξ_right,
    mul_zero, sub_zero] at h
  rw [h]; ring

theorem g_hOp_symm_of_dEta_dPhi {u f : A}
    (hdEta : ∀ U V : L, M.dEta U V = u * M.fundamentalForm U V)
    (hdPhi : ∀ U V W : L, M.dPhi U V W = 2 * f * M.etaWedgePhi U V W) (X Y : L) :
    M.g (M.hOp X) Y = M.g X (M.hOp Y) := by
  have hdξ : ∀ W : L, M.dEta M.ξ W = 0 := fun W ↦ by rw [hdEta, M.fundamentalForm_ξ_left, mul_zero]
  have hanti : M.hOp (M.φ Y) = -M.φ (M.hOp Y) :=
    eq_neg_of_add_eq_zero_left (M.hOp_anticomm_iff.mpr hdξ Y)
  have hsym (U V : L) : M.g U (M.φ (M.hOp V)) = M.g V (M.φ (M.hOp U)) := by
    have h2 := M.two_mul_dEta_eq_g_conn_ξ U V
    rw [hdEta U V, fundamentalForm_apply, M.g_conn_ξ_of_dEta_dPhi_aux hdEta hdPhi U V,
      M.g_conn_ξ_of_dEta_dPhi_aux hdEta hdPhi V U, M.g_symm V U, M.g_φ_right V U,
      M.g_symm (M.φ V) U] at h2
    linear_combination -h2
  have hsub := hsym X (M.φ Y)
  rw [hanti, map_neg, M.φ_sq (M.hOp Y), M.η_hOp_of_dEta_ξ hdξ Y, zero_smul, sub_zero,
    map_neg, M.g_φ_φ Y (M.hOp X), M.η_hOp_of_dEta_ξ hdξ X, mul_zero, add_zero,
    M.g_symm Y (M.hOp X)] at hsub
  linear_combination hsub

/-- Unified Reeb covariant derivative: if `dη = u Φ` and `dΦ = 2 f (η ∧ Φ)`, then
`∇_X ξ = f • (X - η X • ξ) - u • φ X + φ (h X)`. -/
theorem conn_ξ_of_dEta_dPhi {u f : A}
    (hdEta : ∀ U V : L, M.dEta U V = u * M.fundamentalForm U V)
    (hdPhi : ∀ U V W : L, M.dPhi U V W = 2 * f * M.etaWedgePhi U V W) (X : L) :
    M.conn X M.ξ = f • (X - M.η X • M.ξ) - u • M.φ X + M.φ (M.hOp X) := by
  have hdξ : ∀ W : L, M.dEta M.ξ W = 0 := fun W ↦ by rw [hdEta, M.fundamentalForm_ξ_left, mul_zero]
  have hanti : M.hOp (M.φ X) = -M.φ (M.hOp X) :=
    eq_neg_of_add_eq_zero_left (M.hOp_anticomm_iff.mpr hdξ X)
  have hsym := M.g_hOp_symm_of_dEta_dPhi hdEta hdPhi
  refine M.ext_g_left fun Y ↦ ?_
  have hφh : M.g X (M.φ (M.hOp Y)) = M.g (M.φ (M.hOp X)) Y := by
    rw [M.g_φ_right X (M.hOp Y), ← hsym (M.φ X) Y, hanti, map_neg, LinearMap.neg_apply, neg_neg]
  simp only [M.g_conn_ξ_of_dEta_dPhi_aux hdEta hdPhi X Y, hφh, map_add, map_sub, map_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    M.g_ξ_left, M.g_φ_left X Y]
  ring

theorem IsParacontactMetric.g_hOp_symm {M : AlmostParacontactMetric A L}
    (hP : M.IsParacontactMetric) (X Y : L) : M.g (M.hOp X) Y = M.g X (M.hOp Y) :=
  M.g_hOp_symm_of_dEta_dPhi (u := 1) (f := 0) (fun U V ↦ by rw [one_mul, hP U V])
    (fun U V W ↦ by rw [mul_zero, zero_mul, hP.dPhi_eq_zero U V W]) X Y

/-- On any paracontact metric structure: `∇_X ξ = -φ X + φ (h X)`. -/
theorem IsParacontactMetric.conn_ξ {M : AlmostParacontactMetric A L}
    (hP : M.IsParacontactMetric) (X : L) : M.conn X M.ξ = -M.φ X + M.φ (M.hOp X) := by
  simpa using M.conn_ξ_of_dEta_dPhi (u := 1) (f := 0) (fun U V ↦ by rw [one_mul, hP U V])
    (fun U V W ↦ by rw [mul_zero, zero_mul, hP.dPhi_eq_zero U V W]) X

theorem IsAlmostParacosymplectic.g_hOp_symm {M : AlmostParacontactMetric A L}
    (hC : M.IsAlmostParacosymplectic) (X Y : L) : M.g (M.hOp X) Y = M.g X (M.hOp Y) :=
  M.g_hOp_symm_of_dEta_dPhi (u := 0) (f := 0) (fun U V ↦ by rw [zero_mul, hC.1 U V])
    (fun U V W ↦ by rw [mul_zero, zero_mul, hC.2 U V W]) X Y

/-- On any almost paracosymplectic structure: `∇_X ξ = φ (h X)`. -/
theorem IsAlmostParacosymplectic.conn_ξ {M : AlmostParacontactMetric A L}
    (hC : M.IsAlmostParacosymplectic) (X : L) : M.conn X M.ξ = M.φ (M.hOp X) := by
  simpa using M.conn_ξ_of_dEta_dPhi (u := 0) (f := 0) (fun U V ↦ by rw [zero_mul, hC.1 U V])
    (fun U V W ↦ by rw [mul_zero, zero_mul, hC.2 U V W]) X

theorem IsAlmostParaKenmotsu.g_hOp_symm {M : AlmostParacontactMetric A L}
    (hK : M.IsAlmostParaKenmotsu) (X Y : L) : M.g (M.hOp X) Y = M.g X (M.hOp Y) :=
  M.g_hOp_symm_of_dEta_dPhi (u := 0) (f := 1) (fun U V ↦ by rw [zero_mul, hK.1 U V])
    (fun U V W ↦ by rw [mul_one, hK.2 U V W]) X Y

/-- On any almost para-Kenmotsu structure: `∇_X ξ = X - η X • ξ + φ (h X)`. -/
theorem IsAlmostParaKenmotsu.conn_ξ {M : AlmostParacontactMetric A L}
    (hK : M.IsAlmostParaKenmotsu) (X : L) : M.conn X M.ξ = X - M.η X • M.ξ + M.φ (M.hOp X) := by
  simpa using M.conn_ξ_of_dEta_dPhi (u := 0) (f := 1) (fun U V ↦ by rw [zero_mul, hK.1 U V])
    (fun U V W ↦ by rw [mul_one, hK.2 U V W]) X

end Prop8

/-! ### 3D Artin frames (`IsArtinFramePair`), hyperbolic gauge, and Corollary 3 -/

/-- A 3D Artin frame `(E₁, E₂)` with `φ E₁ = E₁`, `φ E₂ = -E₂`, `g(E₁, E₂) = 1`, and expansion. -/
def IsArtinFramePair (E₁ E₂ : L) : Prop :=
  M.φ E₁ = E₁ ∧ M.φ E₂ = -E₂ ∧ M.g E₁ E₂ = 1 ∧
    ∀ X : L, M.η X • M.ξ + M.g X E₂ • E₁ + M.g X E₁ • E₂ = X
theorem isArtinFramePair_iff (E₁ E₂ : L) :
    M.IsArtinFramePair E₁ E₂ ↔
      M.φ E₁ = E₁ ∧ M.φ E₂ = -E₂ ∧ M.g E₁ E₂ = 1 ∧
        ∀ X : L, M.η X • M.ξ + M.g X E₂ • E₁ + M.g X E₁ • E₂ = X := Iff.rfl
/-- Proportionality scalar `f = -(3/2) dΦ(ξ, E₁, E₂)` with `dΦ = 2 f (η ∧ Φ)` in dim `3`. -/
noncomputable def dPhiScalar (E₁ E₂ : L) : A := (-(3 / 2 : ℝ)) • M.dPhi M.ξ E₁ E₂
theorem dPhiScalar_def (E₁ E₂ : L) : M.dPhiScalar E₁ E₂ = (-(3 / 2 : ℝ)) • M.dPhi M.ξ E₁ E₂ := (rfl)

namespace IsArtinFramePair
variable {M} {E₁ E₂ : L} (hA : M.IsArtinFramePair E₁ E₂)
include hA

theorem φ_e1 : M.φ E₁ = E₁ := hA.1
theorem φ_e2 : M.φ E₂ = -E₂ := hA.2.1
theorem g_e1_e2 : M.g E₁ E₂ = 1 := hA.2.2.1
theorem g_e2_e1 : M.g E₂ E₁ = 1 := by rw [M.g_symm, hA.g_e1_e2]
theorem decomp (X : L) : M.η X • M.ξ + M.g X E₂ • E₁ + M.g X E₁ • E₂ = X := hA.2.2.2 X
theorem decomp_horiz {X : L} (hX : M.η X = 0) : M.g X E₂ • E₁ + M.g X E₁ • E₂ = X := by
  simpa [hX] using hA.decomp X
theorem φ_of_η_eq_zero {X : L} (hX : M.η X = 0) : M.φ X = M.g X E₂ • E₁ - M.g X E₁ • E₂ := by
  conv_lhs => rw [← hA.decomp_horiz hX]
  rw [map_add, map_smul, map_smul, hA.φ_e1, hA.φ_e2, smul_neg, sub_eq_add_neg]
theorem fundamentalForm_e1_e2 : M.fundamentalForm E₁ E₂ = -1 := by
  rw [fundamentalForm_apply, hA.φ_e2, map_neg, hA.g_e1_e2]
theorem fundamentalForm_e2_e1 : M.fundamentalForm E₂ E₁ = 1 := by
  rw [fundamentalForm_apply, hA.φ_e1, hA.g_e2_e1]

theorem gauge (f : Aˣ) : M.IsArtinFramePair ((f : A) • E₁) ((↑f⁻¹ : A) • E₂) := by
  refine ⟨by rw [map_smul, hA.φ_e1], by rw [map_smul, hA.φ_e2, smul_neg], ?_, fun X ↦ ?_⟩
  · rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hA.g_e1_e2,
      mul_one, mul_comm, Units.mul_inv]
  · simp only [map_smul, smul_eq_mul, smul_smul]
    rw [show (↑f⁻¹ : A) * M.g X E₂ * (f : A) = M.g X E₂ by
        rw [mul_comm (↑f⁻¹ : A), mul_assoc, Units.inv_mul, mul_one],
      show (f : A) * M.g X E₁ * (↑f⁻¹ : A) = M.g X E₁ by
        rw [mul_comm (f : A), mul_assoc, Units.mul_inv, mul_one]]
    exact hA.decomp X

/-- Any `A`-bilinear skew-symmetric form vanishing on `(ξ, E₁)`, `(ξ, E₂)`, `(E₁, E₂)` vanishes. -/
theorem skew_bilinear_eq_zero (B : L → L → A) (hskew : ∀ U V, B V U = -B U V)
    (hself : ∀ U, B U U = 0) (hadd1 : ∀ U₁ U₂ V, B (U₁ + U₂) V = B U₁ V + B U₂ V)
    (hsmul1 : ∀ a U V, B (a • U) V = a * B U V)
    (h01 : B M.ξ E₁ = 0) (h02 : B M.ξ E₂ = 0) (h12 : B E₁ E₂ = 0) (X Y : L) : B X Y = 0 := by
  have hadd2 (U V₁ V₂ : L) : B U (V₁ + V₂) = B U V₁ + B U V₂ := by
    rw [hskew (V₁ + V₂) U, hadd1, hskew U V₁, hskew U V₂]; ring
  have hsmul2 (a : A) (U V : L) : B U (a • V) = a * B U V := by
    rw [hskew (a • V) U, hsmul1, hskew U V]; ring
  have h10 : B E₁ M.ξ = 0 := by rw [hskew, h01, neg_zero]
  have h20 : B E₂ M.ξ = 0 := by rw [hskew, h02, neg_zero]
  have h21 : B E₂ E₁ = 0 := by rw [hskew, h12, neg_zero]
  rw [← hA.decomp X, ← hA.decomp Y]
  simp only [hadd1, hadd2, hsmul1, hsmul2, hself, h01, h02, h12, h10, h20, h21]; ring

section ReducedArtin
variable [IsReduced A]

theorem η_e1 : M.η E₁ = 0 := by rw [← hA.φ_e1, M.η_φ]
theorem η_e2 : M.η E₂ = 0 := by
  have h := congrArg M.η hA.φ_e2; rw [M.η_φ, map_neg] at h; exact neg_eq_zero.mp h.symm
theorem g_ξ_e1 : M.g M.ξ E₁ = 0 := by rw [M.g_ξ_left, hA.η_e1]
theorem g_ξ_e2 : M.g M.ξ E₂ = 0 := by rw [M.g_ξ_left, hA.η_e2]
theorem g_e1_ξ : M.g E₁ M.ξ = 0 := by rw [M.g_ξ_right, hA.η_e1]
theorem g_e2_ξ : M.g E₂ M.ξ = 0 := by rw [M.g_ξ_right, hA.η_e2]
theorem g_e1_e1 : M.g E₁ E₁ = 0 := cancel_two <| by
  have h := M.g_φ_φ E₁ E₁; rw [hA.φ_e1, hA.η_e1, mul_zero, add_zero] at h; linear_combination h
theorem g_e2_e2 : M.g E₂ E₂ = 0 := cancel_two <| by
  have h := M.g_φ_φ E₂ E₂
  rw [hA.φ_e2, map_neg, map_neg, LinearMap.neg_apply, neg_neg, hA.η_e2, mul_zero, add_zero] at h
  linear_combination h

/-- `![M.ξ, E₁, E₂]` and `![M.ξ, E₂, E₁]` form a `PseudoRiemannianMetric.IsDualFrame`. -/
theorem isDualFrame : M.IsDualFrame ![M.ξ, E₁, E₂] ![M.ξ, E₂, E₁] := by
  rw [PseudoRiemannianMetric.isDualFrame_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun X ↦ ?_⟩
  · fin_cases i; exacts [M.g_ξ_ξ, hA.g_e1_e2, hA.g_e2_e1]
  · fin_cases i <;> fin_cases j <;> simp_all [hA.g_ξ_e1, hA.g_ξ_e2, hA.g_e1_ξ, hA.g_e2_ξ,
      hA.g_e1_e1, hA.g_e2_e2]
  · rw [Fin.sum_univ_three]; simpa [M.g_ξ_right] using hA.decomp X

theorem three_mul_etaWedgePhi_ξ_e1_e2 : (3 : A) * M.etaWedgePhi M.ξ E₁ E₂ = -1 := by
  rw [M.three_mul_etaWedgePhi, M.η_ξ, hA.η_e1, hA.η_e2, hA.fundamentalForm_e1_e2]; ring
theorem etaWedgePhi_ξ_e1_e2 : M.etaWedgePhi M.ξ E₁ E₂ = (-(1 / 3 : ℝ)) • (1 : A) := by
  rw [etaWedgePhi_def, wedgeOneTwo_def, M.η_ξ, hA.η_e1, hA.η_e2, hA.fundamentalForm_e1_e2]
  simp only [zero_mul, add_zero, one_mul, smul_neg, neg_smul]
theorem dEta_e1_e2 : M.dEta E₁ E₂ = (-(1 / 2 : ℝ)) • M.η ⁅E₁, E₂⁆ := by
  rw [dEta_def, extDerivOne_def, hA.η_e1, hA.η_e2, lie_zero, lie_zero, sub_self, zero_sub,
    smul_neg, neg_smul]
theorem dEta_ξ_e1 : M.dEta M.ξ E₁ = (-(1 / 2 : ℝ)) • M.η ⁅M.ξ, E₁⁆ := by
  rw [dEta_def, extDerivOne_def, M.η_ξ, hA.η_e1, lie_zero,
    show (1 : A) = algebraMap ℝ A 1 from (map_one _).symm, lie_algebraMap, sub_self, zero_sub,
    smul_neg, neg_smul]
theorem dEta_ξ_e2 : M.dEta M.ξ E₂ = (-(1 / 2 : ℝ)) • M.η ⁅M.ξ, E₂⁆ := by
  rw [dEta_def, extDerivOne_def, M.η_ξ, hA.η_e2, lie_zero,
    show (1 : A) = algebraMap ℝ A 1 from (map_one _).symm, lie_algebraMap, sub_self, zero_sub,
    smul_neg, neg_smul]
theorem hOp_e1 : M.hOp E₁ = (1 / 2 : ℝ) • (M.η ⁅M.ξ, E₁⁆ • M.ξ) + M.g ⁅M.ξ, E₁⁆ E₁ • E₂ := by
  refine cancel_two_vec ?_
  rw [← two_smul_eq_two_rsmul (A := A), M.two_smul_hOp, hA.φ_e1, smul_add, smul_smul,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
  conv_lhs => rw [← hA.decomp ⁅M.ξ, E₁⁆]
  rw [map_add, map_add, map_smul, map_smul, map_smul, M.φ_ξ, hA.φ_e1, hA.φ_e2, smul_zero,
    zero_add, smul_neg, two_smul]; abel
theorem hOp_e2 : M.hOp E₂ = (-(1 / 2 : ℝ)) • (M.η ⁅M.ξ, E₂⁆ • M.ξ) - M.g ⁅M.ξ, E₂⁆ E₂ • E₁ := by
  refine cancel_two_vec ?_
  rw [← two_smul_eq_two_rsmul (A := A), M.two_smul_hOp, hA.φ_e2, lie_neg, smul_sub, smul_smul,
    show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, neg_one_smul]
  conv_lhs => rw [← hA.decomp ⁅M.ξ, E₂⁆]
  rw [map_add, map_add, map_smul, map_smul, map_smul, M.φ_ξ, hA.φ_e1, hA.φ_e2, smul_zero,
    zero_add, smul_neg, two_smul]; abel
theorem three_mul_dPhi_ξ_e1_e2 :
    (3 : A) * M.dPhi M.ξ E₁ E₂ = M.g ⁅M.ξ, E₁⁆ E₂ + M.g ⁅M.ξ, E₂⁆ E₁ := by
  rw [M.three_mul_dPhi, hA.fundamentalForm_e1_e2, M.fundamentalForm_ξ_left,
    M.fundamentalForm_ξ_right, show (-1 : A) = algebraMap ℝ A (-1) by simp, lie_algebraMap,
    lie_zero, lie_zero, fundamentalForm_apply, fundamentalForm_apply, fundamentalForm_apply,
    hA.φ_e2, M.φ_ξ, hA.φ_e1, map_neg, map_zero, ← lie_skew E₂ M.ξ, map_neg, LinearMap.neg_apply]
  ring
theorem two_mul_dPhiScalar :
    (2 : A) * M.dPhiScalar E₁ E₂ = -(M.g ⁅M.ξ, E₁⁆ E₂ + M.g ⁅M.ξ, E₂⁆ E₁) := by
  rw [dPhiScalar_def, ← hA.three_mul_dPhi_ξ_e1_e2,
    show (2 : A) = algebraMap ℝ A 2 from (map_ofNat _ 2).symm, ← Algebra.smul_def, smul_smul,
    show (2 : ℝ) * -(3 / 2 : ℝ) = -3 by norm_num, Algebra.smul_def, map_neg,
    show algebraMap ℝ A 3 = (3 : A) from map_ofNat _ 3, neg_mul]
theorem dPhiScalar_eq_brackets :
    M.dPhiScalar E₁ E₂ = (-(1 / 2 : ℝ)) • (M.g ⁅M.ξ, E₁⁆ E₂ + M.g ⁅M.ξ, E₂⁆ E₁) :=
  cancel_two <| by
    rw [hA.two_mul_dPhiScalar,
      show (2 : A) = algebraMap ℝ A 2 from (map_ofNat _ 2).symm, ← Algebra.smul_def, smul_smul,
      show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, neg_one_smul]

omit [IsReduced A] in
private lemma trilinear_alt_eq_zero (ω : L → L → L → A)
    (hcyc : ∀ X Y Z, ω Y Z X = ω X Y Z) (hskew : ∀ X Y Z, ω Y X Z = -ω X Y Z)
    (hself : ∀ X Z, ω X X Z = 0) (hadd1 : ∀ X₁ X₂ Y Z, ω (X₁ + X₂) Y Z = ω X₁ Y Z + ω X₂ Y Z)
    (hsmul1 : ∀ a X Y Z, ω (a • X) Y Z = a * ω X Y Z)
    (hval : ω M.ξ E₁ E₂ = 0) (X Y Z : L) : ω X Y Z = 0 := by
  have hadd2 (U V₁ V₂ W : L) : ω U (V₁ + V₂) W = ω U V₁ W + ω U V₂ W := by
    rw [← hcyc U (V₁ + V₂) W, hadd1, hcyc U V₁ W, hcyc U V₂ W]
  have hadd3 (U V W₁ W₂ : L) : ω U V (W₁ + W₂) = ω U V W₁ + ω U V W₂ := by
    rw [← hcyc U V (W₁ + W₂), hadd2, hcyc U V W₁, hcyc U V W₂]
  have hsmul2 (a : A) (U V W : L) : ω U (a • V) W = a * ω U V W := by
    rw [← hcyc U (a • V) W, hsmul1, hcyc U V W]
  have hsmul3 (a : A) (U V W : L) : ω U V (a • W) = a * ω U V W := by
    rw [← hcyc U V (a • W), hsmul2, hcyc U V W]
  have hself23 (U V : L) : ω U V V = 0 := by rw [← hcyc U V V, hself V U]
  have hself13 (U V : L) : ω U V U = 0 := by rw [← hcyc U V U, hself23 V U]
  have h120 : ω E₁ E₂ M.ξ = 0 := by rw [hcyc M.ξ E₁ E₂, hval]
  have h201 : ω E₂ M.ξ E₁ = 0 := by rw [hcyc E₁ E₂ M.ξ, h120]
  have h102 : ω E₁ M.ξ E₂ = 0 := by rw [hskew M.ξ E₁ E₂, hval, neg_zero]
  have h210 : ω E₂ E₁ M.ξ = 0 := by rw [hskew E₁ E₂ M.ξ, h120, neg_zero]
  have h021 : ω M.ξ E₂ E₁ = 0 := by rw [hskew E₂ M.ξ E₁, h201, neg_zero]
  rw [← hA.decomp X, ← hA.decomp Y, ← hA.decomp Z]
  simp only [hadd1, hadd2, hadd3, hsmul1, hsmul2, hsmul3, hself, hself23, hself13,
    hval, h120, h201, h102, h210, h021]; ring

/-- In any 3D Artin frame, `dΦ = 2 f (η ∧ Φ)` identically with `f = M.dPhiScalar E₁ E₂`. -/
theorem dPhi_eq_two_mul_etaWedgePhi (X Y Z : L) :
    M.dPhi X Y Z = 2 * M.dPhiScalar E₁ E₂ * M.etaWedgePhi X Y Z := by
  refine sub_eq_zero.mp (hA.trilinear_alt_eq_zero
    (fun U V W ↦ M.dPhi U V W - 2 * M.dPhiScalar E₁ E₂ * M.etaWedgePhi U V W)
    (fun U V W ↦ by rw [M.dPhi_cycle, M.etaWedgePhi_cycle])
    (fun U V W ↦ by rw [M.dPhi_skew_first_second, M.etaWedgePhi_skew_first_second]; ring)
    (fun U W ↦ by
      rw [M.dPhi_self_first_second,
        show M.etaWedgePhi U U W = 0 from cancel_two <| by
          rw [two_mul, mul_zero]; exact eq_neg_iff_add_eq_zero.mp
            (M.etaWedgePhi_skew_first_second U U W)]; ring)
    (fun U₁ U₂ V W ↦ by rw [M.dPhi_add_first, M.etaWedgePhi_add_first]; ring)
    (fun a U V W ↦ by rw [M.dPhi_smul_first, M.etaWedgePhi_smul_first]; ring) ?_ X Y Z)
  refine cancel_three ?_
  rw [mul_sub, show (3 : A) * (2 * M.dPhiScalar E₁ E₂ * M.etaWedgePhi M.ξ E₁ E₂) =
      (2 * M.dPhiScalar E₁ E₂) * ((3 : A) * M.etaWedgePhi M.ξ E₁ E₂) by ring,
    hA.three_mul_etaWedgePhi_ξ_e1_e2, hA.two_mul_dPhiScalar, hA.three_mul_dPhi_ξ_e1_e2]; ring

/-- Frame-independence of `dPhiScalar`: any two 3D Artin frames give the same scalar `f`. -/
theorem dPhiScalar_eq_of_isArtinFramePair {E₁' E₂' : L} (hA' : M.IsArtinFramePair E₁' E₂') :
    M.dPhiScalar E₁' E₂' = M.dPhiScalar E₁ E₂ := by
  have h := hA.dPhi_eq_two_mul_etaWedgePhi M.ξ E₁' E₂'
  rw [dPhiScalar_def, h, hA'.etaWedgePhi_ξ_e1_e2,
    show (2 : A) * M.dPhiScalar E₁ E₂ * (-(1 / 3 : ℝ)) • (1 : A) =
      (-(1 / 3 : ℝ)) • ((2 : A) * M.dPhiScalar E₁ E₂) by rw [mul_smul_comm, mul_one],
    smul_smul, show (-(3 / 2 : ℝ)) * (-(1 / 3 : ℝ)) = (1 / 2 : ℝ) by norm_num,
    show (2 : A) * M.dPhiScalar E₁ E₂ = (2 : ℝ) • M.dPhiScalar E₁ E₂ by
      rw [show (2 : A) = algebraMap ℝ A 2 from (map_ofNat _ 2).symm, ← Algebra.smul_def],
    smul_smul]; norm_num

/-! #### Horizontal vanishing, 3D normality characterization, and Corollary 3 -/

theorem normalityTensor_eq_zero_of_η_eq_zero {Y Z : L} (hY : M.η Y = 0) (hZ : M.η Z = 0) :
    M.normalityTensor Y Z = 0 := by
  have h12 : M.normalityTensor E₁ E₂ = 0 := by
    rw [normalityTensor_def, nijenhuisTorsion_def, M.two_mul_dEta, hA.φ_e1, hA.φ_e2,
      hA.η_e1, hA.η_e2, lie_zero, lie_zero, M.φ_sq, lie_neg, sub_self, zero_sub,
      add_neg_cancel, map_zero, sub_zero, neg_smul, sub_neg_eq_add]; abel
  have h21 : M.normalityTensor E₂ E₁ = 0 := by rw [M.normalityTensor_skew, h12, neg_zero]
  rw [← hA.decomp_horiz hY, ← hA.decomp_horiz hZ, M.normalityTensor_add_left,
    M.normalityTensor_add_right, M.normalityTensor_add_right,
    M.normalityTensor_smul_left, M.normalityTensor_smul_left,
    M.normalityTensor_smul_left, M.normalityTensor_smul_left,
    M.normalityTensor_smul_right, M.normalityTensor_smul_right,
    M.normalityTensor_smul_right, M.normalityTensor_smul_right,
    M.normalityTensor_self, M.normalityTensor_self, h12, h21]; simp

theorem normalityTwo_eq_zero_of_η_eq_zero {Y Z : L} (hY : M.η Y = 0) (hZ : M.η Z = 0) :
    M.normalityTwo Y Z = 0 := by
  have h12 : M.normalityTwo E₁ E₂ = 0 := by
    rw [normalityTwo_def, lieDerivForm_apply, lieDerivForm_apply, hA.φ_e1, hA.φ_e2,
      hA.η_e1, hA.η_e2, lie_zero, lie_zero, neg_lie, map_neg, ← lie_skew E₂ E₁, map_neg]; ring
  have h21 : M.normalityTwo E₂ E₁ = 0 := by rw [M.normalityTwo_skew, h12, neg_zero]
  rw [← hA.decomp_horiz hY, ← hA.decomp_horiz hZ, M.normalityTwo_add_left,
    M.normalityTwo_add_right, M.normalityTwo_add_right,
    M.normalityTwo_smul_left, M.normalityTwo_smul_left,
    M.normalityTwo_smul_left, M.normalityTwo_smul_left,
    M.normalityTwo_smul_right, M.normalityTwo_smul_right,
    M.normalityTwo_smul_right, M.normalityTwo_smul_right,
    M.normalityTwo_self, M.normalityTwo_self, h12, h21]; ring

theorem isNormal_iff_dEta_ξ_and_hOp :
    M.IsNormal ↔ (∀ X : L, M.dEta M.ξ X = 0) ∧ (∀ X : L, M.hOp X = 0) := by
  refine ⟨fun hN ↦ ⟨hN.dEta_ξ_left, hN.hOp_eq_zero⟩, fun ⟨hd, hh⟩ X Y ↦ ?_⟩
  have hξ (Z : L) : M.normalityTensor M.ξ Z = 0 := by
    rw [M.normalityTensor_ξ_left, hh Z, map_zero, smul_zero, neg_zero, hd Z, mul_zero,
      zero_smul, sub_zero]
  let Xb := X - M.η X • M.ξ; let Yb := Y - M.η Y • M.ξ
  have hXb : M.η Xb = 0 := by simp [Xb]
  have hYb : M.η Yb = 0 := by simp [Yb]
  rw [show X = Xb + M.η X • M.ξ by simp [Xb], show Y = Yb + M.η Y • M.ξ by simp [Yb],
    M.normalityTensor_add_left, M.normalityTensor_add_right, M.normalityTensor_add_right,
    hA.normalityTensor_eq_zero_of_η_eq_zero hXb hYb, M.normalityTensor_smul_right,
    M.normalityTensor_skew M.ξ Xb, hξ Xb, neg_zero, smul_zero,
    M.normalityTensor_smul_left, hξ Yb, smul_zero,
    M.normalityTensor_smul_left, M.normalityTensor_smul_right, M.normalityTensor_self]; simp

theorem g_covDerivPhi_eq_zero_of_η_eq_zero (X : L) {Y Z : L} (hY : M.η Y = 0) (hZ : M.η Z = 0) :
    M.g (M.covDerivPhi X Y) Z = 0 := by
  have h12 : M.g (M.covDerivPhi X E₁) E₂ = 0 := by
    rw [covDerivPhi_def, map_sub, LinearMap.sub_apply, M.g_φ_left, hA.φ_e1, hA.φ_e2,
      map_neg, sub_neg_eq_add, add_neg_cancel]
  have h21 : M.g (M.covDerivPhi X E₂) E₁ = 0 := by rw [M.g_covDerivPhi_skew, h12, neg_zero]
  rw [← hA.decomp_horiz hY, ← hA.decomp_horiz hZ]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    M.g_covDerivPhi_self, h12, h21]; ring

theorem g_covDerivPhi_decomp (X Y Z : L) :
    M.g (M.covDerivPhi X Y) Z =
      M.η Y * M.g (M.conn X M.ξ) (M.φ Z) - M.η Z * M.g (M.conn X M.ξ) (M.φ Y) := by
  let Yb := Y - M.η Y • M.ξ; let Zb := Z - M.η Z • M.ξ
  have hYb : M.η Yb = 0 := by simp [Yb]
  have hZb : M.η Zb = 0 := by simp [Zb]
  conv_lhs => rw [show Y = Yb + M.η Y • M.ξ by simp [Yb], show Z = Zb + M.η Z • M.ξ by simp [Zb]]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hA.g_covDerivPhi_eq_zero_of_η_eq_zero X hYb hZb, M.g_covDerivPhi_ξ_left,
    M.g_covDerivPhi_ξ_right, M.φ_ξ, map_zero, zero_add]
  have hφY : M.φ Yb = M.φ Y := by simp [Yb]
  have hφZ : M.φ Zb = M.φ Z := by simp [Zb]
  rw [hφY, hφZ]; ring

/-- In any 3D Artin frame with `f = M.dPhiScalar E₁ E₂`,
`g(∇_X ξ, φ Z) = f * Φ(X, Z) + dη(X, φ Z) - g(X, h Z)`. -/
theorem g_conn_ξ_φ (X Z : L) :
    M.g (M.conn X M.ξ) (M.φ Z) =
      M.dPhiScalar E₁ E₂ * M.fundamentalForm X Z + M.dEta X (M.φ Z) - M.g X (M.hOp Z) :=
  M.g_conn_ξ_φ_of_dPhi_eq hA.dPhi_eq_two_mul_etaWedgePhi X Z

/-- General 3D covariant derivative of `φ` in an Artin frame:
`g((∇_X φ) Y, Z) = (f Φ(Y, X) + dη(φ Y, X) + g(h Y, X)) η(Z)`
`- (f Φ(Z, X) + dη(φ Z, X) + g(h Z, X)) η(Y)`. -/
theorem g_covDerivPhi_eq (X Y Z : L) :
    M.g (M.covDerivPhi X Y) Z =
      (M.dPhiScalar E₁ E₂ * M.fundamentalForm Y X + M.dEta (M.φ Y) X + M.g (M.hOp Y) X) *
        M.η Z -
      (M.dPhiScalar E₁ E₂ * M.fundamentalForm Z X + M.dEta (M.φ Z) X + M.g (M.hOp Z) X) *
        M.η Y := by
  rw [hA.g_covDerivPhi_decomp, hA.g_conn_ξ_φ X Z, hA.g_conn_ξ_φ X Y,
    M.fundamentalForm_skew X Z, M.fundamentalForm_skew X Y,
    M.dEta_skew X (M.φ Z), M.dEta_skew X (M.φ Y), M.g_symm X (M.hOp Z), M.g_symm X (M.hOp Y)]
  ring

theorem covDerivPhi_of_dEta_eq {u : A}
    (hdEta : ∀ U V : L, M.dEta U V = u * M.fundamentalForm U V) (X Y : L) :
    M.covDerivPhi X Y =
      (M.dPhiScalar E₁ E₂ * M.g (M.φ X) Y - u * M.g X Y + M.g X (M.hOp Y)) • M.ξ -
        M.η Y • (M.dPhiScalar E₁ E₂ • M.φ X - u • X + M.hOp X) := by
  have hsym := M.g_hOp_symm_of_dEta_dPhi hdEta hA.dPhi_eq_two_mul_etaWedgePhi
  refine M.ext_g_left fun Z ↦ ?_
  rw [hA.g_covDerivPhi_eq, hdEta (M.φ Y) X, hdEta (M.φ Z) X]
  simp only [fundamentalForm_apply, map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, M.g_ξ_left, M.g_φ_φ,
    M.g_symm Y X, M.g_symm Z X, M.g_symm (M.hOp Y) X, hsym X Z, M.g_symm (M.hOp Z) X,
    M.g_symm (M.φ X) Y, M.g_symm (M.φ X) Z]
  ring

/-- Explicit 3D covariant derivative `(∇_X φ) Y` on a paracontact metric structure. -/
theorem covDerivPhi_of_isParacontactMetric (hP : M.IsParacontactMetric) (X Y : L) :
    M.covDerivPhi X Y = -M.g X (Y - M.hOp Y) • M.ξ + M.η Y • (X - M.hOp X) := by
  have hf : M.dPhiScalar E₁ E₂ = 0 := by rw [dPhiScalar_def, hP.dPhi_eq_zero, smul_zero]
  have h := hA.covDerivPhi_of_dEta_eq (u := 1) (fun U V ↦ by rw [one_mul, hP U V]) X Y
  rw [hf] at h; rw [h]; simp only [zero_mul, zero_sub, zero_smul, one_mul, one_smul, map_sub]
  module

/-- Explicit 3D covariant derivative `(∇_X φ) Y` on an almost paracosymplectic structure. -/
theorem covDerivPhi_of_isAlmostParacosymplectic (hC : M.IsAlmostParacosymplectic) (X Y : L) :
    M.covDerivPhi X Y = M.g X (M.hOp Y) • M.ξ - M.η Y • M.hOp X := by
  have hf : M.dPhiScalar E₁ E₂ = 0 := by rw [dPhiScalar_def, hC.2, smul_zero]
  have h := hA.covDerivPhi_of_dEta_eq (u := 0) (fun U V ↦ by rw [zero_mul, hC.1 U V]) X Y
  rw [hf] at h; simpa using h

/-- Explicit 3D covariant derivative `(∇_X φ) Y` on an almost para-Kenmotsu structure:
`(∇_X φ) Y = (g(φ X, Y) + g(X, h Y)) • ξ - η(Y) • (φ X + h X)`. -/
theorem covDerivPhi_of_isAlmostParaKenmotsu (hK : M.IsAlmostParaKenmotsu) (X Y : L) :
    M.covDerivPhi X Y =
      (M.g (M.φ X) Y + M.g X (M.hOp Y)) • M.ξ - M.η Y • (M.φ X + M.hOp X) := by
  have hf : M.dPhiScalar E₁ E₂ = 1 := by
    rw [dPhiScalar_def, hK.2 M.ξ E₁ E₂, hA.etaWedgePhi_ξ_e1_e2, mul_smul_comm, mul_one,
      show (2 : A) = (2 : ℝ) • (1 : A) by rw [two_smul]; ring,
      smul_smul, smul_smul]; norm_num
  have h := hA.covDerivPhi_of_dEta_eq (u := 0) (fun U V ↦ by rw [zero_mul, hK.1 U V]) X Y
  rw [hf] at h; simpa using h

end ReducedArtin
end IsArtinFramePair

/-! ### Explicit 3D Koszul builder `ofArtinFrame` -/

section ArtinBuilder
variable (ξ E₁ E₂ : L) (η θ₁ θ₂ : L →ₗ[A] A)

/-- Hyperbolic-signature metric form `g X Y = η X * η Y + θ₁ X * θ₂ Y + θ₂ X * θ₁ Y`. -/
def artinMetricForm : L →ₗ[A] L →ₗ[A] A :=
  LinearMap.mk₂ A (fun X Y ↦ η X * η Y + θ₁ X * θ₂ Y + θ₂ X * θ₁ Y)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)

/-- Canonical paracontact `(1, 1)`-tensor `φ X = θ₁ X • E₁ - θ₂ X • E₂`. -/
def artinPhiMap : L →ₗ[A] L where
  toFun X := θ₁ X • E₁ - θ₂ X • E₂
  map_add' _ _ := by simp only [map_add, add_smul]; abel
  map_smul' _ _ := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_smul, smul_sub]

omit [Algebra ℝ A] [LieAlgebra ℝ L] [LieRingModule L A] [LieRinehartRing A L]
  [LieRinehartAlgebra ℝ A L] in
@[simp, grind =] theorem artinMetricForm_apply (X Y : L) :
    artinMetricForm η θ₁ θ₂ X Y = η X * η Y + θ₁ X * θ₂ Y + θ₂ X * θ₁ Y := (rfl)

omit [Algebra ℝ A] [LieAlgebra ℝ L] [LieRingModule L A] [LieRinehartRing A L]
  [LieRinehartAlgebra ℝ A L] in
@[simp, grind =] theorem artinPhiMap_apply (X : L) :
    artinPhiMap E₁ E₂ θ₁ θ₂ X = θ₁ X • E₁ - θ₂ X • E₂ := (rfl)

/-- Construct an `AlmostParacontactMetric A L` directly from any 3-element generating frame
`(ξ, E₁, E₂)` with biorthogonal coframe `(η, θ₁, θ₂)` via `PseudoRiemannianMetric.ofDualFrame`. -/
noncomputable def ofArtinFrame
    (hηξ : η ξ = 1) (hη1 : η E₁ = 0) (hη2 : η E₂ = 0)
    (hθ1ξ : θ₁ ξ = 0) (hθ11 : θ₁ E₁ = 1) (hθ12 : θ₁ E₂ = 0)
    (hθ2ξ : θ₂ ξ = 0) (hθ21 : θ₂ E₁ = 0) (hθ22 : θ₂ E₂ = 1)
    (hexp : ∀ X : L, η X • ξ + θ₁ X • E₁ + θ₂ X • E₂ = X) :
    AlmostParacontactMetric A L :=
  let g := artinMetricForm η θ₁ θ₂
  have hsym : ∀ X Y : L, g X Y = g Y X := fun X Y ↦ by simp only [g, artinMetricForm_apply]; ring
  have hdual : ∀ X : L, ∑ i : Fin 3, g X (![ξ, E₂, E₁] i) • ![ξ, E₁, E₂] i = X := fun X ↦ by
    rw [Fin.sum_univ_three]
    simp only [g, artinMetricForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hηξ, hη2, hθ1ξ, hθ12, hθ2ξ, hθ22,
      hη1, hθ11, hθ21, mul_zero, mul_one, zero_add, add_zero]
    exact hexp X
  { toPseudoRiemannianMetric :=
      PseudoRiemannianMetric.ofDualFrame g hsym ![ξ, E₁, E₂] ![ξ, E₂, E₁] hdual
    φ := artinPhiMap E₁ E₂ θ₁ θ₂, ξ := ξ, η := η, η_ξ := hηξ
    φ_sq := fun X ↦ by
      simp only [artinPhiMap_apply, map_sub, map_smul, hθ11, hθ12, hθ21, hθ22,
        one_smul, zero_smul, sub_zero, zero_sub, smul_neg, sub_neg_eq_add]
      calc θ₁ X • E₁ + θ₂ X • E₂ = (η X • ξ + θ₁ X • E₁ + θ₂ X • E₂) - η X • ξ := by abel
        _ = X - η X • ξ := by rw [hexp X]
    g_φ_φ := fun X Y ↦ by
      rw [PseudoRiemannianMetric.ofDualFrame_g]
      change (η (θ₁ X • E₁ - θ₂ X • E₂) * η (θ₁ Y • E₁ - θ₂ Y • E₂) +
          θ₁ (θ₁ X • E₁ - θ₂ X • E₂) * θ₂ (θ₁ Y • E₁ - θ₂ Y • E₂) +
          θ₂ (θ₁ X • E₁ - θ₂ X • E₂) * θ₁ (θ₁ Y • E₁ - θ₂ Y • E₂)) =
        -(η X * η Y + θ₁ X * θ₂ Y + θ₂ X * θ₁ Y) + η X * η Y
      simp only [map_sub, map_smul, smul_eq_mul, hη1, hη2, hθ11, hθ12, hθ21, hθ22]
      ring }

variable (hηξ : η ξ = 1) (hη1 : η E₁ = 0) (hη2 : η E₂ = 0)
  (hθ1ξ : θ₁ ξ = 0) (hθ11 : θ₁ E₁ = 1) (hθ12 : θ₁ E₂ = 0)
  (hθ2ξ : θ₂ ξ = 0) (hθ21 : θ₂ E₁ = 0) (hθ22 : θ₂ E₂ = 1)
  (hexp : ∀ X : L, η X • ξ + θ₁ X • E₁ + θ₂ X • E₂ = X)

@[simp, grind =] theorem ofArtinFrame_g :
    (ofArtinFrame ξ E₁ E₂ η θ₁ θ₂ hηξ hη1 hη2 hθ1ξ hθ11 hθ12 hθ2ξ hθ21 hθ22 hexp).g =
      artinMetricForm η θ₁ θ₂ := PseudoRiemannianMetric.ofDualFrame_g _ _ _ _ _
@[simp, grind =] theorem ofArtinFrame_φ :
    (ofArtinFrame ξ E₁ E₂ η θ₁ θ₂ hηξ hη1 hη2 hθ1ξ hθ11 hθ12 hθ2ξ hθ21 hθ22 hexp).φ =
      artinPhiMap E₁ E₂ θ₁ θ₂ := (rfl)
@[simp, grind =] theorem ofArtinFrame_ξ :
    (ofArtinFrame ξ E₁ E₂ η θ₁ θ₂ hηξ hη1 hη2 hθ1ξ hθ11 hθ12 hθ2ξ hθ21 hθ22 hexp).ξ = ξ := (rfl)
@[simp, grind =] theorem ofArtinFrame_η :
    (ofArtinFrame ξ E₁ E₂ η θ₁ θ₂ hηξ hη1 hη2 hθ1ξ hθ11 hθ12 hθ2ξ hθ21 hθ22 hexp).η = η := (rfl)

theorem ofArtinFrame_isArtinFramePair :
    (ofArtinFrame ξ E₁ E₂ η θ₁ θ₂ hηξ hη1 hη2 hθ1ξ hθ11 hθ12 hθ2ξ hθ21 hθ22
      hexp).IsArtinFramePair E₁ E₂ :=
  ⟨by simp [hθ11, hθ21], by simp [hθ12, hθ22], by simp [hη1, hη2, hθ11, hθ12, hθ21, hθ22],
    fun X ↦ by
      simp only [ofArtinFrame_η, ofArtinFrame_ξ, ofArtinFrame_g, artinMetricForm_apply,
        hη1, hη2, hθ11, hθ12, hθ21, hθ22, mul_zero, mul_one, zero_add, add_zero]
      exact hexp X⟩

end ArtinBuilder
end BasicAPI

/-! ### Pointwise bridge to `TauCeti.ParacontactMetric` (over `A = ℝ`) -/

section TauCetiBridge
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRingModule L ℝ]
  [LieRinehartRing ℝ L] [LieRinehartAlgebra ℝ ℝ L]

/-- Forgetful bridge from `AlmostParacontactMetric ℝ L` to `TauCeti.ParacontactMetric L`. -/
@[expose] def toTauCeti (M : AlmostParacontactMetric ℝ L) : TauCeti.ParacontactMetric L where
  φ := M.φ; ξ := M.ξ; η := M.η; η_ξ := M.η_ξ; φ_apply_φ := M.φ_sq
  g := M.g; g_symm := ⟨M.g_symm⟩; g_φ_φ := M.g_φ_φ
  g_nondegenerate :=
    ((⟨M.g_symm⟩ : M.g.IsSymm).isRefl).nondegenerate_iff_separatingLeft.mpr M.g_separating

@[simp, grind =] theorem toTauCeti_φ (M : AlmostParacontactMetric ℝ L) : M.toTauCeti.φ = M.φ := rfl
@[simp, grind =] theorem toTauCeti_ξ (M : AlmostParacontactMetric ℝ L) : M.toTauCeti.ξ = M.ξ := rfl
@[simp, grind =] theorem toTauCeti_η (M : AlmostParacontactMetric ℝ L) : M.toTauCeti.η = M.η := rfl
@[simp, grind =] theorem toTauCeti_g (M : AlmostParacontactMetric ℝ L) : M.toTauCeti.g = M.g := rfl

theorem exists_isArtinFramePair [FiniteDimensional ℝ L] (M : AlmostParacontactMetric ℝ L)
    (hdim : Module.finrank ℝ L = 3) : ∃ E₁ E₂ : L, M.IsArtinFramePair E₁ E₂ := by
  obtain ⟨EPos, ENeg, hA⟩ := M.toTauCeti.exists_isArtinFrame (n := 1) hdim
  refine ⟨EPos 0, ENeg 0, hA.φ_ePos 0, hA.φ_eNeg 0, hA.g_ePos_eNeg_self 0, fun X ↦ ?_⟩
  simpa [toTauCeti] using (hA.decomp X).symm

/-- Existence and uniqueness of `f : ℝ` with `dΦ = 2 f (η ∧ Φ)` and the exact 3D covariant
derivative formula for `(∇_X φ) Y` over `ℝ`. -/
theorem exists_dPhi_and_covDerivPhi_of_finrank_three [FiniteDimensional ℝ L]
    (M : AlmostParacontactMetric ℝ L) (hdim : Module.finrank ℝ L = 3) :
    ∃ f : ℝ, (∀ X Y Z : L, M.dPhi X Y Z = 2 * f * M.etaWedgePhi X Y Z) ∧
      (∀ X Z : L, M.g (M.conn X M.ξ) (M.φ Z) =
        f * M.fundamentalForm X Z + M.dEta X (M.φ Z) - M.g X (M.hOp Z)) ∧
      (∀ X Y Z : L, M.g (M.covDerivPhi X Y) Z =
        (f * M.fundamentalForm Y X + M.dEta (M.φ Y) X + M.g (M.hOp Y) X) * M.η Z -
        (f * M.fundamentalForm Z X + M.dEta (M.φ Z) X + M.g (M.hOp Z) X) * M.η Y) := by
  obtain ⟨E₁, E₂, hA⟩ := M.exists_isArtinFramePair hdim
  exact ⟨M.dPhiScalar E₁ E₂, hA.dPhi_eq_two_mul_etaWedgePhi, hA.g_conn_ξ_φ, hA.g_covDerivPhi_eq⟩

end TauCetiBridge
end AlmostParacontactMetric

/-! ### `[Nontrivial]` Witnesses (Positive, Negative, Erratum 1, and Erratum 8) -/

section FlatWitness
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "Ab3" => Trivial ℝ (Fin 3 → ℝ)
private def abE (i : Fin 3) : Ab3 := ⟨Pi.single i (1 : ℝ)⟩
private def abProj (i : Fin 3) : Ab3 →ₗ[ℝ] ℝ :=
  { toFun := fun x ↦ x.toLie i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private theorem abProj_abE (i j : Fin 3) : abProj i (abE j) = if i = j then 1 else 0 := by
  change (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i = _; simp [Pi.single_apply]
private theorem ab3_lie_zero (X Y : Ab3) : ⁅X, Y⁆ = 0 := by
  apply Trivial.ext; ext i; change X.toLie i * Y.toLie i - Y.toLie i * X.toLie i = 0; ring
private theorem ab3_expand (X : Ab3) :
    abProj 0 X • abE 0 + abProj 1 X • abE 1 + abProj 2 X • abE 2 = X := by
  apply Trivial.ext; ext j
  change X.toLie 0 * (Pi.single 0 1 : Fin 3 → ℝ) j + X.toLie 1 * (Pi.single 1 1 : Fin 3 → ℝ) j +
      X.toLie 2 * (Pi.single 2 1 : Fin 3 → ℝ) j = X.toLie j
  fin_cases j <;> simp

/-- Flat 3D paracosymplectic witness on the abelian Lie algebra `ℝ³`. -/
noncomputable def flatParacosymplecticModel : AlmostParacontactMetric ℝ Ab3 :=
  AlmostParacontactMetric.ofArtinFrame (abE 0) (abE 1) (abE 2) (abProj 0) (abProj 1) (abProj 2)
    (by simp [abProj_abE]) (by simp [abProj_abE]) (by simp [abProj_abE])
    (by simp [abProj_abE]) (by simp [abProj_abE]) (by simp [abProj_abE])
    (by simp [abProj_abE]) (by simp [abProj_abE]) (by simp [abProj_abE]) ab3_expand
private theorem flatParacosymplecticModel_artin :
    flatParacosymplecticModel.IsArtinFramePair (abE 1) (abE 2) :=
  AlmostParacontactMetric.ofArtinFrame_isArtinFramePair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
theorem flatParacosymplecticModel_isParacosymplectic :
    flatParacosymplecticModel.IsParacosymplectic := by
  refine ⟨⟨fun X Y ↦ ?_, fun X Y Z ↦ ?_⟩, fun X Y ↦ ?_⟩
  · rw [AlmostParacontactMetric.dEta_def, extDerivOne_def]
    simp [Trivial.lie_apply_eq_zero, ab3_lie_zero]
  · rw [AlmostParacontactMetric.dPhi_def, extDerivTwo_def]
    simp [Trivial.lie_apply_eq_zero, ab3_lie_zero]
  · rw [AlmostParacontactMetric.normalityTensor_def, nijenhuisTorsion_def,
      AlmostParacontactMetric.dEta_def, extDerivOne_def]
    simp [Trivial.lie_apply_eq_zero, ab3_lie_zero]
theorem flatParacosymplecticModel_isKappaNullity_zero :
    flatParacosymplecticModel.IsKappaNullitySpace 0 := by
  have hconn (X Y : Ab3) : flatParacosymplecticModel.conn X Y = 0 := by
    refine flatParacosymplecticModel.ext_g_left fun Z ↦ cancel_two ?_
    rw [flatParacosymplecticModel.two_mul_g_conn_eq_koszul, koszulRHS_def]
    simp [Trivial.lie_apply_eq_zero, ab3_lie_zero]
  intro X Y; simp [PseudoRiemannianMetric.riemann_def, hconn]
theorem flatParacosymplecticModel_not_isParacontactMetric :
    ¬ flatParacosymplecticModel.IsParacontactMetric := fun hP ↦ by
  have h0 := flatParacosymplecticModel_isParacosymplectic.1.1 (abE 1) (abE 2)
  have h1 := hP (abE 1) (abE 2)
  rw [h0, flatParacosymplecticModel_artin.fundamentalForm_e1_e2] at h1; norm_num at h1
end FlatWitness

section ParaKenmotsuWitness
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
/-- 3D solvable Lie subalgebra of `3×3` matrices supported in row `0`. -/
def paraKenmotsuSubalg : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {M | ∀ i j : Fin 3, i ≠ 0 → M i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb i j hi := by simp [ha i j hi, hb i j hi]
  smul_mem' c {A} ha i j hi := by simp [ha i j hi]
  lie_mem' {A B} ha hb i j hi := by
    change (A * B - B * A) i j = 0; simp [Matrix.mul_apply, ha i _ hi, hb i _ hi]
local notation "PK3" => Trivial ℝ paraKenmotsuSubalg
private def pkMat (t x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => -t | 0, 1 => x | 0, 2 => y | _, _ => 0
private def pkMk (t x y : ℝ) : PK3 :=
  ⟨⟨pkMat t x y, fun i j hi ↦ by fin_cases i <;> fin_cases j <;> simp_all [pkMat]⟩⟩
/-- Reeb generator of the 3D para-Kenmotsu witness. -/
def pkXi : PK3 := pkMk 1 0 0
/-- First Artin generator `E₁` of the 3D para-Kenmotsu witness. -/
def pkE1 : PK3 := pkMk 0 1 0
/-- Second Artin generator `E₂` of the 3D para-Kenmotsu witness. -/
def pkE2 : PK3 := pkMk 0 0 1
private def pkEta : PK3 →ₗ[ℝ] ℝ :=
  { toFun := fun X ↦ -(X.toLie.val 0 0)
    map_add' := fun X Y ↦ by change -(X.toLie.val 0 0 + Y.toLie.val 0 0) = _; ring
    map_smul' := fun r X ↦ by change -(r * X.toLie.val 0 0) = r * -(X.toLie.val 0 0); ring }
private def pkTheta1 : PK3 →ₗ[ℝ] ℝ :=
  { toFun := fun X ↦ X.toLie.val 0 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private def pkTheta2 : PK3 →ₗ[ℝ] ℝ :=
  { toFun := fun X ↦ X.toLie.val 0 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem pk_expand (X : PK3) :
    pkEta X • pkXi + pkTheta1 X • pkE1 + pkTheta2 X • pkE2 = X := by
  apply Trivial.ext; apply Subtype.ext; ext i j
  change -(X.toLie.val 0 0) * pkXi.toLie.val i j + X.toLie.val 0 1 * pkE1.toLie.val i j +
      X.toLie.val 0 2 * pkE2.toLie.val i j = X.toLie.val i j
  have h1 := X.toLie.property 1; have h2 := X.toLie.property 2
  fin_cases i <;> fin_cases j <;>
    simp [pkXi, pkE1, pkE2, pkMk, pkMat, h1, h2]

private theorem pk_bracket_xi_e1 : ⁅pkXi, pkE1⁆ = -pkE1 := by
  apply Trivial.ext; apply Subtype.ext; ext i j
  change (pkXi.toLie.val * pkE1.toLie.val - pkE1.toLie.val * pkXi.toLie.val) i j =
    -(pkE1.toLie.val i j)
  fin_cases i <;> fin_cases j <;>
    simp [pkXi, pkE1, pkMk, pkMat, Matrix.mul_apply, Fin.sum_univ_three]

private theorem pk_bracket_xi_e2 : ⁅pkXi, pkE2⁆ = -pkE2 := by
  apply Trivial.ext; apply Subtype.ext; ext i j
  change (pkXi.toLie.val * pkE2.toLie.val - pkE2.toLie.val * pkXi.toLie.val) i j =
    -(pkE2.toLie.val i j)
  fin_cases i <;> fin_cases j <;>
    simp [pkXi, pkE2, pkMk, pkMat, Matrix.mul_apply, Fin.sum_univ_three]

private theorem pk_eta_lie (X Y : PK3) : pkEta ⁅X, Y⁆ = 0 := by
  change -((X.toLie.val * Y.toLie.val - Y.toLie.val * X.toLie.val) 0 0) = 0
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
  rw [X.toLie.property 1 0 (by decide), X.toLie.property 2 0 (by decide),
    Y.toLie.property 1 0 (by decide), Y.toLie.property 2 0 (by decide)]; ring

/-- Canonical 3D para-Kenmotsu model (`f = 1`, `dη = 0`, `h = 0`). -/
noncomputable def paraKenmotsuModel : AlmostParacontactMetric ℝ PK3 :=
  AlmostParacontactMetric.ofArtinFrame pkXi pkE1 pkE2 pkEta pkTheta1 pkTheta2
    (by change -pkMat 1 0 0 0 0 = 1; simp [pkMat]) (by change -pkMat 0 1 0 0 0 = 0; simp [pkMat])
    (by change -pkMat 0 0 1 0 0 = 0; simp [pkMat]) (by change pkMat 1 0 0 0 1 = 0; simp [pkMat])
    (by change pkMat 0 1 0 0 1 = 1; simp [pkMat]) (by change pkMat 0 0 1 0 1 = 0; simp [pkMat])
    (by change pkMat 1 0 0 0 2 = 0; simp [pkMat]) (by change pkMat 0 1 0 0 2 = 0; simp [pkMat])
    (by change pkMat 0 0 1 0 2 = 1; simp [pkMat]) pk_expand

theorem paraKenmotsuModel_isArtinFramePair : paraKenmotsuModel.IsArtinFramePair pkE1 pkE2 :=
  AlmostParacontactMetric.ofArtinFrame_isArtinFramePair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem paraKenmotsuModel_dPhiScalar : paraKenmotsuModel.dPhiScalar pkE1 pkE2 = 1 := by
  have hA := paraKenmotsuModel_isArtinFramePair
  rw [hA.dPhiScalar_eq_brackets, show paraKenmotsuModel.ξ = pkXi from rfl,
    pk_bracket_xi_e1, pk_bracket_xi_e2, map_neg, map_neg, LinearMap.neg_apply,
    LinearMap.neg_apply, hA.g_e1_e2, hA.g_e2_e1]; norm_num

theorem paraKenmotsuModel_isAlmostParaKenmotsu : paraKenmotsuModel.IsAlmostParaKenmotsu := by
  refine ⟨fun X Y ↦ ?_, fun X Y Z ↦ ?_⟩
  · rw [AlmostParacontactMetric.dEta_def, extDerivOne_def, Trivial.lie_apply_eq_zero,
      Trivial.lie_apply_eq_zero, show paraKenmotsuModel.η = pkEta from rfl, pk_eta_lie]; norm_num
  · rw [paraKenmotsuModel_isArtinFramePair.dPhi_eq_two_mul_etaWedgePhi,
      paraKenmotsuModel_dPhiScalar, mul_one]

theorem paraKenmotsuModel_hOp_eq_zero (X : PK3) : paraKenmotsuModel.hOp X = 0 := by
  have hA := paraKenmotsuModel_isArtinFramePair
  have h1 : paraKenmotsuModel.hOp pkE1 = 0 := by
    rw [hA.hOp_e1, show paraKenmotsuModel.ξ = pkXi from rfl, pk_bracket_xi_e1, map_neg,
      hA.η_e1, neg_zero, zero_smul, smul_zero, zero_add, map_neg, LinearMap.neg_apply,
      hA.g_e1_e1, neg_zero, zero_smul]
  have h2 : paraKenmotsuModel.hOp pkE2 = 0 := by
    rw [hA.hOp_e2, show paraKenmotsuModel.ξ = pkXi from rfl, pk_bracket_xi_e2, map_neg,
      hA.η_e2, neg_zero, zero_smul, smul_zero, zero_sub, map_neg, LinearMap.neg_apply,
      hA.g_e2_e2, neg_zero, zero_smul, neg_zero]
  rw [← hA.decomp X, map_add, map_add, map_smul, map_smul, map_smul, paraKenmotsuModel.hOp_ξ,
    h1, h2]; simp

theorem paraKenmotsuModel_isNormal : paraKenmotsuModel.IsNormal :=
  paraKenmotsuModel_isArtinFramePair.isNormal_iff_dEta_ξ_and_hOp.mpr
    ⟨fun X ↦ paraKenmotsuModel_isAlmostParaKenmotsu.1 _ X, paraKenmotsuModel_hOp_eq_zero⟩

/-- Non-triviality witness on `paraKenmotsuModel` verifying the exact coefficient `f`:
`g(∇_{E₁} ξ, φ E₂) = -1 ≠ -1 / 2`. -/
theorem paraKenmotsuModel_erratum8_counterexample :
    paraKenmotsuModel.g (paraKenmotsuModel.conn pkE1 paraKenmotsuModel.ξ)
        (paraKenmotsuModel.φ pkE2) = -1 ∧
      paraKenmotsuModel.g (paraKenmotsuModel.conn pkE1 paraKenmotsuModel.ξ)
        (paraKenmotsuModel.φ pkE2) ≠
        (paraKenmotsuModel.dPhiScalar pkE1 pkE2 / 2) *
          paraKenmotsuModel.fundamentalForm pkE1 pkE2 +
          paraKenmotsuModel.dEta pkE1 (paraKenmotsuModel.φ pkE2) -
          paraKenmotsuModel.g pkE1 (paraKenmotsuModel.hOp pkE2) := by
  have hA := paraKenmotsuModel_isArtinFramePair
  have hval : paraKenmotsuModel.g (paraKenmotsuModel.conn pkE1 paraKenmotsuModel.ξ)
      (paraKenmotsuModel.φ pkE2) = -1 := by
    rw [hA.g_conn_ξ_φ, paraKenmotsuModel_dPhiScalar, hA.fundamentalForm_e1_e2,
      paraKenmotsuModel_isAlmostParaKenmotsu.1, paraKenmotsuModel_hOp_eq_zero, map_zero]; norm_num
  refine ⟨hval, ?_⟩
  rw [hval, paraKenmotsuModel_dPhiScalar, hA.fundamentalForm_e1_e2,
    paraKenmotsuModel_isAlmostParaKenmotsu.1, paraKenmotsuModel_hOp_eq_zero, map_zero]; norm_num
end ParaKenmotsuWitness

section SL2ParaSasakianWitness
open LieAlgebra.SpecialLinear

local notation "SL2" => Trivial ℝ (sl (Fin 2) ℝ)
private def pslMat (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => -a
private def pslMk (a b c : ℝ) : SL2 :=
  ⟨⟨pslMat a b c, LinearMap.mem_ker.mpr <| by
    change Matrix.trace (pslMat a b c) = 0
    simp [Matrix.trace, Matrix.diag, pslMat, Fin.sum_univ_two]⟩⟩
/-- Reeb generator of the `sl(2, ℝ)` para-Sasakian witness. -/
noncomputable def sl2Xi : SL2 := pslMk (1 / 2) 0 0
/-- First Artin generator `E₁` of the `sl(2, ℝ)` para-Sasakian witness. -/
def sl2E1 : SL2 := pslMk 0 1 0
/-- Second Artin generator `E₂` of the `sl(2, ℝ)` para-Sasakian witness. -/
def sl2E2 : SL2 := pslMk 0 0 1
private def sl2Eta : SL2 →ₗ[ℝ] ℝ :=
  { toFun := fun X ↦ (2 : ℝ) * X.toLie.val 0 0
    map_add' := fun X Y ↦ by change (2 : ℝ) * (X.toLie.val 0 0 + Y.toLie.val 0 0) = _; ring
    map_smul' := fun r X ↦ by
      change (2 : ℝ) * (r * X.toLie.val 0 0) = r * ((2 : ℝ) * X.toLie.val 0 0); ring }
private def sl2Theta1 : SL2 →ₗ[ℝ] ℝ :=
  { toFun := fun X ↦ X.toLie.val 0 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private def sl2Theta2 : SL2 →ₗ[ℝ] ℝ :=
  { toFun := fun X ↦ X.toLie.val 1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem sl2_artin_expand (X : SL2) :
    sl2Eta X • sl2Xi + sl2Theta1 X • sl2E1 + sl2Theta2 X • sl2E2 = X := by
  apply Trivial.ext; apply Subtype.ext; ext i j
  have ht : X.toLie.val 0 0 + X.toLie.val 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using LinearMap.mem_ker.mp X.toLie.property
  change (2 * X.toLie.val 0 0) * sl2Xi.toLie.val i j + X.toLie.val 0 1 * sl2E1.toLie.val i j +
      X.toLie.val 1 0 * sl2E2.toLie.val i j = X.toLie.val i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Xi, sl2E1, sl2E2, pslMk, pslMat] <;> linarith

private theorem sl2_lie_xi_e : ⁅sl2Xi, sl2E1⁆ = sl2E1 := by
  apply Trivial.ext; apply Subtype.ext; ext i j
  change (sl2Xi.toLie.val * sl2E1.toLie.val - sl2E1.toLie.val * sl2Xi.toLie.val) i j =
    sl2E1.toLie.val i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Xi, sl2E1, pslMk, pslMat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

private theorem sl2_lie_xi_f : ⁅sl2Xi, sl2E2⁆ = -sl2E2 := by
  apply Trivial.ext; apply Subtype.ext; ext i j
  change (sl2Xi.toLie.val * sl2E2.toLie.val - sl2E2.toLie.val * sl2Xi.toLie.val) i j =
    -(sl2E2.toLie.val i j)
  fin_cases i <;> fin_cases j <;>
    simp [sl2Xi, sl2E2, pslMk, pslMat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num

private theorem sl2_lie_e_f : ⁅sl2E1, sl2E2⁆ = (2 : ℝ) • sl2Xi := by
  apply Trivial.ext; apply Subtype.ext; ext i j
  change (sl2E1.toLie.val * sl2E2.toLie.val - sl2E2.toLie.val * sl2E1.toLie.val) i j =
    2 * sl2Xi.toLie.val i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Xi, sl2E1, sl2E2, pslMk, pslMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Canonical 3D para-Sasakian model on `Trivial ℝ (sl (Fin 2) ℝ)` (`κ = -1`, `μ = 0`). -/
noncomputable def sl2ParaSasakianModel : AlmostParacontactMetric ℝ SL2 :=
  AlmostParacontactMetric.ofArtinFrame sl2Xi sl2E1 sl2E2 sl2Eta sl2Theta1 sl2Theta2
    (by change 2 * pslMat (1 / 2) 0 0 0 0 = 1; simp [pslMat])
    (by change 2 * pslMat 0 1 0 0 0 = 0; simp [pslMat])
    (by change 2 * pslMat 0 0 1 0 0 = 0; simp [pslMat])
    (by change pslMat (1 / 2) 0 0 0 1 = 0; simp [pslMat])
    (by change pslMat 0 1 0 0 1 = 1; simp [pslMat])
    (by change pslMat 0 0 1 0 1 = 0; simp [pslMat])
    (by change pslMat (1 / 2) 0 0 1 0 = 0; simp [pslMat])
    (by change pslMat 0 1 0 1 0 = 0; simp [pslMat])
    (by change pslMat 0 0 1 1 0 = 1; simp [pslMat]) sl2_artin_expand

theorem sl2ParaSasakianModel_isArtinFramePair :
    sl2ParaSasakianModel.IsArtinFramePair sl2E1 sl2E2 :=
  AlmostParacontactMetric.ofArtinFrame_isArtinFramePair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem sl2ParaSasakianModel_isParacontactMetric :
    sl2ParaSasakianModel.IsParacontactMetric := fun X Y ↦ by
  have hA := sl2ParaSasakianModel_isArtinFramePair
  refine sub_eq_zero.mp (hA.skew_bilinear_eq_zero
    (fun U V ↦ sl2ParaSasakianModel.dEta U V - sl2ParaSasakianModel.fundamentalForm U V)
    (fun U V ↦ by rw [sl2ParaSasakianModel.dEta_skew, sl2ParaSasakianModel.fundamentalForm_skew]
                  ring)
    (fun U ↦ by rw [sl2ParaSasakianModel.dEta_self, sl2ParaSasakianModel.fundamentalForm_self]
                ring)
    (fun U₁ U₂ V ↦ by rw [sl2ParaSasakianModel.dEta_add_left, map_add, LinearMap.add_apply]; ring)
    (fun a U V ↦ by rw [sl2ParaSasakianModel.dEta_smul_left, map_smul, LinearMap.smul_apply,
                        smul_eq_mul]; ring)
    ?_ ?_ ?_ X Y)
  · rw [hA.dEta_ξ_e1, show sl2ParaSasakianModel.ξ = sl2Xi from rfl, sl2_lie_xi_e,
      hA.η_e1, smul_zero, show sl2Xi = sl2ParaSasakianModel.ξ from rfl,
      sl2ParaSasakianModel.fundamentalForm_ξ_left, sub_self]
  · rw [hA.dEta_ξ_e2, show sl2ParaSasakianModel.ξ = sl2Xi from rfl, sl2_lie_xi_f,
      map_neg, hA.η_e2, neg_zero, smul_zero, show sl2Xi = sl2ParaSasakianModel.ξ from rfl,
      sl2ParaSasakianModel.fundamentalForm_ξ_left, sub_self]
  · rw [hA.dEta_e1_e2, sl2_lie_e_f, map_smul, show sl2Xi = sl2ParaSasakianModel.ξ from rfl,
      sl2ParaSasakianModel.η_ξ, hA.fundamentalForm_e1_e2]; norm_num

theorem sl2ParaSasakianModel_hOp_eq_zero (X : SL2) : sl2ParaSasakianModel.hOp X = 0 := by
  have hA := sl2ParaSasakianModel_isArtinFramePair
  have h1 : sl2ParaSasakianModel.hOp sl2E1 = 0 := by
    rw [hA.hOp_e1, show sl2ParaSasakianModel.ξ = sl2Xi from rfl, sl2_lie_xi_e,
      hA.η_e1, zero_smul, smul_zero, zero_add, hA.g_e1_e1, zero_smul]
  have h2 : sl2ParaSasakianModel.hOp sl2E2 = 0 := by
    rw [hA.hOp_e2, show sl2ParaSasakianModel.ξ = sl2Xi from rfl, sl2_lie_xi_f,
      map_neg, hA.η_e2, neg_zero, zero_smul, smul_zero, zero_sub, map_neg, LinearMap.neg_apply,
      hA.g_e2_e2, neg_zero, zero_smul, neg_zero]
  rw [← hA.decomp X, map_add, map_add, map_smul, map_smul, map_smul,
    sl2ParaSasakianModel.hOp_ξ, h1, h2]; simp

theorem sl2ParaSasakianModel_isParaSasakian : sl2ParaSasakianModel.IsParaSasakian :=
  ⟨sl2ParaSasakianModel_isParacontactMetric,
    sl2ParaSasakianModel_isArtinFramePair.isNormal_iff_dEta_ξ_and_hOp.mpr
      ⟨sl2ParaSasakianModel_isParacontactMetric.dEta_ξ_left, sl2ParaSasakianModel_hOp_eq_zero⟩⟩

theorem sl2ParaSasakianModel_isKappaNullity_neg_one :
    sl2ParaSasakianModel.IsKappaNullitySpace (-1) := by
  have hP := sl2ParaSasakianModel_isParacontactMetric
  have hconn_ξ (W : SL2) : sl2ParaSasakianModel.conn W sl2ParaSasakianModel.ξ =
      -sl2ParaSasakianModel.φ W := by
    rw [hP.conn_ξ, sl2ParaSasakianModel_hOp_eq_zero, map_zero, add_zero]
  intro X Y
  rw [PseudoRiemannianMetric.riemann_def, hconn_ξ Y, hconn_ξ X, hconn_ξ ⁅X, Y⁆,
    map_neg, map_neg, ← sl2ParaSasakianModel.torsion_free X Y,
    show sl2ParaSasakianModel.conn X (sl2ParaSasakianModel.φ Y) =
      sl2ParaSasakianModel.covDerivPhi X Y +
        sl2ParaSasakianModel.φ (sl2ParaSasakianModel.conn X Y) by
      rw [AlmostParacontactMetric.covDerivPhi_def]; abel,
    show sl2ParaSasakianModel.conn Y (sl2ParaSasakianModel.φ X) =
      sl2ParaSasakianModel.covDerivPhi Y X +
        sl2ParaSasakianModel.φ (sl2ParaSasakianModel.conn Y X) by
      rw [AlmostParacontactMetric.covDerivPhi_def]; abel,
    map_sub, sl2ParaSasakianModel_isArtinFramePair.covDerivPhi_of_isParacontactMetric hP X Y,
    sl2ParaSasakianModel_isArtinFramePair.covDerivPhi_of_isParacontactMetric hP Y X,
    sl2ParaSasakianModel_hOp_eq_zero X, sl2ParaSasakianModel_hOp_eq_zero Y, sub_zero, sub_zero,
    sl2ParaSasakianModel.g_symm Y X]
  module

/-- Non-flatness witness on `sl2ParaSasakianModel`: `R(E₁, E₂) E₁ = E₁ ≠ 0`. -/
theorem sl2ParaSasakianModel_erratum1_counterexample (κ μ : ℝ) :
    sl2ParaSasakianModel.riemann sl2E1 sl2E2 sl2E1 = sl2E1 ∧
      sl2ParaSasakianModel.riemann sl2E1 sl2E2 sl2E1 ≠
        κ • (sl2ParaSasakianModel.η sl2E2 • sl2E1 - sl2ParaSasakianModel.η sl2E1 • sl2E2) +
          μ • (sl2ParaSasakianModel.η sl2E2 • sl2ParaSasakianModel.hOp sl2E1 -
                sl2ParaSasakianModel.η sl2E1 • sl2ParaSasakianModel.hOp sl2E2) := by
  have hA := sl2ParaSasakianModel_isArtinFramePair
  have hξ : sl2ParaSasakianModel.ξ = sl2Xi := rfl
  have heξ : ⁅sl2E1, sl2Xi⁆ = -sl2E1 := by rw [← lie_skew, sl2_lie_xi_e]
  have hfξ : ⁅sl2E2, sl2Xi⁆ = sl2E2 := by rw [← lie_skew, sl2_lie_xi_f, neg_neg]
  have hfe : ⁅sl2E2, sl2E1⁆ = -((2 : ℝ) • sl2Xi) := by rw [← lie_skew, sl2_lie_e_f]
  have hconn_e_f : sl2ParaSasakianModel.conn sl2E1 sl2E2 = sl2Xi := by
    refine sl2ParaSasakianModel.ext_g_left fun Z ↦ cancel_two ?_
    rw [sl2ParaSasakianModel.two_mul_g_conn_eq_koszul, koszulRHS_def]
    simp only [Trivial.lie_apply_eq_zero, zero_add, add_zero, sub_zero]
    rw [← hA.decomp Z, hξ]
    simp only [lie_add, lie_smul, sl2_lie_e_f, heξ, hfξ, lie_self, hfe, map_add, map_smul,
      map_neg, map_zero, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      LinearMap.zero_apply, smul_eq_mul]
    rw [← hξ, sl2ParaSasakianModel.g_ξ_ξ, hA.g_e1_e2, hA.g_e2_e1, hA.g_ξ_e1, hA.g_ξ_e2]; ring
  have hconn_e_e : sl2ParaSasakianModel.conn sl2E1 sl2E1 = 0 := by
    refine sl2ParaSasakianModel.ext_g_left fun Z ↦ cancel_two ?_
    rw [sl2ParaSasakianModel.two_mul_g_conn_eq_koszul, koszulRHS_def]
    simp only [Trivial.lie_apply_eq_zero, lie_self, map_zero, LinearMap.zero_apply,
      add_zero, sub_zero]
    rw [← hA.decomp Z, hξ]
    simp only [lie_add, lie_smul, heξ, lie_self, sl2_lie_e_f,
      map_add, map_smul, map_neg, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, LinearMap.zero_apply, smul_eq_mul]
    rw [← hξ, hA.g_e1_e1, hA.g_ξ_e1]; ring
  have hconn_ξ_e : sl2ParaSasakianModel.conn sl2Xi sl2E1 = 0 := by
    have h1 : sl2ParaSasakianModel.conn sl2E1 sl2Xi = -sl2E1 := by
      simpa [sl2ParaSasakianModel_hOp_eq_zero, hA.φ_e1, hξ] using
        sl2ParaSasakianModel_isParacontactMetric.conn_ξ sl2E1
    have htf := sl2ParaSasakianModel.torsion_free sl2Xi sl2E1
    rw [sl2_lie_xi_e, h1, sub_neg_eq_add] at htf
    exact add_right_cancel (htf.trans (zero_add sl2E1).symm)
  have hconn_f_e : sl2ParaSasakianModel.conn sl2E2 sl2E1 = -sl2Xi := by
    have htf := sl2ParaSasakianModel.torsion_free sl2E1 sl2E2
    rw [hconn_e_f, sl2_lie_e_f] at htf
    exact eq_of_sub_eq_zero <| by
      rw [← sub_eq_zero] at htf; convert neg_eq_zero.mpr htf using 1; module
  have hR : sl2ParaSasakianModel.riemann sl2E1 sl2E2 sl2E1 = sl2E1 := by
    rw [PseudoRiemannianMetric.riemann_def, hconn_f_e, hconn_e_e, sl2_lie_e_f, map_neg, map_zero,
      show sl2ParaSasakianModel.conn sl2E1 sl2Xi = -sl2E1 by
        simpa [sl2ParaSasakianModel_hOp_eq_zero, hA.φ_e1,
          show sl2ParaSasakianModel.ξ = sl2Xi from rfl] using
          sl2ParaSasakianModel_isParacontactMetric.conn_ξ sl2E1,
      show sl2ParaSasakianModel.conn ((2 : ℝ) • sl2Xi) sl2E1 = 0 by
        rw [Connection.map_smul_left, hconn_ξ_e, smul_zero]]
    abel
  refine ⟨hR, fun heq ↦ ?_⟩
  rw [hR, hA.η_e1, hA.η_e2] at heq
  simp only [zero_smul, sub_zero, smul_zero, add_zero] at heq
  have h01 := congrArg (fun X : SL2 ↦ X.toLie.val 0 1) heq
  change pslMat 0 1 0 0 1 = 0 at h01; simp [pslMat] at h01
end SL2ParaSasakianWitness

end LieRinehartAlgebra
