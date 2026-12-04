module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Friedlander Forward Radiation Fields and Unitary Energy Conservation

This module formalizes Friedlander forward radiation operators on complex seminormed initial-data
spaces together with their automatic isometric energy-conservation laws, continuous linear evolution
equivalences, concrete oscillatory circle-harmonic realizations, and contraction sharpness
theorems:

- `Microlocal.FriedlanderRadiationOperator`: bundled one-parameter continuous $\mathbb{C}$-linear
  evolution group $U(t)$ on `InitSpace`, $\mathbb{C}$-linear forward radiation map
  $\mathcal{R}_+ : \mathrm{InitSpace} \to (\mathbb{R} \to \mathrm{Sphere} \to \mathbb{C})$, and
  cylindrical radiation $\mathbb{C}$-seminorm `radSeminorm` satisfying identity and additive group
  laws, forward translation intertwining
  $\mathcal{R}_+(U(T) \psi_0)(s, \theta) = \mathcal{R}_+(\psi_0)(s + T, \theta)$, spatial energy
  contraction $\|U(T) \psi_0\| \le \|\psi_0\|$, and radiation contraction
  $\|\mathcal{R}_+(\psi_0)\|_{\mathrm{rad}} \le \|\psi_0\|$.
- Group inversion (`Microlocal.FriedlanderRadiationOperator.evolGroup_neg_comp`,
  `Microlocal.FriedlanderRadiationOperator.comp_evolGroup_neg`), continuous $\mathbb{C}$-linear
  equivalences (`Microlocal.FriedlanderRadiationOperator.evolGroupEquiv`), automatic isometric
  energy conservation (`Microlocal.FriedlanderRadiationOperator.norm_evolGroup_eq`), operator-norm
  bounds (`Microlocal.FriedlanderRadiationOperator.opNorm_evolGroup_le_one`,
  `Microlocal.FriedlanderRadiationOperator.opNorm_evolGroup_eq_one`), and evolved radiation shift
  and seminorm bounds (`Microlocal.FriedlanderRadiationOperator.radMap_evol_sub`,
  `Microlocal.FriedlanderRadiationOperator.radSeminorm_evol_le`,
  `Microlocal.FriedlanderRadiationOperator.radSeminorm_shift_radMap_le`).
- Concrete oscillatory realization `Microlocal.phaseRotationRadiationOp` on `ℂ` and `Circle`
  ($U(T) z = e^{i T} z$, $\mathcal{R}_+(z)(s, \theta) = e^{i s} \theta z$,
  `Microlocal.evalOriginCircleSeminorm`), half-period negation identity and non-identity evolution
  witness (`Microlocal.phaseRotationRadiationOp_evolGroup_pi`,
  `Microlocal.evolGroup_pi_ne_id_phaseRotationRadiationOp`), nontrivial existence witness
  `Microlocal.exists_nontrivial_friedlanderRadiationOperator`, and contraction sharpness theorems
  `Microlocal.not_exists_friedlanderRadiationOperator_amplifying` and
  `Microlocal.not_exists_friedlanderRadiationOperator_expEvol`.

## Main declarations

- `Microlocal.FriedlanderRadiationOperator`: bundled Friedlander forward radiation operator on a
  complex seminormed initial-data space `InitSpace` and angular profile carrier `Sphere`.
- `Microlocal.FriedlanderRadiationOperator.evolGroupEquiv`: continuous $\mathbb{C}$-linear
  equivalence $U(T) : \mathrm{InitSpace} \simeq_L[\mathbb{C}] \mathrm{InitSpace}$ with inverse
  $U(-T)$.
- `Microlocal.FriedlanderRadiationOperator.norm_evolGroup_eq`: automatic isometric spatial energy
  conservation $\|U(T) \psi_0\| = \|\psi_0\|$ deduced from group invertibility and contraction.
- `Microlocal.evalOriginCircleSeminorm`, `Microlocal.phaseRotationRadiationMap`,
  `Microlocal.phaseRotationRadiationOp`, `Microlocal.phaseRotationRadiationOp_evolGroup_pi`:
  oscillatory phase-rotation realization over `Circle` and half-period negation identity.
- `Microlocal.amplifyingRadiationMap`,
  `Microlocal.not_exists_friedlanderRadiationOperator_amplifying`,
  `Microlocal.not_exists_friedlanderRadiationOperator_expEvol`: sharpness witnesses refuting
  non-contractive radiation maps and exponentially growing evolution families.
-/

@[expose] public section

namespace Microlocal

section FriedlanderRadiationStructure

/-- A Friedlander forward radiation operator on a complex seminormed initial-data space `InitSpace`
and angular profile space `Sphere` packages a one-parameter group of continuous $\mathbb{C}$-linear
time-evolution operators $U(t)$, a $\mathbb{C}$-linear forward radiation map $\mathcal{R}_+$ into
cylindrical profiles $\mathbb{R} \to \mathrm{Sphere} \to \mathbb{C}$, and a cylindrical radiation
$\mathbb{C}$-seminorm `radSeminorm` intertwining time evolution with forward translation along
$\mathbb{R}$ and contracting spatial norm into cylindrical radiation energy. -/
@[ext, grind ext]
structure FriedlanderRadiationOperator (InitSpace Sphere : Type*)
    [SeminormedAddCommGroup InitSpace] [NormedSpace ℂ InitSpace] where
  /-- One-parameter continuous $\mathbb{C}$-linear evolution group $U(t)$ ($t \in \mathbb{R}$). -/
  evolGroup : ℝ → (InitSpace →L[ℂ] InitSpace)
  /-- $\mathbb{C}$-linear forward radiation map $\mathcal{R}_+$ into cylindrical profiles
  $\mathbb{R} \to \mathrm{Sphere} \to \mathbb{C}$. -/
  radMap : InitSpace →ₗ[ℂ] (ℝ → Sphere → ℂ)
  /-- Cylindrical radiation $\mathbb{C}$-seminorm $\|\cdot\|_{\mathrm{rad}}$ on profiles
  $\mathbb{R} \to \mathrm{Sphere} \to \mathbb{C}$. -/
  radSeminorm : Seminorm ℂ (ℝ → Sphere → ℂ)
  /-- Identity evolution law $U(0) = \mathrm{Id}$. -/
  evolGroup_zero : evolGroup 0 = ContinuousLinearMap.id ℂ InitSpace
  /-- One-parameter group composition law $U(t_1 + t_2) = U(t_1) \circ U(t_2)$. -/
  evolGroup_add : ∀ t₁ t₂ : ℝ, evolGroup (t₁ + t₂) = (evolGroup t₁).comp (evolGroup t₂)
  /-- Forward translation intertwining
  $\mathcal{R}_+(U(T) \psi_0)(s, \theta) = \mathcal{R}_+(\psi_0)(s + T, \theta)$. -/
  radMap_evol : ∀ (T : ℝ) (ψ₀ : InitSpace) (s : ℝ) (θ : Sphere),
    radMap (evolGroup T ψ₀) s θ = radMap ψ₀ (s + T) θ
  /-- Contractive spatial energy bound $\|U(T) \psi_0\| \le \|\psi_0\|$. -/
  norm_evolGroup_le : ∀ (T : ℝ) (ψ₀ : InitSpace), ‖evolGroup T ψ₀‖ ≤ ‖ψ₀‖
  /-- Contractive forward radiation bound $\|\mathcal{R}_+(\psi_0)\|_{\mathrm{rad}} \le \|\psi_0\|$.
  -/
  radSeminorm_radMap_le : ∀ ψ₀ : InitSpace, radSeminorm (radMap ψ₀) ≤ ‖ψ₀‖

end FriedlanderRadiationStructure

namespace FriedlanderRadiationOperator

section SeminormedTheory

variable {InitSpace Sphere : Type*} [SeminormedAddCommGroup InitSpace]
  [NormedSpace ℂ InitSpace] (F : FriedlanderRadiationOperator InitSpace Sphere)

/-- Eta-reduction law for `FriedlanderRadiationOperator.mk`. -/
@[simp, grind =]
lemma mk_eta :
    mk F.evolGroup F.radMap F.radSeminorm F.evolGroup_zero F.evolGroup_add F.radMap_evol
      F.norm_evolGroup_le F.radSeminorm_radMap_le = F := rfl

/-- At time $t = 0$, the evolution operator acts as the identity on `InitSpace`. -/
@[simp, grind =]
lemma evolGroup_zero_apply (ψ₀ : InitSpace) : F.evolGroup 0 ψ₀ = ψ₀ := by
  rw [F.evolGroup_zero]; rfl

/-- Pointwise composition formula $U(t_1 + t_2) \psi_0 = U(t_1) (U(t_2) \psi_0)$. -/
lemma evolGroup_add_apply (t₁ t₂ : ℝ) (ψ₀ : InitSpace) :
    F.evolGroup (t₁ + t₂) ψ₀ = F.evolGroup t₁ (F.evolGroup t₂ ψ₀) := by
  rw [F.evolGroup_add]; rfl

/-- Left inverse operator identity $U(-T) \circ U(T) = \mathrm{Id}$. -/
@[simp, grind =]
theorem evolGroup_neg_comp (T : ℝ) :
    (F.evolGroup (-T)).comp (F.evolGroup T) = ContinuousLinearMap.id ℂ InitSpace := by
  rw [← F.evolGroup_add, neg_add_cancel, F.evolGroup_zero]

/-- Right inverse operator identity $U(T) \circ U(-T) = \mathrm{Id}$. -/
@[simp, grind =]
theorem comp_evolGroup_neg (T : ℝ) :
    (F.evolGroup T).comp (F.evolGroup (-T)) = ContinuousLinearMap.id ℂ InitSpace := by
  rw [← F.evolGroup_add, add_neg_cancel, F.evolGroup_zero]

/-- Pointwise left cancellation $U(-T) (U(T) \psi_0) = \psi_0$. -/
@[simp, grind =]
lemma evolGroup_neg_apply_self (T : ℝ) (ψ₀ : InitSpace) :
    F.evolGroup (-T) (F.evolGroup T ψ₀) = ψ₀ :=
  DFunLike.congr_fun (F.evolGroup_neg_comp T) ψ₀

/-- Pointwise right cancellation $U(T) (U(-T) \psi_0) = \psi_0$. -/
@[simp, grind =]
lemma evolGroup_apply_neg_self (T : ℝ) (ψ₀ : InitSpace) :
    F.evolGroup T (F.evolGroup (-T) ψ₀) = ψ₀ :=
  DFunLike.congr_fun (F.comp_evolGroup_neg T) ψ₀

/-- Commutativity $U(t_1) \circ U(t_2) = U(t_2) \circ U(t_1)$ of the one-parameter evolution group.
-/
theorem evolGroup_comm (t₁ t₂ : ℝ) :
    (F.evolGroup t₁).comp (F.evolGroup t₂) = (F.evolGroup t₂).comp (F.evolGroup t₁) := by
  rw [← F.evolGroup_add, add_comm, F.evolGroup_add]

/-- Continuous $\mathbb{C}$-linear equivalence $U(T) : \mathrm{InitSpace} \simeq_L[\mathbb{C}]
\mathrm{InitSpace}$ with explicit inverse $U(-T)$. -/
def evolGroupEquiv (T : ℝ) : InitSpace ≃L[ℂ] InitSpace :=
  ContinuousLinearEquiv.equivOfInverse (F.evolGroup T) (F.evolGroup (-T))
    (F.evolGroup_neg_apply_self T) (F.evolGroup_apply_neg_self T)

/-- Pointwise action of `evolGroupEquiv T` coincides with `evolGroup T`. -/
@[simp, grind =]
lemma evolGroupEquiv_apply (T : ℝ) (ψ₀ : InitSpace) :
    F.evolGroupEquiv T ψ₀ = F.evolGroup T ψ₀ := rfl

/-- Pointwise action of the inverse equivalence `(evolGroupEquiv T).symm` coincides with
`evolGroup (-T)`. -/
@[simp, grind =]
lemma evolGroupEquiv_symm_apply (T : ℝ) (ψ₀ : InitSpace) :
    (F.evolGroupEquiv T).symm ψ₀ = F.evolGroup (-T) ψ₀ := rfl

/-- Definitional formula for `evolGroupEquiv` via `ContinuousLinearEquiv.equivOfInverse`. -/
lemma evolGroupEquiv_def (T : ℝ) :
    F.evolGroupEquiv T =
      ContinuousLinearEquiv.equivOfInverse (F.evolGroup T) (F.evolGroup (-T))
        (F.evolGroup_neg_apply_self T) (F.evolGroup_apply_neg_self T) := rfl

/-- At $T = 0$, `evolGroupEquiv 0` is the identity continuous $\mathbb{C}$-linear equivalence. -/
theorem evolGroupEquiv_zero :
    F.evolGroupEquiv 0 = ContinuousLinearEquiv.refl ℂ InitSpace := by
  ext ψ₀; simp

/-- Additive group homomorphism law for `evolGroupEquiv` with respect to equivalence composition. -/
theorem evolGroupEquiv_add (t₁ t₂ : ℝ) :
    F.evolGroupEquiv (t₁ + t₂) = (F.evolGroupEquiv t₂).trans (F.evolGroupEquiv t₁) := by
  ext ψ₀; exact F.evolGroup_add_apply t₁ t₂ ψ₀

/-- Automatic isometric spatial energy conservation: because $U(-T) \circ U(T) = \mathrm{Id}$ and
both $U(T)$ and $U(-T)$ contract the seminorm on `InitSpace`, every $U(T)$ preserves norms
exactly. -/
@[simp, grind =]
theorem norm_evolGroup_eq (T : ℝ) (ψ₀ : InitSpace) :
    ‖F.evolGroup T ψ₀‖ = ‖ψ₀‖ := by
  refine le_antisymm (F.norm_evolGroup_le T ψ₀) ?_
  calc
    ‖ψ₀‖ = ‖F.evolGroup (-T) (F.evolGroup T ψ₀)‖ := by rw [F.evolGroup_neg_apply_self]
    _ ≤ ‖F.evolGroup T ψ₀‖ := F.norm_evolGroup_le (-T) (F.evolGroup T ψ₀)

/-- Operator-norm contraction $\|U(T)\| \le 1$ of every evolution operator $U(T)$. -/
theorem opNorm_evolGroup_le_one (T : ℝ) : ‖F.evolGroup T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound (F.evolGroup T) zero_le_one fun ψ₀ ↦ ?_
  rw [one_mul, F.norm_evolGroup_eq]

/-- Zero-time radiation identity $\mathcal{R}_+(U(0) \psi_0)(s, \theta) =
\mathcal{R}_+(\psi_0)(s, \theta)$. -/
theorem radMap_evol_zero (ψ₀ : InitSpace) (s : ℝ) (θ : Sphere) :
    F.radMap (F.evolGroup 0 ψ₀) s θ = F.radMap ψ₀ s θ := by
  rw [F.radMap_evol 0 ψ₀ s θ, add_zero]

/-- Two-step forward translation law $\mathcal{R}_+(U(T_1 + T_2) \psi_0)(s, \theta) =
\mathcal{R}_+(\psi_0)(s + T_1 + T_2, \theta)$. -/
theorem radMap_evol_add (T₁ T₂ : ℝ) (ψ₀ : InitSpace) (s : ℝ) (θ : Sphere) :
    F.radMap (F.evolGroup (T₁ + T₂) ψ₀) s θ = F.radMap ψ₀ (s + T₁ + T₂) θ := by
  rw [F.radMap_evol (T₁ + T₂) ψ₀ s θ, add_assoc]

/-- Backward shift intertwining under the inverse equivalence $(U(T))^{-1} = U(-T)$:
$\mathcal{R}_+((U(T))^{-1} \psi_0)(s, \theta) = \mathcal{R}_+(\psi_0)(s - T, \theta)$. -/
theorem radMap_evol_sub (T : ℝ) (ψ₀ : InitSpace) (s : ℝ) (θ : Sphere) :
    F.radMap ((F.evolGroupEquiv T).symm ψ₀) s θ = F.radMap ψ₀ (s - T) θ := by
  rw [evolGroupEquiv_symm_apply, F.radMap_evol (-T) ψ₀ s θ, sub_eq_add_neg]

/-- Nonnegativity of the cylindrical radiation seminorm `radSeminorm`. -/
theorem radSeminorm_nonneg (G : ℝ → Sphere → ℂ) : 0 ≤ F.radSeminorm G :=
  apply_nonneg F.radSeminorm G

/-- Uniform cylindrical radiation energy bound $\|\mathcal{R}_+(U(T) \psi_0)\|_{\mathrm{rad}} \le
\|\psi_0\|$ along evolved states. -/
theorem radSeminorm_evol_le (T : ℝ) (ψ₀ : InitSpace) :
    F.radSeminorm (F.radMap (F.evolGroup T ψ₀)) ≤ ‖ψ₀‖ :=
  (F.radSeminorm_radMap_le (F.evolGroup T ψ₀)).trans_eq (F.norm_evolGroup_eq T ψ₀)

/-- Uniform cylindrical radiation energy bound on every translated radiation profile
$(s, \theta) \mapsto \mathcal{R}_+(\psi_0)(s + T, \theta)$. -/
theorem radSeminorm_shift_radMap_le (T : ℝ) (ψ₀ : InitSpace) :
    F.radSeminorm (fun s θ ↦ F.radMap ψ₀ (s + T) θ) ≤ ‖ψ₀‖ := by
  have hshift : (fun s θ ↦ F.radMap ψ₀ (s + T) θ) = F.radMap (F.evolGroup T ψ₀) := by
    ext s θ; exact (F.radMap_evol T ψ₀ s θ).symm
  rw [hshift]
  exact F.radSeminorm_evol_le T ψ₀

end SeminormedTheory

section NormedOperatorNorm

variable {InitSpace Sphere : Type*} [NormedAddCommGroup InitSpace]
  [NormedSpace ℂ InitSpace] [Nontrivial InitSpace]

/-- On any nontrivial complex normed space `InitSpace`, every evolution operator $U(T)$ has unit
operator norm $\|U(T)\| = 1$. -/
@[simp]
theorem opNorm_evolGroup_eq_one (F : FriedlanderRadiationOperator InitSpace Sphere) (T : ℝ) :
    ‖F.evolGroup T‖ = 1 := by
  refine le_antisymm (F.opNorm_evolGroup_le_one T) ?_
  obtain ⟨ψ₀, hψ₀⟩ := exists_ne (0 : InitSpace)
  have hpos : 0 < ‖ψ₀‖ := norm_pos_iff.mpr hψ₀
  have hle : 1 * ‖ψ₀‖ ≤ ‖F.evolGroup T‖ * ‖ψ₀‖ := by
    calc
      1 * ‖ψ₀‖ = ‖F.evolGroup T ψ₀‖ := by rw [one_mul, F.norm_evolGroup_eq]
      _ ≤ ‖F.evolGroup T‖ * ‖ψ₀‖ := ContinuousLinearMap.le_opNorm (F.evolGroup T) ψ₀
  exact le_of_mul_le_mul_right hle hpos

end NormedOperatorNorm

end FriedlanderRadiationOperator

section ConcreteOscillatoryRealization

/-- Cylindrical evaluation $\mathbb{C}$-seminorm $G \mapsto \|G(0, 1)\|$ on profiles
$\mathbb{R} \to \mathrm{Circle} \to \mathbb{C}$ at retarded time $s = 0$ and base direction
$1 \in \mathrm{Circle}$. -/
noncomputable def evalOriginCircleSeminorm : Seminorm ℂ (ℝ → Circle → ℂ) where
  toFun G := ‖G 0 1‖
  map_zero' := by simp
  add_le' G₁ G₂ := norm_add_le (G₁ 0 1) (G₂ 0 1)
  neg' G := norm_neg (G 0 1)
  smul' c G := norm_mul c (G 0 1)

/-- Evaluation formula for `evalOriginCircleSeminorm` on a cylindrical profile
$G : \mathbb{R} \to \mathrm{Circle} \to \mathbb{C}$. -/
@[simp, grind =]
lemma evalOriginCircleSeminorm_apply (G : ℝ → Circle → ℂ) :
    evalOriginCircleSeminorm G = ‖G 0 1‖ := rfl

/-- Definitional function formula for `evalOriginCircleSeminorm`. -/
lemma evalOriginCircleSeminorm_def :
    ⇑evalOriginCircleSeminorm = fun G : ℝ → Circle → ℂ ↦ ‖G 0 1‖ := rfl

/-- $\mathbb{C}$-linear oscillatory circle-harmonic forward radiation map
$\mathcal{R}_+(z)(s, \theta) = e^{i s} \theta z$ from $\mathbb{C}$ into
$\mathbb{R} \to \mathrm{Circle} \to \mathbb{C}$. -/
noncomputable def phaseRotationRadiationMap : ℂ →ₗ[ℂ] (ℝ → Circle → ℂ) where
  toFun z s θ := Complex.exp ((s : ℂ) * Complex.I) * (θ : ℂ) * z
  map_add' z₁ z₂ := by ext s θ; simp [mul_add]
  map_smul' c z := by ext s θ; simp [mul_left_comm]

/-- Pointwise evaluation formula $\mathcal{R}_+(z)(s, \theta) = e^{i s} \theta z$ for
`phaseRotationRadiationMap`. -/
@[simp, grind =]
lemma phaseRotationRadiationMap_apply (z : ℂ) (s : ℝ) (θ : Circle) :
    phaseRotationRadiationMap z s θ = Complex.exp ((s : ℂ) * Complex.I) * (θ : ℂ) * z := rfl

/-- Definitional function formula for `phaseRotationRadiationMap`. -/
lemma phaseRotationRadiationMap_def :
    ⇑phaseRotationRadiationMap =
      fun (z : ℂ) (s : ℝ) (θ : Circle) ↦ Complex.exp ((s : ℂ) * Complex.I) * (θ : ℂ) * z := rfl

/-- Concrete oscillatory Friedlander forward radiation operator on `InitSpace = ℂ` and
`Sphere = Circle` ($\mathbb{S}^1 \subset \mathbb{C}$) with unitary phase-rotation evolution
$U(T) z = e^{i T} z$, radiation profile $\mathcal{R}_+(z)(s, \theta) = e^{i s} \theta z$, and
cylindrical evaluation seminorm `evalOriginCircleSeminorm`. -/
noncomputable def phaseRotationRadiationOp : FriedlanderRadiationOperator ℂ Circle where
  evolGroup T := Complex.exp ((T : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ
  radMap := phaseRotationRadiationMap
  radSeminorm := evalOriginCircleSeminorm
  evolGroup_zero := by ext; simp
  evolGroup_add t₁ t₂ := by
    ext
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
      smul_eq_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  radMap_evol T ψ₀ s θ := by
    simp only [phaseRotationRadiationMap_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  norm_evolGroup_le T ψ₀ := by simp [Complex.norm_exp_ofReal_mul_I]
  radSeminorm_radMap_le ψ₀ := by simp

/-- Pointwise evolution formula $U(T) z = e^{i T} z$ for `phaseRotationRadiationOp`. -/
@[simp, grind =]
lemma phaseRotationRadiationOp_evolGroup_apply (T : ℝ) (z : ℂ) :
    phaseRotationRadiationOp.evolGroup T z = Complex.exp ((T : ℂ) * Complex.I) * z := rfl

/-- Pointwise forward radiation formula $\mathcal{R}_+(z)(s, \theta) = e^{i s} \theta z$ for
`phaseRotationRadiationOp`. -/
@[simp, grind =]
lemma phaseRotationRadiationOp_radMap_apply (z : ℂ) (s : ℝ) (θ : Circle) :
    phaseRotationRadiationOp.radMap z s θ = Complex.exp ((s : ℂ) * Complex.I) * (θ : ℂ) * z := rfl

/-- The cylindrical radiation seminorm of `phaseRotationRadiationOp` is
`evalOriginCircleSeminorm`. -/
@[simp, grind =]
lemma phaseRotationRadiationOp_radSeminorm :
    phaseRotationRadiationOp.radSeminorm = evalOriginCircleSeminorm := rfl

/-- Explicit structure characterization of `phaseRotationRadiationOp`. -/
lemma phaseRotationRadiationOp_def :
    phaseRotationRadiationOp.evolGroup =
      (fun T : ℝ ↦ Complex.exp ((T : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ) ∧
    phaseRotationRadiationOp.radMap = phaseRotationRadiationMap ∧
    phaseRotationRadiationOp.radSeminorm = evalOriginCircleSeminorm :=
  ⟨rfl, rfl, rfl⟩

/-- Pointwise modulus preservation $|\mathcal{R}_+(z)(s, \theta)| = |z|$ across all retarded times
$s \in \mathbb{R}$ and directions $\theta \in \mathrm{Circle}$. -/
theorem norm_phaseRotationRadiationOp_radMap (z : ℂ) (s : ℝ) (θ : Circle) :
    ‖phaseRotationRadiationOp.radMap z s θ‖ = ‖z‖ := by
  simp [Complex.norm_exp_ofReal_mul_I]

/-- Exact isometric radiation energy identity $\|\mathcal{R}_+(z)\|_{\mathrm{rad}} = \|z\|$ for
`phaseRotationRadiationOp`. -/
theorem evalOriginCircleSeminorm_phaseRotationRadiationOp_radMap (z : ℂ) :
    evalOriginCircleSeminorm (phaseRotationRadiationOp.radMap z) = ‖z‖ := by
  simp

/-- Half-period negation identity $U(\pi) = -\mathrm{Id}_{\mathbb{C}}$ for
`phaseRotationRadiationOp`. -/
@[simp]
theorem phaseRotationRadiationOp_evolGroup_pi :
    phaseRotationRadiationOp.evolGroup Real.pi = -ContinuousLinearMap.id ℂ ℂ := by
  ext
  simp [Complex.exp_pi_mul_I]

/-- Non-degeneracy of the oscillatory evolution group: at half-period $T = \pi$,
$U(\pi) = -\mathrm{Id}_{\mathbb{C}} \ne \mathrm{Id}_{\mathbb{C}}$. -/
theorem evolGroup_pi_ne_id_phaseRotationRadiationOp :
    phaseRotationRadiationOp.evolGroup Real.pi ≠ ContinuousLinearMap.id ℂ ℂ := by
  intro h
  have h1 := DFunLike.congr_fun h 1
  simp at h1
  norm_num at h1

/-- Joint `[Nontrivial]` non-vacuity witness exhibiting a `FriedlanderRadiationOperator` on
nontrivial initial-data and angular carriers with non-identity evolution $U(\pi) \ne \mathrm{Id}$,
non-zero forward radiation map, and non-zero cylindrical seminorm. -/
theorem exists_nontrivial_friedlanderRadiationOperator :
    ∃ (InitSpace Sphere : Type) (_ : NormedAddCommGroup InitSpace)
      (_ : NormedSpace ℂ InitSpace) (_ : Nontrivial InitSpace) (_ : Nontrivial Sphere)
      (F : FriedlanderRadiationOperator InitSpace Sphere),
      F.evolGroup Real.pi ≠ ContinuousLinearMap.id ℂ InitSpace ∧
      F.radMap ≠ 0 ∧ F.radSeminorm ≠ 0 := by
  refine ⟨ℂ, Circle, inferInstance, inferInstance, inferInstance,
    ⟨⟨-1, 1, Circle.neg_ne_self 1⟩⟩,
    phaseRotationRadiationOp, evolGroup_pi_ne_id_phaseRotationRadiationOp, ?_, ?_⟩
  · intro h0
    have h1 := congr_fun (congr_fun (LinearMap.congr_fun h0 1) 0) 1
    simp at h1
  · intro h0
    have h1 := DFunLike.congr_fun h0 (fun _ _ ↦ 1)
    simp at h1

/-- Non-contractive $2$-amplified circle-harmonic radiation map
$z \mapsto (s, \theta) \mapsto 2 e^{i s} \theta z$. -/
noncomputable def amplifyingRadiationMap : ℂ →ₗ[ℂ] (ℝ → Circle → ℂ) where
  toFun z s θ := 2 * Complex.exp ((s : ℂ) * Complex.I) * (θ : ℂ) * z
  map_add' z₁ z₂ := by ext s θ; simp [mul_add]
  map_smul' c z := by ext s θ; simp [mul_left_comm]

/-- Pointwise evaluation formula $(s, \theta) \mapsto 2 e^{i s} \theta z$ for
`amplifyingRadiationMap`. -/
@[simp, grind =]
lemma amplifyingRadiationMap_apply (z : ℂ) (s : ℝ) (θ : Circle) :
    amplifyingRadiationMap z s θ = 2 * Complex.exp ((s : ℂ) * Complex.I) * (θ : ℂ) * z := rfl

/-- Definitional function formula for `amplifyingRadiationMap`. -/
lemma amplifyingRadiationMap_def :
    ⇑amplifyingRadiationMap =
      fun (z : ℂ) (s : ℝ) (θ : Circle) ↦
        2 * Complex.exp ((s : ℂ) * Complex.I) * (θ : ℂ) * z := rfl

/-- Sharpness of the radiation contraction axiom: no `FriedlanderRadiationOperator ℂ Circle` can
pair the $2$-amplified map `amplifyingRadiationMap` with `evalOriginCircleSeminorm`. -/
theorem not_exists_friedlanderRadiationOperator_amplifying :
    ¬ ∃ F : FriedlanderRadiationOperator ℂ Circle,
      F.radMap = amplifyingRadiationMap ∧ F.radSeminorm = evalOriginCircleSeminorm := by
  rintro ⟨F, hmap, hsem⟩
  have hle := F.radSeminorm_radMap_le 1
  rw [hmap, hsem] at hle
  simp at hle

/-- Sharpness of the spatial evolution contraction axiom: no `FriedlanderRadiationOperator ℂ Circle`
can have the exponentially growing group $T \mapsto e^T \mathrm{Id}_{\mathbb{C}}$. -/
theorem not_exists_friedlanderRadiationOperator_expEvol :
    ¬ ∃ F : FriedlanderRadiationOperator ℂ Circle,
      F.evolGroup = fun T : ℝ ↦ (Real.exp T : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  rintro ⟨F, hevol⟩
  have hle := F.norm_evolGroup_le 1 1
  rw [hevol] at hle
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg 1), norm_one] at hle
  linarith [Real.add_one_le_exp (1 : ℝ)]

end ConcreteOscillatoryRealization

end Microlocal
