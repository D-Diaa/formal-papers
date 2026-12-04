module

public import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity

/-!
# Cuculescu Projections, Weak-Type $(1, 1)$ Inequality, Calderón–Zygmund, and Yeadon's Theorem

This module formalizes discrete tracial filtrations and Cuculescu's decreasing spectral projections
on a concrete von Neumann algebra `M : VonNeumannAlgebra H`, establishes Cuculescu's noncommutative
maximal weak-type $(1, 1)$ inequality (at both finite and infinite horizons), proves the
noncommutative Calderón–Zygmund decomposition and boundedness of its good part under martingale
regularity, and proves Yeadon's finite-horizon noncommutative maximal ergodic inequality together
with concrete two-dimensional `[Nontrivial]` witnesses.

## Main declarations

* `VonNeumannAlgebra.inclusion`, `VonNeumannAlgebra.IsTracialFiltration`,
  `VonNeumannAlgebra.isTracialFiltration_iff`, `VonNeumannAlgebra.martingaleElem`,
  `VonNeumannAlgebra.cuculescuProj`, `VonNeumannAlgebra.cuculescuInc`,
  `VonNeumannAlgebra.cuculescuInfProj`: canonical subalgebra inclusions, discrete tracial
  filtrations, adapted martingale elements, and Cuculescu's decreasing and increment projections.
* `VonNeumannAlgebra.cuculescuProj_succ_eq_projMeet`,
  `VonNeumannAlgebra.cuculescu_step_properties`, `VonNeumannAlgebra.cuculescuInc_mul_eq_zero`,
  `VonNeumannAlgebra.sum_cuculescuInc_eq_one_sub`, `VonNeumannAlgebra.cuculescu_horizon_bounds`,
  `VonNeumannAlgebra.trace_one_sub_cuculescuProj_le`,
  `VonNeumannAlgebra.norm_cuculescuInfProj_martingaleElem_le`,
  `VonNeumannAlgebra.trace_one_sub_cuculescuInfProj_le`: Cuculescu's step calculus and
  noncommutative maximal weak-type $(1, 1)$ inequality.
* `VonNeumannAlgebra.czGood`, `VonNeumannAlgebra.czBad`, `VonNeumannAlgebra.cz_decomposition`,
  `VonNeumannAlgebra.czGood_le_and_norm_le`: noncommutative Calderón–Zygmund decomposition and
  operator-norm bound on the good part.
* `VonNeumannAlgebra.cesaroAvg`, `VonNeumannAlgebra.cesaro_properties`,
  `VonNeumannAlgebra.yeadon_maximal_ergodic`, `VonNeumannAlgebra.twoDimVectorState`,
  `VonNeumannAlgebra.idExpectation`,
  `VonNeumannAlgebra.exists_isTracialFiltration_and_not_isTracialFiltration_twoDim`: Cesàro
  ergodic averages, Yeadon's finite-horizon maximal ergodic inequality, and `[Nontrivial]`
  positive and negative witnesses on `EuclideanSpace ℂ (Fin 2)`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open TauCeti

namespace VonNeumannAlgebra

section CuculescuHelpers
private lemma projle_conjugate_le_smul {A : Type*} [Ring A] [StarRing A] [PartialOrder A]
    [StarOrderedRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    {e r a : A} (he : IsStarProjection e) (hr : IsStarProjection r)
    (hle : StarProjection.ProjLe e r) {c : ℂ} (h : r * a * r ≤ c • r) : e * a * e ≤ c • e := by
  have hconj := he.isSelfAdjoint.conjugate_le_conjugate h
  have lhs_eq : e * (r * a * r) * e = e * a * e := by
    calc e * (r * a * r) * e = (e * r) * a * (r * e) := by simp only [mul_assoc]
      _ = e * a * e := by rw [hle.mul_eq, hle.mul_eq_right he hr]
  rwa [lhs_eq, mul_smul_comm, smul_mul_assoc, hle.mul_eq, he.isIdempotentElem.eq] at hconj

private lemma commute_conjugate_eq {A : Type*} [Semigroup A] {q r a : A} (hq : IsIdempotentElem q)
    (hcomm : Commute q r) : q * (r * (q * a * q) * r) * q = (q * r) * a * (q * r) := by
  calc q * (r * (q * a * q) * r) * q = ((q * r) * q) * a * (q * (r * q)) := by simp only [mul_assoc]
    _ = (q * r) * a * (q * r) := by
        rw [hcomm.eq, mul_assoc r q q, hq.eq, ← hcomm.eq, ← mul_assoc q q r, hq.eq]

private lemma commute_mul_conj_self {A : Type*} [Semigroup A] {q a : A} (hq : IsIdempotentElem q) :
    Commute q (q * a * q) := by
  rw [commute_iff_eq, ← mul_assoc q (q * a) q, ← mul_assoc q q a, hq.eq, mul_assoc (q * a) q q,
    hq.eq]
end CuculescuHelpers

/-! ### Section 1: Tracial Filtrations, Cuculescu Projections, and Weak-Type $(1, 1)$ Inequality -/

section CuculescuProcess
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Canonical unital $*$-algebra inclusion $N \hookrightarrow M$ for $N \le M$. -/
noncomputable def inclusion {M N : VonNeumannAlgebra H} (h : N ≤ M) : N →⋆ₐ[ℂ] M :=
  StarSubalgebra.inclusion h

/-- Coercion of `VonNeumannAlgebra.inclusion h x` to `H →L[ℂ] H` is `x`. -/
@[simp, grind =] lemma coe_inclusion {M N : VonNeumannAlgebra H} (h : N ≤ M) (x : N) :
    ((inclusion h x : M) : H →L[ℂ] H) = (x : H →L[ℂ] H) := rfl

variable {M : VonNeumannAlgebra H}

/-- Discrete tracial filtration $(M_k, E_k)_{k \ge 0}$ of $(M, \tau)$: $\tau$ is a tracial state,
$(M_k)$ is monotone, each $E_k$ is $\tau$-preserving, and $E_j \circ E_k = E_j$ for $j \le k$. -/
def IsTracialFiltration (τ : M →ₚ[ℂ] ℂ) (subalg : ℕ → VonNeumannAlgebra H)
    (hsub : ∀ k, subalg k ≤ M) (exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))) :
    Prop :=
  τ.IsTracialState ∧ Monotone subalg ∧ (∀ k, (exp k).IsTracePreserving τ) ∧
    ∀ ⦃j k : ℕ⦄, j ≤ k → ∀ x : M, exp j (inclusion (hsub k) (exp k x)) = exp j x

/-- Defining equivalence for `VonNeumannAlgebra.IsTracialFiltration`. -/
@[grind =] lemma isTracialFiltration_iff {τ : M →ₚ[ℂ] ℂ} {subalg : ℕ → VonNeumannAlgebra H}
    {hsub : ∀ k, subalg k ≤ M} {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))} :
    IsTracialFiltration τ subalg hsub exp ↔
      τ.IsTracialState ∧ Monotone subalg ∧ (∀ k, (exp k).IsTracePreserving τ) ∧
        ∀ ⦃j k : ℕ⦄, j ≤ k → ∀ x : M, exp j (inclusion (hsub k) (exp k x)) = exp j x := Iff.rfl

variable {subalg : ℕ → VonNeumannAlgebra H}

/-- Extract the tracial-state hypothesis from `IsTracialFiltration`. -/
lemma IsTracialFiltration.isTracialState {τ : M →ₚ[ℂ] ℂ} {hsub : ∀ k, subalg k ≤ M}
    {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))}
    (hF : IsTracialFiltration τ subalg hsub exp) : τ.IsTracialState := hF.1

/-- Extract monotonicity of the filtration subalgebras from `IsTracialFiltration`. -/
lemma IsTracialFiltration.monotone {τ : M →ₚ[ℂ] ℂ} {hsub : ∀ k, subalg k ≤ M}
    {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))}
    (hF : IsTracialFiltration τ subalg hsub exp) : Monotone subalg := hF.2.1

/-- Extract trace preservation of `exp k` from `IsTracialFiltration`. -/
lemma IsTracialFiltration.isTracePreserving {τ : M →ₚ[ℂ] ℂ} {hsub : ∀ k, subalg k ≤ M}
    {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))}
    (hF : IsTracialFiltration τ subalg hsub exp) (k : ℕ) : (exp k).IsTracePreserving τ := hF.2.2.1 k

/-- Extract the conditional expectation tower property $E_j \circ E_k = E_j$ ($j \le k$) from
`IsTracialFiltration`. -/
lemma IsTracialFiltration.tower {τ : M →ₚ[ℂ] ℂ} {hsub : ∀ k, subalg k ≤ M}
    {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))}
    (hF : IsTracialFiltration τ subalg hsub exp) {j k : ℕ} (hjk : j ≤ k) (x : M) :
    exp j (inclusion (hsub k) (exp k x)) = exp j x := hF.2.2.2 hjk x

section MartingaleAndProjections
variable (hsub : ∀ k, subalg k ≤ M) (exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k)))

/-- Adapted martingale element $x_k \coloneqq \iota_k(E_k(x)) \in M$ at time $k \ge 0$. -/
noncomputable def martingaleElem (k : ℕ) (x : M) : M := inclusion (hsub k) (exp k x)

/-- Definitional unfolding of `martingaleElem`. -/
lemma martingaleElem_def (k : ℕ) (x : M) :
    martingaleElem hsub exp k x = inclusion (hsub k) (exp k x) := rfl

/-- Conditional expectation preserves positivity of adapted martingale elements. -/
lemma martingaleElem_nonneg (k : ℕ) {x : M} (hx : 0 ≤ x) : 0 ≤ martingaleElem hsub exp k x :=
  Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr (map_nonneg (exp k) hx))

section CuculescuDefs
variable (x : M) (hx : 0 ≤ x) (lam : ℝ)

/-- Ambient Cuculescu projection $q_k \in \mathcal{P}(M)$ ($q_0 = 1_M$ and
$q_{k+1} = q_k e_{[0, \lambda]}(q_k^* x_{k+1} q_k)$). -/
noncomputable def cuculescuProj : ℕ → M
  | 0 => 1
  | k + 1 =>
      let qk := cuculescuProj k
      qk * spectralProjLe (star qk * martingaleElem hsub exp (k + 1) x * qk)
        (star_left_conjugate_nonneg (martingaleElem_nonneg hsub exp (k + 1) hx) qk) lam

/-- Initial Cuculescu projection $q_0 = 1_M$. -/
@[simp] lemma cuculescuProj_zero : cuculescuProj hsub exp x hx lam 0 = 1 := rfl

/-- Recursive step $q_{k+1} = q_k e_{[0, \lambda]}(q_k^* x_{k+1} q_k)$ of `cuculescuProj`. -/
lemma cuculescuProj_succ (k : ℕ) :
    let qk := cuculescuProj hsub exp x hx lam k
    cuculescuProj hsub exp x hx lam (k + 1) = qk * spectralProjLe
      (star qk * martingaleElem hsub exp (k + 1) x * qk)
      (star_left_conjugate_nonneg (martingaleElem_nonneg hsub exp (k + 1) hx) qk) lam := rfl

/-- Cuculescu increment projection $p_k \in \mathcal{P}(M)$ ($p_0 = 0$, $p_{k+1} = q_k - q_{k+1}$).
-/
noncomputable def cuculescuInc : ℕ → M
  | 0 => 0
  | k + 1 => cuculescuProj hsub exp x hx lam k - cuculescuProj hsub exp x hx lam (k + 1)

/-- Initial Cuculescu increment projection $p_0 = 0$. -/
@[simp] lemma cuculescuInc_zero : cuculescuInc hsub exp x hx lam 0 = 0 := rfl

/-- Recursive identity $p_{k+1} = q_k - q_{k+1}$ for `cuculescuInc`. -/
@[simp] lemma cuculescuInc_succ (k : ℕ) : cuculescuInc hsub exp x hx lam (k + 1) =
    cuculescuProj hsub exp x hx lam k - cuculescuProj hsub exp x hx lam (k + 1) := rfl

/-- Infinite-horizon Cuculescu projection $q_\infty \coloneqq \bigwedge_{k=1}^\infty q_k \in
\mathcal{P}(M)$. -/
noncomputable def cuculescuInfProj : M :=
  projInfFamily (fun k : ℕ ↦ cuculescuProj hsub exp x hx lam (k + 1))

/-- Definitional unfolding of `cuculescuInfProj`. -/
lemma cuculescuInfProj_def : cuculescuInfProj hsub exp x hx lam =
    projInfFamily (fun k : ℕ ↦ cuculescuProj hsub exp x hx lam (k + 1)) := rfl

/-- Every Cuculescu projection `cuculescuProj ... k` is a $*$-projection in $M$. -/
@[simp] lemma isStarProjection_cuculescuProj (k : ℕ) :
    IsStarProjection (cuculescuProj hsub exp x hx lam k) := by
  induction k with
  | zero => exact .one M
  | succ k ih =>
    let qk := cuculescuProj hsub exp x hx lam k
    let y := star qk * martingaleElem hsub exp (k + 1) x * qk
    have hy : 0 ≤ y := star_left_conjugate_nonneg (martingaleElem_nonneg hsub exp (k + 1) hx) qk
    have hcomm_y : Commute qk y := by
      dsimp [y]; rw [ih.isSelfAdjoint.star_eq]; exact commute_mul_conj_self ih.isIdempotentElem
    exact ih.mul (isStarProjection_spectralProjLe y hy lam)
      (commute_spectralProjLe_of_commute hy hcomm_y lam)

/-- Ambient recursion and meet characterization
$q_{k+1} = q_k e_{[0, \lambda]}(q_k x_{k+1} q_k) = q_k \wedge e_{[0, \lambda]}(q_k x_{k+1} q_k)$. -/
theorem cuculescuProj_succ_eq_projMeet (k : ℕ) :
    let qk := cuculescuProj hsub exp x hx lam k
    let yk := qk * martingaleElem hsub exp (k + 1) x * qk
    have hyk : 0 ≤ yk := by
      have h0 := star_left_conjugate_nonneg (martingaleElem_nonneg hsub exp (k + 1) hx) qk
      rwa [(isStarProjection_cuculescuProj hsub exp x hx lam k).isSelfAdjoint.star_eq] at h0
    cuculescuProj hsub exp x hx lam (k + 1) = qk * spectralProjLe yk hyk lam ∧
      cuculescuProj hsub exp x hx lam (k + 1) = projMeet qk (spectralProjLe yk hyk lam) := by
  dsimp only; let qk := cuculescuProj hsub exp x hx lam k
  let yk := qk * martingaleElem hsub exp (k + 1) x * qk
  have hqk := isStarProjection_cuculescuProj hsub exp x hx lam k
  have hyk : 0 ≤ yk :=
    hqk.isSelfAdjoint.conjugate_nonneg (martingaleElem_nonneg hsub exp (k + 1) hx)
  have hy_eq : star qk * martingaleElem hsub exp (k + 1) x * qk = yk := by
    dsimp [yk]; rw [hqk.isSelfAdjoint.star_eq]
  have hspec_eq : ∀ {x₁ x₂ : M} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂), x₁ = x₂ →
      spectralProjLe x₁ hx₁ lam = spectralProjLe x₂ hx₂ lam := by rintro _ _ _ _ rfl; rfl
  have hmul : cuculescuProj hsub exp x hx lam (k + 1) = qk * spectralProjLe yk hyk lam := by
    rw [cuculescuProj_succ, hspec_eq _ hyk hy_eq]
  exact ⟨hmul, hmul.trans (projMeet_eq_mul_of_commute hqk
    (isStarProjection_spectralProjLe yk hyk lam)
    (commute_spectralProjLe_of_commute hyk (commute_mul_conj_self hqk.isIdempotentElem) lam)).symm⟩

private lemma cuculescu_step_core (n : ℕ) :
    let q := cuculescuProj hsub exp x hx lam; let p := cuculescuInc hsub exp x hx lam
    let xn := martingaleElem hsub exp (n + 1) x
    StarProjection.ProjLe (q (n + 1)) (q n) ∧ IsStarProjection (p (n + 1)) ∧
      q (n + 1) * xn * q (n + 1) ≤ (lam : ℂ) • q (n + 1) ∧
      (lam : ℂ) • p (n + 1) ≤ p (n + 1) * xn * p (n + 1) ∧
      p (n + 1) * xn * q (n + 1) = 0 ∧ q (n + 1) * xn * p (n + 1) = 0 := by
  dsimp only
  let qn := cuculescuProj hsub exp x hx lam n; let qn1 := cuculescuProj hsub exp x hx lam (n + 1)
  let pn1 := cuculescuInc hsub exp x hx lam (n + 1); let xn := martingaleElem hsub exp (n + 1) x
  have hqn := isStarProjection_cuculescuProj hsub exp x hx lam n
  have hqn1 := isStarProjection_cuculescuProj hsub exp x hx lam (n + 1)
  have hxn : 0 ≤ xn := martingaleElem_nonneg hsub exp (n + 1) hx
  let yn := qn * xn * qn; have hyn : 0 ≤ yn := hqn.isSelfAdjoint.conjugate_nonneg hxn
  let rn := spectralProjLe yn hyn lam; let gn := spectralProjGt yn hyn lam
  have hstep : qn1 = qn * rn := (cuculescuProj_succ_eq_projMeet hsub exp x hx lam n).1
  have hcomm_rn : Commute qn rn :=
    commute_spectralProjLe_of_commute hyn (commute_mul_conj_self hqn.isIdempotentElem) lam
  have hle_qn : StarProjection.ProjLe qn1 qn := by
    rw [StarProjection.projLe_iff, hstep, hcomm_rn.eq, mul_assoc, hqn.isIdempotentElem.eq,
      ← hcomm_rn.eq]
  have hpn_proj : IsStarProjection pn1 := hle_qn.isStarProjection_sub hqn1 hqn
  have hpn_eq : pn1 = qn * gn := by
    change qn - qn1 = qn * spectralProjGt yn hyn lam
    rw [spectralProjGt_def, mul_sub, mul_one, hstep]
  have hcomm_gt : Commute qn gn := by
    rw [commute_iff_eq]; change qn * spectralProjGt yn hyn lam = spectralProjGt yn hyn lam * qn
    rw [spectralProjGt_def, mul_sub, sub_mul, mul_one, one_mul, hcomm_rn.eq]
  have hupper : qn1 * xn * qn1 ≤ (lam : ℂ) • qn1 := by
    have h1 := hqn.isSelfAdjoint.conjugate_le_conjugate (spectralProjLe_mul_le yn hyn lam)
    rwa [show qn * (rn * yn * rn) * qn = qn1 * xn * qn1 by
        rw [hstep]; exact commute_conjugate_eq hqn.isIdempotentElem hcomm_rn,
      mul_smul_comm, smul_mul_assoc, show qn * rn * qn = qn1 by
        rw [mul_assoc, ← hcomm_rn.eq, ← mul_assoc, hqn.isIdempotentElem.eq, ← hstep]] at h1
  have hlower : (lam : ℂ) • pn1 ≤ pn1 * xn * pn1 := by
    have h1 := hqn.isSelfAdjoint.conjugate_le_conjugate (le_spectralProjGt_mul yn hyn lam)
    rwa [mul_smul_comm, smul_mul_assoc, show qn * gn * qn = pn1 by
        rw [mul_assoc, ← hcomm_gt.eq, ← mul_assoc, hqn.isIdempotentElem.eq, ← hpn_eq],
      show qn * (gn * yn * gn) * qn = pn1 * xn * pn1 by
        rw [hpn_eq]; exact commute_conjugate_eq hqn.isIdempotentElem hcomm_gt] at h1
  have horth1 : pn1 * xn * qn1 = 0 := by
    rw [hpn_eq, hstep, hcomm_gt.eq]
    exact (by dsimp [yn]; simp only [mul_assoc] : (gn * qn) * xn * (qn * rn) = gn * yn * rn).trans
      (spectralProjGt_mul_mul_spectralProjLe yn hyn lam)
  have horth2 : qn1 * xn * pn1 = 0 := by
    have hst := congrArg star horth1
    rwa [star_zero, star_mul, star_mul, hpn_proj.isSelfAdjoint.star_eq,
      hqn1.isSelfAdjoint.star_eq, hxn.isSelfAdjoint.star_eq, ← mul_assoc] at hst
  exact ⟨hle_qn, hpn_proj, hupper, hlower, horth1, horth2⟩

/-- Every Cuculescu increment `cuculescuInc ... k` is a $*$-projection in $M$. -/
@[simp] lemma isStarProjection_cuculescuInc (k : ℕ) :
    IsStarProjection (cuculescuInc hsub exp x hx lam k) := by
  cases k with
  | zero => exact .zero M
  | succ k => exact (cuculescu_step_core hsub exp x hx lam k).2.1

/-- Each increment projection $p_{k+1}$ lies below $q_k$ in the projection order. -/
lemma projLe_cuculescuInc_succ (k : ℕ) :
    StarProjection.ProjLe (cuculescuInc hsub exp x hx lam (k + 1))
      (cuculescuProj hsub exp x hx lam k) := by
  rw [StarProjection.projLe_iff, cuculescuInc_succ, sub_mul,
    (isStarProjection_cuculescuProj hsub exp x hx lam k).isIdempotentElem.eq,
    (cuculescu_step_core hsub exp x hx lam k).1.mul_eq]

/-- The Cuculescu projections $q_k$ are antitone in $k$: $q_m \le_{\mathrm{proj}} q_k$ for
$k \le m$. -/
lemma projLe_cuculescuProj_of_le {k m : ℕ} (hkm : k ≤ m) :
    StarProjection.ProjLe (cuculescuProj hsub exp x hx lam m)
      (cuculescuProj hsub exp x hx lam k) := by
  induction hkm with
  | refl => exact StarProjection.projLe_refl (isStarProjection_cuculescuProj _ _ _ _ _ _)
  | @step m _ ih => exact (cuculescu_step_core hsub exp x hx lam m).1.trans ih

/-- Pairwise orthogonality $p_j p_k = 0$ ($j \ne k$) of the Cuculescu increment projections. -/
theorem cuculescuInc_mul_eq_zero {j k : ℕ} (hjk : j ≠ k) :
    cuculescuInc hsub exp x hx lam j * cuculescuInc hsub exp x hx lam k = 0 := by
  have hlt : ∀ {a b : ℕ}, a < b →
      cuculescuInc hsub exp x hx lam a * cuculescuInc hsub exp x hx lam b = 0 := by
    intro a b hab; cases a with
    | zero => simp
    | succ a =>
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
      have hqa1 := isStarProjection_cuculescuProj hsub exp x hx lam (a + 1)
      have hp_a : cuculescuInc hsub exp x hx lam (a + 1) *
          cuculescuProj hsub exp x hx lam (a + 1) = 0 :=
        (cuculescu_step_core hsub exp x hx lam a).1.sub_mul hqa1
          (isStarProjection_cuculescuProj hsub exp x hx lam a)
      have hqp := ((projLe_cuculescuInc_succ hsub exp x hx lam (a + 1 + c)).trans
        (projLe_cuculescuProj_of_le hsub exp x hx lam (Nat.le_add_right (a + 1) c))).mul_eq_right
        (isStarProjection_cuculescuInc _ _ _ _ _ _) hqa1
      rw [← hqp, ← mul_assoc, hp_a, zero_mul]
  rcases lt_or_gt_of_ne hjk with h | h
  · exact hlt h
  · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
      (isStarProjection_cuculescuInc _ _ _ _ _ k)
      (isStarProjection_cuculescuInc _ _ _ _ _ j) (hlt h)

/-- Telescoping identity $\sum_{k=1}^m p_k = 1_M - q_m$ for every $m \ge 0$. -/
theorem sum_cuculescuInc_eq_one_sub (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, cuculescuInc hsub exp x hx lam k =
      1 - cuculescuProj hsub exp x hx lam m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih, cuculescuInc_succ]; abel

/-- The infinite-horizon Cuculescu projection `cuculescuInfProj` is a $*$-projection in $M$. -/
@[simp] lemma isStarProjection_cuculescuInfProj :
    IsStarProjection (cuculescuInfProj hsub exp x hx lam) := isStarProjection_projInfFamily _

/-- Good part $g \coloneqq q_m x q_m + \sum_{k=1}^m p_k x_k p_k \in M_+$ at horizon $m$. -/
noncomputable def czGood (m : ℕ) : M :=
  cuculescuProj hsub exp x hx lam m * x * cuculescuProj hsub exp x hx lam m +
    ∑ k ∈ Finset.Icc 1 m,
      cuculescuInc hsub exp x hx lam k * martingaleElem hsub exp k x *
        cuculescuInc hsub exp x hx lam k

/-- Definitional unfolding of `czGood`. -/
lemma czGood_def (m : ℕ) : czGood hsub exp x hx lam m =
    cuculescuProj hsub exp x hx lam m * x * cuculescuProj hsub exp x hx lam m +
      ∑ k ∈ Finset.Icc 1 m,
        cuculescuInc hsub exp x hx lam k * martingaleElem hsub exp k x *
          cuculescuInc hsub exp x hx lam k := rfl

/-- Bad summand $b_k \coloneqq p_k(x - x_k)p_k + p_k x q_k + q_k x p_k \in M$. -/
noncomputable def czBad (k : ℕ) : M :=
  cuculescuInc hsub exp x hx lam k * (x - martingaleElem hsub exp k x) *
      cuculescuInc hsub exp x hx lam k +
    cuculescuInc hsub exp x hx lam k * x * cuculescuProj hsub exp x hx lam k +
    cuculescuProj hsub exp x hx lam k * x * cuculescuInc hsub exp x hx lam k

/-- Definitional unfolding of `czBad`. -/
lemma czBad_def (k : ℕ) : czBad hsub exp x hx lam k =
    cuculescuInc hsub exp x hx lam k * (x - martingaleElem hsub exp k x) *
      cuculescuInc hsub exp x hx lam k +
    cuculescuInc hsub exp x hx lam k * x * cuculescuProj hsub exp x hx lam k +
    cuculescuProj hsub exp x hx lam k * x * cuculescuInc hsub exp x hx lam k := rfl
end CuculescuDefs

/-- Adaptedness: each Cuculescu projection $q_k$ lies in the filtration subalgebra `subalg k`. -/
lemma cuculescuProj_mem (hmono : Monotone subalg) (x : M) (hx : 0 ≤ x) (lam : ℝ) (k : ℕ) :
    (cuculescuProj hsub exp x hx lam k : H →L[ℂ] H) ∈ subalg k := by
  induction k with
  | zero => exact one_mem _
  | succ k ih =>
    let qk := cuculescuProj hsub exp x hx lam k
    have hqk_mem : (qk : H →L[ℂ] H) ∈ subalg (k + 1) := hmono (Nat.le_succ k) ih
    let ySub : subalg (k + 1) :=
      star ⟨(qk : H →L[ℂ] H), hqk_mem⟩ * exp (k + 1) x * ⟨(qk : H →L[ℂ] H), hqk_mem⟩
    have hySub : 0 ≤ ySub :=
      star_left_conjugate_nonneg (map_nonneg (exp (k + 1)) hx) ⟨(qk : H →L[ℂ] H), hqk_mem⟩
    have hspec : (spectralProjLe (star qk * martingaleElem hsub exp (k + 1) x * qk)
        (star_left_conjugate_nonneg (martingaleElem_nonneg hsub exp (k + 1) hx) qk) lam :
        H →L[ℂ] H) = (spectralProjLe ySub hySub lam : H →L[ℂ] H) := by
      rfl
    rw [cuculescuProj_succ, MulMemClass.coe_mul, hspec]
    exact mul_mem hqk_mem (spectralProjLe ySub hySub lam).2

/-- **Cuculescu step properties:** for every $k \ge 1$, $q_k \in \mathcal{P}(M_k)$,
$q_k \le_{\mathrm{proj}} q_{k-1}$, $p_k \in \mathcal{P}(M_k)$, $q_k x_k q_k \le \lambda q_k$,
$\lambda p_k \le p_k x_k p_k$, and $p_k x_k q_k = q_k x_k p_k = 0$. -/
theorem cuculescu_step_properties (hmono : Monotone subalg) (x : M) (hx : 0 ≤ x) (lam : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    let q := cuculescuProj hsub exp x hx lam; let p := cuculescuInc hsub exp x hx lam
    let xk := martingaleElem hsub exp k x
    (q k : H →L[ℂ] H) ∈ subalg k ∧ IsStarProjection (q k) ∧
      StarProjection.ProjLe (q k) (q (k - 1)) ∧ (p k : H →L[ℂ] H) ∈ subalg k ∧
      IsStarProjection (p k) ∧ q k * xk * q k ≤ (lam : ℂ) • q k ∧
      (lam : ℂ) • p k ≤ p k * xk * p k ∧ p k * xk * q k = 0 ∧ q k * xk * p k = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp only [Nat.add_sub_cancel]
  have hc := cuculescu_step_core hsub exp x hx lam n
  exact ⟨cuculescuProj_mem hsub exp hmono x hx lam (n + 1),
    isStarProjection_cuculescuProj hsub exp x hx lam (n + 1), hc.1,
    sub_mem (hmono (Nat.le_succ n) (cuculescuProj_mem hsub exp hmono x hx lam n))
      (cuculescuProj_mem hsub exp hmono x hx lam (n + 1)),
    hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩

/-- Horizon bounds $q_m x_k q_m \le \lambda q_m$ and $\|q_m x_k q_m\| \le \lambda$ for
$1 \le k \le m$ and $\lambda > 0$. -/
theorem cuculescu_horizon_bounds (x : M) (hx : 0 ≤ x) {lam : ℝ} (hlam : 0 < lam) {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) :
    let q := cuculescuProj hsub exp x hx lam
    q m * martingaleElem hsub exp k x * q m ≤ (lam : ℂ) • q m ∧
      ‖q m * martingaleElem hsub exp k x * q m‖ ≤ lam := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hqm := isStarProjection_cuculescuProj hsub exp x hx lam m
  have hord := projle_conjugate_le_smul hqm
    (isStarProjection_cuculescuProj hsub exp x hx lam (n + 1))
    (projLe_cuculescuProj_of_le hsub exp x hx lam hkm)
    (cuculescu_step_core hsub exp x hx lam n).2.2.1
  exact ⟨hord, (CStarAlgebra.norm_le_iff_le_algebraMap _ hlam.le
    (hqm.isSelfAdjoint.conjugate_nonneg (martingaleElem_nonneg hsub exp (n + 1) hx))).mpr
    (by simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
      hord.trans (smul_le_smul_of_nonneg_left (sub_nonneg.mp hqm.one_sub.nonneg)
        (Complex.zero_le_real.mpr hlam.le)))⟩

/-- Infinite-horizon bounds $q_\infty x_k q_\infty \le \lambda q_\infty$ and
$\|q_\infty x_k q_\infty\| \le \lambda$ for all $k \ge 1$ and $\lambda > 0$. -/
theorem norm_cuculescuInfProj_martingaleElem_le (x : M) (hx : 0 ≤ x) {lam : ℝ} (hlam : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k) :
    let qInf := cuculescuInfProj hsub exp x hx lam
    qInf * martingaleElem hsub exp k x * qInf ≤ (lam : ℂ) • qInf ∧
      ‖qInf * martingaleElem hsub exp k x * qInf‖ ≤ lam := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hqInf := isStarProjection_cuculescuInfProj hsub exp x hx lam
  have hle : StarProjection.ProjLe (cuculescuInfProj hsub exp x hx lam)
      (cuculescuProj hsub exp x hx lam (n + 1)) := by
    rw [cuculescuInfProj_def]
    exact projLe_projInfFamily (fun j : ℕ ↦ cuculescuProj hsub exp x hx lam (j + 1))
      (fun _ ↦ isStarProjection_cuculescuProj _ _ _ _ _ _) n
  have hord := projle_conjugate_le_smul hqInf
    (isStarProjection_cuculescuProj hsub exp x hx lam (n + 1)) hle
    (cuculescu_step_core hsub exp x hx lam n).2.2.1
  exact ⟨hord, (CStarAlgebra.norm_le_iff_le_algebraMap _ hlam.le
    (hqInf.isSelfAdjoint.conjugate_nonneg (martingaleElem_nonneg hsub exp (n + 1) hx))).mpr
    (by simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
      hord.trans (smul_le_smul_of_nonneg_left (sub_nonneg.mp hqInf.one_sub.nonneg)
        (Complex.zero_le_real.mpr hlam.le)))⟩
end MartingaleAndProjections

/-- **Cuculescu's weak-type $(1, 1)$ maximal inequality:** for every discrete tracial filtration,
$x \in M_+$, $\lambda > 0$, and $m \ge 0$,
$\tau(1_M - q_m) = \sum_{k=1}^m \tau(p_k) \le \lambda^{-1} \tau(x)$. -/
theorem trace_one_sub_cuculescuProj_le {τ : M →ₚ[ℂ] ℂ} {hsub : ∀ k, subalg k ≤ M}
    {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))}
    (hF : IsTracialFiltration τ subalg hsub exp)
    (x : M) (hx : 0 ≤ x) {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    τ (1 - cuculescuProj hsub exp x hx lam m) =
        ∑ k ∈ Finset.Icc 1 m, τ (cuculescuInc hsub exp x hx lam k) ∧
      τ (1 - cuculescuProj hsub exp x hx lam m) ≤ ((lam⁻¹ : ℝ) : ℂ) * τ x := by
  let q := cuculescuProj hsub exp x hx lam; let p := cuculescuInc hsub exp x hx lam
  have htr_sum : τ (1 - q m) = ∑ k ∈ Finset.Icc 1 m, τ (p k) := by
    rw [← sum_cuculescuInc_eq_one_sub hsub exp x hx lam m, map_sum]
  refine ⟨htr_sum, ?_⟩
  have hstep_tr : ∀ k ∈ Finset.Icc 1 m, (lam : ℂ) * τ (p k) ≤ τ (p k * x * p k) := fun k hk ↦ by
    have hstep := cuculescu_step_properties hsub exp hF.monotone x hx lam (Finset.mem_Icc.mp hk).1
    let pSub : subalg k := ⟨(p k : H →L[ℂ] H), hstep.2.2.2.1⟩
    have hp_eq : p k = inclusion (hsub k) pSub := Subtype.ext rfl
    have hbimod : p k * martingaleElem hsub exp k x * p k =
        inclusion (hsub k) (exp k (p k * x * p k)) := by
      rw [martingaleElem_def, hp_eq, ← map_mul, ← map_mul, ← (exp k).map_mul_left,
        ← (exp k).map_mul_right, mul_assoc]
    calc (lam : ℂ) * τ (p k) = τ ((lam : ℂ) • p k) := by rw [map_smul, smul_eq_mul]
      _ ≤ τ (p k * martingaleElem hsub exp k x * p k) := τ.monotone hstep.2.2.2.2.2.2.1
      _ = τ (p k * x * p k) := by rw [hbimod, hF.isTracePreserving k]
  let s : M := CFC.sqrt x; have hs_mul : s * s = x := CFC.sqrt_mul_sqrt_self x hx
  have htr_s : ∀ r : M, IsStarProjection r → τ (r * x * r) = τ (s * r * s) := fun r hr ↦ by
    calc τ (r * x * r) = τ ((r * s) * (s * r)) := by rw [← hs_mul]; simp only [mul_assoc]
      _ = τ ((s * r) * (r * s)) := hF.isTracialState.map_mul_comm (r * s) (s * r)
      _ = τ (s * r * s) := by
          rw [mul_assoc s r (r * s), ← mul_assoc r r s, hr.isIdempotentElem.eq, ← mul_assoc]
  have hsum_le : (lam : ℂ) * τ (1 - q m) ≤ τ x := by
    calc (lam : ℂ) * τ (1 - q m) = ∑ k ∈ Finset.Icc 1 m, (lam : ℂ) * τ (p k) := by
          rw [htr_sum, Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.Icc 1 m, τ (p k * x * p k) := Finset.sum_le_sum hstep_tr
      _ = ∑ k ∈ Finset.Icc 1 m, τ (s * p k * s) :=
          Finset.sum_congr rfl fun k _ ↦ htr_s (p k) (isStarProjection_cuculescuInc _ _ _ _ _ k)
      _ = τ ((1 - q m) * x * (1 - q m)) := by
          rw [← map_sum, ← Finset.sum_mul, ← Finset.mul_sum,
            sum_cuculescuInc_eq_one_sub hsub exp x hx lam m,
            ← htr_s (1 - q m) (isStarProjection_cuculescuProj _ _ _ _ _ m).one_sub]
      _ ≤ τ x := trace_proj_mul_proj_le hF.isTracialState
          (isStarProjection_cuculescuProj _ _ _ _ _ m).one_sub hx
  have hmul := mul_le_mul_of_nonneg_left hsum_le (Complex.zero_le_real.mpr (inv_nonneg.mpr hlam.le))
  rwa [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hlam.ne', Complex.ofReal_one,
    one_mul] at hmul

/-- **Infinite-horizon Cuculescu weak-type $(1, 1)$ bound:** when $\tau(1_M - q_\infty) =
\sup_{m \ge 1} \tau(1_M - q_m)$, $\tau(1_M - q_\infty) \le \lambda^{-1} \tau(x)$. -/
theorem trace_one_sub_cuculescuInfProj_le {τ : M →ₚ[ℂ] ℂ} {hsub : ∀ k, subalg k ≤ M}
    {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))}
    (hF : IsTracialFiltration τ subalg hsub exp) (x : M) (hx : 0 ≤ x) {lam : ℝ} (hlam : 0 < lam)
    (hnorm : IsLUB (Set.range fun m : ℕ ↦
      τ (1 - cuculescuProj hsub exp x hx lam (m + 1)))
      (τ (1 - cuculescuInfProj hsub exp x hx lam))) :
    τ (1 - cuculescuInfProj hsub exp x hx lam) ≤ ((lam⁻¹ : ℝ) : ℂ) * τ x := by
  rw [isLUB_le_iff hnorm]; rintro _ ⟨m, rfl⟩
  exact (trace_one_sub_cuculescuProj_le hF x hx hlam (m + 1)).2

/-! ### Section 2: Noncommutative Calderón–Zygmund Decomposition -/

/-- The Calderón–Zygmund good part $g = q_m x q_m + \sum_{k=1}^m p_k x_k p_k$ is nonnegative for
every $x \ge 0$. -/
theorem czGood_nonneg {hsub : ∀ k, subalg k ≤ M}
    (exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k)))
    (x : M) (hx : 0 ≤ x) (lam : ℝ) (m : ℕ) :
    0 ≤ czGood hsub exp x hx lam m := by
  rw [czGood_def]
  exact add_nonneg ((isStarProjection_cuculescuProj _ _ _ _ _ m).isSelfAdjoint.conjugate_nonneg hx)
    (Finset.sum_nonneg fun k _ ↦
      (isStarProjection_cuculescuInc _ _ _ _ _ k).isSelfAdjoint.conjugate_nonneg
        (martingaleElem_nonneg hsub exp k hx))

/-- **Noncommutative Calderón–Zygmund decomposition:** $x = g + \sum_{k=1}^m b_k$, $0 \le g$,
$\tau(g) = \tau(x)$, $E_j(b_k) = 0$ ($1 \le j \le k$), and $\tau(b_k) = 0$ ($1 \le k$). -/
theorem cz_decomposition {τ : M →ₚ[ℂ] ℂ} {hsub : ∀ k, subalg k ≤ M}
    {exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k))}
    (hF : IsTracialFiltration τ subalg hsub exp) (x : M) (hx : 0 ≤ x) (lam : ℝ) (m : ℕ) :
    x = czGood hsub exp x hx lam m + ∑ k ∈ Finset.Icc 1 m, czBad hsub exp x hx lam k ∧
      0 ≤ czGood hsub exp x hx lam m ∧ τ (czGood hsub exp x hx lam m) = τ x ∧
      (∀ ⦃j k : ℕ⦄, 1 ≤ k → j ≤ k → exp j (czBad hsub exp x hx lam k) = 0) ∧
      ∀ ⦃k : ℕ⦄, 1 ≤ k → τ (czBad hsub exp x hx lam k) = 0 := by
  let q := cuculescuProj hsub exp x hx lam; let p := cuculescuInc hsub exp x hx lam
  have hdecomp : ∀ n : ℕ,
      x = czGood hsub exp x hx lam n + ∑ k ∈ Finset.Icc 1 n, czBad hsub exp x hx lam k := by
    have hstep : ∀ k : ℕ, q k * x * q k - q (k + 1) * x * q (k + 1) =
        p (k + 1) * martingaleElem hsub exp (k + 1) x * p (k + 1) +
          czBad hsub exp x hx lam (k + 1) := fun k ↦ by
      have hqk : q k = p (k + 1) + q (k + 1) := by
        change q k = (q k - q (k + 1)) + q (k + 1); abel
      rw [czBad_def]
      change q k * x * q k - q (k + 1) * x * q (k + 1) =
        p (k + 1) * martingaleElem hsub exp (k + 1) x * p (k + 1) +
          (p (k + 1) * (x - martingaleElem hsub exp (k + 1) x) * p (k + 1) +
            p (k + 1) * x * q (k + 1) + q (k + 1) * x * p (k + 1))
      rw [hqk]; noncomm_ring
    intro n; induction n with
    | zero => simp [czGood_def]
    | succ n ih =>
      rw [czGood_def] at ih ⊢
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Finset.sum_Icc_succ_top (Nat.succ_pos n)]
      refine ih.trans ?_
      have hsplit : q n * x * q n = q (n + 1) * x * q (n + 1) +
          (q n * x * q n - q (n + 1) * x * q (n + 1)) := by abel
      change q n * x * q n + (∑ k ∈ Finset.Icc 1 n, p k * martingaleElem hsub exp k x * p k) +
          ∑ k ∈ Finset.Icc 1 n, czBad hsub exp x hx lam k = _
      rw [hsplit, hstep n]; abel
  have hnonneg : 0 ≤ czGood hsub exp x hx lam m := czGood_nonneg exp x hx lam m
  have hexp_bad : ∀ ⦃j k : ℕ⦄, 1 ≤ k → j ≤ k → exp j (czBad hsub exp x hx lam k) = 0 := by
    intro j k hk hjk
    have hexpk : exp k (czBad hsub exp x hx lam k) = 0 := by
      apply (exp k).inclusion_injective
      rw [map_zero, czBad_def, map_add, map_add, map_add, map_add]
      have hstep := cuculescu_step_properties hsub exp hF.monotone x hx lam hk
      let qSub : subalg k := ⟨(q k : H →L[ℂ] H), hstep.1⟩
      let pSub : subalg k := ⟨(p k : H →L[ℂ] H), hstep.2.2.2.1⟩
      have hq_eq : cuculescuProj hsub exp x hx lam k = inclusion (hsub k) qSub := Subtype.ext rfl
      have hp_eq : cuculescuInc hsub exp x hx lam k = inclusion (hsub k) pSub := Subtype.ext rfl
      have ht1 : inclusion (hsub k) (exp k (cuculescuInc hsub exp x hx lam k *
          (x - martingaleElem hsub exp k x) * cuculescuInc hsub exp x hx lam k)) = 0 := by
        rw [hp_eq, martingaleElem_def, (exp k).map_mul_right, (exp k).map_mul_left,
          (exp k).map_sub_inclusion, mul_zero, zero_mul, map_zero]
      have ht2 : inclusion (hsub k) (exp k (cuculescuInc hsub exp x hx lam k * x *
          cuculescuProj hsub exp x hx lam k)) = 0 := by
        rw [hp_eq, hq_eq, (exp k).map_mul_right, (exp k).map_mul_left, map_mul, map_mul,
          ← hp_eq, ← hq_eq, ← martingaleElem_def, hstep.2.2.2.2.2.2.2.1]
      have ht3 : inclusion (hsub k) (exp k (cuculescuProj hsub exp x hx lam k * x *
          cuculescuInc hsub exp x hx lam k)) = 0 := by
        rw [hp_eq, hq_eq, (exp k).map_mul_right, (exp k).map_mul_left, map_mul, map_mul,
          ← hp_eq, ← hq_eq, ← martingaleElem_def, hstep.2.2.2.2.2.2.2.2]
      rw [ht1, ht2, ht3, add_zero, add_zero]
    rw [← hF.tower hjk, hexpk, map_zero, map_zero]
  have htr_bad : ∀ ⦃k : ℕ⦄, 1 ≤ k → τ (czBad hsub exp x hx lam k) = 0 := fun k hk ↦ by
    rw [← hF.isTracePreserving k, hexp_bad hk le_rfl, map_zero, map_zero]
  have htr_good : τ (czGood hsub exp x hx lam m) = τ x := by
    conv_rhs => rw [hdecomp m]
    rw [map_add, map_sum, Finset.sum_eq_zero fun k hk ↦ htr_bad (Finset.mem_Icc.mp hk).1, add_zero]
  exact ⟨hdecomp m, hnonneg, htr_good, hexp_bad, htr_bad⟩

/-- **Boundedness of the Calderón–Zygmund good part:** under $x \in M_m$ ($m \ge 1$), regularity
$x_k \le \kappa x_{k-1}$ ($2 \le k \le m$, $\kappa \ge 1$), and $x_1 \le \lambda 1_M$
($\lambda > 0$), $g \le \kappa\lambda 1_M$ and $\|g\| \le \kappa\lambda$. -/
theorem czGood_le_and_norm_le {hsub : ∀ k, subalg k ≤ M}
    (exp : ∀ k, CStarConditionalExpectation (inclusion (hsub k)))
    (x : M) (hx : 0 ≤ x) {lam κ : ℝ} (hlam : 0 < lam) (hκ : 1 ≤ κ)
    {m : ℕ} (hm : 1 ≤ m) (hx_mem : (x : H →L[ℂ] H) ∈ subalg m)
    (hreg : ∀ k : ℕ, 2 ≤ k → k ≤ m →
      martingaleElem hsub exp k x ≤ (κ : ℂ) • martingaleElem hsub exp (k - 1) x)
    (hx1 : martingaleElem hsub exp 1 x ≤ (lam : ℂ) • (1 : M)) :
    czGood hsub exp x hx lam m ≤ ((κ * lam : ℝ) : ℂ) • (1 : M) ∧
      ‖czGood hsub exp x hx lam m‖ ≤ κ * lam := by
  let q := cuculescuProj hsub exp x hx lam; let p := cuculescuInc hsub exp x hx lam
  have hxm : martingaleElem hsub exp m x = x := by
    rw [martingaleElem_def, ← (Subtype.ext rfl : inclusion (hsub m) ⟨(x : H →L[ℂ] H), hx_mem⟩ = x),
      (exp m).map_inclusion]
  have hqm := isStarProjection_cuculescuProj hsub exp x hx lam m
  have hlam_c : (lam : ℂ) ≤ ((κ * lam : ℝ) : ℂ) := by
    rw [← sub_nonneg, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (le_mul_of_one_le_left hlam.le hκ))
  have hhead : q m * x * q m ≤ ((κ * lam : ℝ) : ℂ) • q m := by
    calc q m * x * q m = q m * martingaleElem hsub exp m x * q m := by rw [hxm]
      _ ≤ (lam : ℂ) • q m := (cuculescu_horizon_bounds hsub exp x hx hlam hm le_rfl).1
      _ ≤ ((κ * lam : ℝ) : ℂ) • q m := smul_le_smul_of_nonneg_right hlam_c hqm.nonneg
  have hterm : ∀ k ∈ Finset.Icc 1 m,
      p k * martingaleElem hsub exp k x * p k ≤ ((κ * lam : ℝ) : ℂ) • p k := fun k hk ↦ by
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have hp1_zero : p 1 = 0 := by
        have hstep1 := (cuculescuProj_succ_eq_projMeet hsub exp x hx lam 0).1
        have hy0_eq : cuculescuProj hsub exp x hx lam 0 *
            martingaleElem hsub exp (0 + 1) x * cuculescuProj hsub exp x hx lam 0 =
            martingaleElem hsub exp 1 x := by rw [cuculescuProj_zero, one_mul, mul_one]
        have hspec1 := spectralProjLe_eq_one_of_le
          ((isStarProjection_cuculescuProj hsub exp x hx lam 0).isSelfAdjoint.conjugate_nonneg
            (martingaleElem_nonneg hsub exp (0 + 1) hx)) (hy0_eq.symm ▸ hx1)
        change cuculescuProj hsub exp x hx lam 0 - cuculescuProj hsub exp x hx lam 1 = 0
        rw [hstep1, hspec1, cuculescuProj_zero, mul_one, sub_self]
      rw [hp1_zero, zero_mul, mul_zero, smul_zero]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hk2)
      have hpk_proj := isStarProjection_cuculescuInc hsub exp x hx lam (n + 2)
      have h1 := hpk_proj.isSelfAdjoint.conjugate_le_conjugate
        (hreg (n + 2) (Nat.le_add_left 2 n) hkm : martingaleElem hsub exp (n + 2) x ≤
          (κ : ℂ) • martingaleElem hsub exp (n + 1) x)
      have h2 := smul_le_smul_of_nonneg_left
        (projle_conjugate_le_smul hpk_proj
          (isStarProjection_cuculescuProj hsub exp x hx lam (n + 1))
          (projLe_cuculescuInc_succ hsub exp x hx lam (n + 1))
          (cuculescu_step_core hsub exp x hx lam n).2.2.1)
        (Complex.zero_le_real.mpr (zero_le_one.trans hκ))
      rw [smul_smul, ← Complex.ofReal_mul] at h2
      exact h1.trans (by rwa [mul_smul_comm, smul_mul_assoc])
  have hgood_le : czGood hsub exp x hx lam m ≤ ((κ * lam : ℝ) : ℂ) • (1 : M) := by
    rw [czGood_def]
    exact (add_le_add hhead (Finset.sum_le_sum hterm)).trans_eq (by
      rw [← Finset.smul_sum, ← smul_add, sum_cuculescuInc_eq_one_sub hsub exp x hx lam m,
        add_sub_cancel])
  exact ⟨hgood_le, (CStarAlgebra.norm_le_iff_le_algebraMap _
    (mul_nonneg (zero_le_one.trans hκ) hlam.le) (czGood_nonneg exp x hx lam m)).mpr
    (by simpa only [Algebra.algebraMap_eq_smul_one, Complex.coe_smul] using hgood_le)⟩
end CuculescuProcess

/-! ### Section 3: Yeadon's Maximal Ergodic Inequality and Two-Dimensional Witnesses -/

section Yeadon
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- Cesàro ergodic average $A_n(x) \coloneqq n^{-1} \sum_{k=0}^{n-1} T^k(x)$ of $T : M \to M$. -/
noncomputable def cesaroAvg (T : M →ₚ[ℂ] M) (n : ℕ) (x : M) : M :=
  (((n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range n, (T.toLinearMap ^ k) x

/-- Definitional unfolding of `cesaroAvg`. -/
lemma cesaroAvg_def (T : M →ₚ[ℂ] M) (n : ℕ) (x : M) :
    cesaroAvg T n x = (((n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range n, (T.toLinearMap ^ k) x := rfl

private lemma pow_positiveLinearMap_nonneg (T : M →ₚ[ℂ] M) (k : ℕ) {x : M} (hx : 0 ≤ x) :
    0 ≤ (T.toLinearMap ^ k) x := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact map_nonneg T ih

/-- The Cesàro average of a positive operator under a positive linear map is positive. -/
lemma cesaroAvg_nonneg (T : M →ₚ[ℂ] M) (n : ℕ) {x : M} (hx : 0 ≤ x) : 0 ≤ cesaroAvg T n x :=
  smul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg n)))
    (Finset.sum_nonneg fun k _ ↦ pow_positiveLinearMap_nonneg T k hx)

/-- Positivity, unital sub-invariance, trace contractivity, and weak-type $(1, 1)$ bound for
Cesàro averages $A_n(x)$ ($n \ge 1$). -/
theorem cesaro_properties {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (T : M →ₚ[ℂ] M) (hT1 : T 1 ≤ 1)
    (hTτ : ∀ y : M, 0 ≤ y → τ (T y) ≤ τ y) {n : ℕ} (hn : 1 ≤ n) {x : M} (hx : 0 ≤ x)
    {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ cesaroAvg T n x ∧ cesaroAvg T n 1 ≤ 1 ∧ τ (cesaroAvg T n x) ≤ τ x ∧
      τ (spectralProjGt (cesaroAvg T n x) (cesaroAvg_nonneg T n hx) lam) ≤
        ((lam⁻¹ : ℝ) : ℂ) * τ x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hinv_nn : (0 : ℂ) ≤ (((n : ℝ)⁻¹ : ℝ) : ℂ) :=
    Complex.zero_le_real.mpr (inv_nonneg.mpr hn_pos.le)
  have hpow1 : ∀ k : ℕ, (T.toLinearMap ^ k) 1 ≤ 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact (T.monotone ih).trans hT1
  have hpowτ : ∀ k : ℕ, τ ((T.toLinearMap ^ k) x) ≤ τ x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (hTτ _ (pow_positiveLinearMap_nonneg T k hx)).trans ih
  have hone : cesaroAvg T n 1 ≤ 1 := by
    rw [cesaroAvg_def]
    refine (smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpow1 k) hinv_nn).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hn_pos.ne',
      Complex.ofReal_one, one_smul]
  have htr : τ (cesaroAvg T n x) ≤ τ x := by
    rw [cesaroAvg_def, map_smul, map_sum, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpowτ k) hinv_nn).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hn_pos.ne',
      Complex.ofReal_one, one_mul]
  exact ⟨cesaroAvg_nonneg T n hx, hone, htr,
    (trace_spectralProjGt_le hτ (cesaroAvg_nonneg T n hx) hlam).trans
      (mul_le_mul_of_nonneg_left htr (Complex.zero_le_real.mpr (inv_nonneg.mpr hlam.le)))⟩

/-- **Yeadon's finite-horizon noncommutative maximal ergodic inequality:** for positive $T : M \to
M$ with $T(1_M) \le 1_M$ and $\tau \circ T \le \tau$ on $M_+$, $x \in M_+$, and positive thresholds
$\lambda_0, \dots, \lambda_{N-1} > 0$, there exists $e \in \mathcal{P}(M)$ with $e A_{i+1}(x) e \le
\lambda_i e$ and $\tau(1_M - e) \le \sum_{i=0}^{N-1} \lambda_i^{-1} \tau(x)$. -/
theorem yeadon_maximal_ergodic {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (T : M →ₚ[ℂ] M)
    (hT1 : T 1 ≤ 1) (hTτ : ∀ y : M, 0 ≤ y → τ (T y) ≤ τ y) {x : M} (hx : 0 ≤ x) (N : ℕ)
    (lam : Fin N → ℝ) (hlam : ∀ i : Fin N, 0 < lam i) :
    ∃ e : M, IsStarProjection e ∧
      (∀ i : Fin N, cesaroAvg T (i.1 + 1) 1 ≤ 1 ∧
        e * cesaroAvg T (i.1 + 1) x * e ≤ (lam i : ℂ) • e) ∧
      τ (1 - e) ≤ ∑ i : Fin N, (((lam i)⁻¹ : ℝ) : ℂ) * τ x := by
  let r : Fin N → M := fun i ↦
    spectralProjLe (cesaroAvg T (i.1 + 1) x) (cesaroAvg_nonneg T (i.1 + 1) hx) (lam i)
  have hr : ∀ i : Fin N, IsStarProjection (r i) := fun _ ↦ isStarProjection_spectralProjLe _ _ _
  let e : M := projInfFamily r; have he : IsStarProjection e := isStarProjection_projInfFamily r
  refine ⟨e, he, fun i ↦ ⟨(cesaro_properties hτ T hT1 hTτ (Nat.succ_pos i.1) hx (hlam i)).2.1,
    projle_conjugate_le_smul he (hr i) (projLe_projInfFamily r hr i)
      (spectralProjLe_mul_le _ _ _)⟩,
    (trace_one_sub_projInfFamily_le_sum hτ r hr).trans (Finset.sum_le_sum fun i _ ↦
      (cesaro_properties hτ T hT1 hTτ (Nat.succ_pos i.1) hx (hlam i)).2.2.2)⟩
end Yeadon

section ConcreteWitnesses
/-- Coordinate vector state $x \mapsto \langle e_i, x e_i \rangle$ on `EuclideanSpace ℂ (Fin 2)`.
-/
noncomputable def twoDimVectorState (i : Fin 2)
    (M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) : M →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ ⟪(PiLp.single 2 i (1 : ℂ) : EuclideanSpace ℂ (Fin 2)),
        (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (PiLp.single 2 i 1)⟫_ℂ
      map_add' := fun x y ↦ by
        change ⟪_, ((x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
          (y : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) _⟫_ℂ = _
        rw [add_apply, inner_add_right]
      map_smul' := fun c x ↦ by
        change ⟪_, (c • (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) _⟫_ℂ = c * _
        rw [smul_apply, inner_smul_right] }
    fun _ hx ↦ (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (Subtype.coe_le_coe.mpr hx)).inner_nonneg_right _

/-- Evaluation of `twoDimVectorState i M` on an operator `x`. -/
@[simp] lemma twoDimVectorState_apply (i : Fin 2) (M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
    (x : M) : twoDimVectorState i M x = ⟪(PiLp.single 2 i (1 : ℂ) : EuclideanSpace ℂ (Fin 2)),
      (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (PiLp.single 2 i 1)⟫_ℂ := rfl

/-- Identity $C^*$-conditional expectation along `inclusion le_rfl`. -/
noncomputable def idExpectation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) :
    CStarConditionalExpectation (inclusion (le_rfl : M ≤ M)) where
  toPositiveLinearMap := PositiveLinearMap.id ℂ M
  map_one' := rfl
  map_mul_left' _ _ := rfl
  map_mul_right' _ _ := rfl

/-- Concrete `[Nontrivial]` positive and negative witnesses for `IsTracialFiltration` on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_isTracialFiltration_and_not_isTracialFiltration_twoDim :
    IsTracialFiltration (twoDimVectorState 0 diagVonNeumannAlgebra)
      (fun _ ↦ diagVonNeumannAlgebra) (fun _ ↦ le_rfl)
      (fun _ ↦ idExpectation diagVonNeumannAlgebra) ∧
    ¬ IsTracialFiltration (twoDimVectorState 0 (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))))
      (fun _ ↦ ⊤) (fun _ ↦ le_rfl) (fun _ ↦ idExpectation ⊤) := by
  refine ⟨?_, ?_⟩
  · rw [isTracialFiltration_iff]
    refine ⟨?_, monotone_const, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    rw [PositiveLinearMap.isTracialState_iff]; refine ⟨?_, fun x y ↦ ?_⟩
    · rw [twoDimVectorState_apply]
      change ⟪(PiLp.single 2 (0 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2)),
        (PiLp.single 2 0 1 : EuclideanSpace ℂ (Fin 2))⟫_ℂ = 1; simp
    · rw [show x * y = y * x from Subtype.ext (mul_comm_of_mem_diagVonNeumannAlgebra x.2 y.2)]
  · intro hF
    let u : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 0 1
    let v : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 1 1
    have hcomm := hF.isTracialState.map_mul_comm
      (⟨InnerProductSpace.rankOne ℂ u v, mem_top⟩ :
        (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))))
      ⟨InnerProductSpace.rankOne ℂ v u, mem_top⟩
    rw [twoDimVectorState_apply, twoDimVectorState_apply] at hcomm
    change ⟪u, (InnerProductSpace.rankOne ℂ u v * InnerProductSpace.rankOne ℂ v u) u⟫_ℂ =
      ⟪u, (InnerProductSpace.rankOne ℂ v u * InnerProductSpace.rankOne ℂ u v) u⟫_ℂ at hcomm
    simp [u, v, mul_apply_eq_comp, InnerProductSpace.rankOne_apply, PiLp.inner_apply] at hcomm
end ConcreteWitnesses

end VonNeumannAlgebra
