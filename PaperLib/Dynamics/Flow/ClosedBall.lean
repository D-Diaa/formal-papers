module

public import PaperLib.Dynamics.Flow.MinimalSet
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Closed-Ball Stationary Points, Boundary Invariance, Circle Lifting, and Real Orbit Dichotomy

This module develops dyadic-step stationarity, Brouwer's stationary-point theorem on closed balls
in finite-dimensional real normed vector spaces, open-ball and boundary-sphere invariance for
closed-ball self-homeomorphisms and flows, and global path lifting and punctured-circle interval
homeomorphisms on `AddCircle` and `UnitAddCircle`:

1. **Dyadic-step stationarity and compact fixed-point intersection**:
   on any Hausdorff ($T_2$) space $X$, any point $x \in X$ fixed by every dyadic time step
   $\varphi_{2^{-n}}$ ($n \in \mathbb{N}$) belongs to $\mathrm{Fix}(\varphi)$
   (`Flow.isStationaryPt_of_forall_apply_two_inv_pow_eq`), and any compact subset $K \subseteq X$
   containing a fixed point of $\varphi_{2^{-n}}$ for every $n \in \mathbb{N}$ meets
   $\mathrm{Fix}(\varphi)$ (`Flow.exists_mem_isStationaryPt_of_isCompact`).
2. **Brouwer stationary-point theorem and closed-ball boundary invariance**:
   for $x_0 \in E$ and $r \ge 0$ in a finite-dimensional real normed space $E$, ambient flows
   leaving $\overline{B}(x_0, r)$ invariant (`Flow.exists_mem_closedBall_isStationaryPt`),
   intrinsic flows on $\overline{B}(x_0, r)$ (`Flow.exists_isStationaryPt_closedBall`), and flows
   on spaces homeomorphic to $\overline{B}(x_0, r)$
   (`Flow.exists_isStationaryPt_of_homeomorph_closedBall`) all admit stationary points. For
   $r > 0$, every self-homeomorphism and every continuous $\mathbb{R}$-flow on
   $\overline{B}(x_0, r)$ preserves both $B(x_0, r)$ and $S(x_0, r)$
   (`Homeomorph.coe_apply_mem_ball_iff`, `Homeomorph.coe_apply_mem_sphere_iff`,
   `Flow.isInvariant_closedBall_ball`, `Flow.isInvariant_closedBall_sphere`) and restricts to the
   continuous boundary $\mathbb{R}$-flow `Flow.boundarySphereFlow` on $S(x_0, r)$ whose orbits,
   periods, and stationary points match $\varphi$ at boundary points.
3. **Global path lifting and punctured-circle interval homeomorphisms**:
   every continuous curve $\gamma \colon \mathbb{R} \to \mathrm{AddCircle}(p)$ ($p \neq 0$, and in
   particular $p = 1$ on `UnitAddCircle`) admits a unique continuous lift
   $G \colon \mathbb{R} \to \mathbb{R}$ with prescribed initial value over $\gamma(0)$
   (`AddCircle.existsUnique_continuous_lift`, `AddCircle.continuousLift`,
   `UnitAddCircle.existsUnique_continuous_lift`, `UnitAddCircle.continuousLift`), and puncturing at
   $\pi(a)$ ($p > 0$) yields the explicit homeomorphism `AddCircle.puncturedHomeomorphIoo`
   (`UnitAddCircle.puncturedHomeomorphIoo`) onto $(a, a + p)$ with inverse $x \mapsto \pi(x)$.
4. **One-dimensional real orbit dichotomy**:
   for any continuous $\mathbb{R}$-flow $\varphi$ on $\mathbb{R}$ and $x \in \mathbb{R}$, either
   $x \in \mathrm{Fix}(\varphi)$, or $t \mapsto \varphi_t(x)$ is injective,
   $\mathcal{O}_\varphi(x)$ is open in $\mathbb{R}$,
   $\mathrm{frontier}(\mathcal{O}_\varphi(x)) \subseteq \mathrm{Fix}(\varphi)$, and $x$ has no
   positive period (`Flow.real_orbit_dichotomy`).

## Main declarations

* `Flow.isStationaryPt_of_forall_apply_two_inv_pow_eq`,
  `Flow.exists_mem_isStationaryPt_of_isCompact`: dyadic-step stationarity and compact fixed-point
  intersection on Hausdorff spaces.
* `Flow.exists_mem_closedBall_isStationaryPt`, `Flow.exists_isStationaryPt_closedBall`,
  `Flow.exists_isStationaryPt_of_homeomorph_closedBall`: Brouwer stationary-point theorem for
  ambient, intrinsic, and homeomorphic closed-ball flows.
* `Homeomorph.coe_apply_mem_ball_iff`, `Homeomorph.coe_apply_mem_sphere_iff`,
  `Flow.closedBall_apply_coe_mem_ball_iff`, `Flow.closedBall_apply_coe_mem_sphere_iff`,
  `Flow.isInvariant_closedBall_ball`, `Flow.isInvariant_closedBall_sphere`,
  `Flow.boundarySphereFlow`, `Flow.coe_boundarySphereFlow_apply`,
  `Flow.orbit_boundarySphereFlow_image_coe`, `Flow.periods_boundarySphereFlow`,
  `Flow.isStationaryPt_boundarySphereFlow_iff`: open-ball and boundary-sphere invariance and
  induced boundary flow on `Metric.sphere x₀ r`.
* `AddCircle.existsUnique_continuous_lift`, `AddCircle.continuousLift`,
  `AddCircle.continuous_continuousLift`, `AddCircle.continuousLift_zero`,
  `AddCircle.coe_continuousLift`, `AddCircle.eq_continuousLift`,
  `UnitAddCircle.existsUnique_continuous_lift`, `UnitAddCircle.continuousLift`,
  `AddCircle.puncturedHomeomorphIoo`, `UnitAddCircle.puncturedHomeomorphIoo`: global path lifting
  and punctured-circle homeomorphisms onto open intervals.
* `Flow.exists_mem_isStationaryPt_of_isCompact_convex`,
  `Flow.exists_pos_period_of_not_injective`,
  `Flow.injective_and_isOpen_orbit_and_frontier_subset_of_not_isStationaryPt`,
  `Flow.real_orbit_dichotomy`: Schauder compact-convex stationary-point theorem and
  one-dimensional real orbit dichotomy.
-/

@[expose] public section

open Filter Function Metric Set Topology

/-! ### Dyadic-step stationarity and compact fixed-point intersection -/

namespace Flow

section DyadicStationarity

variable {X : Type*} [TopologicalSpace X] [T2Space X] (ϕ : Flow ℝ X)

/-- On a Hausdorff ($T_2$) space $X$, any point $x \in X$ fixed by every dyadic time step
$\varphi_{2^{-n}}$ ($n \in \mathbb{N}$) is a stationary point of $\varphi$. -/
theorem isStationaryPt_of_forall_apply_two_inv_pow_eq {x : X}
    (hx : ∀ n : ℕ, ϕ ((2 : ℝ)⁻¹ ^ n) x = x) : ϕ.IsStationaryPt x := by
  by_contra hnot
  rw [isStationaryPt_iff, not_forall] at hnot
  have h1 : ϕ 1 x = x := by simpa using hx 0
  obtain ⟨k, hkpos, hper⟩ := ϕ.exists_periods_eq_zmultiples_inv h1 hnot
  have h2k : (2 : ℝ)⁻¹ ^ k ∈ ϕ.periods x := ϕ.mem_periods.mpr (hx k)
  rw [hper, AddSubgroup.mem_zmultiples_iff] at h2k
  obtain ⟨m, hm⟩ := h2k
  rw [zsmul_eq_mul] at hm
  have hpos2 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  have hm_pos : (0 : ℝ) < m := pos_of_mul_pos_left (hm ▸ hpos2) (inv_nonneg.mpr hk0.le)
  have hm1 : (1 : ℝ) ≤ m := by
    have hm_int : (1 : ℤ) ≤ m := Int.add_one_le_iff.mpr (by exact_mod_cast hm_pos)
    exact_mod_cast hm_int
  have hle : (k : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ ^ k := by
    calc (k : ℝ)⁻¹ = 1 * (k : ℝ)⁻¹ := (one_mul _).symm
      _ ≤ m * (k : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hm1 (inv_nonneg.mpr hk0.le)
      _ = (2 : ℝ)⁻¹ ^ k := hm
  rw [inv_pow] at hle
  have hlt : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  exact (inv_strictAnti₀ hk0 hlt).not_ge hle

/-- On a Hausdorff ($T_2$) space $X$, if a compact subset $K \subseteq X$ contains a fixed point of
$\varphi_{2^{-n}}$ for every $n \in \mathbb{N}$, then $K$ contains a stationary point of
$\varphi$. -/
theorem exists_mem_isStationaryPt_of_isCompact {K : Set X} (hK : IsCompact K)
    (hfix : ∀ n : ℕ, ∃ x ∈ K, ϕ ((2 : ℝ)⁻¹ ^ n) x = x) :
    ∃ x ∈ K, ϕ.IsStationaryPt x := by
  let F : ℕ → Set X := fun n ↦ K ∩ fixedPoints (ϕ ((2 : ℝ)⁻¹ ^ n))
  have hFne : ∀ n, (F n).Nonempty := fun n ↦ by
    obtain ⟨x, hxK, hxn⟩ := hfix n
    exact ⟨x, hxK, hxn⟩
  have hFcl : ∀ n, IsClosed (F n) := fun n ↦
    hK.isClosed.inter (isClosed_fixedPoints (ϕ.continuous_toFun _))
  have hFcpt : ∀ n, IsCompact (F n) := fun n ↦
    hK.of_isClosed_subset (hFcl n) inter_subset_left
  have hanti : Antitone F := by
    refine antitone_nat_of_succ_le fun n x hx ↦ ⟨hx.1, ?_⟩
    have hstep : (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (n + 1) + (2 : ℝ)⁻¹ ^ (n + 1) := by ring
    change ϕ ((2 : ℝ)⁻¹ ^ n) x = x
    have hx2 : ϕ ((2 : ℝ)⁻¹ ^ (n + 1)) x = x := hx.2
    rw [hstep, ϕ.map_add, hx2, hx2]
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun n ↦ hanti (Nat.le_succ n)) hFne (hFcpt 0) hFcl
  rw [mem_iInter] at hx
  exact ⟨x, (hx 0).1, ϕ.isStationaryPt_of_forall_apply_two_inv_pow_eq fun n ↦ (hx n).2⟩

end DyadicStationarity

end Flow

/-! ### Brouwer stationary-point theorem and closed-ball boundary invariance -/

namespace Homeomorph

section ClosedBallBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space $E$, every self-homeomorphism
$H \colon \overline{B}(x_0, r) \simeq_{\mathrm{t}} \overline{B}(x_0, r)$ of a closed ball of
positive radius $r > 0$ preserves the open ball $B(x_0, r)$. -/
theorem coe_apply_mem_ball_iff {x₀ : E} {r : ℝ} (hr : 0 < r)
    (H : closedBall x₀ r ≃ₜ closedBall x₀ r) (u : closedBall x₀ r) :
    (H u : E) ∈ ball x₀ r ↔ (u : E) ∈ ball x₀ r := by
  simpa [interior_closedBall x₀ hr.ne'] using
    H.coe_apply_mem_interior_iff (E := E) (F := E) rfl u

/-- In a finite-dimensional real normed space $E$, every self-homeomorphism
$H \colon \overline{B}(x_0, r) \simeq_{\mathrm{t}} \overline{B}(x_0, r)$ of a closed ball of
positive radius $r > 0$ preserves the boundary sphere $S(x_0, r)$. -/
theorem coe_apply_mem_sphere_iff {x₀ : E} {r : ℝ} (hr : 0 < r)
    (H : closedBall x₀ r ≃ₜ closedBall x₀ r) (u : closedBall x₀ r) :
    (H u : E) ∈ sphere x₀ r ↔ (u : E) ∈ sphere x₀ r := by
  simpa [frontier_closedBall x₀ hr.ne'] using
    H.coe_apply_mem_frontier_iff (E := E) (F := E) rfl u

end ClosedBallBoundary

end Homeomorph

namespace Flow

section ClosedBallStationary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Brouwer Stationary-Point Theorem** (intrinsic closed-ball flow): in a finite-dimensional real
normed vector space $E$, every continuous $\mathbb{R}$-flow on `Metric.closedBall x₀ r` (`0 ≤ r`)
admits a stationary point. -/
theorem exists_isStationaryPt_closedBall {x₀ : E} {r : ℝ} (hr : 0 ≤ r)
    (ϕ : Flow ℝ (closedBall x₀ r)) :
    ∃ u : closedBall x₀ r, ϕ.IsStationaryPt u := by
  have : CompactSpace (closedBall x₀ r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ r)
  obtain ⟨u, -, hu⟩ := ϕ.exists_mem_isStationaryPt_of_isCompact (K := univ) isCompact_univ
    fun n ↦ by
      let f : C(closedBall x₀ r, closedBall x₀ r) := ⟨ϕ ((2 : ℝ)⁻¹ ^ n), ϕ.continuous_toFun _⟩
      obtain ⟨u, hu⟩ := TauCeti.brouwerFixedPoint_closedBall x₀ hr f
      exact ⟨u, mem_univ u, hu⟩
  exact ⟨u, hu⟩

/-- **Brouwer Stationary-Point Theorem** (ambient flow leaving a closed ball invariant): in a
finite-dimensional real normed vector space $E$, every continuous $\mathbb{R}$-flow $\varphi$ on $E$
leaving `Metric.closedBall x₀ r` (`0 ≤ r`) invariant admits a stationary point
$x_\star \in \overline{B}(x_0, r)$. -/
theorem exists_mem_closedBall_isStationaryPt {ϕ : Flow ℝ E} {x₀ : E} {r : ℝ} (hr : 0 ≤ r)
    (hinv : IsInvariant ϕ (closedBall x₀ r)) :
    ∃ x ∈ closedBall x₀ r, ϕ.IsStationaryPt x := by
  obtain ⟨u, hu⟩ := exists_isStationaryPt_closedBall hr (ϕ.restrict hinv)
  exact ⟨u.1, u.2, (ϕ.isStationaryPt_restrict_iff hinv u).mp hu⟩

/-- **Brouwer Stationary-Point Theorem** (homeomorphic transport): every continuous
$\mathbb{R}$-flow on a topological space $X$ homeomorphic to `Metric.closedBall x₀ r` (`0 ≤ r`) in a
finite-dimensional real normed space $E$ admits a stationary point. -/
theorem exists_isStationaryPt_of_homeomorph_closedBall {X : Type*} [TopologicalSpace X]
    {x₀ : E} {r : ℝ} (hr : 0 ≤ r) (e : X ≃ₜ closedBall x₀ r) (ϕ : Flow ℝ X) :
    ∃ x : X, ϕ.IsStationaryPt x := by
  obtain ⟨u, hu⟩ := exists_isStationaryPt_closedBall hr (e.conjFlow ϕ)
  refine ⟨e.symm u, ?_⟩
  exact ((isFlowEquivalence_conjFlow e ϕ).isStationaryPt_iff (e.symm u)).mpr
    (by simpa only [e.apply_symm_apply] using hu)

/-- For $r > 0$ in a finite-dimensional real normed space $E$, every continuous $\mathbb{R}$-flow
$\varphi$ on $\overline{B}(x_0, r)$ preserves membership in the open ball $B(x_0, r)$ at every time
$t \in \mathbb{R}$. -/
@[grind =]
theorem closedBall_apply_coe_mem_ball_iff {x₀ : E} {r : ℝ} (hr : 0 < r)
    (ϕ : Flow ℝ (closedBall x₀ r)) (t : ℝ) (u : closedBall x₀ r) :
    (ϕ t u : E) ∈ ball x₀ r ↔ (u : E) ∈ ball x₀ r :=
  Homeomorph.coe_apply_mem_ball_iff hr (ϕ.toHomeomorph t) u

/-- For $r > 0$ in a finite-dimensional real normed space $E$, every continuous $\mathbb{R}$-flow
$\varphi$ on $\overline{B}(x_0, r)$ preserves membership in the boundary sphere $S(x_0, r)$ at every
time $t \in \mathbb{R}$. -/
@[grind =]
theorem closedBall_apply_coe_mem_sphere_iff {x₀ : E} {r : ℝ} (hr : 0 < r)
    (ϕ : Flow ℝ (closedBall x₀ r)) (t : ℝ) (u : closedBall x₀ r) :
    (ϕ t u : E) ∈ sphere x₀ r ↔ (u : E) ∈ sphere x₀ r :=
  Homeomorph.coe_apply_mem_sphere_iff hr (ϕ.toHomeomorph t) u

/-- For $r > 0$ in a finite-dimensional real normed space $E$, the open ball subset
$\{u \in \overline{B}(x_0, r) \mid u \in B(x_0, r)\}$ is $\varphi$-invariant for every continuous
$\mathbb{R}$-flow $\varphi$ on $\overline{B}(x_0, r)$. -/
theorem isInvariant_closedBall_ball {x₀ : E} {r : ℝ} (hr : 0 < r)
    (ϕ : Flow ℝ (closedBall x₀ r)) :
    IsInvariant ϕ {u : closedBall x₀ r | (u : E) ∈ ball x₀ r} :=
  fun t u hu ↦ (closedBall_apply_coe_mem_ball_iff hr ϕ t u).mpr hu

/-- For $r > 0$ in a finite-dimensional real normed space $E$, the boundary sphere subset
$\{u \in \overline{B}(x_0, r) \mid u \in S(x_0, r)\}$ is $\varphi$-invariant for every continuous
$\mathbb{R}$-flow $\varphi$ on $\overline{B}(x_0, r)$. -/
theorem isInvariant_closedBall_sphere {x₀ : E} {r : ℝ} (hr : 0 < r)
    (ϕ : Flow ℝ (closedBall x₀ r)) :
    IsInvariant ϕ {u : closedBall x₀ r | (u : E) ∈ sphere x₀ r} :=
  fun t u hu ↦ (closedBall_apply_coe_mem_sphere_iff hr ϕ t u).mpr hu

/-- The continuous boundary $\mathbb{R}$-flow $\varphi_\partial$ on `Metric.sphere x₀ r` (`0 < r`)
induced by a continuous $\mathbb{R}$-flow $\varphi$ on `Metric.closedBall x₀ r` in a
finite-dimensional real normed space $E$. -/
def boundarySphereFlow {x₀ : E} {r : ℝ} (hr : 0 < r)
    (ϕ : Flow ℝ (closedBall x₀ r)) : Flow ℝ (sphere x₀ r) where
  toFun t u :=
    ⟨(ϕ t ⟨u.1, sphere_subset_closedBall u.2⟩).1,
      (closedBall_apply_coe_mem_sphere_iff hr ϕ t ⟨u.1, sphere_subset_closedBall u.2⟩).mpr u.2⟩
  cont' :=
    (continuous_subtype_val.comp
      (ϕ.continuous continuous_fst
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).subtype_mk _
  map_add' t₁ t₂ u := Subtype.ext <| by
    change (ϕ (t₁ + t₂) ⟨u.1, sphere_subset_closedBall u.2⟩).1 =
      (ϕ t₁ (ϕ t₂ ⟨u.1, sphere_subset_closedBall u.2⟩)).1
    exact congrArg Subtype.val (ϕ.map_add t₁ t₂ ⟨u.1, sphere_subset_closedBall u.2⟩)
  map_zero' u := Subtype.ext <| by
    change (ϕ 0 ⟨u.1, sphere_subset_closedBall u.2⟩).1 = u.1
    exact congrArg Subtype.val (ϕ.map_zero_apply ⟨u.1, sphere_subset_closedBall u.2⟩)

/-- Definitional equality for `Flow.boundarySphereFlow`. -/
lemma boundarySphereFlow_def {x₀ : E} {r : ℝ} (hr : 0 < r)
    (ϕ : Flow ℝ (closedBall x₀ r)) :
    boundarySphereFlow hr ϕ =
      { toFun := fun t u ↦
          ⟨(ϕ t ⟨u.1, sphere_subset_closedBall u.2⟩).1,
            (closedBall_apply_coe_mem_sphere_iff hr ϕ t
              ⟨u.1, sphere_subset_closedBall u.2⟩).mpr u.2⟩
        cont' :=
          (continuous_subtype_val.comp
            (ϕ.continuous continuous_fst
              ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).subtype_mk _
        map_add' := fun t₁ t₂ u ↦ Subtype.ext <| by
          change (ϕ (t₁ + t₂) ⟨u.1, sphere_subset_closedBall u.2⟩).1 =
            (ϕ t₁ (ϕ t₂ ⟨u.1, sphere_subset_closedBall u.2⟩)).1
          exact congrArg Subtype.val (ϕ.map_add t₁ t₂ ⟨u.1, sphere_subset_closedBall u.2⟩)
        map_zero' := fun u ↦ Subtype.ext <| by
          change (ϕ 0 ⟨u.1, sphere_subset_closedBall u.2⟩).1 = u.1
          exact congrArg Subtype.val
            (ϕ.map_zero_apply ⟨u.1, sphere_subset_closedBall u.2⟩) } := rfl

/-- Coercion to the ambient space of `Flow.boundarySphereFlow`. -/
@[simp, grind =]
lemma coe_boundarySphereFlow_apply {x₀ : E} {r : ℝ} (hr : 0 < r)
    (ϕ : Flow ℝ (closedBall x₀ r)) (t : ℝ) (u : sphere x₀ r) :
    (boundarySphereFlow hr ϕ t u : E) = (ϕ t ⟨u.1, sphere_subset_closedBall u.2⟩ : E) := rfl

/-- At every boundary point $u \in S(x_0, r)$, the ambient image of the `boundarySphereFlow` orbit
equals the ambient image of the $\varphi$-orbit in $\overline{B}(x_0, r)$. -/
theorem orbit_boundarySphereFlow_image_coe {x₀ : E} {r : ℝ} (hr : 0 < r)
    (ϕ : Flow ℝ (closedBall x₀ r)) (u : sphere x₀ r) :
    Subtype.val '' (boundarySphereFlow hr ϕ).orbit u =
      Subtype.val '' ϕ.orbit ⟨u.1, sphere_subset_closedBall u.2⟩ := by
  ext y
  simp only [mem_image, mem_orbit_iff, Subtype.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, _, ⟨t, htw⟩, rfl⟩
    have hw : (ϕ t ⟨u.1, sphere_subset_closedBall u.2⟩ : E) = w :=
      congrArg Subtype.val htw
    exact ⟨w, hw ▸ (ϕ t ⟨u.1, sphere_subset_closedBall u.2⟩).2, ⟨t, Subtype.ext hw⟩, rfl⟩
  · rintro ⟨w, _, ⟨t, htw⟩, rfl⟩
    have hw : (ϕ t ⟨u.1, sphere_subset_closedBall u.2⟩ : E) = w :=
      congrArg Subtype.val htw
    have hsp : w ∈ sphere x₀ r :=
      hw ▸ (closedBall_apply_coe_mem_sphere_iff hr ϕ t ⟨u.1, sphere_subset_closedBall u.2⟩).mpr u.2
    exact ⟨w, hsp, ⟨t, Subtype.ext hw⟩, rfl⟩

/-- At every boundary point $u \in S(x_0, r)$, the period subgroup of `boundarySphereFlow` equals
the period subgroup of $\varphi$ at $u \in \overline{B}(x_0, r)$. -/
@[simp]
theorem periods_boundarySphereFlow {x₀ : E} {r : ℝ} (hr : 0 < r)
    (ϕ : Flow ℝ (closedBall x₀ r)) (u : sphere x₀ r) :
    (boundarySphereFlow hr ϕ).periods u =
      ϕ.periods ⟨u.1, sphere_subset_closedBall u.2⟩ := by
  ext t
  simp [Subtype.ext_iff]

/-- A boundary point $u \in S(x_0, r)$ is stationary for `boundarySphereFlow` if and only if it is
stationary for $\varphi$ in $\overline{B}(x_0, r)$. -/
@[grind =]
theorem isStationaryPt_boundarySphereFlow_iff {x₀ : E} {r : ℝ} (hr : 0 < r)
    (ϕ : Flow ℝ (closedBall x₀ r)) (u : sphere x₀ r) :
    (boundarySphereFlow hr ϕ).IsStationaryPt u ↔
      ϕ.IsStationaryPt ⟨u.1, sphere_subset_closedBall u.2⟩ := by
  simp [isStationaryPt_iff, Subtype.ext_iff]

end ClosedBallStationary

end Flow

/-! ### Global path lifting and punctured-circle interval homeomorphisms -/

namespace AddCircle

section Lift

variable {p : ℝ}

/-- **Global Path Lifting on `AddCircle p`**: for every continuous curve
$\gamma \colon \mathbb{R} \to \mathrm{AddCircle}(p)$ and every $y_0 \in \mathbb{R}$ with
$\pi(y_0) = \gamma(0)$, there exists a unique continuous lift $G \colon \mathbb{R} \to \mathbb{R}$
satisfying $G(0) = y_0$ and $\pi(G(t)) = \gamma(t)$ for all $t \in \mathbb{R}$. -/
theorem existsUnique_continuous_lift {γ : ℝ → AddCircle p} (hγ : Continuous γ) (y₀ : ℝ)
    (hy₀ : (y₀ : AddCircle p) = γ 0) :
    ∃! G : ℝ → ℝ, Continuous G ∧ G 0 = y₀ ∧ ∀ t : ℝ, (G t : AddCircle p) = γ t := by
  obtain ⟨G, ⟨hG0, hG⟩, huniq⟩ :=
    (isCoveringMap_coe p).existsUnique_continuousMap_lifts ⟨γ, hγ⟩ 0 y₀ hy₀
  refine ⟨G, ⟨G.continuous, hG0, fun t ↦ congr_fun hG t⟩, fun G' ⟨hG'c, hG'0, hG'⟩ ↦ ?_⟩
  exact congrArg DFunLike.coe (huniq ⟨G', hG'c⟩ ⟨hG'0, funext hG'⟩)

/-- The unique continuous global lift $G \colon \mathbb{R} \to \mathbb{R}$ of a continuous curve
$\gamma \colon \mathbb{R} \to \mathrm{AddCircle}(p)$ with prescribed initial value $G(0) = y_0$
over $\gamma(0)$. -/
noncomputable def continuousLift {γ : ℝ → AddCircle p} (hγ : Continuous γ) (y₀ : ℝ)
    (hy₀ : (y₀ : AddCircle p) = γ 0) : ℝ → ℝ :=
  (existsUnique_continuous_lift hγ y₀ hy₀).choose

/-- Definitional equality for `AddCircle.continuousLift`. -/
lemma continuousLift_def {γ : ℝ → AddCircle p} (hγ : Continuous γ) (y₀ : ℝ)
    (hy₀ : (y₀ : AddCircle p) = γ 0) :
    continuousLift hγ y₀ hy₀ = (existsUnique_continuous_lift hγ y₀ hy₀).choose := rfl

/-- Specification of `AddCircle.continuousLift`: continuity, initial value at $0$, and projection
identity onto $\gamma$. -/
theorem continuousLift_spec {γ : ℝ → AddCircle p} (hγ : Continuous γ) (y₀ : ℝ)
    (hy₀ : (y₀ : AddCircle p) = γ 0) :
    Continuous (continuousLift hγ y₀ hy₀) ∧ continuousLift hγ y₀ hy₀ 0 = y₀ ∧
      ∀ t : ℝ, (continuousLift hγ y₀ hy₀ t : AddCircle p) = γ t :=
  (existsUnique_continuous_lift hγ y₀ hy₀).choose_spec.1

/-- Continuity of `AddCircle.continuousLift`. -/
theorem continuous_continuousLift {γ : ℝ → AddCircle p} (hγ : Continuous γ) (y₀ : ℝ)
    (hy₀ : (y₀ : AddCircle p) = γ 0) :
    Continuous (continuousLift hγ y₀ hy₀) :=
  (continuousLift_spec hγ y₀ hy₀).1

/-- Initial-value normalization `continuousLift hγ y₀ hy₀ 0 = y₀`. -/
@[simp, grind =]
lemma continuousLift_zero {γ : ℝ → AddCircle p} (hγ : Continuous γ) (y₀ : ℝ)
    (hy₀ : (y₀ : AddCircle p) = γ 0) :
    continuousLift hγ y₀ hy₀ 0 = y₀ :=
  (continuousLift_spec hγ y₀ hy₀).2.1

/-- Projection identity `(continuousLift hγ y₀ hy₀ t : AddCircle p) = γ t`. -/
@[simp, grind =]
lemma coe_continuousLift {γ : ℝ → AddCircle p} (hγ : Continuous γ) (y₀ : ℝ)
    (hy₀ : (y₀ : AddCircle p) = γ 0) (t : ℝ) :
    (continuousLift hγ y₀ hy₀ t : AddCircle p) = γ t :=
  (continuousLift_spec hγ y₀ hy₀).2.2 t

/-- Uniqueness of `AddCircle.continuousLift`: any continuous lift $G \colon \mathbb{R} \to
\mathbb{R}$ of $\gamma$ with $G(0) = y_0$ equals `continuousLift hγ y₀ hy₀`. -/
theorem eq_continuousLift {γ : ℝ → AddCircle p} (hγ : Continuous γ) (y₀ : ℝ)
    (hy₀ : (y₀ : AddCircle p) = γ 0) {G : ℝ → ℝ} (hGc : Continuous G) (hG0 : G 0 = y₀)
    (hG : ∀ t : ℝ, (G t : AddCircle p) = γ t) :
    G = continuousLift hγ y₀ hy₀ :=
  (existsUnique_continuous_lift hγ y₀ hy₀).choose_spec.2 G ⟨hGc, hG0, hG⟩

end Lift

section Puncture

variable (p : ℝ) [Fact (0 < p)]

/-- **Punctured-Circle Interval Homeomorphism** on `AddCircle p` ($p > 0$): for every
$a \in \mathbb{R}$, the punctured circle $\{z \in \mathrm{AddCircle}(p) \mid z \neq \pi(a)\}$ is
homeomorphic to the open interval $(a, a + p) \subseteq \mathbb{R}$, with inverse sending
$x \in (a, a + p)$ to $\pi(x)$. -/
noncomputable def puncturedHomeomorphIoo (a : ℝ) :
    {z : AddCircle p // z ≠ (a : AddCircle p)} ≃ₜ Ioo a (a + p) where
  toFun z := ⟨(equivIco p a z.1 : ℝ), (openPartialHomeomorphCoe p a).map_target' z.2⟩
  invFun x := ⟨(x.1 : AddCircle p), (openPartialHomeomorphCoe p a).map_source' x.2⟩
  left_inv z := Subtype.ext ((openPartialHomeomorphCoe p a).right_inv' z.2)
  right_inv x := Subtype.ext ((openPartialHomeomorphCoe p a).left_inv' x.2)
  continuous_toFun :=
    ((openPartialHomeomorphCoe p a).continuousOn_invFun.comp_continuous
      continuous_subtype_val fun z ↦ z.2).subtype_mk _
  continuous_invFun :=
    ((AddCircle.continuous_mk' p).comp continuous_subtype_val).subtype_mk _

/-- Definitional equality for `AddCircle.puncturedHomeomorphIoo`. -/
lemma puncturedHomeomorphIoo_def (a : ℝ) :
    puncturedHomeomorphIoo p a =
      { toFun := fun z ↦ ⟨(equivIco p a z.1 : ℝ), (openPartialHomeomorphCoe p a).map_target' z.2⟩
        invFun := fun x ↦ ⟨(x.1 : AddCircle p), (openPartialHomeomorphCoe p a).map_source' x.2⟩
        left_inv := fun z ↦ Subtype.ext ((openPartialHomeomorphCoe p a).right_inv' z.2)
        right_inv := fun x ↦ Subtype.ext ((openPartialHomeomorphCoe p a).left_inv' x.2)
        continuous_toFun :=
          ((openPartialHomeomorphCoe p a).continuousOn_invFun.comp_continuous
            continuous_subtype_val fun z ↦ z.2).subtype_mk _
        continuous_invFun :=
          ((AddCircle.continuous_mk' p).comp continuous_subtype_val).subtype_mk _ } := rfl

/-- Real value of `AddCircle.puncturedHomeomorphIoo` via `AddCircle.equivIco`. -/
@[simp, grind =]
lemma coe_puncturedHomeomorphIoo_apply (a : ℝ)
    (z : {z : AddCircle p // z ≠ (a : AddCircle p)}) :
    (puncturedHomeomorphIoo p a z : ℝ) = (equivIco p a z.1 : ℝ) := rfl

/-- Circle value of the inverse of `AddCircle.puncturedHomeomorphIoo`. -/
@[simp, grind =]
lemma coe_puncturedHomeomorphIoo_symm_apply (a : ℝ)
    (x : Ioo a (a + p)) :
    ((puncturedHomeomorphIoo p a).symm x : AddCircle p) = (x.1 : AddCircle p) := rfl

end Puncture

end AddCircle

namespace UnitAddCircle

/-- **Global Path Lifting on `UnitAddCircle`** ($\mathbb{R}/\mathbb{Z}$): for every continuous curve
$\gamma \colon \mathbb{R} \to \mathbb{R}/\mathbb{Z}$ and every $y_0 \in \mathbb{R}$ with
$\pi(y_0) = \gamma(0)$, there exists a unique continuous lift $G \colon \mathbb{R} \to \mathbb{R}$
satisfying $G(0) = y_0$ and $\pi(G(t)) = \gamma(t)$ for all $t \in \mathbb{R}$. -/
theorem existsUnique_continuous_lift {γ : ℝ → UnitAddCircle} (hγ : Continuous γ) (y₀ : ℝ)
    (hy₀ : (y₀ : UnitAddCircle) = γ 0) :
    ∃! G : ℝ → ℝ, Continuous G ∧ G 0 = y₀ ∧ ∀ t : ℝ, (G t : UnitAddCircle) = γ t :=
  AddCircle.existsUnique_continuous_lift hγ y₀ hy₀

/-- The unique continuous global lift $G \colon \mathbb{R} \to \mathbb{R}$ of a continuous curve
$\gamma \colon \mathbb{R} \to \mathbb{R}/\mathbb{Z}$ with prescribed initial value $G(0) = y_0$
over $\gamma(0)$. -/
noncomputable def continuousLift {γ : ℝ → UnitAddCircle} (hγ : Continuous γ) (y₀ : ℝ)
    (hy₀ : (y₀ : UnitAddCircle) = γ 0) : ℝ → ℝ :=
  AddCircle.continuousLift hγ y₀ hy₀

/-- Definitional equality for `UnitAddCircle.continuousLift`. -/
lemma continuousLift_def {γ : ℝ → UnitAddCircle} (hγ : Continuous γ) (y₀ : ℝ)
    (hy₀ : (y₀ : UnitAddCircle) = γ 0) :
    continuousLift hγ y₀ hy₀ = AddCircle.continuousLift hγ y₀ hy₀ := rfl

/-- Continuity of `UnitAddCircle.continuousLift`. -/
theorem continuous_continuousLift {γ : ℝ → UnitAddCircle} (hγ : Continuous γ) (y₀ : ℝ)
    (hy₀ : (y₀ : UnitAddCircle) = γ 0) :
    Continuous (continuousLift hγ y₀ hy₀) :=
  AddCircle.continuous_continuousLift hγ y₀ hy₀

/-- Initial-value normalization `UnitAddCircle.continuousLift hγ y₀ hy₀ 0 = y₀`. -/
@[simp, grind =]
lemma continuousLift_zero {γ : ℝ → UnitAddCircle} (hγ : Continuous γ) (y₀ : ℝ)
    (hy₀ : (y₀ : UnitAddCircle) = γ 0) :
    continuousLift hγ y₀ hy₀ 0 = y₀ :=
  AddCircle.continuousLift_zero hγ y₀ hy₀

/-- Projection identity `(UnitAddCircle.continuousLift hγ y₀ hy₀ t : UnitAddCircle) = γ t`. -/
@[simp, grind =]
lemma coe_continuousLift {γ : ℝ → UnitAddCircle} (hγ : Continuous γ) (y₀ : ℝ)
    (hy₀ : (y₀ : UnitAddCircle) = γ 0) (t : ℝ) :
    (continuousLift hγ y₀ hy₀ t : UnitAddCircle) = γ t :=
  AddCircle.coe_continuousLift hγ y₀ hy₀ t

/-- Uniqueness of `UnitAddCircle.continuousLift`: any continuous lift
$G \colon \mathbb{R} \to \mathbb{R}$ of $\gamma$ with $G(0) = y_0$ equals
`continuousLift hγ y₀ hy₀`. -/
theorem eq_continuousLift {γ : ℝ → UnitAddCircle} (hγ : Continuous γ) (y₀ : ℝ)
    (hy₀ : (y₀ : UnitAddCircle) = γ 0) {G : ℝ → ℝ} (hGc : Continuous G) (hG0 : G 0 = y₀)
    (hG : ∀ t : ℝ, (G t : UnitAddCircle) = γ t) :
    G = continuousLift hγ y₀ hy₀ :=
  AddCircle.eq_continuousLift hγ y₀ hy₀ hGc hG0 hG

/-- **Punctured-Circle Interval Homeomorphism** on `UnitAddCircle` ($\mathbb{R}/\mathbb{Z}$): for
every $a \in \mathbb{R}$, the punctured circle
$\{z \in \mathbb{R}/\mathbb{Z} \mid z \neq \pi(a)\}$ is homeomorphic to the open interval
$(a, a + 1) \subseteq \mathbb{R}$, with inverse sending $x \in (a, a + 1)$ to $\pi(x)$. -/
noncomputable def puncturedHomeomorphIoo (a : ℝ) :
    {z : UnitAddCircle // z ≠ (a : UnitAddCircle)} ≃ₜ Ioo a (a + 1) :=
  AddCircle.puncturedHomeomorphIoo (1 : ℝ) a

/-- Definitional equality for `UnitAddCircle.puncturedHomeomorphIoo`. -/
lemma puncturedHomeomorphIoo_def (a : ℝ) :
    puncturedHomeomorphIoo a = AddCircle.puncturedHomeomorphIoo (1 : ℝ) a := rfl

/-- Real value of `UnitAddCircle.puncturedHomeomorphIoo` via `AddCircle.equivIco`. -/
@[simp, grind =]
lemma coe_puncturedHomeomorphIoo_apply (a : ℝ)
    (z : {z : UnitAddCircle // z ≠ (a : UnitAddCircle)}) :
    (puncturedHomeomorphIoo a z : ℝ) = (AddCircle.equivIco (1 : ℝ) a z.1 : ℝ) := rfl

/-- Circle value of the inverse of `UnitAddCircle.puncturedHomeomorphIoo`. -/
@[simp, grind =]
lemma coe_puncturedHomeomorphIoo_symm_apply (a : ℝ) (x : Ioo a (a + 1)) :
    ((puncturedHomeomorphIoo a).symm x : UnitAddCircle) = (x.1 : UnitAddCircle) := rfl

end UnitAddCircle

/-! ### One-dimensional real orbit dichotomy -/

namespace Flow

section RealOrbitDichotomy

/-- **Schauder Stationary-Point Theorem** on compact convex subsets: for a continuous
$\mathbb{R}$-flow $\varphi$ on a real normed space $E$, every nonempty compact convex
$\varphi$-invariant subset $K \subseteq E$ contains a stationary point of $\varphi$. -/
theorem exists_mem_isStationaryPt_of_isCompact_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ϕ : Flow ℝ E) {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) (hinv : IsInvariant ϕ K) :
    ∃ x ∈ K, ϕ.IsStationaryPt x := by
  refine ϕ.exists_mem_isStationaryPt_of_isCompact hK fun n ↦ ?_
  let f : C(K, K) :=
    ⟨fun u ↦ ⟨ϕ ((2 : ℝ)⁻¹ ^ n) u.1, hinv _ u.2⟩,
      ((ϕ.continuous_toFun _).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨u, hu⟩ := TauCeti.schauderFixedPoint_compactConvex hK hconv hne f
  exact ⟨u.1, u.2, congrArg Subtype.val hu⟩

/-- For any continuous $\mathbb{R}$-flow $\varphi$ on $X$, if the orbit map $t \mapsto \varphi_t(x)$
is not injective, then $x$ admits a positive period $T > 0$ ($\varphi_T(x) = x$). -/
theorem exists_pos_period_of_not_injective {X : Type*} [TopologicalSpace X]
    {ϕ : Flow ℝ X} {x : X} (hnot_inj : ¬ Injective (fun t : ℝ ↦ ϕ t x)) :
    ∃ T > 0, ϕ T x = x := by
  rw [Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨t₁, t₂, heq, hne⟩ := hnot_inj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨t₂ - t₁, sub_pos.mpr hlt, ?_⟩
    apply (ϕ.toHomeomorph t₁).injective
    change ϕ t₁ (ϕ (t₂ - t₁) x) = ϕ t₁ x
    rw [← ϕ.map_add, add_sub_cancel]
    exact heq.symm
  · refine ⟨t₁ - t₂, sub_pos.mpr hgt, ?_⟩
    apply (ϕ.toHomeomorph t₂).injective
    change ϕ t₂ (ϕ (t₁ - t₂) x) = ϕ t₂ x
    rw [← ϕ.map_add, add_sub_cancel]
    exact heq

/-- For a continuous $\mathbb{R}$-flow $\varphi$ on $\mathbb{R}$, every non-stationary point
$x \notin \mathrm{Fix}(\varphi)$ has injective orbit map $t \mapsto \varphi_t(x)$, open orbit
$\mathcal{O}_\varphi(x) \subseteq \mathbb{R}$, frontier contained in $\mathrm{Fix}(\varphi)$, and no
positive period. -/
theorem injective_and_isOpen_orbit_and_frontier_subset_of_not_isStationaryPt
    (ϕ : Flow ℝ ℝ) {x : ℝ} (hx : ¬ ϕ.IsStationaryPt x) :
    Injective (fun t : ℝ ↦ ϕ t x) ∧ IsOpen (ϕ.orbit x) ∧
      frontier (ϕ.orbit x) ⊆ ϕ.stationarySet ∧ ¬ ∃ T > 0, ϕ T x = x := by
  have hnoper : ¬ ∃ T > 0, ϕ T x = x := by
    rintro ⟨T, hTpos, hTx⟩
    have hcpt : IsCompact (ϕ.orbit x) := ϕ.isCompact_orbit_of_pos_period hTpos hTx
    have hconn : IsPreconnected (ϕ.orbit x) := by
      rw [ϕ.orbit_eq_range x]
      exact isPreconnected_range (ϕ.continuous continuous_id continuous_const)
    obtain ⟨y, hy_orb, hy_stat⟩ :=
      exists_mem_isStationaryPt_of_isCompact_convex ϕ hcpt hconn.convex
        (ϕ.nonempty_orbit x) (ϕ.isInvariant_orbit x)
    obtain ⟨s, rfl⟩ := (mem_orbit_iff ϕ).mp hy_orb
    apply hx
    intro t
    have ht := hy_stat t
    rw [ϕ.apply_comm] at ht
    exact (ϕ.toHomeomorph s).injective ht
  have hinj : Injective (fun t : ℝ ↦ ϕ t x) := by
    by_contra hnot_inj
    exact hnoper (exists_pos_period_of_not_injective hnot_inj)
  have hcont : Continuous (fun t : ℝ ↦ ϕ t x) :=
    ϕ.continuous continuous_id continuous_const
  have hopen : IsOpen (ϕ.orbit x) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨t₀, rfl⟩
    have hsub : (fun t : ℝ ↦ ϕ t x) '' Ioo (t₀ - 1) (t₀ + 1) ⊆ ϕ.orbit x := by
      rintro _ ⟨t, _, rfl⟩
      exact ϕ.mem_orbit x t
    rcases hcont.strictMono_of_inj hinj with hmono | hanti
    · rw [hcont.image_Ioo_of_strictMono hmono] at hsub
      exact mem_of_superset (Ioo_mem_nhds (hmono (by linarith)) (hmono (by linarith))) hsub
    · have himg := hcont.continuousOn.image_Ioo_of_strictAntiOn
        (by linarith : t₀ - 1 ≤ t₀ + 1) (hanti.strictAntiOn _)
      rw [himg] at hsub
      exact mem_of_superset (Ioo_mem_nhds (hanti (by linarith)) (hanti (by linarith))) hsub
  have hfront : frontier (ϕ.orbit x) ⊆ ϕ.stationarySet := by
    intro y hy
    rw [frontier, hopen.interior_eq] at hy
    rw [mem_stationarySet_iff, isStationaryPt_iff]
    intro t
    by_contra hne
    have hy_orb_sub : ϕ.orbit y ⊆ closure (ϕ.orbit x) \ ϕ.orbit x := by
      rintro _ ⟨s, rfl⟩
      change ϕ s y ∈ closure (ϕ.orbit x) \ ϕ.orbit x
      refine ⟨(ϕ.isInvariant_orbit x).closure s hy.1, fun hmem ↦ hy.2 ?_⟩
      obtain ⟨u, hu⟩ := (mem_orbit_iff ϕ).mp hmem
      refine (mem_orbit_iff ϕ).mpr ⟨u - s, ?_⟩
      rw [sub_eq_add_neg, add_comm, ϕ.map_add, hu, ϕ.map_neg_apply_map]
    have hconn_y : Convex ℝ (ϕ.orbit y) := by
      rw [Real.convex_iff_isPreconnected, ϕ.orbit_eq_range y]
      exact isPreconnected_range (ϕ.continuous continuous_id continuous_const)
    have hconn_x : Convex ℝ (ϕ.orbit x) := by
      rw [Real.convex_iff_isPreconnected, ϕ.orbit_eq_range x]
      exact isPreconnected_range hcont
    let m : ℝ := (1 / 2 : ℝ) * y + (1 / 2 : ℝ) * ϕ t y
    have hm_y : m ∈ ϕ.orbit y := by
      have hy0 : y ∈ ϕ.orbit y := by simpa using ϕ.mem_orbit y 0
      exact hconn_y hy0 (ϕ.mem_orbit y t) (by norm_num) (by norm_num) (by norm_num)
    have hm_not_x : m ∉ ϕ.orbit x := (hy_orb_sub hm_y).2
    let ε : ℝ := |ϕ t y - y| / 2
    have hε : 0 < ε := half_pos (abs_sub_pos.mpr hne)
    obtain ⟨x₁, hx₁_orb, hx₁_dist⟩ := Metric.mem_closure_iff.mp hy.1 ε hε
    obtain ⟨x₂, hx₂_orb, hx₂_dist⟩ :=
      Metric.mem_closure_iff.mp (hy_orb_sub (ϕ.mem_orbit y t)).1 ε hε
    rw [Real.dist_eq] at hx₁_dist hx₂_dist
    have hlt_or_gt : x₁ < m ∧ m < x₂ ∨ x₂ < m ∧ m < x₁ := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right
        have hε_eq : ε = (y - ϕ t y) / 2 := by
          dsimp [ε]
          rw [abs_of_neg (sub_neg.mpr hlt)]
          ring
        rw [hε_eq] at hx₁_dist hx₂_dist
        constructor <;> dsimp [m] <;> linarith [abs_lt.mp hx₁_dist, abs_lt.mp hx₂_dist]
      · left
        have hε_eq : ε = (ϕ t y - y) / 2 := by
          dsimp [ε]
          rw [abs_of_pos (sub_pos.mpr hgt)]
        rw [hε_eq] at hx₁_dist hx₂_dist
        constructor <;> dsimp [m] <;> linarith [abs_lt.mp hx₁_dist, abs_lt.mp hx₂_dist]
    have hm_x : m ∈ ϕ.orbit x := by
      rcases hlt_or_gt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hconn_x.ordConnected.out hx₁_orb hx₂_orb ⟨h1.le, h2.le⟩
      · exact hconn_x.ordConnected.out hx₂_orb hx₁_orb ⟨h1.le, h2.le⟩
    exact hm_not_x hm_x
  exact ⟨hinj, hopen, hfront, hnoper⟩

/-- **Orbit Dichotomy on $\mathbb{R}$**: for any continuous $\mathbb{R}$-flow $\varphi$ on
$\mathbb{R}$ and any $x \in \mathbb{R}$, either $x$ is stationary, or $t \mapsto \varphi_t(x)$ is
injective, $\mathcal{O}_\varphi(x)$ is open in $\mathbb{R}$, and
$\mathrm{frontier}(\mathcal{O}_\varphi(x)) \subseteq \mathrm{Fix}(\varphi)$ (with
$\mathrm{frontier}(\mathcal{O}_\varphi(x)) = \overline{\mathcal{O}_\varphi(x)} \setminus
\mathcal{O}_\varphi(x)$ since $\mathcal{O}_\varphi(x)$ is open). -/
theorem real_orbit_dichotomy (ϕ : Flow ℝ ℝ) (x : ℝ) :
    ϕ.IsStationaryPt x ∨
      (Injective (fun t : ℝ ↦ ϕ t x) ∧ IsOpen (ϕ.orbit x) ∧
        frontier (ϕ.orbit x) ⊆ ϕ.stationarySet) := by
  by_cases hx : ϕ.IsStationaryPt x
  · exact Or.inl hx
  · obtain ⟨hinj, hopen, hfront, -⟩ :=
      ϕ.injective_and_isOpen_orbit_and_frontier_subset_of_not_isStationaryPt hx
    exact Or.inr ⟨hinj, hopen, hfront⟩

end RealOrbitDichotomy

end Flow
