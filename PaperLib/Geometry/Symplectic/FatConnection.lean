module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Symplectic.Duality
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Fat Connections, Sternberg--Weinstein Coupling, Thurston's Form, and Subspace Avoidance

Pointwise linear-algebraic, measure-theoretic, and Euclidean foundations of Weinstein's fat
connections, Sternberg--Weinstein coupling, Thurston's theorem for symplectic fibrations (with
full mixed horizontal-vertical cross-term via Schur complement), and compact-subspace avoidance.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace TauCeti

section BlockHelpers
variable {R V H : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup H] [Module R H]
private lemma directSum_separatingLeft_iff (B₁ : LinearMap.BilinForm R V)
    (B₂ : LinearMap.BilinForm R H) :
    (B₁.comp (LinearMap.fst R V H) (LinearMap.fst R V H) +
      B₂.comp (LinearMap.snd R V H) (LinearMap.snd R V H)).SeparatingLeft ↔
      B₁.SeparatingLeft ∧ B₂.SeparatingLeft :=
  ⟨fun h ↦ ⟨fun v hv ↦ congrArg Prod.fst (h (v, 0) fun q ↦ by simp [hv q.1]),
      fun w hw ↦ congrArg Prod.snd (h (0, w) fun q ↦ by simp [hw q.2])⟩,
    fun ⟨h₁, h₂⟩ ⟨v, w⟩ hp ↦ Prod.ext (h₁ v fun v' ↦ by simpa using hp (v', 0))
      (h₂ w fun w' ↦ by simpa using hp (0, w'))⟩

private lemma directSum_nondegenerate_iff (B₁ : LinearMap.BilinForm R V)
    (B₂ : LinearMap.BilinForm R H) :
    (B₁.comp (LinearMap.fst R V H) (LinearMap.fst R V H) +
      B₂.comp (LinearMap.snd R V H) (LinearMap.snd R V H)).Nondegenerate ↔
      B₁.Nondegenerate ∧ B₂.Nondegenerate :=
  ⟨fun h ↦ have hL := (directSum_separatingLeft_iff B₁ B₂).mp h.1
    ⟨⟨hL.1, fun v hv ↦ congrArg Prod.fst (h.2 (v, 0) fun p ↦ by simp [hv p.1])⟩,
      ⟨hL.2, fun w hw ↦ congrArg Prod.snd (h.2 (0, w) fun p ↦ by simp [hw p.2])⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨(directSum_separatingLeft_iff B₁ B₂).mpr ⟨h₁.1, h₂.1⟩, fun q hq ↦ Prod.ext
      (h₁.2 q.1 fun v ↦ by simpa using hq (v, 0)) (h₂.2 q.2 fun w ↦ by simpa using hq (0, w))⟩⟩

private lemma separatingLeft_congr_iff {V' : Type*} [AddCommGroup V'] [Module R V']
    (e : V ≃ₗ[R] V') (B : LinearMap.BilinForm R V) :
    (LinearMap.BilinForm.congr e B).SeparatingLeft ↔ B.SeparatingLeft :=
  ⟨fun h x hx ↦ e.injective <| (h (e x) fun y ↦ by
      simpa [LinearMap.BilinForm.congr_apply] using hx (e.symm y)).trans (map_zero e).symm,
    fun h x hx ↦ e.symm.injective <| (h (e.symm x) fun y ↦ by
      simpa [LinearMap.BilinForm.congr_apply] using hx (e y)).trans (map_zero e.symm).symm⟩

private lemma nondegenerate_congr_iff {V' : Type*} [AddCommGroup V'] [Module R V']
    (e : V ≃ₗ[R] V') (B : LinearMap.BilinForm R V) :
    (LinearMap.BilinForm.congr e B).Nondegenerate ↔ B.Nondegenerate :=
  ⟨fun h ↦ by simpa [LinearMap.BilinForm.congr_congr] using h.congr e.symm, fun h ↦ h.congr e⟩
end BlockHelpers

/-! ### 1. Curvature pairing, fat covectors, coadjoint equivariance, and openness -/
section CurvatureRing
variable {R H L : Type*} [CommRing R] [AddCommGroup H] [Module R H] [AddCommGroup L] [Module R L]
  (Θ : H →ₗ[R] H →ₗ[R] L)
/-- The scalar bilinear pairing $\langle u, \Theta \rangle(x, y) = u(\Theta(x, y))$. -/
def curvaturePairing (u : Module.Dual R L) : LinearMap.BilinForm R H := Θ.compr₂ u

theorem curvaturePairing_def (u : Module.Dual R L) : curvaturePairing Θ u = Θ.compr₂ u := rfl

@[simp, grind =] theorem curvaturePairing_apply (u : Module.Dual R L) (x y : H) :
    curvaturePairing Θ u x y = u (Θ x y) := rfl

@[simp] theorem curvaturePairing_zero : curvaturePairing Θ (0 : Module.Dual R L) = 0 :=
  LinearMap.ext₂ fun _ _ ↦ by simp

@[simp] theorem curvaturePairing_add (u v : Module.Dual R L) :
    curvaturePairing Θ (u + v) = curvaturePairing Θ u + curvaturePairing Θ v :=
  LinearMap.ext₂ fun _ _ ↦ by simp

@[simp] theorem curvaturePairing_neg (u : Module.Dual R L) :
    curvaturePairing Θ (-u) = -curvaturePairing Θ u := LinearMap.ext₂ fun _ _ ↦ by simp

@[simp] theorem curvaturePairing_sub (u v : Module.Dual R L) :
    curvaturePairing Θ (u - v) = curvaturePairing Θ u - curvaturePairing Θ v :=
  LinearMap.ext₂ fun _ _ ↦ by simp

@[simp] theorem curvaturePairing_smul (c : R) (u : Module.Dual R L) :
    curvaturePairing Θ (c • u) = c • curvaturePairing Θ u := LinearMap.ext₂ fun _ _ ↦ by simp

/-- The `R`-linear map $u \mapsto \langle u, \Theta \rangle$. -/
def curvaturePairingHom : Module.Dual R L →ₗ[R] LinearMap.BilinForm R H :=
  ⟨⟨curvaturePairing Θ, curvaturePairing_add Θ⟩, curvaturePairing_smul Θ⟩

@[simp, grind =] theorem curvaturePairingHom_apply (u : Module.Dual R L) :
    curvaturePairingHom Θ u = curvaturePairing Θ u := rfl

/-- When $\Theta$ vanishes on the diagonal, every curvature pairing is alternating. -/
theorem isAlt_curvaturePairing {Θ : H →ₗ[R] H →ₗ[R] L} (hΘ : ∀ x, Θ x x = 0)
    (u : Module.Dual R L) : (curvaturePairing Θ u).IsAlt :=
  fun x ↦ by rw [curvaturePairing_apply, hΘ x, map_zero]

/-- When $\Theta$ is skew-symmetric, every curvature pairing is skew-symmetric. -/
theorem curvaturePairing_skew {Θ : H →ₗ[R] H →ₗ[R] L} (hΘ : ∀ x y, Θ x y = -Θ y x)
    (u : Module.Dual R L) (x y : H) : curvaturePairing Θ u x y = -curvaturePairing Θ u y x := by
  rw [curvaturePairing_apply, hΘ x y, map_neg, curvaturePairing_apply]

/-- A covector $u \in L^*$ is *fat* for $\Theta$ if $\langle u, \Theta \rangle$ is nondegenerate. -/
def IsFatCovector (u : Module.Dual R L) : Prop := (curvaturePairing Θ u).Nondegenerate

theorem isFatCovector_iff (u : Module.Dual R L) :
    IsFatCovector Θ u ↔ (curvaturePairing Θ u).Nondegenerate := Iff.rfl

theorem IsFatCovector.separatingLeft {Θ : H →ₗ[R] H →ₗ[R] L} {u : Module.Dual R L}
    (h : IsFatCovector Θ u) : (curvaturePairing Θ u).SeparatingLeft := h.1

/-- For alternating $\Theta$, fatness is equivalent to left-separation. -/
theorem isFatCovector_iff_separatingLeft {Θ : H →ₗ[R] H →ₗ[R] L} (hΘ : ∀ x, Θ x x = 0)
    (u : Module.Dual R L) : IsFatCovector Θ u ↔ (curvaturePairing Θ u).SeparatingLeft :=
  (isAlt_curvaturePairing hΘ u).isRefl.nondegenerate_iff_separatingLeft

/-- The zero covector is never fat on a nontrivial horizontal space. -/
@[simp] theorem not_isFatCovector_zero [Nontrivial H] : ¬ IsFatCovector Θ (0 : Module.Dual R L) :=
  fun h ↦ let ⟨x, hx⟩ := exists_ne (0 : H); hx (h.separatingLeft x fun y ↦ by simp)

/-- Every fat covector on a nontrivial horizontal space is nonzero. -/
theorem IsFatCovector.ne_zero [Nontrivial H] {Θ : H →ₗ[R] H →ₗ[R] L} {u : Module.Dual R L}
    (h : IsFatCovector Θ u) : u ≠ 0 := fun hu ↦ not_isFatCovector_zero Θ (hu ▸ h)

/-- Scaling a covector by a unit of $R$ preserves and reflects fatness. -/
theorem isFatCovector_smul_of_isUnit {c : R} (hc : IsUnit c) (u : Module.Dual R L) :
    IsFatCovector Θ (c • u) ↔ IsFatCovector Θ u := by
  obtain ⟨uR, rfl⟩ := hc
  have hm : ∀ a : R, (uR : R) * a = 0 → a = 0 := fun a ha ↦ by
    simpa using congrArg ((↑uR⁻¹ : R) * ·) ha
  exact ⟨fun h ↦ ⟨fun x hx ↦ h.1 x fun y ↦ by simp [hx y], fun y hy ↦ h.2 y fun x ↦ by simp [hy x]⟩,
    fun h ↦ ⟨fun x hx ↦ h.1 x fun y ↦ hm _ (by simpa using hx y),
      fun y hy ↦ h.2 y fun x ↦ hm _ (by simpa using hy x)⟩⟩

/-- Negating a covector preserves and reflects fatness. -/
@[simp] theorem isFatCovector_neg (u : Module.Dual R L) :
    IsFatCovector Θ (-u) ↔ IsFatCovector Θ u := by
  simpa using isFatCovector_smul_of_isUnit Θ isUnit_one.neg u

/-- A subset $S \subseteq L^*$ is a *fat covector set* if every $u \in S$ is fat for $\Theta$. -/
def IsFatCovectorSet (S : Set (Module.Dual R L)) : Prop := ∀ u ∈ S, IsFatCovector Θ u

theorem isFatCovectorSet_iff (S : Set (Module.Dual R L)) :
    IsFatCovectorSet Θ S ↔ ∀ u ∈ S, IsFatCovector Θ u := Iff.rfl

/-- Fatness is transported across linear equivalences intertwining two curvature maps. -/
theorem isFatCovector_transport_iff {H' L' : Type*} [AddCommGroup H'] [Module R H']
    [AddCommGroup L'] [Module R L'] {Θ : H →ₗ[R] H →ₗ[R] L} {Θ' : H' →ₗ[R] H' →ₗ[R] L'}
    (eH : H ≃ₗ[R] H') (eL : L ≃ₗ[R] L') (hΘ : ∀ x y, Θ' (eH x) (eH y) = eL (Θ x y))
    (u' : Module.Dual R L') : IsFatCovector Θ' u' ↔ IsFatCovector Θ (u'.comp eL.toLinearMap) := by
  have heq : LinearMap.BilinForm.congr eH (curvaturePairing Θ (u'.comp eL.toLinearMap)) =
      curvaturePairing Θ' u' := LinearMap.ext₂ fun x' y' ↦ by
    have hxy := hΘ (eH.symm x') (eH.symm y'); simp [LinearMap.BilinForm.congr_apply, ← hxy]
  rw [isFatCovector_iff, isFatCovector_iff, ← heq, nondegenerate_congr_iff]
section CoadjointAction
variable {G : Type*} [Group G] (rep : G →* (L ≃ₗ[R] L))
/-- The left dual (coadjoint) action $(g \cdot u)(v) = u(\mathrm{rep}(g)^{-1} v)$. -/
def coadjointAct (g : G) (u : Module.Dual R L) : Module.Dual R L := u.comp (rep g).symm.toLinearMap

theorem coadjointAct_def (g : G) (u : Module.Dual R L) :
    coadjointAct rep g u = u.comp (rep g).symm.toLinearMap := rfl

@[simp, grind =] theorem coadjointAct_apply (g : G) (u : Module.Dual R L) (v : L) :
    coadjointAct rep g u v = u ((rep g).symm v) := rfl

@[simp] theorem coadjointAct_one (u : Module.Dual R L) : coadjointAct rep 1 u = u := by
  ext v; simp [LinearEquiv.one_eq_refl]

@[simp] theorem coadjointAct_mul (g₁ g₂ : G) (u : Module.Dual R L) :
    coadjointAct rep (g₁ * g₂) u = coadjointAct rep g₁ (coadjointAct rep g₂ u) := by
  ext v; simp [LinearEquiv.mul_eq_trans]

@[simp] theorem coadjointAct_inv_coadjointAct (g : G) (u : Module.Dual R L) :
    coadjointAct rep g⁻¹ (coadjointAct rep g u) = u := by
  rw [← coadjointAct_mul, inv_mul_cancel, coadjointAct_one]

/-- The coadjoint orbit of $u \in L^*$ under `coadjointAct rep`. -/
def coadjointOrbit (u : Module.Dual R L) : Set (Module.Dual R L) :=
  Set.range fun g ↦ coadjointAct rep g u

theorem mem_coadjointOrbit_iff {rep : G →* (L ≃ₗ[R] L)} {u v : Module.Dual R L} :
    v ∈ coadjointOrbit rep u ↔ ∃ g : G, coadjointAct rep g u = v := Iff.rfl

/-- Principal-bundle fiber equivariance across a fiber isomorphism $\alpha \colon H \simeq H'$. -/
theorem isFatCovector_fiber_equivariant_iff {H' : Type*} [AddCommGroup H'] [Module R H']
    {Θ₁ : H →ₗ[R] H →ₗ[R] L} {Θ₂ : H' →ₗ[R] H' →ₗ[R] L} {g : G} (α : H ≃ₗ[R] H')
    (hα : ∀ x y, Θ₂ (α x) (α y) = rep g (Θ₁ x y)) (u : Module.Dual R L) :
    IsFatCovector Θ₂ (coadjointAct rep g u) ↔ IsFatCovector Θ₁ u := by
  have ht := isFatCovector_transport_iff α (rep g) hα (coadjointAct rep g u)
  rwa [show (coadjointAct rep g u).comp (rep g).toLinearMap = u by ext v; simp] at ht

/-- Fatness is invariant under coadjoint action when intertwined by an automorphism of $H$. -/
theorem isFatCovector_coadjointAct_iff {Θ : H →ₗ[R] H →ₗ[R] L} {g : G} (α : H ≃ₗ[R] H)
    (hα : ∀ x y, Θ (α x) (α y) = rep g (Θ x y)) (u : Module.Dual R L) :
    IsFatCovector Θ (coadjointAct rep g u) ↔ IsFatCovector Θ u :=
  isFatCovector_fiber_equivariant_iff rep α hα u

/-- **Orbit invariance of fatness**: the coadjoint orbit through $u$ is fat iff $u$ is fat. -/
theorem isFatCovectorSet_coadjointOrbit_iff {Θ : H →ₗ[R] H →ₗ[R] L}
    (heq : ∀ g : G, ∃ α : H ≃ₗ[R] H, ∀ x y, Θ (α x) (α y) = rep g (Θ x y))
    (u : Module.Dual R L) : IsFatCovectorSet Θ (coadjointOrbit rep u) ↔ IsFatCovector Θ u :=
  ⟨fun h ↦ h u ⟨1, coadjointAct_one rep u⟩, fun hu _ ⟨g, hg⟩ ↦
    let ⟨α, hα⟩ := heq g; hg ▸ (isFatCovector_coadjointAct_iff rep α hα u).mpr hu⟩
end CoadjointAction
end CurvatureRing
section CurvatureField
variable {K H L : Type*} [Field K] [AddCommGroup H] [Module K H] [AddCommGroup L] [Module K L]
/-- Over a field, nonzero scalar multiplication preserves and reflects fatness. -/
theorem isFatCovector_smul (Θ : H →ₗ[K] H →ₗ[K] L) {c : K} (hc : c ≠ 0) (u : Module.Dual K L) :
    IsFatCovector Θ (c • u) ↔ IsFatCovector Θ u := isFatCovector_smul_of_isUnit Θ hc.isUnit u

/-- On finite-dimensional $H$ over a field, fatness coincides with left-separation. -/
theorem isFatCovector_iff_separatingLeft_of_finiteDimensional [FiniteDimensional K H]
    (Θ : H →ₗ[K] H →ₗ[K] L) (u : Module.Dual K L) :
    IsFatCovector Θ u ↔ (curvaturePairing Θ u).SeparatingLeft :=
  ⟨fun h ↦ h.1, fun h ↦ LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft h⟩
end CurvatureField
section CurvatureReal
variable {H L : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup L] [Module ℝ L]
  (Θ : H →ₗ[ℝ] H →ₗ[ℝ] L)
/-- The symplectic form on $H$ determined by an alternating curvature $\Theta$ and fat $u$. -/
def curvatureSymplecticForm (hΘ : ∀ x, Θ x x = 0) (u : Module.Dual ℝ L) (hu : IsFatCovector Θ u) :
    SymplecticForm H := ⟨curvaturePairing Θ u, isAlt_curvaturePairing hΘ u, hu⟩

@[simp] theorem curvatureSymplecticForm_toBilinForm (hΘ : ∀ x, Θ x x = 0) (u : Module.Dual ℝ L)
    (hu : IsFatCovector Θ u) :
    (curvatureSymplecticForm Θ hΘ u hu).toBilinForm = curvaturePairing Θ u := rfl

@[simp, grind =] theorem curvatureSymplecticForm_apply (hΘ : ∀ x, Θ x x = 0) (u : Module.Dual ℝ L)
    (hu : IsFatCovector Θ u) (x y : H) : curvatureSymplecticForm Θ hΘ u hu x y = u (Θ x y) := rfl

/-- **Openness of the fat locus for continuous families** on finite-dimensional $H$. -/
theorem isOpen_setOf_isFatCovector_of_continuous [FiniteDimensional ℝ H]
    {X : Type*} [TopologicalSpace X] (u : X → Module.Dual ℝ L)
    (hu : ∀ v w : H, Continuous fun x ↦ u x (Θ v w)) : IsOpen {x : X | IsFatCovector Θ (u x)} :=
  TauCeti.isOpen_setOf_nondegenerate (B := fun x ↦ curvaturePairing Θ (u x)) hu

/-- **Openness of the fat cone in `StrongDual ℝ L'`**. -/
theorem isOpen_setOf_isFatCovector_strongDual [FiniteDimensional ℝ H]
    {L' : Type*} [NormedAddCommGroup L'] [NormedSpace ℝ L'] (Θ' : H →ₗ[ℝ] H →ₗ[ℝ] L') :
    IsOpen {u : StrongDual ℝ L' | IsFatCovector Θ' (u : Module.Dual ℝ L')} :=
  isOpen_setOf_isFatCovector_of_continuous Θ' (fun u : StrongDual ℝ L' ↦ (u : Module.Dual ℝ L'))
    fun v w ↦ (ContinuousLinearMap.apply ℝ ℝ (Θ' v w)).continuous
end CurvatureReal

/-! ### 2. Sternberg--Weinstein coupling form and fiber-average normalization -/
section SternbergWeinstein
variable {R V H L : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup H]
  [Module R H] [AddCommGroup L] [Module R L] (ωV : LinearMap.BilinForm R V)
  (Θ : H →ₗ[R] H →ₗ[R] L) (u : Module.Dual R L)
/-- The Sternberg--Weinstein coupling form `((v₁, h₁), (v₂, h₂)) ↦ ωV v₁ v₂ + u (Θ h₁ h₂)`. -/
def sternbergCouplingForm : LinearMap.BilinForm R (V × H) :=
  ωV.comp (LinearMap.fst R V H) (LinearMap.fst R V H) +
    (curvaturePairing Θ u).comp (LinearMap.snd R V H) (LinearMap.snd R V H)

theorem sternbergCouplingForm_def : sternbergCouplingForm ωV Θ u =
    ωV.comp (LinearMap.fst R V H) (LinearMap.fst R V H) +
      (curvaturePairing Θ u).comp (LinearMap.snd R V H) (LinearMap.snd R V H) := rfl

@[simp, grind =] theorem sternbergCouplingForm_apply (p q : V × H) :
    sternbergCouplingForm ωV Θ u p q = ωV p.1 q.1 + u (Θ p.2 q.2) := rfl

/-- `sternbergCouplingForm` is alternating iff both summands are alternating. -/
theorem isAlt_sternbergCouplingForm_iff :
    (sternbergCouplingForm ωV Θ u).IsAlt ↔ ωV.IsAlt ∧ (curvaturePairing Θ u).IsAlt :=
  ⟨fun h ↦ ⟨fun v ↦ by simpa using h (v, 0), fun w ↦ by simpa using h (0, w)⟩,
    fun ⟨hV, hH⟩ ⟨v, w⟩ ↦ by rw [sternbergCouplingForm_apply, hV v]; simpa using hH w⟩

/-- `sternbergCouplingForm` is left-separating iff both summands are left-separating. -/
theorem separatingLeft_sternbergCouplingForm_iff :
    (sternbergCouplingForm ωV Θ u).SeparatingLeft ↔
      ωV.SeparatingLeft ∧ (curvaturePairing Θ u).SeparatingLeft :=
  directSum_separatingLeft_iff ωV (curvaturePairing Θ u)

/-- `sternbergCouplingForm` is nondegenerate iff $\omega_V$ is nondegenerate and $u$ is fat. -/
theorem nondegenerate_sternbergCouplingForm_iff :
    (sternbergCouplingForm ωV Θ u).Nondegenerate ↔ ωV.Nondegenerate ∧ IsFatCovector Θ u :=
  directSum_nondegenerate_iff ωV (curvaturePairing Θ u)

/-- When $\omega_V$ is nondegenerate, `sternbergCouplingForm` is nondegenerate iff $u$ is fat. -/
theorem nondegenerate_sternbergCouplingForm_iff_isFatCovector {ωV : LinearMap.BilinForm R V}
    (hV : ωV.Nondegenerate) : (sternbergCouplingForm ωV Θ u).Nondegenerate ↔ IsFatCovector Θ u := by
  rw [nondegenerate_sternbergCouplingForm_iff, and_iff_right hV]

/-- Negating the covector preserves nondegeneracy of `sternbergCouplingForm`. -/
@[simp] theorem nondegenerate_sternbergCouplingForm_neg_iff :
    (sternbergCouplingForm ωV Θ (-u)).Nondegenerate ↔
      (sternbergCouplingForm ωV Θ u).Nondegenerate := by
  simp only [nondegenerate_sternbergCouplingForm_iff, isFatCovector_neg]
end SternbergWeinstein
section SternbergSymplectic
variable {V H L : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup H] [Module ℝ H]
  [AddCommGroup L] [Module ℝ L] (ωV : SymplecticForm V) (Θ : H →ₗ[ℝ] H →ₗ[ℝ] L)
  (hΘ : ∀ x, Θ x x = 0) (u : Module.Dual ℝ L) (hu : IsFatCovector Θ u)
/-- The Sternberg--Weinstein symplectic form $\omega_V \oplus \langle u, \Theta \rangle$. -/
def sternbergSymplecticForm : SymplecticForm (V × H) := ωV.prod (curvatureSymplecticForm Θ hΘ u hu)

@[simp, grind =] theorem sternbergSymplecticForm_apply (p q : V × H) :
    sternbergSymplecticForm ωV Θ hΘ u hu p q = ωV p.1 q.1 + u (Θ p.2 q.2) := rfl

theorem sternbergSymplecticForm_toBilinForm :
    (sternbergSymplecticForm ωV Θ hΘ u hu).toBilinForm =
      sternbergCouplingForm ωV.toBilinForm Θ u := rfl

/-- The negative-sign Sternberg--Weinstein symplectic form via `SymplecticForm.twistedProd`. -/
def sternbergSymplecticFormNeg : SymplecticForm (V × H) :=
  ωV.twistedProd (curvatureSymplecticForm Θ hΘ u hu)

@[simp, grind =] theorem sternbergSymplecticFormNeg_apply (p q : V × H) :
    sternbergSymplecticFormNeg ωV Θ hΘ u hu p q = ωV p.1 q.1 - u (Θ p.2 q.2) :=
  SymplecticForm.twistedProd_apply ωV (curvatureSymplecticForm Θ hΘ u hu) p q
end SternbergSymplectic
section FiberAverage
variable {M H L : Type*} [MeasurableSpace M] [AddCommGroup H] [Module ℝ H]
  [AddCommGroup L] [Module ℝ L] (ν : Measure M) [IsFiniteMeasure ν]
  (Θ : H →ₗ[ℝ] H →ₗ[ℝ] L) (μ : M → Module.Dual ℝ L) (ξ : Module.Dual ℝ L)
/-- **Fiber-average shift formula**: shifting $\mu$ by $\xi$ adds $\nu(M)\,\xi(\Theta(h_1,h_2))$. -/
theorem integral_momentShift_curvaturePairing (h₁ h₂ : H)
    (hμ : Integrable (fun m ↦ μ m (Θ h₁ h₂)) ν) :
    (∫ m, (μ m + ξ) (Θ h₁ h₂) ∂ν) = (∫ m, μ m (Θ h₁ h₂) ∂ν) + ν.real Set.univ * ξ (Θ h₁ h₂) := by
  simp_rw [LinearMap.add_apply]
  rw [integral_add hμ (integrable_const _), integral_const, smul_eq_mul]

/-- **Top-power binomial coefficient shift formula** corresponding to $\pi_!(\Omega^{n+1})$. -/
theorem mul_integral_momentShift_curvaturePairing (n : ℕ) (h₁ h₂ : H)
    (hμ : Integrable (fun m ↦ μ m (Θ h₁ h₂)) ν) :
    (n + 1 : ℝ) * (∫ m, (μ m + ξ) (Θ h₁ h₂) ∂ν) =
      (n + 1 : ℝ) * (∫ m, μ m (Θ h₁ h₂) ∂ν) + (n + 1 : ℝ) * ν.real Set.univ * ξ (Θ h₁ h₂) := by
  rw [integral_momentShift_curvaturePairing ν Θ μ ξ h₁ h₂ hμ]; ring

/-- Mean-zero normalization is preserved under shift $\xi$ iff $\nu(M)=0$ or $\xi(\Theta)=0$. -/
theorem integral_momentShift_eq_zero_iff (h₁ h₂ : H) (hμ : Integrable (fun m ↦ μ m (Θ h₁ h₂)) ν)
    (h0 : (∫ m, μ m (Θ h₁ h₂) ∂ν) = 0) :
    (∫ m, (μ m + ξ) (Θ h₁ h₂) ∂ν) = 0 ↔ ν.real Set.univ = 0 ∨ ξ (Θ h₁ h₂) = 0 := by
  rw [integral_momentShift_curvaturePairing ν Θ μ ξ h₁ h₂ hμ, h0, zero_add, mul_eq_zero]

/-- Shifting a mean-zero moment map by a fat covector over a positive finite measure gives a
strictly nonzero fiber average and top-power coefficient. -/
theorem exists_integral_momentShift_ne_zero_of_isFatCovector [Nontrivial H]
    (hν : 0 < ν.real Set.univ) (hξ : IsFatCovector Θ ξ) (n : ℕ)
    (hμ : ∀ h₁ h₂, Integrable (fun m ↦ μ m (Θ h₁ h₂)) ν)
    (h0 : ∀ h₁ h₂, (∫ m, μ m (Θ h₁ h₂) ∂ν) = 0) :
    ∃ h₁ h₂ : H, (∫ m, (μ m + ξ) (Θ h₁ h₂) ∂ν) ≠ 0 ∧
      (n + 1 : ℝ) * (∫ m, (μ m + ξ) (Θ h₁ h₂) ∂ν) ≠ 0 := by
  obtain ⟨h₁, hh₁⟩ := exists_ne (0 : H)
  obtain ⟨h₂, hh₂⟩ : ∃ h₂ : H, ξ (Θ h₁ h₂) ≠ 0 := by
    by_contra! hall; exact hh₁ (hξ.separatingLeft h₁ fun h₂ ↦ hall h₂)
  have hne : (∫ m, (μ m + ξ) (Θ h₁ h₂) ∂ν) ≠ 0 := by
    rw [ne_eq, integral_momentShift_eq_zero_iff ν Θ μ ξ h₁ h₂ (hμ h₁ h₂) (h0 h₁ h₂)]
    exact not_or.mpr ⟨hν.ne', hh₂⟩
  exact ⟨h₁, h₂, hne, mul_ne_zero (by positivity) hne⟩
end FiberAverage

/-! ### 3. Thurston's coupling form with full mixed term and Schur complement -/
section ThurstonAlgebra
variable {V H : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup H] [Module ℝ H]
section FormDef
variable (τV : LinearMap.BilinForm ℝ V) (τHV : V →ₗ[ℝ] H →ₗ[ℝ] ℝ)
  (τH ωB : LinearMap.BilinForm ℝ H) (K : ℝ)
/-- Thurston's coupling form with arbitrary mixed term $\tau_{HV}$. -/
def thurstonForm : LinearMap.BilinForm ℝ (V × H) :=
  τV.comp (LinearMap.fst ℝ V H) (LinearMap.fst ℝ V H) +
    τHV.compl₁₂ (LinearMap.fst ℝ V H) (LinearMap.snd ℝ V H) -
    τHV.flip.compl₁₂ (LinearMap.snd ℝ V H) (LinearMap.fst ℝ V H) +
    (τH + K • ωB).comp (LinearMap.snd ℝ V H) (LinearMap.snd ℝ V H)

theorem thurstonForm_def : thurstonForm τV τHV τH ωB K =
    τV.comp (LinearMap.fst ℝ V H) (LinearMap.fst ℝ V H) +
      τHV.compl₁₂ (LinearMap.fst ℝ V H) (LinearMap.snd ℝ V H) -
      τHV.flip.compl₁₂ (LinearMap.snd ℝ V H) (LinearMap.fst ℝ V H) +
      (τH + K • ωB).comp (LinearMap.snd ℝ V H) (LinearMap.snd ℝ V H) := rfl

@[simp, grind =] theorem thurstonForm_apply (p q : V × H) :
    thurstonForm τV τHV τH ωB K p q =
      τV p.1 q.1 + τHV p.1 q.2 - τHV q.1 p.2 + (τH p.2 q.2 + K * ωB p.2 q.2) := by
  simp [thurstonForm]

/-- `thurstonForm` is alternating iff both $\tau_V$ and $\tau_H + K \cdot \omega_B$ are. -/
theorem isAlt_thurstonForm_iff :
    (thurstonForm τV τHV τH ωB K).IsAlt ↔ τV.IsAlt ∧ (τH + K • ωB).IsAlt :=
  ⟨fun h ↦ ⟨fun v ↦ by simpa using h (v, 0), fun w ↦ by simpa using h (0, w)⟩,
    fun ⟨hV, hH⟩ ⟨v, w⟩ ↦ by
      have hH0 : τH w w + K * ωB w w = 0 := by simpa using hH w
      rw [thurstonForm_apply, hV v, hH0]; ring⟩
end FormDef
/-- Alternating $\tau_V, \tau_H, \omega_B$ produce an alternating `thurstonForm`. -/
theorem isAlt_thurstonForm {τV : LinearMap.BilinForm ℝ V} {τH ωB : LinearMap.BilinForm ℝ H}
    (hV : τV.IsAlt) (hH : τH.IsAlt) (hB : ωB.IsAlt) (τHV : V →ₗ[ℝ] H →ₗ[ℝ] ℝ) (K : ℝ) :
    (thurstonForm τV τHV τH ωB K).IsAlt :=
  (isAlt_thurstonForm_iff τV τHV τH ωB K).mpr ⟨hV, fun w ↦ by simp [hH w, hB w]⟩

/-- The shear linear automorphism $(v, h) \mapsto (v + S h, h)$ of $V \times H$. -/
def thurstonShearEquiv (S : H →ₗ[ℝ] V) : (V × H) ≃ₗ[ℝ] (V × H) where
  toFun p := (p.1 + S p.2, p.2)
  invFun p := (p.1 - S p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := Prod.ext (by simp [map_add]; abel) rfl
  map_smul' c p := Prod.ext (by simp [map_smul, smul_add]) rfl

@[simp, grind =] theorem thurstonShearEquiv_apply (S : H →ₗ[ℝ] V) (p : V × H) :
    thurstonShearEquiv S p = (p.1 + S p.2, p.2) := rfl

@[simp, grind =] theorem thurstonShearEquiv_symm_apply (S : H →ₗ[ℝ] V) (p : V × H) :
    (thurstonShearEquiv S).symm p = (p.1 - S p.2, p.2) := rfl
section FiniteDimV
variable [FiniteDimensional ℝ V] (ωV : SymplecticForm V) (τHV : V →ₗ[ℝ] H →ₗ[ℝ] ℝ)
/-- The unique horizontal lift $S \colon H \to V$ solving $\omega_V(S h, v) = \tau_{HV}(v, h)$. -/
def thurstonHorizontalLift : H →ₗ[ℝ] V :=
  (ωV.toBilinForm.toDual ωV.nondegenerate).symm.toLinearMap.comp τHV.flip

theorem thurstonHorizontalLift_def : thurstonHorizontalLift ωV τHV =
    (ωV.toBilinForm.toDual ωV.nondegenerate).symm.toLinearMap.comp τHV.flip := rfl

@[simp] theorem apply_thurstonHorizontalLift_left (h : H) (v : V) :
    ωV (thurstonHorizontalLift ωV τHV h) v = τHV v h :=
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := ωV.nondegenerate) (τHV.flip h) v

@[simp] theorem apply_thurstonHorizontalLift_right (v : V) (h : H) :
    ωV v (thurstonHorizontalLift ωV τHV h) = -τHV v h := by
  rw [← ωV.neg_eq (thurstonHorizontalLift ωV τHV h) v, apply_thurstonHorizontalLift_left]

/-- The Schur-complement form $\tau_H(h_1, h_2) - \omega_V(S h_1, S h_2)$. -/
def thurstonSchurForm (τH : LinearMap.BilinForm ℝ H) : LinearMap.BilinForm ℝ H :=
  τH - ωV.toBilinForm.comp (thurstonHorizontalLift ωV τHV) (thurstonHorizontalLift ωV τHV)

theorem thurstonSchurForm_def (τH : LinearMap.BilinForm ℝ H) : thurstonSchurForm ωV τHV τH =
    τH - ωV.toBilinForm.comp (thurstonHorizontalLift ωV τHV) (thurstonHorizontalLift ωV τHV) := rfl

@[simp, grind =] theorem thurstonSchurForm_apply (τH : LinearMap.BilinForm ℝ H) (h₁ h₂ : H) :
    thurstonSchurForm ωV τHV τH h₁ h₂ =
      τH h₁ h₂ - ωV (thurstonHorizontalLift ωV τHV h₁) (thurstonHorizontalLift ωV τHV h₂) := rfl

/-- Equivalent evaluation $\tau_{\mathrm{Schur}}(h_1, h_2) = \tau_H + \tau_{HV}(S h_1, h_2)$. -/
theorem thurstonSchurForm_apply_eq_add_mixed (τH : LinearMap.BilinForm ℝ H) (h₁ h₂ : H) :
    thurstonSchurForm ωV τHV τH h₁ h₂ = τH h₁ h₂ + τHV (thurstonHorizontalLift ωV τHV h₁) h₂ := by
  rw [thurstonSchurForm_apply, sub_eq_add_neg,
    ← apply_thurstonHorizontalLift_left ωV τHV h₂ (thurstonHorizontalLift ωV τHV h₁), ωV.neg_eq]

/-- When $\tau_H$ is alternating, `thurstonSchurForm` is alternating. -/
theorem isAlt_thurstonSchurForm {τH : LinearMap.BilinForm ℝ H} (hH : τH.IsAlt) :
    (thurstonSchurForm ωV τHV τH).IsAlt := fun h ↦ by simp [hH h]

/-- **Exact block-diagonal decoupling identity** for `thurstonForm` under `thurstonShearEquiv`. -/
theorem thurstonForm_shear (τH ωB : LinearMap.BilinForm ℝ H) (K : ℝ) (v₁ v₂ : V) (h₁ h₂ : H) :
    thurstonForm ωV.toBilinForm τHV τH ωB K
        (thurstonShearEquiv (thurstonHorizontalLift ωV τHV) (v₁, h₁))
        (thurstonShearEquiv (thurstonHorizontalLift ωV τHV) (v₂, h₂)) =
      ωV v₁ v₂ + (thurstonSchurForm ωV τHV τH h₁ h₂ + K * ωB h₁ h₂) := by
  set S := thurstonHorizontalLift ωV τHV
  have h1 : τHV (S h₁) h₂ = -ωV (S h₁) (S h₂) := by
    rw [← apply_thurstonHorizontalLift_left ωV τHV h₂ (S h₁), ωV.neg_eq]
  rw [thurstonShearEquiv_apply, thurstonShearEquiv_apply, thurstonForm_apply,
    thurstonSchurForm_apply]; simp only [map_add, LinearMap.add_apply]
  linarith [show ωV.toBilinForm v₁ (S h₂) = -τHV v₁ h₂ from
      apply_thurstonHorizontalLift_right ωV τHV v₁ h₂,
    show ωV.toBilinForm (S h₁) v₂ = τHV v₂ h₁ from apply_thurstonHorizontalLift_left ωV τHV h₁ v₂,
    show ωV.toBilinForm (S h₁) (S h₂) = τHV (S h₂) h₁ from
      apply_thurstonHorizontalLift_left ωV τHV h₁ (S h₂)]

private lemma thurstonForm_congr_shear (τH ωB : LinearMap.BilinForm ℝ H) (K : ℝ) :
    LinearMap.BilinForm.congr (thurstonShearEquiv (thurstonHorizontalLift ωV τHV)).symm
        (thurstonForm ωV.toBilinForm τHV τH ωB K) =
      ωV.toBilinForm.comp (LinearMap.fst ℝ V H) (LinearMap.fst ℝ V H) +
        (thurstonSchurForm ωV τHV τH + K • ωB).comp (LinearMap.snd ℝ V H) (LinearMap.snd ℝ V H) :=
  LinearMap.ext₂ fun ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ ↦ by
    simpa [LinearMap.BilinForm.congr_apply] using thurstonForm_shear ωV τHV τH ωB K v₁ v₂ h₁ h₂

/-- Left-separation of `thurstonForm` iff left-separation of $\tau_{\mathrm{Schur}} + K\omega_B$. -/
theorem thurstonForm_separatingLeft_iff (τH ωB : LinearMap.BilinForm ℝ H) (K : ℝ) :
    (thurstonForm ωV.toBilinForm τHV τH ωB K).SeparatingLeft ↔
      (thurstonSchurForm ωV τHV τH + K • ωB).SeparatingLeft := by
  rw [← separatingLeft_congr_iff (thurstonShearEquiv (thurstonHorizontalLift ωV τHV)).symm,
    thurstonForm_congr_shear, directSum_separatingLeft_iff, and_iff_right ωV.separatingLeft]

/-- **Schur-complement equivalence**: `thurstonForm` is nondegenerate iff
$\tau_{\mathrm{Schur}} + K \omega_B$ is. -/
theorem thurstonForm_nondegenerate_iff (τH ωB : LinearMap.BilinForm ℝ H) (K : ℝ) :
    (thurstonForm ωV.toBilinForm τHV τH ωB K).Nondegenerate ↔
      (thurstonSchurForm ωV τHV τH + K • ωB).Nondegenerate := by
  rw [← nondegenerate_congr_iff (thurstonShearEquiv (thurstonHorizontalLift ωV τHV)).symm,
    thurstonForm_congr_shear, directSum_nondegenerate_iff, and_iff_right ωV.nondegenerate]
end FiniteDimV
end ThurstonAlgebra
section OperatorLowerBound
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
/-- Lower bound for `K • id + A`: `(|K| - ‖A‖) * ‖h‖ ≤ ‖K • h + A h‖`. -/
theorem norm_smul_add_ge_of_operator (A : H →L[ℝ] H) (K : ℝ) (h : H) :
    (|K| - ‖A‖) * ‖h‖ ≤ ‖K • h + A h‖ := by
  have h1 : ‖K • h‖ - ‖A h‖ ≤ ‖K • h + A h‖ := by
    simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le (K • h) (-A h)
  linarith [A.le_opNorm h, show ‖K • h‖ = |K| * ‖h‖ by simp [norm_smul]]

/-- Whenever `‖A‖ < |K|`, the operator `K • id + A` is injective. -/
theorem injective_smul_id_add_of_norm_lt_abs (A : H →L[ℝ] H) {K : ℝ} (hK : ‖A‖ < |K|) :
    Function.Injective fun h : H ↦ K • h + A h := by
  change Function.Injective (K • ContinuousLinearMap.id ℝ H + A : H →L[ℝ] H)
  rw [injective_iff_map_eq_zero]; intro h hh
  have hge := norm_smul_add_ge_of_operator A K h
  rw [show K • h + A h = 0 by simpa using hh, norm_zero] at hge
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hge (sub_pos.mpr hK))
    (norm_nonneg h))
end OperatorLowerBound
section ThurstonQuantitative
variable {V H : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  (ωV : SymplecticForm V) (τHV : V →ₗ[ℝ] H →ₗ[ℝ] ℝ)
  (τH : LinearMap.BilinForm ℝ H) (ωB : SymplecticForm H)
/-- The continuous linear endomorphism $A = \omega_B^{-1} \circ \tau_{\mathrm{Schur}}$ on $H$. -/
def thurstonSchurOperator : H →L[ℝ] H :=
  ((thurstonSchurForm ωV τHV τH).symmCompOfNondegenerate ωB.toBilinForm
    ωB.nondegenerate).toContinuousLinearMap

theorem thurstonSchurOperator_apply_symplectic (h₁ h₂ : H) :
    ωB (thurstonSchurOperator ωV τHV τH ωB h₁) h₂ = thurstonSchurForm ωV τHV τH h₁ h₂ :=
  LinearMap.BilinForm.symmCompOfNondegenerate_left_apply (thurstonSchurForm ωV τHV τH)
    ωB.nondegenerate h₂ h₁

/-- **Quantitative Thurston nondegeneracy theorem**: whenever `‖thurstonSchurOperator‖ < |K|`,
`thurstonForm` with full mixed cross-term $\tau_{HV}$ is nondegenerate on $V \times H$. -/
theorem thurstonForm_nondegenerate_of_norm_lt_abs {K : ℝ}
    (hK : ‖thurstonSchurOperator ωV τHV τH ωB‖ < |K|) :
    (thurstonForm ωV.toBilinForm τHV τH ωB.toBilinForm K).Nondegenerate := by
  rw [thurstonForm_nondegenerate_iff]
  refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun h₁ hh₁ ↦ ?_
  have hzero : K • h₁ + thurstonSchurOperator ωV τHV τH ωB h₁ = 0 :=
    ωB.separatingLeft _ fun h₂ ↦ by
      have h0 : thurstonSchurForm ωV τHV τH h₁ h₂ + K * ωB h₁ h₂ = 0 := by simpa using hh₁ h₂
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      change K * ωB h₁ h₂ + ωB (thurstonSchurOperator ωV τHV τH ωB h₁) h₂ = 0
      rw [thurstonSchurOperator_apply_symplectic, add_comm]; exact h0
  exact injective_smul_id_add_of_norm_lt_abs (thurstonSchurOperator ωV τHV τH ωB) hK
    (by simp [hzero])

/-- The bundled `SymplecticForm (V × H)` once `‖thurstonSchurOperator‖ < |K|`. -/
def thurstonSymplecticForm (hH : τH.IsAlt) {K : ℝ}
    (hK : ‖thurstonSchurOperator ωV τHV τH ωB‖ < |K|) : SymplecticForm (V × H) :=
  ⟨thurstonForm ωV.toBilinForm τHV τH ωB.toBilinForm K,
    isAlt_thurstonForm ωV.isAlt hH ωB.isAlt τHV K,
    thurstonForm_nondegenerate_of_norm_lt_abs ωV τHV τH ωB hK⟩

@[simp, grind =] theorem thurstonSymplecticForm_apply (hH : τH.IsAlt) {K : ℝ}
    (hK : ‖thurstonSchurOperator ωV τHV τH ωB‖ < |K|) (p q : V × H) :
    thurstonSymplecticForm ωV τHV τH ωB hH hK p q =
      ωV p.1 q.1 + τHV p.1 q.2 - τHV q.1 p.2 + (τH p.2 q.2 + K * ωB p.2 q.2) :=
  thurstonForm_apply ωV.toBilinForm τHV τH ωB.toBilinForm K p q
end ThurstonQuantitative
section ThurstonCompact
section ScaleHelper
variable {V H : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup H] [Module ℝ H]
  (ωV : LinearMap.BilinForm ℝ V) (τHV : V →ₗ[ℝ] H →ₗ[ℝ] ℝ) (τH ωB : LinearMap.BilinForm ℝ H)
private def thurstonRescaledBilin (s : ℝ) : LinearMap.BilinForm ℝ (V × H) :=
  ωV.comp (LinearMap.fst ℝ V H) (LinearMap.fst ℝ V H) +
    s • (τHV.compl₁₂ (LinearMap.fst ℝ V H) (LinearMap.snd ℝ V H) -
      τHV.flip.compl₁₂ (LinearMap.snd ℝ V H) (LinearMap.fst ℝ V H)) +
    (s ^ 2 • τH + ωB).comp (LinearMap.snd ℝ V H) (LinearMap.snd ℝ V H)

private lemma thurstonRescaledBilin_apply (s : ℝ) (p q : V × H) :
    thurstonRescaledBilin ωV τHV τH ωB s p q =
      ωV p.1 q.1 + s * (τHV p.1 q.2 - τHV q.1 p.2) + (s ^ 2 * τH p.2 q.2 + ωB p.2 q.2) := by
  simp [thurstonRescaledBilin]

private lemma thurstonRescaledBilin_zero :
    thurstonRescaledBilin ωV τHV τH ωB 0 =
      ωV.comp (LinearMap.fst ℝ V H) (LinearMap.fst ℝ V H) +
        ωB.comp (LinearMap.snd ℝ V H) (LinearMap.snd ℝ V H) :=
  LinearMap.ext₂ fun p q ↦ by simp [thurstonRescaledBilin_apply]

private lemma thurstonForm_nondegenerate_of_rescaled {K : ℝ} (hK : 0 < K)
    (h : (thurstonRescaledBilin ωV τHV τH ωB (Real.sqrt K)⁻¹).Nondegenerate) :
    (thurstonForm ωV τHV τH ωB K).Nondegenerate := by
  set s := (Real.sqrt K)⁻¹
  have hs : s ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hK).ne'
  have hs2 : s ^ 2 * K = 1 := by
    dsimp only [s]; rw [inv_pow, Real.sq_sqrt hK.le, inv_mul_cancel₀ hK.ne']
  let e := (LinearEquiv.refl ℝ V).prodCongr (LinearEquiv.smulOfNeZero ℝ H s hs)
  have heq : LinearMap.BilinForm.congr e.symm (thurstonForm ωV τHV τH ωB K) =
      thurstonRescaledBilin ωV τHV τH ωB s := LinearMap.ext₂ fun p q ↦ by
    rw [LinearMap.BilinForm.congr_apply, thurstonRescaledBilin_apply]
    change thurstonForm ωV τHV τH ωB K (p.1, s • p.2) (q.1, s • q.2) = _
    rw [thurstonForm_apply]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    calc _ = ωV p.1 q.1 + s * (τHV p.1 q.2 - τHV q.1 p.2) +
              (s ^ 2 * τH p.2 q.2 + (s ^ 2 * K) * ωB p.2 q.2) := by ring
      _ = _ := by rw [hs2, one_mul]
  exact (nondegenerate_congr_iff e.symm _).mp (heq.symm ▸ h)
end ScaleHelper
private lemma inv_sqrt_lt_of_sq_le {ε K : ℝ} (hε : 0 < ε) (hK : (ε / 2)⁻¹ ^ 2 ≤ K) :
    0 < K ∧ |(Real.sqrt K)⁻¹| < ε := by
  have hinv : 0 < (ε / 2)⁻¹ := inv_pos.mpr (half_pos hε)
  have hKpos : 0 < K := lt_of_lt_of_le (sq_pos_of_pos hinv) hK
  have hsqrt : (ε / 2)⁻¹ ≤ Real.sqrt K := by
    have h := Real.sqrt_le_sqrt hK; rwa [Real.sqrt_sq hinv.le] at h
  have hs_le : (Real.sqrt K)⁻¹ ≤ ε / 2 :=
    (inv_le_comm₀ (Real.sqrt_pos.mpr hKpos) (half_pos hε)).mpr (by simpa using hsqrt)
  exact ⟨hKpos, by rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hKpos))]; linarith⟩

private lemma exists_pos_ball_of_isOpen_univ_prod_zero {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {S : Set (X × ℝ)} (hS : IsOpen S) (h0 : ∀ x : X, (x, (0 : ℝ)) ∈ S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : X, ∀ s : ℝ, |s| < ε → (x, s) ∈ S := by
  obtain ⟨U, W, _, hW_open, hXU, h0W, hUW⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton hS (by
      rintro ⟨x, s⟩ ⟨_, hs⟩; obtain rfl := Set.mem_singleton_iff.mp hs; exact h0 x)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open 0 (h0W (Set.mem_singleton 0))
  exact ⟨ε, hε, fun x s hs ↦
    hUW ⟨hXU (Set.mem_univ x), hball (by simpa [Metric.mem_ball, Real.dist_eq] using hs)⟩⟩
section CompactFamily
variable {X V H : Type*} [TopologicalSpace X]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  (ωV : X → SymplecticForm V) (τHV : X → V →ₗ[ℝ] H →ₗ[ℝ] ℝ)
  (τH : X → LinearMap.BilinForm ℝ H) (ωB : X → SymplecticForm H)
  (hωV : ∀ v₁ v₂ : V, Continuous fun x ↦ ωV x v₁ v₂)
  (hτHV : ∀ v : V, ∀ h : H, Continuous fun x ↦ τHV x v h)
  (hτH : ∀ h₁ h₂ : H, Continuous fun x ↦ τH x h₁ h₂)
  (hωB : ∀ h₁ h₂ : H, Continuous fun x ↦ ωB x h₁ h₂)
include hωV hτHV hτH hωB
private lemma isOpen_thurstonRescaled :
    IsOpen {p : X × ℝ | (thurstonRescaledBilin (ωV p.1).toBilinForm (τHV p.1) (τH p.1)
      (ωB p.1).toBilinForm p.2).Nondegenerate} :=
  TauCeti.isOpen_setOf_nondegenerate (B := fun p : X × ℝ ↦
      thurstonRescaledBilin (ωV p.1).toBilinForm (τHV p.1) (τH p.1) (ωB p.1).toBilinForm p.2)
    fun p q ↦ by
      have h1 : Continuous fun z : X × ℝ ↦ (ωV z.1) p.1 q.1 := (hωV p.1 q.1).comp continuous_fst
      have h2 : Continuous fun z : X × ℝ ↦ z.2 * (τHV z.1 p.1 q.2 - τHV z.1 q.1 p.2) :=
        continuous_snd.mul (((hτHV p.1 q.2).comp continuous_fst).sub
          ((hτHV q.1 p.2).comp continuous_fst))
      have h3 : Continuous fun z : X × ℝ ↦ z.2 ^ 2 * τH z.1 p.2 q.2 + ωB z.1 p.2 q.2 :=
        ((continuous_snd.pow 2).mul ((hτH p.2 q.2).comp continuous_fst)).add
          ((hωB p.2 q.2).comp continuous_fst)
      exact ((h1.add h2).add h3).congr fun z ↦ (thurstonRescaledBilin_apply _ _ _ _ z.2 p q).symm

/-- **Uniform Thurston threshold on compact spaces**: for any pointwise-continuous family over
compact $X$ with alternating $\tau_H(x)$, there exists $K_0 > 0$ such that for all $K \ge K_0$ and
$x \in X$, `thurstonForm` is nondegenerate and yields an actual `SymplecticForm (V × H)`. -/
theorem exists_uniform_thurston_threshold_of_compactSpace [CompactSpace X]
    (hH : ∀ x, (τH x).IsAlt) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ x : X,
      (thurstonForm (ωV x).toBilinForm (τHV x) (τH x) (ωB x).toBilinForm K).Nondegenerate ∧
        ∃ Ω : SymplecticForm (V × H), Ω.toBilinForm =
          thurstonForm (ωV x).toBilinForm (τHV x) (τH x) (ωB x).toBilinForm K := by
  obtain ⟨ε, hε, hball⟩ := exists_pos_ball_of_isOpen_univ_prod_zero
    (isOpen_thurstonRescaled ωV τHV τH ωB hωV hτHV hτH hωB) fun x ↦ by
      rw [Set.mem_ofPred_eq, thurstonRescaledBilin_zero]
      exact (directSum_nondegenerate_iff _ _).mpr ⟨(ωV x).nondegenerate, (ωB x).nondegenerate⟩
  refine ⟨(ε / 2)⁻¹ ^ 2, sq_pos_of_pos (inv_pos.mpr (half_pos hε)), fun K hK x ↦ ?_⟩
  obtain ⟨hKpos, hdist⟩ := inv_sqrt_lt_of_sq_le hε hK
  have hnd := thurstonForm_nondegenerate_of_rescaled (ωV x).toBilinForm (τHV x) (τH x)
    (ωB x).toBilinForm hKpos (hball x (Real.sqrt K)⁻¹ hdist)
  exact ⟨hnd, ⟨⟨_, isAlt_thurstonForm (ωV x).isAlt (hH x) (ωB x).isAlt (τHV x) K, hnd⟩, rfl⟩⟩
end CompactFamily
/-- **Operator-norm uniform threshold on compact spaces**: for continuous `A : X → (H →L[ℝ] H)`,
there is $K_0 > 0$ such that $K \cdot \mathrm{id} + A(x)$ is injective for $|K| \ge K_0$. -/
theorem exists_uniform_operator_threshold_of_compactSpace
    {X H : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : X → (H →L[ℝ] H)) (hA : Continuous A) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ |K| → ∀ x : X,
      Function.Injective fun h : H ↦ K • h + A x h := by
  by_cases hX : IsEmpty X
  · exact ⟨1, zero_lt_one, fun _ _ x ↦ hX.elim x⟩
  · rw [not_isEmpty_iff] at hX
    obtain ⟨x₀, _, hx₀⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty (continuous_norm.comp hA).continuousOn
    exact ⟨‖A x₀‖ + 1, by positivity, fun K hK x ↦ injective_smul_id_add_of_norm_lt_abs (A x)
      (by have : ‖A x‖ ≤ ‖A x₀‖ := hx₀ (Set.mem_univ x); linarith)⟩
end ThurstonCompact

/-! ### 4. Euclidean compact-subspace avoidance -/
section SubspaceAvoidance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
section SingleSubspace
variable {V : Submodule ℝ E} [V.HasOrthogonalProjection]
/-- If $x \notin V$ for a projectable subspace $V$, then $\|x - P_V x\| > 0$. -/
theorem norm_sub_starProjection_pos_of_notMem {x : E} (hx : x ∉ V) :
    0 < ‖x - V.starProjection x‖ :=
  norm_pos_iff.mpr fun h0 ↦ hx ((sub_eq_zero.mp h0) ▸ V.starProjection_apply_mem x)

private lemma norm_sub_starProjection_le (y : E) : ‖y - V.starProjection y‖ ≤ ‖y‖ := by
  set p := V.starProjection y
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (V.starProjection_inner_eq_zero y p (V.starProjection_apply_mem y))
  rw [sub_add_cancel] at hp; nlinarith [mul_self_nonneg ‖p‖, norm_nonneg (y - p), norm_nonneg y]

/-- Quantitative projection estimate: $c x + y \in V \implies |c|\,\|x - P_V x\| \le \|y\|$. -/
theorem abs_mul_norm_sub_starProjection_le_of_add_mem {x y : E} {c : ℝ} (hmem : c • x + y ∈ V) :
    |c| * ‖x - V.starProjection x‖ ≤ ‖y‖ := by
  have hp : c • V.starProjection x + V.starProjection y = c • x + y := by
    simpa [map_add, map_smul] using Submodule.starProjection_eq_self_iff.mpr hmem
  have hd : c • (x - V.starProjection x) = -(y - V.starProjection y) := by
    rw [← zero_sub (y - V.starProjection y), ← sub_eq_zero.mpr hp.symm]; module
  exact (show |c| * ‖x - V.starProjection x‖ = ‖y - V.starProjection y‖ by
    rw [← Real.norm_eq_abs, ← norm_smul, hd, norm_neg]).le.trans (norm_sub_starProjection_le y)

/-- Single-subspace avoidance: $\|y\| < |c|\,\|x - P_V x\| \implies c x + y \notin V$. -/
theorem smul_add_notMem_of_lt_abs_mul {x y : E} {c : ℝ}
    (hlt : ‖y‖ < |c| * ‖x - V.starProjection x‖) : c • x + y ∉ V :=
  fun hmem ↦ not_le_of_gt hlt (abs_mul_norm_sub_starProjection_le_of_add_mem hmem)

/-- Single-subspace avoidance with explicit quotient threshold $|c| > R / \|x - P_V x\|$. -/
theorem add_smul_notMem_of_div_lt_abs {x y : E} {R c : ℝ} (hx : x ∉ V) (hy : ‖y‖ ≤ R)
    (hc : R / ‖x - V.starProjection x‖ < |c|) : y + c • x ∉ V := by
  rw [add_comm]
  exact smul_add_notMem_of_lt_abs_mul
    (lt_of_le_of_lt hy ((div_lt_iff₀ (norm_sub_starProjection_pos_of_notMem hx)).mp hc))
end SingleSubspace
section FamilySubspace
variable {ι : Type*} (s : Finset ι) (W : ι → Submodule ℝ E) [∀ i, (W i).HasOrthogonalProjection]
/-- **Finite-family subspace avoidance for bounded sets**. -/
theorem exists_forall_mem_add_notMem_iUnion_of_isBounded {K : Set E} (hK : Bornology.IsBounded K)
    {v : E} (hv : ∀ i ∈ s, v ∉ W i) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, C ≤ |c| → ∀ y ∈ K, ∀ i ∈ s, y + c • v ∉ W i := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : E)
  have hM : 0 ≤ max R 0 := le_max_right R 0
  have hbound : ∀ y ∈ K, ‖y‖ ≤ max R 0 := fun y hy ↦
    le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy) (le_max_left R 0)
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ _ _ _ _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert a s _ ih =>
    have hva : v ∉ W a := hv a (Finset.mem_insert_self a s)
    obtain ⟨Cs, _, hCs⟩ := ih (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))
    have hda : 0 < ‖v - (W a).starProjection v‖ := norm_sub_starProjection_pos_of_notMem hva
    refine ⟨max ((max R 0 + 1) / ‖v - (W a).starProjection v‖) Cs,
      lt_max_of_lt_left (div_pos (by linarith) hda), fun c hc y hy i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact add_smul_notMem_of_div_lt_abs hva (hbound y hy)
        (lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith) hda) (le_trans (le_max_left _ _) hc))
    · exact hCs c (le_trans (le_max_right _ _) hc) y hy i his

/-- **Finite-family subspace avoidance for compact sets**. -/
theorem exists_forall_mem_add_notMem_iUnion_of_isCompact {K : Set E} (hK : IsCompact K) {v : E}
    (hv : ∀ i ∈ s, v ∉ W i) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, C ≤ |c| → ∀ y ∈ K, ∀ i ∈ s, y + c • v ∉ W i :=
  exists_forall_mem_add_notMem_iUnion_of_isBounded s W hK.isBounded hv

/-- Positive-scalar corollary on compact sets: $\exists c > 0$ avoiding $\bigcup_{i \in s} W_i$. -/
theorem exists_pos_forall_mem_add_notMem_iUnion_of_isCompact {K : Set E} (hK : IsCompact K)
    {v : E} (hv : ∀ i ∈ s, v ∉ W i) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, ∀ i ∈ s, y + c • v ∉ W i :=
  let ⟨C, hC_pos, hC⟩ := exists_forall_mem_add_notMem_iUnion_of_isCompact s W hK hv
  ⟨C, hC_pos, hC C (by rw [abs_of_pos hC_pos])⟩

/-- **Filter / sequential subspace avoidance** as $c \to +\infty$ along $l$. -/
theorem eventually_forall_add_notMem_of_tendsto_atTop {α : Type*} {l : Filter α} {K : Set E}
    (hK : Bornology.IsBounded K) {v : E} (hv : ∀ i ∈ s, v ∉ W i) {c : α → ℝ}
    (hc : Tendsto c l atTop) : ∀ᶠ a in l, ∀ y ∈ K, ∀ i ∈ s, y + c a • v ∉ W i := by
  obtain ⟨C, _, hC⟩ := exists_forall_mem_add_notMem_iUnion_of_isBounded s W hK hv
  filter_upwards [hc.eventually (eventually_ge_atTop C)] with a ha
  exact hC (c a) (le_trans ha (le_abs_self (c a)))
end FamilySubspace
end SubspaceAvoidance

/-! ### 5. Concrete nontrivial witnesses (positive and negative) -/
section Witnesses
/-- Standard curvature map on `ℝ × ℝ` valued in `ℝ`: `ω((a, b), (c, d)) = a * d - b * c`. -/
def stdCurvature : LinearMap.BilinForm ℝ (ℝ × ℝ) := (stdSymplecticForm (V := ℝ)).toBilinForm

@[simp] theorem stdCurvature_apply (p q : ℝ × ℝ) : stdCurvature p q = p.1 * q.2 - p.2 * q.1 := by
  simp [stdCurvature, stdSymplecticForm_apply, mul_comm]

/-- Positive witness: `LinearMap.id : Module.Dual ℝ ℝ` is fat for `stdCurvature`. -/
theorem isFatCovector_stdCurvature_id :
    IsFatCovector stdCurvature (LinearMap.id : Module.Dual ℝ ℝ) := by
  rw [isFatCovector_iff, show curvaturePairing stdCurvature (LinearMap.id : Module.Dual ℝ ℝ) =
    (stdSymplecticForm (V := ℝ)).toBilinForm from LinearMap.ext₂ fun _ _ ↦ rfl]
  exact (stdSymplecticForm (V := ℝ)).nondegenerate

/-- Negative witness: `0` is not fat for `stdCurvature`. -/
theorem not_isFatCovector_stdCurvature_zero :
    ¬ IsFatCovector stdCurvature (0 : Module.Dual ℝ ℝ) := not_isFatCovector_zero stdCurvature

/-- Witness showing the fat cone is a proper open subset of $L^* \setminus \{0\}$. -/
theorem exists_nonzero_not_isFatCovector_prod :
    ∃ (Θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) (u₁ u₂ : Module.Dual ℝ (ℝ × ℝ)),
      IsFatCovector Θ u₁ ∧ u₂ ≠ 0 ∧ ¬ IsFatCovector Θ u₂ := by
  let Θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ := stdCurvature.compr₂ (LinearMap.inl ℝ ℝ ℝ)
  refine ⟨Θ, LinearMap.fst ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ, ?_,
    fun h ↦ by simpa using LinearMap.congr_fun h (0, 1), fun h ↦ ?_⟩
  · rw [isFatCovector_iff, show curvaturePairing Θ (LinearMap.fst ℝ ℝ ℝ) =
      (stdSymplecticForm (V := ℝ)).toBilinForm from LinearMap.ext₂ fun _ _ ↦ rfl]
    exact (stdSymplecticForm (V := ℝ)).nondegenerate
  · exact absurd (h.separatingLeft (1, 0) fun q ↦ by simp [Θ]) (by simp)

/-- **Mixed-coupling Thurston witness**: with $\omega_V = \omega_B = \tau_{HV} = \omega_0$ and
$\tau_H = 0$, `thurstonForm` is nondegenerate iff $K \neq 1$. -/
theorem thurstonForm_mixed_nondegenerate_iff (K : ℝ) :
    (thurstonForm stdCurvature stdCurvature 0 stdCurvature K).Nondegenerate ↔ K ≠ 1 := by
  set ω0 := stdSymplecticForm (V := ℝ)
  rw [show stdCurvature = ω0.toBilinForm from rfl, thurstonForm_nondegenerate_iff]
  have hlift : ∀ h : ℝ × ℝ, thurstonHorizontalLift ω0 ω0.toBilinForm h = -h := fun h ↦
    sub_eq_zero.mp <| ω0.separatingLeft _ fun v ↦ by
      have h1 := apply_thurstonHorizontalLift_left ω0 ω0.toBilinForm h v
      change ω0.toBilinForm (thurstonHorizontalLift ω0 ω0.toBilinForm h - (-h)) v = 0
      rw [map_sub, LinearMap.sub_apply]; change ω0 _ v - ω0 (-h) v = 0; rw [h1]; simp [ω0.neg_eq]
  have hschur : thurstonSchurForm ω0 ω0.toBilinForm 0 + K • ω0.toBilinForm =
      (K - 1) • ω0.toBilinForm := LinearMap.ext₂ fun p q ↦ by
    simp only [LinearMap.add_apply, thurstonSchurForm_apply, LinearMap.zero_apply, zero_sub,
      hlift, LinearMap.smul_apply, smul_eq_mul]
    have hn : ω0.toBilinForm (-p) (-q) = ω0.toBilinForm p q := by simp
    change -(ω0.toBilinForm (-p) (-q)) + K * ω0.toBilinForm p q = (K - 1) * ω0.toBilinForm p q
    rw [hn]; ring
  rw [hschur]
  refine ⟨fun h hK ↦ ?_, fun hK ↦ (ω0.rescale (K - 1) (sub_ne_zero.mpr hK)).nondegenerate⟩
  subst hK; exact absurd (h.1 (1, 0) fun _ ↦ by simp) (by simp)

/-- Witness confirming $\tau_{HV} \neq 0$, degeneracy at $K = 1$, and nondegeneracy at $K = 2$. -/
theorem thurstonForm_mixed_witness :
    stdCurvature ≠ 0 ∧ ¬ (thurstonForm stdCurvature stdCurvature 0 stdCurvature 1).Nondegenerate ∧
      (thurstonForm stdCurvature stdCurvature 0 stdCurvature 2).Nondegenerate :=
  ⟨fun h ↦ by simpa using LinearMap.congr_fun (LinearMap.congr_fun h (1, 0)) (0, 1),
    by rw [thurstonForm_mixed_nondegenerate_iff]; norm_num,
    by rw [thurstonForm_mixed_nondegenerate_iff]; norm_num⟩

/-- **Sharpness of compactness**: over $\mathbb{R}$, $\tau_H(x) = -x \cdot \omega_0$ admits no
uniform threshold $K_0$. -/
theorem not_exists_uniform_thurston_threshold_real :
    ¬ ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ x : ℝ,
      (thurstonForm stdCurvature 0 ((-x) • stdCurvature) stdCurvature K).Nondegenerate := by
  rintro ⟨K₀, hK₀⟩
  have h0 := (hK₀ K₀ le_rfl K₀).1 ((0 : ℝ × ℝ), (1, 0)) fun _ ↦ by simp [thurstonForm_apply]
  exact absurd (congrArg Prod.snd h0) (by simp)

/-- **Fiber-average shift witness on `Bool`**: with $\nu = \delta_{\mathrm{true}} +
\delta_{\mathrm{false}}$, $\mu$ has mean zero while $\mu + \mathrm{id}$ integrates to $2$. -/
theorem bool_fiber_average_shift_witness :
    let ν : Measure Bool := Measure.dirac true + Measure.dirac false
    let μ : Bool → Module.Dual ℝ ℝ := fun b ↦ if b then LinearMap.id else -LinearMap.id
    let ξ : Module.Dual ℝ ℝ := LinearMap.id
    0 < ν.real Set.univ ∧ (∀ h₁ h₂, (∫ b, μ b (stdCurvature h₁ h₂) ∂ν) = 0) ∧
      (∫ b, (μ b + ξ) (stdCurvature (1, 0) (0, 1)) ∂ν) = 2 := by
  intro ν μ ξ
  have hν : ν.real Set.univ = 2 := by simp [ν, Measure.real]; norm_num
  have hμ0 : ∀ h₁ h₂ : ℝ × ℝ, (∫ b, μ b (stdCurvature h₁ h₂) ∂ν) = 0 := fun h₁ h₂ ↦ by
    dsimp only [ν]
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]; simp [μ]
  refine ⟨by linarith, hμ0, ?_⟩
  rw [integral_momentShift_curvaturePairing ν stdCurvature μ ξ (1, 0) (0, 1)
    (Integrable.add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))),
    hμ0 (1, 0) (0, 1), zero_add, hν]; simp [ξ]

/-- **Euclidean avoidance witness in `EuclideanSpace ℝ (Fin 2)`**. -/
theorem euclidean_avoidance_fin2_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let W : Fin 2 → Submodule ℝ E := fun i ↦ (EuclideanSpace.proj i).ker
    let v : E := WithLp.toLp 2 ![1, 1]
    (∀ i : Fin 2, v ∉ W i) ∧ ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, C ≤ |c| →
      ∀ y ∈ Metric.closedBall (0 : E) 1, ∀ i : Fin 2, y + c • v ∉ W i := by
  intro E W v
  have hv : ∀ i : Fin 2, v ∉ W i := fun i hi ↦ by
    have h0 : EuclideanSpace.proj i v = 0 := hi; fin_cases i <;> simp [v] at h0
  obtain ⟨C, hC_pos, hC⟩ := exists_forall_mem_add_notMem_iUnion_of_isCompact
    (Finset.univ : Finset (Fin 2)) W (isCompact_closedBall (0 : E) 1) fun i _ ↦ hv i
  exact ⟨hv, C, hC_pos, fun c hc y hy i ↦ hC c hc y hy i (Finset.mem_univ i)⟩
end Witnesses
end TauCeti
