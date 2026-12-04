module

public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.EquivariantRigidity.Defs
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.EquivariantRigidity.MaxwellCalladine
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.EquivariantRigidity.SquareWitness
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Balanced
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Defs
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.DerivedCovering
public import TauCeti.Combinatorics.Graph.Serre.Cycle.Forest

/-!
# Phase-Twisted Orbit Rigidity Operators and $\chi$-Eigenblock Equivalences

This module defines the phase-twisted Schulze--Whiteley orbit rigidity operator
$O_{\psi, \tau, \chi, O, q} \colon V^{V_0} \to \mathbb{R}^O$ and its fully symmetric specialization
$O^{\mathrm{sym}}_{\psi, \tau, O, q}$ ($\chi = 1$), lifts base configurations to $(G, \tau)$-
equivariant configurations on $G \times V_0$, constructs the $\chi$-equivariant velocity and strain
submodules $\mathcal{U}_\chi$ and $\mathcal{S}_\chi$ with sheet-$1$ restriction equivalences, and
proves the exact $\chi$-eigenblock intertwining identity, kernel isomorphism, Asimow--Roth
comparison on derived simple support graphs, and symmetric flex equivalence.

## Main declarations

* `EuclideanGeometry.LeftSheetAction.instSMulLeftSheet`,
  `EuclideanGeometry.LeftSheetAction.instMulActionLeftSheet`,
  `EuclideanGeometry.LeftSheetAction.smul_leftSheet`.
* `EuclideanGeometry.orbitRigidityMap`, `EuclideanGeometry.symOrbitRigidityMap`,
  `EuclideanGeometry.liftedConfig`, `EuclideanGeometry.isEquivariantConfig_liftedConfig`,
  `EuclideanGeometry.liftedStrainMap`.
* `EuclideanGeometry.chiVelocitySubmodule`,
  `EuclideanGeometry.chiVelocitySubmodule_one_eq_invariants`,
  `EuclideanGeometry.chiStrainSubmodule`, `EuclideanGeometry.chiVelocityLinearEquiv`,
  `EuclideanGeometry.chiStrainLinearEquiv`.
* `EuclideanGeometry.chiStrainLinearEquiv_liftedStrainMap`,
  `EuclideanGeometry.kerLiftedInfChiEquivKerOrbit`,
  `EuclideanGeometry.ker_liftedStrainMap_eq_ker_asimowRothRigidityMap`,
  `EuclideanGeometry.symFlexDerivedEquivKerSymOrbit`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace EuclideanGeometry

namespace LeftSheetAction

/-- Left sheet scalar multiplication `h • (g, x) = (h * g, x)` on `G × α`. -/
@[instance_reducible]
scoped instance (priority := 10000) instSMulLeftSheet {G α : Type*} [Group G] :
    SMul G (G × α) where
  smul h gx := (h * gx.1, gx.2)

/-- Left sheet `MulAction` of `G` on `G × α`. -/
@[instance_reducible]
scoped instance (priority := 10000) instMulActionLeftSheet {G α : Type*} [Group G] :
    MulAction G (G × α) where
  smul := (· • ·)
  one_smul gx := Prod.ext (one_mul gx.1) rfl
  mul_smul h₁ h₂ gx := Prod.ext (mul_assoc h₁ h₂ gx.1) rfl

/-- Evaluation of the left sheet scalar action on `G × α`. -/
@[simp, grind =]
theorem smul_leftSheet {G α : Type*} [Group G] (h : G) (gx : G × α) :
    h • gx = (h * gx.1, gx.2) := rfl

end LeftSheetAction

section OrbitEigenblock

open scoped LeftSheetAction

section OrbitDefs

variable (Γ₀ : TauCeti.SerreGraph) {G V : Type*} [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Phase-twisted Schulze--Whiteley orbit rigidity operator**
$O_{\psi, \tau, \chi, O, q} \colon V^{V_0} \to \mathbb{R}^O$. -/
def orbitRigidityMap (ψ : Γ₀.E → G) (τ : Representation ℝ G V) (χ : G →* ℝˣ)
    (O : Set Γ₀.E) (q : Γ₀.V → V) : (Γ₀.V → V) →ₗ[ℝ] (O → ℝ) where
  toFun w e := ⟪q (Γ₀.src e.1) - τ (ψ e.1) (q (Γ₀.tgt e.1)),
    w (Γ₀.src e.1) - (χ (ψ e.1) : ℝ) • τ (ψ e.1) (w (Γ₀.tgt e.1))⟫_ℝ
  map_add' w₁ w₂ := by
    ext e; simp only [Pi.add_apply, map_add, smul_add]
    have hsub : (w₁ (Γ₀.src e.1) + w₂ (Γ₀.src e.1)) -
        ((χ (ψ e.1) : ℝ) • τ (ψ e.1) (w₁ (Γ₀.tgt e.1)) +
          (χ (ψ e.1) : ℝ) • τ (ψ e.1) (w₂ (Γ₀.tgt e.1))) =
        (w₁ (Γ₀.src e.1) - (χ (ψ e.1) : ℝ) • τ (ψ e.1) (w₁ (Γ₀.tgt e.1))) +
          (w₂ (Γ₀.src e.1) - (χ (ψ e.1) : ℝ) • τ (ψ e.1) (w₂ (Γ₀.tgt e.1))) := by abel
    rw [hsub, inner_add_right]
  map_smul' c w := by
    ext e; simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul]
    rw [smul_comm (χ (ψ e.1) : ℝ) c, ← smul_sub, real_inner_smul_right]

/-- Definitional unfolding of `EuclideanGeometry.orbitRigidityMap`. -/
theorem orbitRigidityMap_def (ψ : Γ₀.E → G) (τ : Representation ℝ G V) (χ : G →* ℝˣ)
    (O : Set Γ₀.E) (q : Γ₀.V → V) :
    (orbitRigidityMap Γ₀ ψ τ χ O q : (Γ₀.V → V) → (O → ℝ)) =
      fun w e ↦ ⟪q (Γ₀.src e.1) - τ (ψ e.1) (q (Γ₀.tgt e.1)),
        w (Γ₀.src e.1) - (χ (ψ e.1) : ℝ) • τ (ψ e.1) (w (Γ₀.tgt e.1))⟫_ℝ := rfl

/-- Evaluation of `EuclideanGeometry.orbitRigidityMap` on velocity `w` and dart `e ∈ O`. -/
@[simp, grind =]
theorem orbitRigidityMap_apply (ψ : Γ₀.E → G) (τ : Representation ℝ G V) (χ : G →* ℝˣ)
    (O : Set Γ₀.E) (q : Γ₀.V → V) (w : Γ₀.V → V) (e : O) :
    orbitRigidityMap Γ₀ ψ τ χ O q w e =
      ⟪q (Γ₀.src e.1) - τ (ψ e.1) (q (Γ₀.tgt e.1)),
        w (Γ₀.src e.1) - (χ (ψ e.1) : ℝ) • τ (ψ e.1) (w (Γ₀.tgt e.1))⟫_ℝ := rfl

/-- **Fully symmetric Schulze--Whiteley orbit rigidity operator** at $\chi = 1$. -/
def symOrbitRigidityMap (ψ : Γ₀.E → G) (τ : Representation ℝ G V) (O : Set Γ₀.E)
    (q : Γ₀.V → V) : (Γ₀.V → V) →ₗ[ℝ] (O → ℝ) :=
  orbitRigidityMap Γ₀ ψ τ 1 O q

/-- Definitional unfolding of `EuclideanGeometry.symOrbitRigidityMap`. -/
theorem symOrbitRigidityMap_def (ψ : Γ₀.E → G) (τ : Representation ℝ G V)
    (O : Set Γ₀.E) (q : Γ₀.V → V) :
    symOrbitRigidityMap Γ₀ ψ τ O q = orbitRigidityMap Γ₀ ψ τ 1 O q := rfl

/-- Evaluation of `EuclideanGeometry.symOrbitRigidityMap` on velocity `w` and dart `e ∈ O`. -/
@[simp, grind =]
theorem symOrbitRigidityMap_apply (ψ : Γ₀.E → G) (τ : Representation ℝ G V)
    (O : Set Γ₀.E) (q : Γ₀.V → V) (w : Γ₀.V → V) (e : O) :
    symOrbitRigidityMap Γ₀ ψ τ O q w e =
      ⟪q (Γ₀.src e.1) - τ (ψ e.1) (q (Γ₀.tgt e.1)),
        w (Γ₀.src e.1) - τ (ψ e.1) (w (Γ₀.tgt e.1))⟫_ℝ := by
  simp [symOrbitRigidityMap, orbitRigidityMap_apply]

end OrbitDefs

/-- Lifted $(G, \tau)$-equivariant configuration $\widetilde{p}(g, v_0) := \tau(g)(q(v_0))$. -/
def liftedConfig {G α V : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    (τ : Representation ℝ G V) (q : α → V) : G × α → V :=
  fun gv ↦ τ gv.1 (q gv.2)

/-- Definitional unfolding of `EuclideanGeometry.liftedConfig`. -/
theorem liftedConfig_def {G α V : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    (τ : Representation ℝ G V) (q : α → V) :
    liftedConfig τ q = fun gv ↦ τ gv.1 (q gv.2) := rfl

/-- Evaluation of `EuclideanGeometry.liftedConfig` at `(g, v₀) : G × α`. -/
@[simp, grind =]
theorem liftedConfig_apply {G α V : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    (τ : Representation ℝ G V) (q : α → V) (gv : G × α) :
    liftedConfig τ q gv = τ gv.1 (q gv.2) := rfl

/-- `liftedConfig τ q` is $(G, \tau)$-equivariant under the left sheet action on $G \times \alpha$.
-/
theorem isEquivariantConfig_liftedConfig {G α V : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    (τ : Representation ℝ G V) (q : α → V) :
    IsEquivariantConfig τ (liftedConfig τ q) := fun _ ⟨_, _⟩ ↦ by simp [liftedConfig_apply]

/-- Upstairs directed strain operator $\widetilde{R}_{\widetilde{p}} \colon (G \times V_0 \to V)
\to (G \times O \to \mathbb{R})$ on the derived covering over $O \subseteq E(\Gamma_0)$. -/
def liftedStrainMap (Γ₀ : TauCeti.SerreGraph) {G V : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ψ : Γ₀.E → G)
    (τ : Representation ℝ G V) (O : Set Γ₀.E) (q : Γ₀.V → V) :
    (G × Γ₀.V → V) →ₗ[ℝ] (G × O → ℝ) where
  toFun u ge := ⟪liftedConfig τ q (ge.1, Γ₀.src ge.2.1) -
      liftedConfig τ q (ge.1 * ψ ge.2.1, Γ₀.tgt ge.2.1),
    u (ge.1, Γ₀.src ge.2.1) - u (ge.1 * ψ ge.2.1, Γ₀.tgt ge.2.1)⟫_ℝ
  map_add' u₁ u₂ := by
    ext ge
    have hsub : (u₁ (ge.1, Γ₀.src ge.2.1) + u₂ (ge.1, Γ₀.src ge.2.1)) -
        (u₁ (ge.1 * ψ ge.2.1, Γ₀.tgt ge.2.1) + u₂ (ge.1 * ψ ge.2.1, Γ₀.tgt ge.2.1)) =
        (u₁ (ge.1, Γ₀.src ge.2.1) - u₁ (ge.1 * ψ ge.2.1, Γ₀.tgt ge.2.1)) +
          (u₂ (ge.1, Γ₀.src ge.2.1) - u₂ (ge.1 * ψ ge.2.1, Γ₀.tgt ge.2.1)) := by abel
    simp only [Pi.add_apply]; rw [hsub, inner_add_right]
  map_smul' c u := by
    ext ge
    simp only [Pi.smul_apply, ← smul_sub, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]

/-- Definitional unfolding of `EuclideanGeometry.liftedStrainMap`. -/
theorem liftedStrainMap_def (Γ₀ : TauCeti.SerreGraph) {G V : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ψ : Γ₀.E → G)
    (τ : Representation ℝ G V) (O : Set Γ₀.E) (q : Γ₀.V → V) :
    (liftedStrainMap Γ₀ ψ τ O q : (G × Γ₀.V → V) → (G × O → ℝ)) =
      fun u ge ↦ ⟪liftedConfig τ q (ge.1, Γ₀.src ge.2.1) -
          liftedConfig τ q (ge.1 * ψ ge.2.1, Γ₀.tgt ge.2.1),
        u (ge.1, Γ₀.src ge.2.1) - u (ge.1 * ψ ge.2.1, Γ₀.tgt ge.2.1)⟫_ℝ := rfl

/-- Evaluation of `EuclideanGeometry.liftedStrainMap` on velocity `u` and lifted dart `(g, e)`. -/
@[simp, grind =]
theorem liftedStrainMap_apply (Γ₀ : TauCeti.SerreGraph) {G V : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ψ : Γ₀.E → G)
    (τ : Representation ℝ G V) (O : Set Γ₀.E) (q : Γ₀.V → V)
    (u : G × Γ₀.V → V) (ge : G × O) :
    liftedStrainMap Γ₀ ψ τ O q u ge =
      ⟪liftedConfig τ q (ge.1, Γ₀.src ge.2.1) -
          liftedConfig τ q (ge.1 * ψ ge.2.1, Γ₀.tgt ge.2.1),
        u (ge.1, Γ₀.src ge.2.1) - u (ge.1 * ψ ge.2.1, Γ₀.tgt ge.2.1)⟫_ℝ := rfl

/-- The $\chi$-equivariant velocity submodule $\mathcal{U}_\chi := \{u \colon G \times \alpha \to V
\mid \forall g\,v_0,\; u(g, v_0) = \chi(g)\,\tau(g)(u(1, v_0))\}$. -/
def chiVelocitySubmodule {G V : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    (τ : Representation ℝ G V) (χ : G →* ℝˣ) (α : Type*) :
    Submodule ℝ (G × α → V) where
  carrier := {u | ∀ (g : G) (v₀ : α), u (g, v₀) = (χ g : ℝ) • τ g (u (1, v₀))}
  zero_mem' g v₀ := by simp
  add_mem' h₁ h₂ g v₀ := by simp [h₁ g v₀, h₂ g v₀, smul_add]
  smul_mem' c u h g v₀ := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, map_smul] at h ⊢; rw [h g v₀, smul_comm c]

/-- Definitional unfolding of `EuclideanGeometry.chiVelocitySubmodule`. -/
theorem chiVelocitySubmodule_def {G V : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    (τ : Representation ℝ G V) (χ : G →* ℝˣ) (α : Type*) :
    (chiVelocitySubmodule τ χ α : Set (G × α → V)) =
      {u | ∀ (g : G) (v₀ : α), u (g, v₀) = (χ g : ℝ) • τ g (u (1, v₀))} := rfl

/-- Membership characterization for `EuclideanGeometry.chiVelocitySubmodule`. -/
@[simp, grind =]
theorem mem_chiVelocitySubmodule_iff {G V α : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    {τ : Representation ℝ G V} {χ : G →* ℝˣ} {u : G × α → V} :
    u ∈ chiVelocitySubmodule τ χ α ↔
      ∀ (g : G) (v₀ : α), u (g, v₀) = (χ g : ℝ) • τ g (u (1, v₀)) := Iff.rfl

/-- At $\chi = 1$, `chiVelocitySubmodule τ 1 α` coincides with `(velocityRep (G × α) τ).invariants`.
-/
theorem chiVelocitySubmodule_one_eq_invariants {G V α : Type*} [Group G] [AddCommGroup V]
    [Module ℝ V] (τ : Representation ℝ G V) :
    chiVelocitySubmodule τ 1 α = (velocityRep (G × α) τ).invariants := by
  ext u; rw [mem_chiVelocitySubmodule_iff, mem_velocityRep_invariants_iff]
  refine ⟨fun hu h ⟨g, v₀⟩ ↦ ?_, fun hu g v₀ ↦ by simpa using hu g (1, v₀)⟩
  rw [LeftSheetAction.smul_leftSheet, hu (h * g) v₀, hu g v₀]; simp

/-- The $\chi$-equivariant strain submodule $\mathcal{S}_\chi := \{\omega \colon G \times \beta \to
\mathbb{R} \mid \forall g\,e,\; \omega(g, e) = \chi(g)\,\omega(1, e)\}$. -/
def chiStrainSubmodule {G : Type*} [Group G] (χ : G →* ℝˣ) (β : Type*) :
    Submodule ℝ (G × β → ℝ) where
  carrier := {ω | ∀ (g : G) (e : β), ω (g, e) = (χ g : ℝ) * ω (1, e)}
  zero_mem' g e := by simp
  add_mem' h₁ h₂ g e := by simp [h₁ g e, h₂ g e, mul_add]
  smul_mem' c ω h g e := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at h ⊢; rw [h g e]; ring

/-- Definitional unfolding of `EuclideanGeometry.chiStrainSubmodule`. -/
theorem chiStrainSubmodule_def {G : Type*} [Group G] (χ : G →* ℝˣ) (β : Type*) :
    (chiStrainSubmodule χ β : Set (G × β → ℝ)) =
      {ω | ∀ (g : G) (e : β), ω (g, e) = (χ g : ℝ) * ω (1, e)} := rfl

/-- Membership characterization for `EuclideanGeometry.chiStrainSubmodule`. -/
@[simp, grind =]
theorem mem_chiStrainSubmodule_iff {G β : Type*} [Group G] {χ : G →* ℝˣ} {ω : G × β → ℝ} :
    ω ∈ chiStrainSubmodule χ β ↔
      ∀ (g : G) (e : β), ω (g, e) = (χ g : ℝ) * ω (1, e) := Iff.rfl

/-- Explicit sheet-$1$ restriction $\mathbb{R}$-linear isomorphism $\mathrm{res}_V \colon
\mathcal{U}_\chi \xrightarrow{\sim} V^\alpha$. -/
def chiVelocityLinearEquiv {G V : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    (τ : Representation ℝ G V) (χ : G →* ℝˣ) (α : Type*) :
    chiVelocitySubmodule τ χ α ≃ₗ[ℝ] (α → V) where
  toFun u v₀ := u.1 (1, v₀)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun gv ↦ (χ gv.1 : ℝ) • τ gv.1 (w gv.2), fun g v₀ ↦ by simp⟩
  left_inv u := Subtype.ext <| funext fun ⟨g, v₀⟩ ↦ (u.2 g v₀).symm
  right_inv w := funext fun v₀ ↦ by simp

/-- Evaluation of `EuclideanGeometry.chiVelocityLinearEquiv` restricts a $\chi$-equivariant velocity
to sheet $1$. -/
@[simp, grind =]
theorem chiVelocityLinearEquiv_apply {G V α : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    (τ : Representation ℝ G V) (χ : G →* ℝˣ) (u : chiVelocitySubmodule τ χ α) (v₀ : α) :
    chiVelocityLinearEquiv τ χ α u v₀ = u.1 (1, v₀) := rfl

/-- Evaluation of the inverse of `EuclideanGeometry.chiVelocityLinearEquiv` extends `w : α → V` to
`G × α` by $\chi(g) \cdot \tau(g)(w(v_0))$. -/
@[simp, grind =]
theorem chiVelocityLinearEquiv_symm_apply {G V α : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    (τ : Representation ℝ G V) (χ : G →* ℝˣ) (w : α → V) (gv : G × α) :
    ((chiVelocityLinearEquiv τ χ α).symm w : G × α → V) gv =
      (χ gv.1 : ℝ) • τ gv.1 (w gv.2) := rfl

/-- Explicit sheet-$1$ restriction $\mathbb{R}$-linear isomorphism $\mathrm{res}_O \colon
\mathcal{S}_\chi \xrightarrow{\sim} \mathbb{R}^\beta$. -/
def chiStrainLinearEquiv {G : Type*} [Group G] (χ : G →* ℝˣ) (β : Type*) :
    chiStrainSubmodule χ β ≃ₗ[ℝ] (β → ℝ) where
  toFun ω e := ω.1 (1, e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun ge ↦ (χ ge.1 : ℝ) * f ge.2, fun g e ↦ by simp⟩
  left_inv ω := Subtype.ext <| funext fun ⟨g, e⟩ ↦ (ω.2 g e).symm
  right_inv f := funext fun e ↦ by simp

/-- Evaluation of `EuclideanGeometry.chiStrainLinearEquiv` restricts a $\chi$-equivariant strain to
sheet $1$. -/
@[simp, grind =]
theorem chiStrainLinearEquiv_apply {G β : Type*} [Group G] (χ : G →* ℝˣ)
    (ω : chiStrainSubmodule χ β) (e : β) :
    chiStrainLinearEquiv χ β ω e = ω.1 (1, e) := rfl

/-- Evaluation of the inverse of `EuclideanGeometry.chiStrainLinearEquiv` extends `f : β → ℝ` to
`G × β` by $\chi(g) \cdot f(e)$. -/
@[simp, grind =]
theorem chiStrainLinearEquiv_symm_apply {G β : Type*} [Group G] (χ : G →* ℝˣ)
    (f : β → ℝ) (ge : G × β) :
    ((chiStrainLinearEquiv χ β).symm f : G × β → ℝ) ge = (χ ge.1 : ℝ) * f ge.2 := rfl

/-- Pointwise intertwining formula on $\mathcal{U}_\chi$:
$(\widetilde{R}_{\widetilde{p}} u)(g, e) = \chi(g)\,(O_{\psi, \tau, \chi, O, q}(\mathrm{res}_V
u))(e)$. -/
theorem liftedStrainMap_apply_of_mem_chiVelocitySubmodule (Γ₀ : TauCeti.SerreGraph)
    {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ψ : Γ₀.E → G)
    {τ : Representation ℝ G V} (hτ : IsOrthogonalRepresentation τ) (χ : G →* ℝˣ) (O : Set Γ₀.E)
    (q : Γ₀.V → V)
    {u : G × Γ₀.V → V} (hu : u ∈ chiVelocitySubmodule τ χ Γ₀.V) (g : G) (e : O) :
    liftedStrainMap Γ₀ ψ τ O q u (g, e) =
      (χ g : ℝ) * orbitRigidityMap Γ₀ ψ τ χ O q (fun v₀ ↦ u (1, v₀)) e := by
  simp only [liftedStrainMap_apply, liftedConfig_apply, orbitRigidityMap_apply]
  have hu_src := hu g (Γ₀.src e.1)
  have hu_tgt : u (g * ψ e.1, Γ₀.tgt e.1) =
      (χ g : ℝ) • τ g ((χ (ψ e.1) : ℝ) • τ (ψ e.1) (u (1, Γ₀.tgt e.1))) := by
    rw [hu (g * ψ e.1) (Γ₀.tgt e.1), map_mul, Units.val_mul, map_mul, mul_apply_eq_comp,
      map_smul, smul_smul]
  have hp_tgt : τ (g * ψ e.1) (q (Γ₀.tgt e.1)) = τ g (τ (ψ e.1) (q (Γ₀.tgt e.1))) := by
    rw [map_mul, mul_apply_eq_comp]
  rw [hu_src, hu_tgt, hp_tgt, ← smul_sub, ← map_sub, ← map_sub, real_inner_smul_right, hτ g]

/-- `liftedStrainMap` carries `chiVelocitySubmodule τ χ Γ₀.V` into `chiStrainSubmodule χ O`. -/
theorem liftedStrainMap_mem_chiStrainSubmodule (Γ₀ : TauCeti.SerreGraph) {G V : Type*}
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ψ : Γ₀.E → G)
    {τ : Representation ℝ G V} (hτ : IsOrthogonalRepresentation τ) (χ : G →* ℝˣ) (O : Set Γ₀.E)
    (q : Γ₀.V → V)
    {u : G × Γ₀.V → V} (hu : u ∈ chiVelocitySubmodule τ χ Γ₀.V) :
    liftedStrainMap Γ₀ ψ τ O q u ∈ chiStrainSubmodule χ O := fun g e ↦ by
  rw [liftedStrainMap_apply_of_mem_chiVelocitySubmodule Γ₀ ψ hτ χ O q hu g e,
    liftedStrainMap_apply_of_mem_chiVelocitySubmodule Γ₀ ψ hτ χ O q hu 1 e,
    map_one, Units.val_one, one_mul]

/-- **Exact $\chi$-eigenblock intertwining identity**:
$\mathrm{res}_O(\widetilde{R}_{\widetilde{p}} u) = O_{\psi, \tau, \chi, O, q}(\mathrm{res}_V u)$.
-/
theorem chiStrainLinearEquiv_liftedStrainMap (Γ₀ : TauCeti.SerreGraph) {G V : Type*}
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ψ : Γ₀.E → G)
    {τ : Representation ℝ G V} (hτ : IsOrthogonalRepresentation τ) (χ : G →* ℝˣ) (O : Set Γ₀.E)
    (q : Γ₀.V → V)
    (u : chiVelocitySubmodule τ χ Γ₀.V) :
    chiStrainLinearEquiv χ O
      ⟨liftedStrainMap Γ₀ ψ τ O q u.1,
        liftedStrainMap_mem_chiStrainSubmodule Γ₀ ψ hτ χ O q u.2⟩ =
      orbitRigidityMap Γ₀ ψ τ χ O q (chiVelocityLinearEquiv τ χ Γ₀.V u) := by
  ext e; change liftedStrainMap Γ₀ ψ τ O q u.1 (1, e) = _
  rw [liftedStrainMap_apply_of_mem_chiVelocitySubmodule Γ₀ ψ hτ χ O q u.2 1 e,
    map_one, Units.val_one, one_mul]; rfl

/-- **Exact $\chi$-eigenblock kernel isomorphism**
$\ker(\widetilde{R}_{\widetilde{p}}) \cap \mathcal{U}_\chi \simeq_{\mathbb{R}}
\ker(O_{\psi, \tau, \chi, O, q})$. -/
def kerLiftedInfChiEquivKerOrbit (Γ₀ : TauCeti.SerreGraph) {G V : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ψ : Γ₀.E → G)
    {τ : Representation ℝ G V} (hτ : IsOrthogonalRepresentation τ) (χ : G →* ℝˣ) (O : Set Γ₀.E)
    (q : Γ₀.V → V) :
    ↥(LinearMap.ker (liftedStrainMap Γ₀ ψ τ O q) ⊓ chiVelocitySubmodule τ χ Γ₀.V) ≃ₗ[ℝ]
      ↥(LinearMap.ker (orbitRigidityMap Γ₀ ψ τ χ O q)) where
  toFun u := ⟨fun v₀ ↦ u.1 (1, v₀), LinearMap.mem_ker.mpr <| funext fun e ↦ by
    have h0 : liftedStrainMap Γ₀ ψ τ O q u.1 (1, e) = 0 := congr_fun u.2.1 (1, e)
    rwa [liftedStrainMap_apply_of_mem_chiVelocitySubmodule Γ₀ ψ hτ χ O q u.2.2 1 e,
      map_one, Units.val_one, one_mul] at h0⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun gv ↦ (χ gv.1 : ℝ) • τ gv.1 (w.1 gv.2), ⟨LinearMap.mem_ker.mpr <|
    funext fun ⟨g, e⟩ ↦ by
      have hmem : (fun gv : G × Γ₀.V ↦ (χ gv.1 : ℝ) • τ gv.1 (w.1 gv.2)) ∈
          chiVelocitySubmodule τ χ Γ₀.V := fun _ _ ↦ by simp
      rw [liftedStrainMap_apply_of_mem_chiVelocitySubmodule Γ₀ ψ hτ χ O q hmem g e]
      have h1 : (fun v₀ ↦ (χ (1 : G) : ℝ) • τ 1 (w.1 v₀)) = w.1 := by ext; simp
      rw [h1, congr_fun w.2 e, Pi.zero_apply, mul_zero]; rfl,
    fun _ _ ↦ by simp⟩⟩
  left_inv u := Subtype.ext <| funext fun ⟨g, v₀⟩ ↦ (u.2.2 g v₀).symm
  right_inv w := Subtype.ext <| funext fun v₀ ↦ by simp

/-- Evaluation of `EuclideanGeometry.kerLiftedInfChiEquivKerOrbit` restricts a lifted
$\chi$-equivariant flex to sheet $1$. -/
@[simp, grind =]
theorem kerLiftedInfChiEquivKerOrbit_apply (Γ₀ : TauCeti.SerreGraph) {G V : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ψ : Γ₀.E → G)
    {τ : Representation ℝ G V} (hτ : IsOrthogonalRepresentation τ) (χ : G →* ℝˣ) (O : Set Γ₀.E)
    (q : Γ₀.V → V)
    (u : ↥(LinearMap.ker (liftedStrainMap Γ₀ ψ τ O q) ⊓ chiVelocitySubmodule τ χ Γ₀.V))
    (v₀ : Γ₀.V) :
    Subtype.val (kerLiftedInfChiEquivKerOrbit Γ₀ ψ hτ χ O q u) v₀ =
      Subtype.val u (1, v₀) := rfl

/-- Evaluation of the inverse of `EuclideanGeometry.kerLiftedInfChiEquivKerOrbit` extends an orbit
kernel velocity `w` to `G × Γ₀.V` by $\chi(g) \cdot \tau(g)(w(v_0))$. -/
@[simp, grind =]
theorem kerLiftedInfChiEquivKerOrbit_symm_apply (Γ₀ : TauCeti.SerreGraph) {G V : Type*}
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ψ : Γ₀.E → G)
    {τ : Representation ℝ G V} (hτ : IsOrthogonalRepresentation τ) (χ : G →* ℝˣ) (O : Set Γ₀.E)
    (q : Γ₀.V → V) (w : ↥(LinearMap.ker (orbitRigidityMap Γ₀ ψ τ χ O q))) (gv : G × Γ₀.V) :
    Subtype.val ((kerLiftedInfChiEquivKerOrbit Γ₀ ψ hτ χ O q).symm w) gv =
      (χ gv.1 : ℝ) • τ gv.1 (Subtype.val w gv.2) := rfl

/-- **Asimow--Roth comparison on derived simple support graphs.** When $O$ is an orientation of
$\Gamma_0$ and $(\Gamma_0, \psi)$ has no gain-trivial loops, $\ker(\widetilde{R}_{\widetilde{p}}) =
\ker(R_{\widetilde{G}, \widetilde{p}})$ on $\widetilde{G} :=
(\Gamma_0.\mathrm{derivedGraph}\,\psi\,h\psi).\mathrm{supportGraph}\,\top$. -/
theorem ker_liftedStrainMap_eq_ker_asimowRothRigidityMap (Γ₀ : TauCeti.SerreGraph)
    {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ψ : Γ₀.E → G}
    (hψ : Γ₀.IsGainAssignment ψ) (τ : Representation ℝ G V) {O : Set Γ₀.E}
    (hO : Γ₀.IsOrientation O)
    (hloop : ∀ e : Γ₀.E, Γ₀.src e = Γ₀.tgt e → ψ e ≠ 1) (q : Γ₀.V → V) :
    LinearMap.ker (liftedStrainMap Γ₀ ψ τ O q) =
      LinearMap.ker (asimowRothRigidityMap ((Γ₀.derivedGraph ψ hψ).supportGraph Set.univ)
        (liftedConfig τ q)) := by
  have hstrain_all : ∀ {u : G × Γ₀.V → V},
      (∀ ge : G × O, liftedStrainMap Γ₀ ψ τ O q u ge = 0) →
      ∀ (g : G) (e : Γ₀.E),
        ⟪liftedConfig τ q (g, Γ₀.src e) - liftedConfig τ q (g * ψ e, Γ₀.tgt e),
          u (g, Γ₀.src e) - u (g * ψ e, Γ₀.tgt e)⟫_ℝ = 0 := fun {u} hu g e ↦ by
    by_cases he : e ∈ O
    · exact hu (g, ⟨e, he⟩)
    · have hrev : Γ₀.rev e ∈ O := by
        by_contra hnot; exact he (((Γ₀.isOrientation_iff O).mp hO e).mpr hnot)
      have hstep := hu (g * ψ e, ⟨Γ₀.rev e, hrev⟩)
      simp only [liftedStrainMap_apply, Γ₀.src_rev, Γ₀.tgt_rev, hψ.apply_rev,
        mul_inv_cancel_right] at hstep
      have hneg_p : liftedConfig τ q (g, Γ₀.src e) - liftedConfig τ q (g * ψ e, Γ₀.tgt e) =
          -(liftedConfig τ q (g * ψ e, Γ₀.tgt e) - liftedConfig τ q (g, Γ₀.src e)) := by abel
      have hneg_u : u (g, Γ₀.src e) - u (g * ψ e, Γ₀.tgt e) =
          -(u (g * ψ e, Γ₀.tgt e) - u (g, Γ₀.src e)) := by abel
      rw [hneg_p, hneg_u, inner_neg_left, inner_neg_right, neg_neg]; exact hstep
  ext u; simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply]
  refine ⟨fun hu ⟨⟨gv₁, gv₂⟩, hadj⟩ ↦ ?_, fun hu ⟨g, e, _⟩ ↦ ?_⟩
  · rw [asimowRothRigidityMap_apply]
    rw [TauCeti.SerreGraph.supportGraph_adj] at hadj
    rcases hadj with ⟨_, ⟨⟨g, e⟩, _, rfl, rfl⟩ | ⟨⟨g, e⟩, _, rfl, rfl⟩⟩
    · exact hstrain_all hu g e
    · simp only [TauCeti.SerreGraph.derivedGraph_src, TauCeti.SerreGraph.derivedGraph_tgt]
      have hneg_p : liftedConfig τ q (g * ψ e, Γ₀.tgt e) - liftedConfig τ q (g, Γ₀.src e) =
          -(liftedConfig τ q (g, Γ₀.src e) - liftedConfig τ q (g * ψ e, Γ₀.tgt e)) := by abel
      have hneg_u : u (g * ψ e, Γ₀.tgt e) - u (g, Γ₀.src e) =
          -(u (g, Γ₀.src e) - u (g * ψ e, Γ₀.tgt e)) := by abel
      rw [hneg_p, hneg_u, inner_neg_left, inner_neg_right, neg_neg]; exact hstrain_all hu g e
  · have hne : ((g, Γ₀.src e) : G × Γ₀.V) ≠ (g * ψ e, Γ₀.tgt e) := fun heq ↦
      hloop e (congrArg Prod.snd heq)
        (mul_left_cancel ((mul_one g).trans (congrArg Prod.fst heq))).symm
    exact hu ⟨((g, Γ₀.src e), (g * ψ e, Γ₀.tgt e)),
      (TauCeti.SerreGraph.supportGraph_adj _ _ _ _).mpr
        ⟨hne, Or.inl ⟨(g, e), mem_univ _, rfl, rfl⟩⟩⟩

/-- **Symmetric flex isomorphism via `symOrbitRigidityMap`** identifying the $G$-symmetric
infinitesimal flex submodule of $(\widetilde{G}, \widetilde{p})$ with
$\ker(O^{\mathrm{sym}}_{\psi, \tau, O, q})$. -/
noncomputable def symFlexDerivedEquivKerSymOrbit (Γ₀ : TauCeti.SerreGraph) {G V : Type*}
    [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ψ : Γ₀.E → G}
    (hψ : Γ₀.IsGainAssignment ψ) {τ : Representation ℝ G V} (hτ : IsOrthogonalRepresentation τ)
    {O : Set Γ₀.E} (hO : Γ₀.IsOrientation O)
    (hloop : ∀ e : Γ₀.E, Γ₀.src e = Γ₀.tgt e → ψ e ≠ 1) (q : Γ₀.V → V) :
    ↥(infinitesimalFlexSubmodule ((Γ₀.derivedGraph ψ hψ).supportGraph Set.univ) (liftedConfig τ q) ⊓
      (velocityRep (G × Γ₀.V) τ).invariants) ≃ₗ[ℝ]
      ↥(LinearMap.ker (symOrbitRigidityMap Γ₀ ψ τ O q)) :=
  (LinearEquiv.ofEq _ _ (by
    rw [infinitesimalFlexSubmodule_def,
      ← ker_liftedStrainMap_eq_ker_asimowRothRigidityMap Γ₀ hψ τ hO hloop q,
      chiVelocitySubmodule_one_eq_invariants])).trans
    (kerLiftedInfChiEquivKerOrbit Γ₀ ψ hτ 1 O q)

end OrbitEigenblock

end EuclideanGeometry
