module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coupled Stokes–Darcy and Navier–Stokes–Darcy Systems

Euclidean calculus on `EuclideanSpace ℝ (Fin d)` for coupled fluid–porous systems: partitioned
domains, positive-definite parameters, intrinsic permeability, Beavers–Joseph friction, bulk
Stokes/Navier–Stokes/Darcy PDEs (reusing `PaperLib.Analysis.PDE.Biharmonic` and
`PaperLib.Analysis.PDE.IncompressibleFluid`), interface transmission laws (with the
$\alpha \to +\infty$ high-friction limit), dissipation densities, monotone energy decay, and
non-vacuity/separation witnesses in dimensions `2` and `3`.

## Main declarations
- Domains: `CoupledDomain`, `CoupledDomain.porousUnitNormal`, `IsWellPartitioned`,
  `planarSlabDomain`, `unitSlabDomain`, `overlappingCoupledDomain`.
- Parameters: `StokesDarcyParams`, `StokesDarcyParams.isotropic`, `StokesDarcyParams.withAlpha`,
  `HasPositiveParams`, `permeability`, `beaversJosephFriction`, `beaversJosephDirectionalFriction`,
  `kinematicStress`, `divMatrix_kinematicStress`.
- Bulk PDEs: `SatisfiesUnsteadyStokesOn`, `SatisfiesUnsteadyNavierStokesOn`, `SatisfiesDarcyLawOn`,
  `SatisfiesDarcyConservationOn`, `SatisfiesParabolicDarcyOn`, `hydraulicHead`,
  `dynamicPressureFromHead`, `isClassicalNavierStokesOn_of_satisfiesUnsteadyNavierStokesOn`.
- Interface: `SatisfiesNormalFluxContinuity`, `SatisfiesNormalStressBalance`,
  `SatisfiesBeaversJoseph`, `SatisfiesBeaversJosephSaffman`, `SatisfiesSimplifiedBeaversJoseph`,
  `SatisfiesExteriorDirichletOn`, `tendsto_inner_tangent_sub_zero_of_beaversJoseph`.
- Dissipation & witnesses: `viscousDissipationDensity`, `darcyDissipationDensity`,
  `interfaceDissipationDensity`, `energy_le_of_hasDerivAt_neg`, `hydrostatic_coupled_witness`,
  `decaying_stokesDarcy_witness`, `not_satisfiesBeaversJosephSaffman_decayingShear`.
-/

@[expose] public section
noncomputable section
namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian Matrix PaperLib.Analysis.PDE Set TopologicalSpace
open scoped ContDiff Gradient Matrix RealInnerProductSpace Topology

variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ
local notation "Vec" => EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
local notation "Sca" => EuclideanSpace ℝ (Fin d) → ℝ
local notation "VecT" => ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
local notation "ScaT" => ℝ → EuclideanSpace ℝ (Fin d) → ℝ

/-! ### Coupled Fluid–Porous Domains and Slab Realizations -/

/-- Coupled fluid–porous domain decomposition in `EuclideanSpace ℝ (Fin d)`. -/
@[ext] structure CoupledDomain (d : ℕ) where
  /-- Open fluid (free-flow) region $\Omega_S$. -/
  fluidDomain : Set (EuclideanSpace ℝ (Fin d))
  /-- Open porous-medium (Darcy) region $\Omega_D$. -/
  porousDomain : Set (EuclideanSpace ℝ (Fin d))
  /-- Shared fluid–porous interface $\Gamma$. -/
  interface : Set (EuclideanSpace ℝ (Fin d))
  /-- Exterior boundary of the fluid region $\partial \Omega_S \setminus \Gamma$. -/
  fluidExterior : Set (EuclideanSpace ℝ (Fin d))
  /-- Exterior boundary of the porous region $\partial \Omega_D \setminus \Gamma$. -/
  porousExterior : Set (EuclideanSpace ℝ (Fin d))
  /-- Outward unit normal vector field $n_S$ from the fluid into the porous region. -/
  unitNormal : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
local notation "CDom" => CoupledDomain d

/-- Outward unit normal from the porous medium into the fluid region, `n_D = -n_S`. -/
def CoupledDomain.porousUnitNormal (Ω : CDom) (x : Euc) : Euc := -Ω.unitNormal x

@[simp, grind =] theorem CoupledDomain.porousUnitNormal_apply (Ω : CDom) (x : Euc) :
    Ω.porousUnitNormal x = -Ω.unitNormal x := rfl

/-- Geometric well-partitioning predicate for a coupled fluid–porous domain. -/
structure IsWellPartitioned (Ω : CDom) : Prop where
  isOpen_fluidDomain : IsOpen Ω.fluidDomain
  isOpen_porousDomain : IsOpen Ω.porousDomain
  disjoint_domains : Disjoint Ω.fluidDomain Ω.porousDomain
  nonempty_interface : Ω.interface.Nonempty
  interface_eq_inter_closure : Ω.interface = closure Ω.fluidDomain ∩ closure Ω.porousDomain
  norm_unitNormal : ∀ ⦃x : Euc⦄, x ∈ Ω.interface → ‖Ω.unitNormal x‖ = 1
  disjoint_fluidExterior_interface : Disjoint Ω.fluidExterior Ω.interface
  disjoint_porousExterior_interface : Disjoint Ω.porousExterior Ω.interface

theorem isWellPartitioned_iff {Ω : CDom} :
    IsWellPartitioned Ω ↔
      IsOpen Ω.fluidDomain ∧ IsOpen Ω.porousDomain ∧ Disjoint Ω.fluidDomain Ω.porousDomain ∧
      Ω.interface.Nonempty ∧ Ω.interface = closure Ω.fluidDomain ∩ closure Ω.porousDomain ∧
      (∀ x ∈ Ω.interface, ‖Ω.unitNormal x‖ = 1) ∧
      Disjoint Ω.fluidExterior Ω.interface ∧ Disjoint Ω.porousExterior Ω.interface :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, fun _ hx ↦ h.6 hx, h.7, h.8⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, fun _ hx ↦ h6 _ hx, h7, h8⟩⟩

theorem IsWellPartitioned.norm_porousUnitNormal {Ω : CDom} (h : IsWellPartitioned Ω) {x : Euc}
    (hx : x ∈ Ω.interface) : ‖Ω.porousUnitNormal x‖ = 1 := by
  rw [CoupledDomain.porousUnitNormal_apply, norm_neg]; exact h.norm_unitNormal hx

theorem IsWellPartitioned.isClosed_interface {Ω : CDom} (h : IsWellPartitioned Ω) :
    IsClosed Ω.interface := h.interface_eq_inter_closure ▸ isClosed_closure.inter isClosed_closure

theorem IsWellPartitioned.interface_subset_closure_fluid {Ω : CDom} (h : IsWellPartitioned Ω) :
    Ω.interface ⊆ closure Ω.fluidDomain := h.interface_eq_inter_closure ▸ inter_subset_left

theorem IsWellPartitioned.interface_subset_closure_porous {Ω : CDom} (h : IsWellPartitioned Ω) :
    Ω.interface ⊆ closure Ω.porousDomain := h.interface_eq_inter_closure ▸ inter_subset_right

private lemma isOpen_and_closure_box {lo hi : Fin d → ℝ} (hlt : ∀ i, lo i < hi i) :
    let S : Set Euc := {x | ∀ i, x i ∈ Ioo (lo i) (hi i)}
    IsOpen S ∧ closure S = {x | ∀ i, x i ∈ Icc (lo i) (hi i)} := by
  let e : Euc ≃ₜ (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.toHomeomorph
  have hpre : {x : Euc | ∀ i, x i ∈ Ioo (lo i) (hi i)} =
      e ⁻¹' (Set.univ.pi fun i : Fin d ↦ Ioo (lo i) (hi i)) := by ext x; simp [e, Set.mem_pi]
  refine ⟨hpre ▸ (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage e.continuous, ?_⟩
  rw [hpre, ← e.preimage_closure, closure_pi_set]; ext x
  simp only [e, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
  exact forall_congr' fun i ↦ by rw [closure_Ioo (hlt i).ne]; rfl

private lemma isWellPartitioned_of_boxSlab {Ω : CDom} (k : Fin d) (loF hiF loP hiP : Fin d → ℝ)
    (hFlt : ∀ i, loF i < hiF i) (hPlt : ∀ i, loP i < hiP i)
    (hF : Ω.fluidDomain = {x : Euc | ∀ i, x i ∈ Ioo (loF i) (hiF i)})
    (hP : Ω.porousDomain = {x : Euc | ∀ i, x i ∈ Ioo (loP i) (hiP i)}) (hdisj : hiP k ≤ loF k)
    (hne : Ω.interface.Nonempty) (hΓ : Ω.interface = {x : Euc | ∀ i, x i ∈ Icc (loF i) (hiF i)} ∩
      {x : Euc | ∀ i, x i ∈ Icc (loP i) (hiP i)}) (hnorm : ∀ x ∈ Ω.interface, ‖Ω.unitNormal x‖ = 1)
    (hfE : Disjoint Ω.fluidExterior Ω.interface) (hpE : Disjoint Ω.porousExterior Ω.interface) :
    IsWellPartitioned Ω :=
  ⟨hF ▸ (isOpen_and_closure_box hFlt).1, hP ▸ (isOpen_and_closure_box hPlt).1,
   by rw [Set.disjoint_left, hF, hP]; intro x hxf hxp; linarith [(hxf k).1, (hxp k).2], hne,
   by rw [hF, hP, (isOpen_and_closure_box hFlt).2, (isOpen_and_closure_box hPlt).2]; exact hΓ,
   fun _ hx ↦ hnorm _ hx, hfE, hpE⟩

/-- Planar `d = 2` slab: `(a, b) × (0, y_high)` above `(a, b) × (y_low, 0)`, `n_S = (0, -1)`. -/
def planarSlabDomain (a b y_low y_high : ℝ) : CoupledDomain 2 :=
  let Ωf : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo 0 y_high}
  let Ωp : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo y_low 0}
  let Γ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc a b ∧ x 1 = 0}
  ⟨Ωf, Ωp, Γ, frontier Ωf \ Γ, frontier Ωp \ Γ, fun _ ↦ -EuclideanSpace.single (1 : Fin 2) 1⟩
section
variable {a b y_low y_high : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
@[simp, grind =] theorem planarSlabDomain_unitNormal (a b y_low y_high : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (planarSlabDomain a b y_low y_high).unitNormal x = -EuclideanSpace.single (1 : Fin 2) 1 := rfl

@[simp, grind =] theorem mem_planarSlabDomain_fluidDomain :
    x ∈ (planarSlabDomain a b y_low y_high).fluidDomain ↔ x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo 0 y_high := .rfl

@[simp, grind =] theorem mem_planarSlabDomain_porousDomain :
    x ∈ (planarSlabDomain a b y_low y_high).porousDomain ↔
      x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo y_low 0 := .rfl

@[simp, grind =] theorem mem_planarSlabDomain_interface :
    x ∈ (planarSlabDomain a b y_low y_high).interface ↔ x 0 ∈ Icc a b ∧ x 1 = 0 := .rfl
end
/-- `planarSlabDomain a b y_low y_high` is well-partitioned for `a < b`, `y_low < 0 < y_high`. -/
theorem isWellPartitioned_planarSlabDomain {a b y_low y_high : ℝ} (hab : a < b) (hlow : y_low < 0)
    (hhigh : 0 < y_high) : IsWellPartitioned (planarSlabDomain a b y_low y_high) := by
  refine isWellPartitioned_of_boxSlab (1 : Fin 2) ![a, 0] ![b, y_high] ![a, y_low] ![b, 0]
    (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)
    (by ext x; simp [Fin.forall_fin_two]) (by ext x; simp [Fin.forall_fin_two]) le_rfl
    ⟨EuclideanSpace.single (0 : Fin 2) a, by simp [hab.le]⟩ ?_
    (fun _ _ ↦ by rw [planarSlabDomain_unitNormal, norm_neg, PiLp.norm_single]; norm_num)
    disjoint_sdiff_self_left disjoint_sdiff_self_left
  ext x; simp only [mem_planarSlabDomain_interface, mem_inter_iff, mem_ofPred_eq,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Icc]
  exact ⟨fun ⟨hx0, hx1⟩ ↦ ⟨⟨hx0, hx1.symm.le, hx1 ▸ hhigh.le⟩, ⟨hx0, hx1 ▸ hlow.le, hx1.le⟩⟩,
    fun ⟨⟨hx0, h0, _⟩, ⟨_, _, h1⟩⟩ ↦ ⟨hx0, le_antisymm h1 h0⟩⟩

/-- General `d`-dimensional unit slab partitioned across `x_{d - 1} = 0` (`n_S = -e_{d - 1}`). -/
def unitSlabDomain (d : ℕ) : CoupledDomain d :=
  let Ωf : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ Ioo (0 : ℝ) 1}
  let Ωp : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin d, if i.val = d - 1 then x i ∈ Ioo (-1 : ℝ) 0 else x i ∈ Ioo (0 : ℝ) 1}
  let Γ : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i : Fin d, if i.val = d - 1 then x i = 0 else x i ∈ Icc (0 : ℝ) 1}
  ⟨Ωf, Ωp, Γ, frontier Ωf \ Γ, frontier Ωp \ Γ,
    if h : 0 < d then fun _ ↦ -EuclideanSpace.single ⟨d - 1, Nat.sub_lt h one_pos⟩ 1 else fun _ ↦ 0⟩

@[simp, grind =] theorem mem_unitSlabDomain_fluidDomain {x : Euc} :
    x ∈ (unitSlabDomain d).fluidDomain ↔ ∀ i : Fin d, x i ∈ Ioo (0 : ℝ) 1 := .rfl

@[simp, grind =] theorem mem_unitSlabDomain_porousDomain {x : Euc} :
    x ∈ (unitSlabDomain d).porousDomain ↔
      ∀ i : Fin d, if i.val = d - 1 then x i ∈ Ioo (-1 : ℝ) 0 else x i ∈ Ioo (0 : ℝ) 1 := .rfl

@[simp, grind =] theorem mem_unitSlabDomain_interface {x : Euc} :
    x ∈ (unitSlabDomain d).interface ↔
      ∀ i : Fin d, if i.val = d - 1 then x i = 0 else x i ∈ Icc (0 : ℝ) 1 := .rfl

theorem unitSlabDomain_unitNormal (hd : 0 < d) (x : Euc) :
    (unitSlabDomain d).unitNormal x = -EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd one_pos⟩ 1 := by
  simp [unitSlabDomain, hd]

/-- The `d`-dimensional unit slab domain is well-partitioned for every `d ≥ 1`. -/
theorem isWellPartitioned_unitSlabDomain (hd : 0 < d) : IsWellPartitioned (unitSlabDomain d) := by
  let loP : Fin d → ℝ := fun i ↦ if i.val = d - 1 then -1 else 0
  let hiP : Fin d → ℝ := fun i ↦ if i.val = d - 1 then 0 else 1
  refine isWellPartitioned_of_boxSlab ⟨d - 1, Nat.sub_lt hd one_pos⟩
    (fun _ ↦ 0) (fun _ ↦ 1) loP hiP (fun _ ↦ by norm_num)
    (fun i ↦ by dsimp [loP, hiP]; split_ifs <;> norm_num) rfl
    (by ext x; simp only [mem_unitSlabDomain_porousDomain, mem_ofPred_eq, loP, hiP]
        exact forall_congr' fun _ ↦ by split_ifs <;> rfl)
    (by simp [hiP]) ⟨0, fun i ↦ by split_ifs <;> simp⟩ ?_
    (fun _ _ ↦ by rw [unitSlabDomain_unitNormal hd, norm_neg, PiLp.norm_single]; norm_num)
    disjoint_sdiff_self_left disjoint_sdiff_self_left
  ext x; simp only [mem_unitSlabDomain_interface, mem_inter_iff, mem_ofPred_eq]
  refine ⟨fun hx ↦ ⟨fun i ↦ by specialize hx i; split_ifs at hx <;> simp_all,
      fun i ↦ by specialize hx i; dsimp [loP, hiP]; split_ifs at hx ⊢ <;> simp_all⟩,
    fun ⟨hF, hP⟩ i ↦ ?_⟩
  have hPi := hP i; dsimp [loP, hiP] at hPi
  split_ifs with hi
  · simp only [hi, ↓reduceIte, mem_Icc] at hPi; exact le_antisymm hPi.2 (hF i).1
  · exact hF i

/-- Pathological overlapping domain (`fluidDomain = porousDomain = univ`). -/
def overlappingCoupledDomain (d : ℕ) : CoupledDomain d := ⟨univ, univ, univ, ∅, ∅, fun _ ↦ 0⟩

theorem not_isWellPartitioned_overlappingCoupledDomain (d : ℕ) :
    ¬ IsWellPartitioned (overlappingCoupledDomain d) := fun h ↦
  (Set.disjoint_left.mp h.disjoint_domains) (a := (0 : EuclideanSpace ℝ (Fin d))) trivial trivial

/-! ### Physical Parameters, Permeability, Friction Coefficients, and Kinematic Stress -/

/-- Physical parameters for coupled Stokes–Darcy and Navier–Stokes–Darcy flows in `ℝ^d`. -/
@[ext] structure StokesDarcyParams (d : ℕ) where
  /-- Kinematic viscosity $\nu > 0$ of the fluid. -/
  nu : ℝ
  /-- Fluid density $\rho > 0$. -/
  rho : ℝ
  /-- Gravitational acceleration $g > 0$. -/
  g : ℝ
  /-- Specific storage coefficient $S_0 \ge 0$ of the porous medium. -/
  S0 : ℝ
  /-- Hydraulic conductivity tensor $K \in M_{d \times d}(\mathbb{R})$. -/
  K : Matrix (Fin d) (Fin d) ℝ
  /-- Dimensionless Beavers–Joseph slip parameter $\alpha > 0$. -/
  alpha : ℝ
local notation "SDP" => StokesDarcyParams d

/-- Isotropic parameter constructor with hydraulic conductivity tensor `k • 1`. -/
@[simps] def StokesDarcyParams.isotropic (nu rho g S0 k alpha : ℝ) : SDP :=
  ⟨nu, rho, g, S0, k • (1 : Mat), alpha⟩
local notation "isoP" => StokesDarcyParams.isotropic (d := d)
/-- Replace the Beavers–Joseph parameter `alpha` while keeping all other parameters fixed. -/
@[simps] def StokesDarcyParams.withAlpha (P : SDP) (α : ℝ) : SDP := { P with alpha := α }

/-- Physical positivity conditions: `ν, ρ, g, α > 0`, `S0 ≥ 0`, and `K` positive-definite. -/
structure HasPositiveParams (P : SDP) : Prop where
  nu_pos : 0 < P.nu
  rho_pos : 0 < P.rho
  g_pos : 0 < P.g
  S0_nonneg : 0 ≤ P.S0
  alpha_pos : 0 < P.alpha
  K_posDef : P.K.PosDef

theorem hasPositiveParams_iff {P : SDP} : HasPositiveParams P ↔
    0 < P.nu ∧ 0 < P.rho ∧ 0 < P.g ∧ 0 ≤ P.S0 ∧ 0 < P.alpha ∧ P.K.PosDef :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨a, b, c, e, f, g⟩ ↦ ⟨a, b, c, e, f, g⟩⟩

theorem HasPositiveParams.withAlpha {P : SDP} (h : HasPositiveParams P) {α : ℝ} (hα : 0 < α) :
    HasPositiveParams (P.withAlpha α) := ⟨h.nu_pos, h.rho_pos, h.g_pos, h.S0_nonneg, hα, h.K_posDef⟩

private lemma posDef_smul_one_iff (hd : 0 < d) {k : ℝ} : (k • (1 : Mat)).PosDef ↔ 0 < k := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [show k • (1 : Mat) = Matrix.diagonal (fun _ ↦ k) by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply], Matrix.posDef_diagonal_iff]; simp

theorem hasPositiveParams_isotropic_iff (hd : 0 < d) {nu rho g S0 k alpha : ℝ} :
    HasPositiveParams (isoP nu rho g S0 k alpha) ↔
      0 < nu ∧ 0 < rho ∧ 0 < g ∧ 0 ≤ S0 ∧ 0 < alpha ∧ 0 < k := by
  simp only [hasPositiveParams_iff, StokesDarcyParams.isotropic_nu, StokesDarcyParams.isotropic_rho,
    StokesDarcyParams.isotropic_g, StokesDarcyParams.isotropic_S0,
    StokesDarcyParams.isotropic_alpha, StokesDarcyParams.isotropic_K, posDef_smul_one_iff hd]

/-- Intrinsic permeability tensor `Π = (ν / g) • K`. -/
def permeability (P : SDP) : Mat := (P.nu / P.g) • P.K

theorem permeability_def (P : SDP) : permeability P = (P.nu / P.g) • P.K := rfl

@[simp, grind =] theorem permeability_apply (P : SDP) (i j : Fin d) :
    permeability P i j = (P.nu / P.g) * P.K i j := rfl

@[simp, grind =] theorem permeability_withAlpha (P : SDP) (α : ℝ) :
    permeability (P.withAlpha α) = permeability P := rfl

theorem permeability_isotropic (nu rho g S0 k alpha : ℝ) :
    permeability (isoP nu rho g S0 k alpha) = (nu * k / g) • (1 : Mat) := by
  ext i j; simp only [permeability_apply, StokesDarcyParams.isotropic_nu,
    StokesDarcyParams.isotropic_g, StokesDarcyParams.isotropic_K, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]; split_ifs <;> ring

theorem HasPositiveParams.permeability_posDef {P : SDP} (h : HasPositiveParams P) :
    (permeability P).PosDef := h.K_posDef.smul (div_pos h.nu_pos h.g_pos)

private lemma inner_toEuclideanLin_eq_dotProduct (A : Mat) (u v : Euc) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = star (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change star (WithLp.ofLp (A.toEuclideanLin v)) ⬝ᵥ WithLp.ofLp u = _
  simp only [star_trivial, dotProduct_comm]; rfl

theorem HasPositiveParams.trace_permeability_pos (hd : 0 < d) {P : SDP} (h : HasPositiveParams P) :
    0 < (permeability P).trace :=
  Finset.sum_pos (fun _ _ ↦ h.permeability_posDef.diag_pos) ⟨⟨0, hd⟩, Finset.mem_univ _⟩

/-- Trace-averaged Beavers–Joseph friction coefficient `γ_BJ = α ν √d / √(tr Π)`. -/
def beaversJosephFriction (P : SDP) : ℝ :=
  P.alpha * P.nu * Real.sqrt d / Real.sqrt (permeability P).trace

theorem beaversJosephFriction_def (P : SDP) :
    beaversJosephFriction P = P.alpha * P.nu * Real.sqrt d / Real.sqrt (permeability P).trace := rfl

theorem beaversJosephFriction_withAlpha (P : SDP) (α : ℝ) :
    beaversJosephFriction (P.withAlpha α) =
      α * (P.nu * Real.sqrt d / Real.sqrt (permeability P).trace) := by
  simp only [beaversJosephFriction_def, StokesDarcyParams.withAlpha_alpha,
    StokesDarcyParams.withAlpha_nu, permeability_withAlpha]; ring

theorem HasPositiveParams.beaversJosephFriction_pos (hd : 0 < d) {P : SDP}
    (h : HasPositiveParams P) : 0 < beaversJosephFriction P :=
  div_pos (mul_pos (mul_pos h.alpha_pos h.nu_pos) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)))
    (Real.sqrt_pos.mpr (h.trace_permeability_pos hd))

/-- Directional Beavers–Joseph friction coefficient `γ_BJ(τ) = α ν / √⟪τ, Π τ⟫`. -/
def beaversJosephDirectionalFriction (P : SDP) (τ : Euc) : ℝ :=
  P.alpha * P.nu / Real.sqrt ⟪τ, (permeability P).toEuclideanLin τ⟫_ℝ

theorem beaversJosephDirectionalFriction_def (P : SDP) (τ : Euc) :
    beaversJosephDirectionalFriction P τ =
      P.alpha * P.nu / Real.sqrt ⟪τ, (permeability P).toEuclideanLin τ⟫_ℝ := rfl

theorem HasPositiveParams.beaversJosephDirectionalFriction_pos {P : SDP} (h : HasPositiveParams P)
    {τ : Euc} (hτ : τ ≠ 0) : 0 < beaversJosephDirectionalFriction P τ := by
  rw [beaversJosephDirectionalFriction_def, inner_toEuclideanLin_eq_dotProduct]
  exact div_pos (mul_pos h.alpha_pos h.nu_pos) (Real.sqrt_pos.mpr
    ((Matrix.posDef_iff_dotProduct_mulVec.mp h.permeability_posDef).2
      fun h0 ↦ hτ (by ext i; exact congrFun h0 i)))

private lemma nu_div_sqrt_eq {nu g k : ℝ} (hnu : 0 < nu) (hg : 0 < g) (hk : 0 < k) :
    nu / Real.sqrt (nu * k / g) = Real.sqrt (nu * g / k) := by
  rw [div_eq_iff (Real.sqrt_pos.mpr (div_pos (mul_pos hnu hk) hg)).ne',
    ← Real.sqrt_mul (by positivity),
    show nu * g / k * (nu * k / g) = nu ^ 2 by field_simp, Real.sqrt_sq hnu.le]

/-- Closed-form trace-averaged Beavers–Joseph friction for isotropic conductivity `K = k • 1`. -/
theorem beaversJosephFriction_isotropic (hd : 0 < d) {nu rho g S0 k alpha : ℝ} (hnu : 0 < nu)
    (hg : 0 < g) (hk : 0 < k) :
    beaversJosephFriction (isoP nu rho g S0 k alpha) = alpha * Real.sqrt (nu * g / k) := by
  rw [beaversJosephFriction_def, StokesDarcyParams.isotropic_alpha,
    StokesDarcyParams.isotropic_nu, permeability_isotropic]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqd := (Real.sqrt_pos.mpr hd_pos).ne'
  have hsqf := (Real.sqrt_pos.mpr (div_pos (mul_pos hnu hk) hg)).ne'
  rw [show ((nu * k / g) • (1 : Mat)).trace = (d : ℝ) * (nu * k / g) by
      simp [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm],
    Real.sqrt_mul hd_pos.le,
    show alpha * nu * Real.sqrt ↑d / (Real.sqrt ↑d * Real.sqrt (nu * k / g)) =
      alpha * (nu / Real.sqrt (nu * k / g)) by field_simp, nu_div_sqrt_eq hnu hg hk]

/-- Closed-form directional Beavers–Joseph friction along unit `τ` for `K = k • 1`. -/
theorem beaversJosephDirectionalFriction_isotropic {nu rho g S0 k alpha : ℝ} (hnu : 0 < nu)
    (hg : 0 < g) (hk : 0 < k) {τ : Euc} (hτ : ‖τ‖ = 1) :
    beaversJosephDirectionalFriction (isoP nu rho g S0 k alpha) τ =
      alpha * Real.sqrt (nu * g / k) := by
  rw [beaversJosephDirectionalFriction_def, StokesDarcyParams.isotropic_alpha,
    StokesDarcyParams.isotropic_nu, permeability_isotropic, map_smul, LinearMap.smul_apply,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simp only [toLin_one, LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hτ, one_pow, mul_one]; rw [mul_div_assoc, nu_div_sqrt_eq hnu hg hk]

theorem beaversJosephFriction_eq_directional_of_isotropic (hd : 0 < d) {nu rho g S0 k alpha : ℝ}
    (hP : HasPositiveParams (isoP nu rho g S0 k alpha)) {τ : Euc} (hτ : ‖τ‖ = 1) :
    beaversJosephFriction (isoP nu rho g S0 k alpha) =
      beaversJosephDirectionalFriction (isoP nu rho g S0 k alpha) τ := by
  obtain ⟨hnu, _, hg, _, _, hk⟩ := (hasPositiveParams_isotropic_iff hd).mp hP
  rw [beaversJosephFriction_isotropic hd hnu hg hk,
    beaversJosephDirectionalFriction_isotropic hnu hg hk hτ]

/-- Kinematic Newtonian fluid stress tensor `T_k(u, p) = (2 ν) • symmGrad u - p • 1`. -/
def kinematicStress (ν : ℝ) (u : Vec) (p : Sca) (x : Euc) : Mat :=
  (2 * ν) • symmGrad u x - p x • (1 : Mat)

theorem kinematicStress_def (ν : ℝ) (u : Vec) (p : Sca) (x : Euc) :
    kinematicStress ν u p x = (2 * ν) • symmGrad u x - p x • (1 : Mat) := rfl

@[simp, grind =] theorem kinematicStress_apply (ν : ℝ) (u : Vec) (p : Sca) (x : Euc) (i j : Fin d) :
    kinematicStress ν u p x i j = (2 * ν) * symmGrad u x i j - p x * (1 : Mat) i j := rfl

theorem isSymm_kinematicStress (ν : ℝ) (u : Vec) (p : Sca) (x : Euc) :
    (kinematicStress ν u p x).IsSymm :=
  ((isSymm_symmGrad u x).smul (2 * ν)).sub ((Matrix.isSymm_one).smul (p x))

theorem trace_kinematicStress (ν : ℝ) (u : Vec) (p : Sca) (x : Euc) :
    (kinematicStress ν u p x).trace = 2 * ν * spatialDiv u x - (d : ℝ) * p x := by
  rw [kinematicStress_def, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    trace_symmGrad, Matrix.trace_one, smul_eq_mul, smul_eq_mul, Fintype.card_fin]; ring

/-- General stress divergence identity via `two_smul_divMatrix_symmGrad`. -/
theorem divMatrix_kinematicStress (ν : ℝ) {u : Vec} {p : Sca} {x : Euc} (hu : ContDiffAt ℝ 2 u x)
    (hp : DifferentiableAt ℝ p x) : divMatrix (kinematicStress ν u p) x =
      ν • (Δ u x + spatialGrad (spatialDiv u) x) - spatialGrad p x := by
  have hdu : ∀ a b : Fin d, DifferentiableAt ℝ (partialDeriv b (fun y ↦ u y a)) x := fun a b ↦
    (ContDiffAt.partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp x hu)
      (m := 1) (by norm_num) b).differentiableAt (by norm_num)
  have hsd : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ symmGrad u y i j) x := fun i j ↦ by
    rw [show (fun y ↦ symmGrad u y i j) = fun y ↦ (1 / 2 : ℝ) * (partialDeriv j (fun z ↦ u z i) y +
      partialDeriv i (fun z ↦ u z j) y) from funext fun y ↦ symmGrad_apply u y i j]
    exact (differentiableAt_const _).mul ((hdu i j).fun_add (hdu j i))
  ext i; have h2i := congrArg (fun v : Euc ↦ v i) (two_smul_divMatrix_symmGrad hu)
  simp only [PiLp.smul_apply, smul_eq_mul, divMatrix_apply] at h2i
  rw [divMatrix_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← h2i]
  have hterm : ∀ j : Fin d, partialDeriv j (fun y ↦ kinematicStress ν u p y i j) x =
      (2 * ν) * partialDeriv j (fun y ↦ symmGrad u y i j) x -
        (if i = j then partialDeriv j p x else 0) := fun j ↦ by
    rw [show (fun y ↦ kinematicStress ν u p y i j) =
      fun y ↦ (2 * ν) * symmGrad u y i j - p y * (1 : Mat) i j from rfl,
      partialDeriv_sub j ((hsd i j).const_mul (2 * ν)) (hp.mul_const _),
      show partialDeriv j (fun y ↦ (2 * ν) * symmGrad u y i j) x =
        (2 * ν) * partialDeriv j (fun y ↦ symmGrad u y i j) x by
        simpa only [smul_eq_mul] using partialDeriv_const_smul j (2 * ν) (hsd i j)]
    by_cases hij : i = j
    · subst hij; rw [show (fun y ↦ p y * (1 : Mat) i i) = p from funext fun _ ↦ by simp]; simp
    · rw [show (fun y ↦ p y * (1 : Mat) i j) = fun _ ↦ 0 from
        funext fun _ ↦ by simp [Matrix.one_apply_ne hij], partialDeriv_const]; simp [hij]
  simp_rw [hterm]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, spatialGrad_apply]; ring

theorem divMatrix_kinematicStress_of_eventually_div_eq_zero (ν : ℝ) {u : Vec} {p : Sca} {x : Euc}
    (hu : ContDiffAt ℝ 2 u x) (hp : DifferentiableAt ℝ p x) (hdiv : spatialDiv u =ᶠ[𝓝 x] 0) :
    divMatrix (kinematicStress ν u p) x = ν • Δ u x - spatialGrad p x := by
  rw [divMatrix_kinematicStress ν hu hp, show spatialGrad (spatialDiv u) x = 0 by
    ext i; rw [spatialGrad_apply, partialDeriv_congr_nhds i hdiv, partialDeriv_zero]; rfl, add_zero]

theorem divMatrix_kinematicStress_of_isOpen (ν : ℝ) {Ω : Set Euc} (hΩ : IsOpen Ω) {u : Vec}
    {p : Sca} {x : Euc} (hx : x ∈ Ω) (hu : ContDiffAt ℝ 2 u x) (hp : DifferentiableAt ℝ p x)
    (hdiv : ∀ y ∈ Ω, spatialDiv u y = 0) :
    divMatrix (kinematicStress ν u p) x = ν • Δ u x - spatialGrad p x :=
  divMatrix_kinematicStress_of_eventually_div_eq_zero ν hu hp
    (Filter.eventually_of_mem (hΩ.mem_nhds hx) hdiv)

/-! ### Bulk PDE Predicates and Hydraulic Head–Pressure Duality -/

/-- Unsteady incompressible Stokes equations in stress-divergence form on `I × Ω_f`. -/
def SatisfiesUnsteadyStokesOn (P : SDP) (I : Set ℝ) (Ω_f : Set Euc) (u : VecT) (p : ScaT)
    (f_f : VecT) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω_f,
    deriv (fun s ↦ u s x) t - divMatrix (kinematicStress P.nu (u t) (p t)) x = f_f t x ∧
    spatialDiv (u t) x = 0

@[simp, grind =] theorem satisfiesUnsteadyStokesOn_iff {P : SDP} {I : Set ℝ} {Ω_f : Set Euc}
    {u f_f : VecT} {p : ScaT} : SatisfiesUnsteadyStokesOn P I Ω_f u p f_f ↔ ∀ t ∈ I, ∀ x ∈ Ω_f,
      deriv (fun s ↦ u s x) t - divMatrix (kinematicStress P.nu (u t) (p t)) x = f_f t x ∧
      spatialDiv (u t) x = 0 := .rfl

/-- Unsteady incompressible Navier–Stokes equations in stress-divergence form on `I × Ω_f`. -/
def SatisfiesUnsteadyNavierStokesOn (P : SDP) (I : Set ℝ) (Ω_f : Set Euc) (u : VecT) (p : ScaT)
    (f_f : VecT) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω_f, deriv (fun s ↦ u s x) t + directionalConvection (u t) (u t) x -
    divMatrix (kinematicStress P.nu (u t) (p t)) x = f_f t x ∧ spatialDiv (u t) x = 0

@[simp, grind =] theorem satisfiesUnsteadyNavierStokesOn_iff {P : SDP} {I : Set ℝ} {Ω_f : Set Euc}
    {u f_f : VecT} {p : ScaT} : SatisfiesUnsteadyNavierStokesOn P I Ω_f u p f_f ↔
      ∀ t ∈ I, ∀ x ∈ Ω_f, deriv (fun s ↦ u s x) t + directionalConvection (u t) (u t) x -
        divMatrix (kinematicStress P.nu (u t) (p t)) x = f_f t x ∧ spatialDiv (u t) x = 0 := .rfl

/-- Darcy's law on `I × Ω_p`: `u_D = -K ∇ φ`. -/
def SatisfiesDarcyLawOn (P : SDP) (I : Set ℝ) (Ω_p : Set Euc) (u_D : VecT) (φ : ScaT) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω_p, u_D t x = -(P.K.toEuclideanLin (spatialGrad (φ t) x))

@[simp, grind =] theorem satisfiesDarcyLawOn_iff {P : SDP} {I : Set ℝ} {Ω_p : Set Euc} {u_D : VecT}
    {φ : ScaT} : SatisfiesDarcyLawOn P I Ω_p u_D φ ↔
      ∀ t ∈ I, ∀ x ∈ Ω_p, u_D t x = -(P.K.toEuclideanLin (spatialGrad (φ t) x)) := .rfl

/-- Darcy mass conservation on `I × Ω_p`: `S_0 ∂_t φ + div u_D = f_p`. -/
def SatisfiesDarcyConservationOn (P : SDP) (I : Set ℝ) (Ω_p : Set Euc) (φ : ScaT) (u_D : VecT)
    (f_p : ScaT) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω_p, P.S0 * deriv (fun s ↦ φ s x) t + spatialDiv (u_D t) x = f_p t x

@[simp, grind =] theorem satisfiesDarcyConservationOn_iff {P : SDP} {I : Set ℝ} {Ω_p : Set Euc}
    {φ f_p : ScaT} {u_D : VecT} : SatisfiesDarcyConservationOn P I Ω_p φ u_D f_p ↔
      ∀ t ∈ I, ∀ x ∈ Ω_p, P.S0 * deriv (fun s ↦ φ s x) t + spatialDiv (u_D t) x = f_p t x := .rfl

/-- Second-order parabolic Darcy equation on `I × Ω_p`: `S_0 ∂_t φ - div(K ∇ φ) = f_p`. -/
def SatisfiesParabolicDarcyOn (P : SDP) (I : Set ℝ) (Ω_p : Set Euc) (φ f_p : ScaT) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω_p, P.S0 * deriv (fun s ↦ φ s x) t -
    spatialDiv (fun y ↦ P.K.toEuclideanLin (spatialGrad (φ t) y)) x = f_p t x

@[simp, grind =] theorem satisfiesParabolicDarcyOn_iff {P : SDP} {I : Set ℝ} {Ω_p : Set Euc}
    {φ f_p : ScaT} : SatisfiesParabolicDarcyOn P I Ω_p φ f_p ↔
      ∀ t ∈ I, ∀ x ∈ Ω_p, P.S0 * deriv (fun s ↦ φ s x) t -
        spatialDiv (fun y ↦ P.K.toEuclideanLin (spatialGrad (φ t) y)) x = f_p t x := .rfl

private lemma spatialDiv_neg (v : Vec) (x : Euc) :
    spatialDiv (fun y ↦ -v y) x = -spatialDiv v x := by
  rw [spatialDiv_apply, spatialDiv_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ partialDeriv_neg i (fun y ↦ v y i) x

private lemma spatialDiv_congr_nhds {u v : Vec} {x : Euc} (h : u =ᶠ[𝓝 x] v) :
    spatialDiv u x = spatialDiv v x := by
  rw [spatialDiv_apply, spatialDiv_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    partialDeriv_congr_nhds i (h.mono fun _ hy ↦ congrArg (fun w : Euc ↦ w i) hy)

theorem satisfiesDarcyConservationOn_iff_parabolic (P : SDP) (I : Set ℝ) (Ω_p : Set Euc)
    (φ f_p : ScaT) : SatisfiesDarcyConservationOn P I Ω_p φ
        (fun t x ↦ -(P.K.toEuclideanLin (spatialGrad (φ t) x))) f_p ↔
      SatisfiesParabolicDarcyOn P I Ω_p φ f_p := by
  simp only [satisfiesDarcyConservationOn_iff, satisfiesParabolicDarcyOn_iff, spatialDiv_neg,
    sub_eq_add_neg]

theorem satisfiesDarcyConservationOn_iff_parabolic_of_darcyLaw {P : SDP} {I : Set ℝ}
    {Ω_p : Set Euc} (hΩ : IsOpen Ω_p) {φ f_p : ScaT} {u_D : VecT}
    (hlaw : SatisfiesDarcyLawOn P I Ω_p u_D φ) :
    SatisfiesDarcyConservationOn P I Ω_p φ u_D f_p ↔ SatisfiesParabolicDarcyOn P I Ω_p φ f_p := by
  simp only [satisfiesDarcyConservationOn_iff, satisfiesParabolicDarcyOn_iff]
  refine forall₂_congr fun t ht ↦ forall₂_congr fun x hx ↦ ?_
  rw [spatialDiv_congr_nhds (Filter.eventually_of_mem (hΩ.mem_nhds hx) (hlaw t ht)),
    spatialDiv_neg, sub_eq_add_neg]

theorem satisfiesParabolicDarcyOn_isotropic_iff {nu rho g S0 k alpha : ℝ} {I : Set ℝ}
    {Ω_p : Set Euc} {φ f_p : ScaT} (hφ : ∀ t ∈ I, ∀ x ∈ Ω_p, ContDiffAt ℝ 2 (φ t) x) :
    SatisfiesParabolicDarcyOn (isoP nu rho g S0 k alpha) I Ω_p φ f_p ↔
      ∀ t ∈ I, ∀ x ∈ Ω_p, S0 * deriv (fun s ↦ φ s x) t - k * Δ (φ t) x = f_p t x := by
  simp only [satisfiesParabolicDarcyOn_iff, StokesDarcyParams.isotropic_S0,
    StokesDarcyParams.isotropic_K]
  refine forall₂_congr fun t ht ↦ forall₂_congr fun x hx ↦ ?_
  rw [show (fun y ↦ (k • (1 : Mat)).toEuclideanLin (spatialGrad (φ t) y)) =
      fun y ↦ k • spatialGrad (φ t) y from funext fun y ↦ by
        rw [map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal]; simp,
    show spatialDiv (fun y ↦ k • spatialGrad (φ t) y) x = k * Δ (φ t) x by
      rw [spatialDiv_apply, ← spatialDiv_spatialGrad (hφ t ht x hx), spatialDiv_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simpa [PiLp.smul_apply, smul_eq_mul] using partialDeriv_const_smul i k
          ((ContDiffAt.partialDeriv (hφ t ht x hx) (m := 1) (by norm_num) i).differentiableAt
            (by norm_num))]

/-- Hydraulic head recovered from elevation `z` and dynamic pressure `p_D`: `z + p_D / (ρ g)`. -/
def hydraulicHead (z p_D : Sca) (ρ g : ℝ) (x : Euc) : ℝ := z x + p_D x / (ρ * g)

theorem hydraulicHead_def (z p_D : Sca) (ρ g : ℝ) (x : Euc) :
    hydraulicHead z p_D ρ g x = z x + p_D x / (ρ * g) := rfl

/-- Dynamic pressure recovered from elevation `z` and hydraulic head `φ`: `ρ g (φ - z)`. -/
def dynamicPressureFromHead (z φ : Sca) (ρ g : ℝ) (x : Euc) : ℝ := ρ * g * (φ x - z x)

theorem dynamicPressureFromHead_def (z φ : Sca) (ρ g : ℝ) (x : Euc) :
    dynamicPressureFromHead z φ ρ g x = ρ * g * (φ x - z x) := rfl

theorem hydraulicHead_dynamicPressureFromHead (z φ : Sca) {ρ g : ℝ} (hρ : ρ ≠ 0) (hg : g ≠ 0)
    (x : Euc) : hydraulicHead z (dynamicPressureFromHead z φ ρ g) ρ g x = φ x := by
  rw [hydraulicHead_def, dynamicPressureFromHead_def]; field_simp; ring

theorem dynamicPressureFromHead_hydraulicHead (z p_D : Sca) {ρ g : ℝ} (hρ : ρ ≠ 0) (hg : g ≠ 0)
    (x : Euc) : dynamicPressureFromHead z (hydraulicHead z p_D ρ g) ρ g x = p_D x := by
  rw [dynamicPressureFromHead_def, hydraulicHead_def]; field_simp; ring

theorem hydraulicHead_eq_iff_dynamicPressure_eq {z φ p_D : Sca} {ρ g : ℝ} (hρ : ρ ≠ 0)
    (hg : g ≠ 0) (x : Euc) :
    φ x = hydraulicHead z p_D ρ g x ↔ p_D x = dynamicPressureFromHead z φ ρ g x := by
  rw [hydraulicHead_def, dynamicPressureFromHead_def]
  constructor <;> (intro h; rw [h]; field_simp; ring)

private lemma stress_sub_iff_laplacian {ν : ℝ} {Ω_f : Set Euc} (hΩ : IsOpen Ω_f) {u a f : Vec}
    {p : Sca} (hu : ∀ x ∈ Ω_f, ContDiffAt ℝ 2 u x) (hp : ∀ x ∈ Ω_f, DifferentiableAt ℝ p x) :
    (∀ x ∈ Ω_f, a x - divMatrix (kinematicStress ν u p) x = f x ∧ spatialDiv u x = 0) ↔
      (∀ x ∈ Ω_f, a x - ν • Δ u x + spatialGrad p x = f x ∧ spatialDiv u x = 0) := by
  constructor <;> intro h x hx <;>
    have hdiv : ∀ y ∈ Ω_f, spatialDiv u y = 0 := fun y hy ↦ (h y hy).2
  · have hm := (h x hx).1; refine ⟨?_, hdiv x hx⟩
    rwa [divMatrix_kinematicStress_of_isOpen ν hΩ hx (hu x hx) (hp x hx) hdiv,
      sub_sub_eq_add_sub, add_sub_right_comm] at hm
  · refine ⟨?_, hdiv x hx⟩
    rw [divMatrix_kinematicStress_of_isOpen ν hΩ hx (hu x hx) (hp x hx) hdiv,
      sub_sub_eq_add_sub, add_sub_right_comm]; exact (h x hx).1

theorem satisfiesUnsteadyStokesOn_iff_laplacian {P : SDP} {I : Set ℝ} {Ω_f : Set Euc}
    (hΩ : IsOpen Ω_f) {u f_f : VecT} {p : ScaT} (hu : ∀ t ∈ I, ∀ x ∈ Ω_f, ContDiffAt ℝ 2 (u t) x)
    (hp : ∀ t ∈ I, ∀ x ∈ Ω_f, DifferentiableAt ℝ (p t) x) :
    SatisfiesUnsteadyStokesOn P I Ω_f u p f_f ↔ ∀ t ∈ I, ∀ x ∈ Ω_f,
      deriv (fun s ↦ u s x) t - P.nu • Δ (u t) x + spatialGrad (p t) x = f_f t x ∧
      spatialDiv (u t) x = 0 :=
  forall₂_congr fun t ht ↦ stress_sub_iff_laplacian hΩ (hu t ht) (hp t ht)

theorem satisfiesUnsteadyNavierStokesOn_iff_laplacian {P : SDP} {I : Set ℝ} {Ω_f : Set Euc}
    (hΩ : IsOpen Ω_f) {u f_f : VecT} {p : ScaT} (hu : ∀ t ∈ I, ∀ x ∈ Ω_f, ContDiffAt ℝ 2 (u t) x)
    (hp : ∀ t ∈ I, ∀ x ∈ Ω_f, DifferentiableAt ℝ (p t) x) :
    SatisfiesUnsteadyNavierStokesOn P I Ω_f u p f_f ↔ ∀ t ∈ I, ∀ x ∈ Ω_f,
      deriv (fun s ↦ u s x) t + directionalConvection (u t) (u t) x -
        P.nu • Δ (u t) x + spatialGrad (p t) x = f_f t x ∧ spatialDiv (u t) x = 0 :=
  forall₂_congr fun t ht ↦ stress_sub_iff_laplacian hΩ (hu t ht) (hp t ht)

/-- Bridge from `SatisfiesUnsteadyNavierStokesOn` to `IsClassicalNavierStokesOn`. -/
theorem isClassicalNavierStokesOn_of_satisfiesUnsteadyNavierStokesOn {P : SDP} {I : Set ℝ}
    {Ω_f : Set Euc} (hΩ : IsOpen Ω_f) {u f_f : VecT} {p : ScaT}
    (hu_cd : ∀ t ∈ I, ContDiffOn ℝ 2 (u t) Ω_f) (hp_diff : ∀ t ∈ I, DifferentiableOn ℝ (p t) Ω_f)
    (hu_t : ∀ t ∈ I, ∀ x ∈ Ω_f, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hns : SatisfiesUnsteadyNavierStokesOn P I Ω_f u p f_f) :
    IsClassicalNavierStokesOn P.nu (Function.uncurry f_f) I Ω_f
      (Function.uncurry u) (Function.uncurry p) := by
  have hlap := (satisfiesUnsteadyNavierStokesOn_iff_laplacian hΩ
    (fun t ht x hx ↦ (hu_cd t ht).contDiffAt (hΩ.mem_nhds hx))
    (fun t ht x hx ↦ (hp_diff t ht).differentiableAt (hΩ.mem_nhds hx))).mp hns
  intro t ht; have hu_diff := (hu_cd t ht).differentiableOn (by norm_num)
  refine ⟨hu_cd t ht, ⟨hu_diff, fun x hx ↦ ?_⟩, hp_diff t ht, fun x hx ↦ ⟨hu_t t ht x hx, ?_⟩⟩
  · change pointwiseDiv (u t) x = 0
    rw [pointwiseDiv_apply, ← spatialDiv_eq_trace_fderiv (hu_diff.differentiableAt
      (hΩ.mem_nhds hx))]; exact (hlap t ht x hx).2
  · have hm := (hlap t ht x hx).1; rwa [spatialGrad_eq_gradient] at hm

/-! ### Interface Transmission Conditions and High-Friction Limit -/

local notation "trac(" ν ", " u ", " p ", " x ", " n ")" =>
  Matrix.toEuclideanLin (kinematicStress ν u p x) n

private lemma inner_add_neg_eq_zero_iff (u_S u_D n_S : Euc) :
    ⟪u_S, n_S⟫_ℝ + ⟪u_D, -n_S⟫_ℝ = 0 ↔ ⟪u_S, n_S⟫_ℝ = ⟪u_D, n_S⟫_ℝ := by
  rw [inner_neg_right, ← sub_eq_add_neg, sub_eq_zero]

/-- Normal flux continuity across `Γ`: `⟪u_S, n_S⟫ + ⟪u_D, n_D⟫ = 0` (`n_D = -n_S`). -/
def SatisfiesNormalFluxContinuity (Ω : CDom) (u_S u_D : Vec) : Prop :=
  ∀ x ∈ Ω.interface, ⟪u_S x, Ω.unitNormal x⟫_ℝ + ⟪u_D x, Ω.porousUnitNormal x⟫_ℝ = 0

@[simp, grind =] theorem satisfiesNormalFluxContinuity_iff {Ω : CDom} {u_S u_D : Vec} :
    SatisfiesNormalFluxContinuity Ω u_S u_D ↔
      ∀ x ∈ Ω.interface, ⟪u_S x, Ω.unitNormal x⟫_ℝ + ⟪u_D x, -Ω.unitNormal x⟫_ℝ = 0 := .rfl

/-- Balance of normal stress on `Γ` with elevation head `z`. -/
def SatisfiesNormalStressBalance (Ω : CDom) (P : SDP) (z : Sca) (u_S : Vec) (p_S φ : Sca) : Prop :=
  ∀ x ∈ Ω.interface, -⟪Ω.unitNormal x, trac(P.nu, u_S, p_S, x, Ω.unitNormal x)⟫_ℝ =
    P.g * (φ x - z x)

@[simp, grind =] theorem satisfiesNormalStressBalance_iff {Ω : CDom} {P : SDP} {z p_S φ : Sca}
    {u_S : Vec} : SatisfiesNormalStressBalance Ω P z u_S p_S φ ↔ ∀ x ∈ Ω.interface,
      -⟪Ω.unitNormal x, trac(P.nu, u_S, p_S, x, Ω.unitNormal x)⟫_ℝ = P.g * (φ x - z x) := .rfl

/-- Full Beavers–Joseph tangential slip condition on `Γ`. -/
def SatisfiesBeaversJoseph (Ω : CDom) (P : SDP) (u_S u_D : Vec) (p_S : Sca) : Prop :=
  ∀ x ∈ Ω.interface, ∀ τ : Euc, ⟪τ, Ω.unitNormal x⟫_ℝ = 0 → ‖τ‖ = 1 →
    -⟪τ, trac(P.nu, u_S, p_S, x, Ω.unitNormal x)⟫_ℝ = beaversJosephFriction P * ⟪τ, u_S x - u_D x⟫_ℝ

@[simp, grind =] theorem satisfiesBeaversJoseph_iff {Ω : CDom} {P : SDP} {u_S u_D : Vec}
    {p_S : Sca} : SatisfiesBeaversJoseph Ω P u_S u_D p_S ↔
      ∀ x ∈ Ω.interface, ∀ τ : Euc, ⟪τ, Ω.unitNormal x⟫_ℝ = 0 → ‖τ‖ = 1 →
        -⟪τ, trac(P.nu, u_S, p_S, x, Ω.unitNormal x)⟫_ℝ =
          beaversJosephFriction P * ⟪τ, u_S x - u_D x⟫_ℝ := .rfl

/-- Beavers–Joseph–Saffman tangential slip condition on `Γ` (dropping `u_D`). -/
def SatisfiesBeaversJosephSaffman (Ω : CDom) (P : SDP) (u_S : Vec) (p_S : Sca) : Prop :=
  ∀ x ∈ Ω.interface, ∀ τ : Euc, ⟪τ, Ω.unitNormal x⟫_ℝ = 0 → ‖τ‖ = 1 →
    -⟪τ, trac(P.nu, u_S, p_S, x, Ω.unitNormal x)⟫_ℝ = beaversJosephFriction P * ⟪τ, u_S x⟫_ℝ

@[simp, grind =] theorem satisfiesBeaversJosephSaffman_iff {Ω : CDom} {P : SDP} {u_S : Vec}
    {p_S : Sca} : SatisfiesBeaversJosephSaffman Ω P u_S p_S ↔
      ∀ x ∈ Ω.interface, ∀ τ : Euc, ⟪τ, Ω.unitNormal x⟫_ℝ = 0 → ‖τ‖ = 1 →
        -⟪τ, trac(P.nu, u_S, p_S, x, Ω.unitNormal x)⟫_ℝ =
          beaversJosephFriction P * ⟪τ, u_S x⟫_ℝ := .rfl

/-- Simplified Beavers–Joseph condition (no-slip tangential limit): `⟪τ, u_S⟫ = 0` on `Γ`. -/
def SatisfiesSimplifiedBeaversJoseph (Ω : CDom) (u_S : Vec) : Prop :=
  ∀ x ∈ Ω.interface, ∀ τ : Euc, ⟪τ, Ω.unitNormal x⟫_ℝ = 0 → ‖τ‖ = 1 → ⟪τ, u_S x⟫_ℝ = 0

@[simp, grind =] theorem satisfiesSimplifiedBeaversJoseph_iff {Ω : CDom} {u_S : Vec} :
    SatisfiesSimplifiedBeaversJoseph Ω u_S ↔
      ∀ x ∈ Ω.interface, ∀ τ : Euc, ⟪τ, Ω.unitNormal x⟫_ℝ = 0 → ‖τ‖ = 1 → ⟪τ, u_S x⟫_ℝ = 0 := .rfl

/-- Exterior Dirichlet boundary conditions on `Γ_f` and `Γ_p` over `I`. -/
def SatisfiesExteriorDirichletOn (Ω : CDom) (I : Set ℝ) (u_S : VecT) (φ : ScaT) (g_S : VecT)
    (g_D : ScaT) : Prop :=
  ∀ t ∈ I, (∀ x ∈ Ω.fluidExterior, u_S t x = g_S t x) ∧ (∀ x ∈ Ω.porousExterior, φ t x = g_D t x)

@[simp, grind =] theorem satisfiesExteriorDirichletOn_iff {Ω : CDom} {I : Set ℝ} {u_S g_S : VecT}
    {φ g_D : ScaT} : SatisfiesExteriorDirichletOn Ω I u_S φ g_S g_D ↔
      ∀ t ∈ I, (∀ x ∈ Ω.fluidExterior, u_S t x = g_S t x) ∧
        (∀ x ∈ Ω.porousExterior, φ t x = g_D t x) := .rfl

theorem satisfiesExteriorDirichletOn_self (Ω : CDom) (I : Set ℝ) (u_S : VecT) (φ : ScaT) :
    SatisfiesExteriorDirichletOn Ω I u_S φ u_S φ := fun _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem satisfiesNormalFluxContinuity_iff_eq {Ω : CDom} {u_S u_D : Vec} :
    SatisfiesNormalFluxContinuity Ω u_S u_D ↔
      ∀ x ∈ Ω.interface, ⟪u_S x, Ω.unitNormal x⟫_ℝ = ⟪u_D x, Ω.unitNormal x⟫_ℝ := by
  simp only [satisfiesNormalFluxContinuity_iff, inner_add_neg_eq_zero_iff]

theorem satisfiesNormalStressBalance_zero_elevation_iff {Ω : CDom} {P : SDP} {u_S : Vec}
    {p_S φ : Sca} : SatisfiesNormalStressBalance Ω P 0 u_S p_S φ ↔ ∀ x ∈ Ω.interface,
      -⟪Ω.unitNormal x, trac(P.nu, u_S, p_S, x, Ω.unitNormal x)⟫_ℝ = P.g * φ x := by
  simp [satisfiesNormalStressBalance_iff]

theorem satisfiesNormalStressBalance_hydraulicHead_iff {Ω : CDom} {P : SDP} (hρ : P.rho ≠ 0)
    (hg : P.g ≠ 0) {z p_D p_S : Sca} {u_S : Vec} :
    SatisfiesNormalStressBalance Ω P z u_S p_S (hydraulicHead z p_D P.rho P.g) ↔
      ∀ x ∈ Ω.interface,
        -⟪Ω.unitNormal x, trac(P.nu, u_S, p_S, x, Ω.unitNormal x)⟫_ℝ = p_D x / P.rho := by
  simp only [satisfiesNormalStressBalance_iff, hydraulicHead_def]
  exact forall₂_congr fun x _ ↦ by
    rw [show P.g * (z x + p_D x / (P.rho * P.g) - z x) = p_D x / P.rho by field_simp; ring]

theorem satisfiesBeaversJosephSaffman_iff_zero_darcy {Ω : CDom} {P : SDP} {u_S : Vec} {p_S : Sca} :
    SatisfiesBeaversJosephSaffman Ω P u_S p_S ↔ SatisfiesBeaversJoseph Ω P u_S 0 p_S := by
  simp [satisfiesBeaversJosephSaffman_iff, satisfiesBeaversJoseph_iff]

theorem satisfiesBeaversJoseph_iff_saffman_of_tangent_darcy_zero {Ω : CDom} {P : SDP}
    {u_S u_D : Vec} {p_S : Sca}
    (htan : ∀ x ∈ Ω.interface, ∀ τ : Euc, ⟪τ, Ω.unitNormal x⟫_ℝ = 0 → ‖τ‖ = 1 →
      ⟪τ, u_D x⟫_ℝ = 0) :
    SatisfiesBeaversJoseph Ω P u_S u_D p_S ↔ SatisfiesBeaversJosephSaffman Ω P u_S p_S := by
  simp only [satisfiesBeaversJoseph_iff, satisfiesBeaversJosephSaffman_iff]
  refine forall₂_congr fun x hx ↦ forall_congr' fun τ ↦
    imp_congr_right fun horth ↦ imp_congr_right fun hnorm ↦ ?_
  rw [inner_sub_right, htan x hx τ horth hnorm, sub_zero]

/-- Quantitative tangential slip bound under Beavers–Joseph: `|⟪τ, u_S - u_D⟫| ≤ M / γ_BJ`. -/
theorem abs_inner_tangent_sub_le_of_beaversJoseph (hd : 0 < d) {Ω : CDom} {P : SDP}
    (hP : HasPositiveParams P) {u_S u_D : Vec} {p_S : Sca}
    (hbj : SatisfiesBeaversJoseph Ω P u_S u_D p_S) {x : Euc} (hx : x ∈ Ω.interface) {τ : Euc}
    (horth : ⟪τ, Ω.unitNormal x⟫_ℝ = 0) (hnorm : ‖τ‖ = 1) {M : ℝ}
    (hM : |⟪τ, trac(P.nu, u_S, p_S, x, Ω.unitNormal x)⟫_ℝ| ≤ M) :
    |⟪τ, u_S x - u_D x⟫_ℝ| ≤ M / beaversJosephFriction P := by
  have hγ := hP.beaversJosephFriction_pos hd
  rw [le_div_iff₀' hγ, ← abs_of_pos hγ, ← abs_mul, ← hbj x hx τ horth hnorm, abs_neg]; exact hM

/-- High-friction asymptotic limit (`α → +∞`) driving relative tangential slip to `0`. -/
theorem tendsto_inner_tangent_sub_zero_of_beaversJoseph {ι : Type*} {l : Filter ι} (hd : 0 < d)
    {Ω : CDom} {P : SDP} (hP : HasPositiveParams P) {α : ι → ℝ} (hα : Tendsto α l atTop)
    {u_S u_D : ι → Vec} {p_S : ι → Sca}
    (hbj : ∀ᶠ i in l, SatisfiesBeaversJoseph Ω (P.withAlpha (α i)) (u_S i) (u_D i) (p_S i))
    {x : Euc} (hx : x ∈ Ω.interface) {τ : Euc} (horth : ⟪τ, Ω.unitNormal x⟫_ℝ = 0)
    (hnorm : ‖τ‖ = 1) {M : ℝ}
    (hM : ∀ᶠ i in l, |⟪τ, trac(P.nu, u_S i, p_S i, x, Ω.unitNormal x)⟫_ℝ| ≤ M) :
    Tendsto (fun i ↦ ⟪τ, u_S i x - u_D i x⟫_ℝ) l (𝓝 0) := by
  have hfric : Tendsto (fun i ↦ beaversJosephFriction (P.withAlpha (α i))) l atTop := by
    simp_rw [beaversJosephFriction_withAlpha]
    exact Tendsto.atTop_mul_const (div_pos (mul_pos hP.nu_pos (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr hd))) (Real.sqrt_pos.mpr (hP.trace_permeability_pos hd))) hα
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := M)).div_atTop hfric)
  filter_upwards [hbj, hM, hα.eventually (eventually_gt_atTop (0 : ℝ))] with i hbj_i hM_i hα_i
  rw [Real.norm_eq_abs]
  exact abs_inner_tangent_sub_le_of_beaversJoseph hd (hP.withAlpha hα_i) hbj_i hx horth hnorm hM_i

/-- High-friction asymptotic limit (`α → +∞`) for the Beavers–Joseph–Saffman law. -/
theorem tendsto_inner_tangent_stokes_zero_of_beaversJosephSaffman {ι : Type*} {l : Filter ι}
    (hd : 0 < d) {Ω : CDom} {P : SDP} (hP : HasPositiveParams P) {α : ι → ℝ}
    (hα : Tendsto α l atTop) {u_S : ι → Vec} {p_S : ι → Sca}
    (hbjs : ∀ᶠ i in l, SatisfiesBeaversJosephSaffman Ω (P.withAlpha (α i)) (u_S i) (p_S i))
    {x : Euc} (hx : x ∈ Ω.interface) {τ : Euc} (horth : ⟪τ, Ω.unitNormal x⟫_ℝ = 0)
    (hnorm : ‖τ‖ = 1) {M : ℝ}
    (hM : ∀ᶠ i in l, |⟪τ, trac(P.nu, u_S i, p_S i, x, Ω.unitNormal x)⟫_ℝ| ≤ M) :
    Tendsto (fun i ↦ ⟪τ, u_S i x⟫_ℝ) l (𝓝 0) := by
  simpa using tendsto_inner_tangent_sub_zero_of_beaversJoseph hd hP hα
    (hbjs.mono fun _ hi ↦ satisfiesBeaversJosephSaffman_iff_zero_darcy.mp hi) hx horth hnorm hM

/-! ### Coupled Energy Dissipation Densities and Monotone Decay -/

/-- Pointwise viscous dissipation density `2 ν ‖symmGrad u x‖_F²`. -/
def viscousDissipationDensity (ν : ℝ) (u : Vec) (x : Euc) : ℝ :=
  2 * ν * ∑ i : Fin d, ∑ j : Fin d, (symmGrad u x i j) ^ 2

theorem viscousDissipationDensity_def (ν : ℝ) (u : Vec) (x : Euc) :
    viscousDissipationDensity ν u x = 2 * ν * ∑ i, ∑ j, (symmGrad u x i j) ^ 2 := rfl

theorem viscousDissipationDensity_nonneg {ν : ℝ} (hν : 0 ≤ ν) (u : Vec) (x : Euc) :
    0 ≤ viscousDissipationDensity ν u x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem viscousDissipationDensity_pos {ν : ℝ} (hν : 0 < ν) {u : Vec} {x : Euc}
    (hne : symmGrad u x ≠ 0) : 0 < viscousDissipationDensity ν u x := by
  have ⟨i, j, hij⟩ : ∃ i j : Fin d, symmGrad u x i j ≠ 0 := by
    by_contra h; push Not at h; exact hne (Matrix.ext fun i j ↦ h i j)
  exact mul_pos (by positivity) (Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hij⟩⟩)

/-- Pointwise Darcy dissipation density `g ⟪∇ φ, K ∇ φ⟫`. -/
def darcyDissipationDensity (P : SDP) (φ : Sca) (x : Euc) : ℝ :=
  P.g * ⟪spatialGrad φ x, P.K.toEuclideanLin (spatialGrad φ x)⟫_ℝ

theorem darcyDissipationDensity_def (P : SDP) (φ : Sca) (x : Euc) :
    darcyDissipationDensity P φ x =
      P.g * ⟪spatialGrad φ x, P.K.toEuclideanLin (spatialGrad φ x)⟫_ℝ := rfl

theorem darcyDissipationDensity_nonneg {P : SDP} (hP : HasPositiveParams P) (φ : Sca) (x : Euc) :
    0 ≤ darcyDissipationDensity P φ x := by
  rw [darcyDissipationDensity_def, inner_toEuclideanLin_eq_dotProduct]
  exact mul_nonneg hP.g_pos.le
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hP.K_posDef.posSemidef).2 _)

theorem darcyDissipationDensity_pos {P : SDP} (hP : HasPositiveParams P) {φ : Sca} {x : Euc}
    (hne : spatialGrad φ x ≠ 0) : 0 < darcyDissipationDensity P φ x := by
  rw [darcyDissipationDensity_def, inner_toEuclideanLin_eq_dotProduct]
  exact mul_pos hP.g_pos ((Matrix.posDef_iff_dotProduct_mulVec.mp hP.K_posDef).2
    fun h0 ↦ hne (by ext i; exact congrFun h0 i))

/-- Pointwise Beavers–Joseph interface slip dissipation density `γ_BJ ⟪τ, u_S - u_D⟫²`. -/
def interfaceDissipationDensity (P : SDP) (u_S u_D : Vec) (τ x : Euc) : ℝ :=
  beaversJosephFriction P * ⟪τ, u_S x - u_D x⟫_ℝ ^ 2

theorem interfaceDissipationDensity_def (P : SDP) (u_S u_D : Vec) (τ x : Euc) :
    interfaceDissipationDensity P u_S u_D τ x =
      beaversJosephFriction P * ⟪τ, u_S x - u_D x⟫_ℝ ^ 2 := rfl

theorem interfaceDissipationDensity_nonneg (hd : 0 < d) {P : SDP} (hP : HasPositiveParams P)
    (u_S u_D : Vec) (τ x : Euc) : 0 ≤ interfaceDissipationDensity P u_S u_D τ x :=
  mul_nonneg (hP.beaversJosephFriction_pos hd).le (sq_nonneg _)

theorem interfaceDissipationDensity_pos (hd : 0 < d) {P : SDP} (hP : HasPositiveParams P)
    {u_S u_D : Vec} {τ x : Euc} (hne : ⟪τ, u_S x - u_D x⟫_ℝ ≠ 0) :
    0 < interfaceDissipationDensity P u_S u_D τ x :=
  mul_pos (hP.beaversJosephFriction_pos hd) (sq_pos_of_ne_zero hne)

theorem interface_traction_power_eq_dissipation {Ω : CDom} {P : SDP} {u_S u_D : Vec} {p_S : Sca}
    (hbj : SatisfiesBeaversJoseph Ω P u_S u_D p_S) {x : Euc} (hx : x ∈ Ω.interface) {τ : Euc}
    (horth : ⟪τ, Ω.unitNormal x⟫_ℝ = 0) (hnorm : ‖τ‖ = 1) :
    -⟪τ, trac(P.nu, u_S, p_S, x, Ω.unitNormal x)⟫_ℝ * ⟪τ, u_S x - u_D x⟫_ℝ =
      interfaceDissipationDensity P u_S u_D τ x := by
  rw [hbj x hx τ horth hnorm, interfaceDissipationDensity_def]; ring

/-- Monotone energy decay: continuous `E` on `[t₁, t₂]` with `E'(t) = -D(t) ≤ 0` on `(t₁, t₂)`. -/
theorem energy_le_of_hasDerivAt_neg {E D : ℝ → ℝ} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (hcont : ContinuousOn E (Icc t₁ t₂)) (hderiv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt E (-D t) t)
    (hD : ∀ t ∈ Ioo t₁ t₂, 0 ≤ D t) : E t₂ ≤ E t₁ := by
  have hint : ∀ t ∈ interior (Icc t₁ t₂), t ∈ Ioo t₁ t₂ := fun _ ht ↦ by rwa [interior_Icc] at ht
  exact (antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂) hcont
    (fun t ht ↦ (hderiv t (hint t ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hderiv t (hint t ht)).deriv]; exact neg_nonpos.mpr (hD t (hint t ht))))
    (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle

theorem energy_le_of_dissipative_balance {E D_v D_d D_i : ℝ → ℝ} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (hcont : ContinuousOn E (Icc t₁ t₂))
    (hderiv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt E (-(D_v t + D_d t + D_i t)) t)
    (hv : ∀ t ∈ Ioo t₁ t₂, 0 ≤ D_v t) (hd : ∀ t ∈ Ioo t₁ t₂, 0 ≤ D_d t)
    (hi : ∀ t ∈ Ioo t₁ t₂, 0 ≤ D_i t) : E t₂ ≤ E t₁ :=
  energy_le_of_hasDerivAt_neg hle hcont hderiv fun t ht ↦
    add_nonneg (add_nonneg (hv t ht) (hd t ht)) (hi t ht)

/-! ### Non-Vacuity, Hydrostatic Equilibrium, and Decaying Stokes–Darcy Witnesses -/

section Witnesses
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
local notation "Ω0" => planarSlabDomain 0 1 (-1) 1
local notation "P0" => StokesDarcyParams.isotropic (d := 2) 1 1 1 1 1 1

theorem isWellPartitioned_planarSlabDomain_unit : IsWellPartitioned Ω0 :=
  isWellPartitioned_planarSlabDomain (by norm_num) (by norm_num) (by norm_num)

theorem isWellPartitioned_unitSlabDomain_three : IsWellPartitioned (unitSlabDomain 3) :=
  isWellPartitioned_unitSlabDomain (by norm_num)

theorem hasPositiveParams_unitIsotropic (d : ℕ) (hd : 0 < d) :
    HasPositiveParams (StokesDarcyParams.isotropic (d := d) 1 1 1 1 1 1) :=
  (hasPositiveParams_isotropic_iff hd).mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem not_hasPositiveParams_negNu (d : ℕ) :
    ¬ HasPositiveParams (StokesDarcyParams.isotropic (d := d) (-1) 1 1 1 1 1) := fun h ↦ by
  have hnu : (0 : ℝ) < -1 := h.nu_pos; norm_num at hnu

/-- Hydrostatic fluid pressure `p_S(x) = g (c - x₁)` for constant piezometric head `φ = c`. -/
def stokesDarcyHydrostaticPressure (g c : ℝ) (x : E2) : ℝ := g * (c - x 1)
local notation "pH" => stokesDarcyHydrostaticPressure

private lemma spatialGrad_affine_coord (k : Fin 2) (a b : ℝ) (x : E2) :
    spatialGrad (fun y : E2 ↦ a + b * y k) x = b • EuclideanSpace.single k 1 := by
  let L : E2 →L[ℝ] ℝ := b • EuclideanSpace.proj (𝕜 := ℝ) k
  ext i; rw [spatialGrad_apply, show (fun y : E2 ↦ a + b * y k) = fun y ↦ a + L y from
    funext fun y ↦ by simp [L], partialDeriv_add i (differentiableAt_const a) L.differentiableAt,
    partialDeriv_const, zero_add, partialDeriv_clm L i x]
  fin_cases k <;> fin_cases i <;> simp [L]

/-- Nontrivial hydrostatic equilibrium witness on `planarSlabDomain 0 1 (-1) 1`. -/
theorem hydrostatic_coupled_witness {P : StokesDarcyParams 2} (c : ℝ) :
    let Ω := Ω0; let f_f : ℝ → E2 → E2 := fun _ _ ↦ (-P.g) • e1
    SatisfiesUnsteadyStokesOn P univ Ω.fluidDomain (fun _ _ ↦ 0) (fun _ ↦ pH P.g c) f_f ∧
    SatisfiesUnsteadyNavierStokesOn P univ Ω.fluidDomain (fun _ _ ↦ 0) (fun _ ↦ pH P.g c) f_f ∧
    SatisfiesDarcyLawOn P univ Ω.porousDomain (fun _ _ ↦ 0) (fun _ _ ↦ c) ∧
    SatisfiesDarcyConservationOn P univ Ω.porousDomain (fun _ _ ↦ c) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
    (∀ _ : ℝ, SatisfiesNormalFluxContinuity Ω (fun _ ↦ 0) (fun _ ↦ 0)) ∧
    (∀ _ : ℝ, SatisfiesNormalStressBalance Ω P (fun x ↦ x 1) (fun _ ↦ 0) (pH P.g c) (fun _ ↦ c)) ∧
    (∀ _ : ℝ, SatisfiesBeaversJoseph Ω P (fun _ ↦ 0) (fun _ ↦ 0) (pH P.g c)) ∧
    (∀ _ : ℝ, SatisfiesBeaversJosephSaffman Ω P (fun _ ↦ 0) (pH P.g c)) ∧
    (∀ _ : ℝ, SatisfiesSimplifiedBeaversJoseph Ω (fun _ ↦ 0)) := by
  dsimp only
  have hp_diff : ∀ x, DifferentiableAt ℝ (pH P.g c) x := fun x ↦ (differentiableAt_const P.g).mul
    ((differentiableAt_const c).sub (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt)
  have hgrad_p : ∀ x, spatialGrad (pH P.g c) x = (-P.g) • e1 := fun x ↦ by
    rw [show pH P.g c = fun y ↦ P.g * c + (-P.g) * y 1 from
      funext fun y ↦ by simp only [stokesDarcyHydrostaticPressure]; ring]
    exact spatialGrad_affine_coord 1 (P.g * c) (-P.g) x
  have hstress0 : ∀ x, kinematicStress P.nu (fun _ ↦ 0) (pH P.g c) x =
      (-pH P.g c x) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun x ↦ by
    rw [kinematicStress_def, show symmGrad (fun _ : E2 ↦ (0 : E2)) x = 0 by
      ext i j; simp [symmGrad_apply], smul_zero, zero_sub, neg_smul]
  have hstokes : SatisfiesUnsteadyStokesOn P univ (Ω0).fluidDomain (fun _ _ ↦ 0) (fun _ ↦ pH P.g c)
      (fun _ _ ↦ (-P.g) • e1) := fun t _ x _ ↦ ⟨by
    change deriv (fun _ : ℝ ↦ (0 : E2)) t -
      divMatrix (kinematicStress P.nu (fun _ ↦ 0) (pH P.g c)) x = _
    rw [deriv_const, divMatrix_kinematicStress_of_eventually_div_eq_zero P.nu contDiffAt_const
      (hp_diff x) (Filter.Eventually.of_forall fun _ ↦ by simp [spatialDiv_apply]), hgrad_p x,
      show Δ (fun _ : E2 ↦ (0 : E2)) x = 0 by simp, smul_zero, zero_sub, zero_sub, neg_neg],
    by simp [spatialDiv_apply]⟩
  have htan0 : ∀ x τ, ⟪τ, (Ω0).unitNormal x⟫_ℝ = 0 →
      -⟪τ, (kinematicStress P.nu (fun _ ↦ 0) (pH P.g c) x).toEuclideanLin ((Ω0).unitNormal x)⟫_ℝ =
        0 := fun x τ horth ↦ by
    rw [planarSlabDomain_unitNormal, inner_neg_right, neg_eq_zero] at horth
    rw [hstress0 x, map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simp [toLin_one, real_inner_smul_right, horth]
  refine ⟨hstokes, fun t _ x hx ↦ ⟨?_, (hstokes t trivial x hx).2⟩,
    fun _ _ x _ ↦ by
      simp [show spatialGrad (fun _ : E2 ↦ c) x = 0 by ext i; simp [spatialGrad_apply]],
    fun t _ x _ ↦ by rw [deriv_const, show spatialDiv (fun _ : E2 ↦ (0 : E2)) x = 0 by
      simp [spatialDiv_apply]]; ring,
    fun _ x _ ↦ by simp, fun _ x hx ↦ ?_, fun _ x _ τ horth _ ↦ by rw [htan0 x τ horth]; simp,
    fun _ x _ τ horth _ ↦ by rw [htan0 x τ horth]; simp, fun _ x _ τ _ _ ↦ by simp⟩
  · rw [show directionalConvection (fun _ : E2 ↦ (0 : E2)) (fun _ ↦ 0) x = 0 by
      simp [directionalConvection_apply], add_zero]; exact (hstokes t trivial x hx).1
  · rw [hstress0 x, map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simp only [toLin_one, LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
      isWellPartitioned_planarSlabDomain_unit.norm_unitNormal hx, one_pow, mul_one, neg_neg]; rfl

/-- Exponentially decaying `d = 2` planar Couette velocity `u_S(t, x) = (e^{-t}(x₁ + 2), 0)`. -/
def decayingShearVelocity (t : ℝ) (x : E2) : E2 := (Real.exp (-t) * (x 1 + 2)) • e0

/-- Exponentially decaying `d = 2` hydraulic head and pressure `φ(t, x) = e^{-t}(1 - x₀)`. -/
def decayingDarcyHead (t : ℝ) (x : E2) : ℝ := Real.exp (-t) * (1 - x 0)

/-- Exponentially decaying `d = 2` Darcy velocity `u_D(t, x) = (e^{-t}, 0)`. -/
def decayingDarcyVelocity (t : ℝ) (_ : E2) : E2 := Real.exp (-t) • e0
local notation "uS" => decayingShearVelocity
local notation "φD" => decayingDarcyHead
local notation "uD" => decayingDarcyVelocity

private lemma hasDerivAt_exp_neg_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-s) * c) (-(Real.exp (-t) * c)) t := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_id t).neg.exp).mul_const c

private lemma beaversJosephFriction_unit2 : beaversJosephFriction P0 = 1 := by
  rw [beaversJosephFriction_isotropic (by norm_num : 0 < 2) (by norm_num) (by norm_num)
    (by norm_num)]; norm_num

private lemma symmGrad_decayingShear (t : ℝ) (x : E2) (i j : Fin 2) :
    symmGrad (uS t) x i j = if i = j then 0 else (1 / 2 : ℝ) * Real.exp (-t) := by
  have hd0 : ∀ k : Fin 2, partialDeriv k (fun y ↦ uS t y 0) x =
      if k = 1 then Real.exp (-t) else 0 := fun k ↦ by
    have hg := congrArg (fun v : E2 ↦ v k)
      (spatialGrad_affine_coord 1 (Real.exp (-t) * 2) (Real.exp (-t)) x)
    rw [spatialGrad_apply] at hg
    rw [show (fun y : E2 ↦ uS t y 0) = fun y ↦ Real.exp (-t) * 2 + Real.exp (-t) * y 1 from
      funext fun y ↦ by simp [decayingShearVelocity]; ring, hg]; fin_cases k <;> simp
  have hd1 : ∀ k : Fin 2, partialDeriv k (fun y ↦ uS t y 1) x = 0 := fun k ↦ by
    rw [show (fun y : E2 ↦ uS t y 1) = fun _ ↦ 0 from funext fun _ ↦ by
      simp [decayingShearVelocity], partialDeriv_const]
  rw [symmGrad_apply]; fin_cases i <;> fin_cases j <;> simp [hd0, hd1]

private lemma decayingShear_spatial_aux (t : ℝ) (x : E2) :
    spatialGrad (φD t) x = (-Real.exp (-t)) • e0 ∧ spatialDiv (uS t) x = 0 ∧
    divMatrix (kinematicStress 1 (uS t) (φD t)) x = Real.exp (-t) • e0 ∧
    directionalConvection (uS t) (uS t) x = 0 ∧
    (kinematicStress 1 (uS t) (φD t) x).toEuclideanLin ((Ω0).unitNormal x) =
      (-Real.exp (-t)) • e0 + (φD t x) • e1 := by
  let L : E2 →L[ℝ] E2 := Real.exp (-t) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e0
  have haff : uS t = fun y ↦ (Real.exp (-t) * 2) • e0 + L y := by
    funext y; ext i; fin_cases i <;> simp [decayingShearVelocity, L]; ring
  have hgrad : spatialGrad (φD t) x = (-Real.exp (-t)) • e0 := by
    rw [show φD t = fun y ↦ Real.exp (-t) + (-Real.exp (-t)) * y 0 from
      funext fun y ↦ by simp [decayingDarcyHead]; ring]
    exact spatialGrad_affine_coord 0 (Real.exp (-t)) (-Real.exp (-t)) x
  have hdiv : ∀ y, spatialDiv (uS t) y = 0 := fun y ↦ by
    rw [← trace_symmGrad, Matrix.trace, Fin.sum_univ_two]
    change symmGrad (uS t) y 0 0 + symmGrad (uS t) y 1 1 = 0
    rw [symmGrad_decayingShear, symmGrad_decayingShear]; simp
  have hu_cd : ContDiffAt ℝ 2 (uS t) x := ((contDiff_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.add contDiff_const)).smul
      contDiff_const).contDiffAt
  have hφ_diff : DifferentiableAt ℝ (φD t) x := (differentiableAt_const _).mul
    ((differentiableAt_const _).sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt)
  have hΔ : Δ (uS t) x = 0 := by
    rw [haff, laplacian_eq_sum_partialDeriv_of_contDiffAt (by rw [← haff]; exact hu_cd)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show partialDeriv i (fun y ↦ (Real.exp (-t) * 2) • e0 + L y) =
      fun _ ↦ L (EuclideanSpace.single i 1) from funext fun y ↦ by
        rw [partialDeriv_add i (differentiableAt_const _) L.differentiableAt, partialDeriv_const,
          zero_add, partialDeriv_clm], partialDeriv_const]
  refine ⟨hgrad, hdiv x, ?_, ?_, ?_⟩
  · rw [divMatrix_kinematicStress_of_eventually_div_eq_zero 1 hu_cd hφ_diff
      (Filter.Eventually.of_forall hdiv), hΔ, smul_zero, zero_sub, hgrad, neg_smul, neg_neg]
  · have hfd : HasFDerivAt (uS t) L x := by
      rw [haff]; simpa using (hasFDerivAt_const ((Real.exp (-t) * 2) • e0) x).fun_add L.hasFDerivAt
    rw [directionalConvection_apply, hfd.fderiv]; simp [L, decayingShearVelocity]
  · ext i; change (kinematicStress 1 (uS t) (φD t) x *ᵥ WithLp.ofLp (-e1)) i = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, kinematicStress_apply, kinematicStress_apply,
      symmGrad_decayingShear, symmGrad_decayingShear]
    fin_cases i <;> simp [Matrix.one_apply]

/-- Nontrivial time-dependent exponentially decaying `d = 2` witness on
`planarSlabDomain 0 1 (-1) 1` with unit isotropic parameters and dissipation densities `e^{-2t}`. -/
theorem decaying_stokesDarcy_witness :
    let Ω := Ω0; let P := P0
    let f_f : ℝ → E2 → E2 := fun t x ↦ (-(Real.exp (-t) * (x 1 + 3))) • e0
    let f_p : ℝ → E2 → ℝ := fun t x ↦ -(Real.exp (-t) * (1 - x 0))
    SatisfiesUnsteadyStokesOn P univ Ω.fluidDomain uS φD f_f ∧
    SatisfiesUnsteadyNavierStokesOn P univ Ω.fluidDomain uS φD f_f ∧
    SatisfiesDarcyLawOn P univ Ω.porousDomain uD φD ∧
    SatisfiesDarcyConservationOn P univ Ω.porousDomain φD uD f_p ∧
    SatisfiesParabolicDarcyOn P univ Ω.porousDomain φD f_p ∧
    (∀ t, SatisfiesNormalFluxContinuity Ω (uS t) (uD t)) ∧
    (∀ t, SatisfiesNormalStressBalance Ω P 0 (uS t) (φD t) (φD t)) ∧
    (∀ t, SatisfiesBeaversJoseph Ω P (uS t) (uD t) (φD t)) ∧
    (∀ t x, viscousDissipationDensity P.nu (uS t) x = Real.exp (-2 * t)) ∧
    (∀ t x, darcyDissipationDensity P (φD t) x = Real.exp (-2 * t)) ∧
    (∀ t x, x ∈ Ω.interface →
      interfaceDissipationDensity P (uS t) (uD t) e0 x = Real.exp (-2 * t)) ∧
    (∀ t₁ t₂, t₁ ≤ t₂ → Real.exp (-2 * t₂) ≤ Real.exp (-2 * t₁)) := by
  dsimp only
  have hsub_if : ∀ t (x : E2), x ∈ (Ω0).interface → uS t x - uD t x = Real.exp (-t) • e0 :=
    fun t x hx ↦ by
      rw [decayingShearVelocity, decayingDarcyVelocity, hx.2, ← sub_smul]; congr 1; ring
  have hstokes : SatisfiesUnsteadyStokesOn P0 univ (Ω0).fluidDomain uS φD
      (fun t x ↦ (-(Real.exp (-t) * (x 1 + 3))) • e0) := fun t _ x _ ↦ ⟨by
    have hdt : deriv (fun s ↦ uS s x) t = (-(Real.exp (-t) * (x 1 + 2))) • e0 :=
      ((hasDerivAt_exp_neg_mul (x 1 + 2) t).smul_const e0).deriv
    rw [hdt, StokesDarcyParams.isotropic_nu, (decayingShear_spatial_aux t x).2.2.1]
    ext i; fin_cases i <;> simp; ring, (decayingShear_spatial_aux t x).2.1⟩
  have hlaw : SatisfiesDarcyLawOn P0 univ (Ω0).porousDomain uD φD := fun t _ x _ ↦ by
    rw [(decayingShear_spatial_aux t x).1]
    change Real.exp (-t) • e0 =
      -((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin ((-Real.exp (-t)) • e0)
    rw [one_smul, Matrix.toEuclideanLin_eq_toLin_orthonormal]; simp [toLin_one]
  have hcons : SatisfiesDarcyConservationOn P0 univ (Ω0).porousDomain φD uD
      (fun t x ↦ -(Real.exp (-t) * (1 - x 0))) := fun t _ x _ ↦ by
    have hdt : deriv (fun s ↦ φD s x) t = -(Real.exp (-t) * (1 - x 0)) :=
      (hasDerivAt_exp_neg_mul (1 - x 0) t).deriv
    change (1 : ℝ) * deriv (fun s ↦ φD s x) t + spatialDiv (uD t) x = _
    rw [hdt, show spatialDiv (uD t) x = 0 by simp [decayingDarcyVelocity, spatialDiv_apply],
      one_mul, add_zero]
  have hexp : ∀ t : ℝ, Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := fun t ↦ by
    rw [← Real.exp_add]; ring_nf
  refine ⟨hstokes, fun t _ x hx ↦ ⟨?_, (decayingShear_spatial_aux t x).2.1⟩, hlaw, hcons,
    (satisfiesDarcyConservationOn_iff_parabolic_of_darcyLaw
      isWellPartitioned_planarSlabDomain_unit.isOpen_porousDomain hlaw).mp hcons,
    fun t x _ ↦ by
      rw [CoupledDomain.porousUnitNormal_apply, inner_add_neg_eq_zero_iff]
      simp [decayingShearVelocity, decayingDarcyVelocity, planarSlabDomain_unitNormal,
        EuclideanSpace.inner_single_right],
    fun t x _ ↦ by
      rw [StokesDarcyParams.isotropic_nu, (decayingShear_spatial_aux t x).2.2.2.2]
      simp [planarSlabDomain_unitNormal, inner_add_right, EuclideanSpace.inner_single_left],
    fun t x hx τ horth _ ↦ ?_, fun t x ↦ ?_, fun t x ↦ ?_, fun t x hx ↦ ?_, fun t₁ t₂ hle ↦ ?_⟩
  · rw [(decayingShear_spatial_aux t x).2.2.2.1, add_zero]; exact (hstokes t trivial x hx).1
  · have hτ1 : τ 1 = 0 := by
      have : ⟪τ, -e1⟫_ℝ = 0 := horth
      simp only [inner_neg_right, neg_eq_zero, EuclideanSpace.inner_single_right] at this
      simpa using this
    rw [StokesDarcyParams.isotropic_nu, (decayingShear_spatial_aux t x).2.2.2.2,
      beaversJosephFriction_unit2, one_mul, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
    simp only [one_mul, hτ1, mul_zero, add_zero, conj_trivial]
    rw [hsub_if t x hx, real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
  · rw [viscousDissipationDensity_def, StokesDarcyParams.isotropic_nu, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [symmGrad_decayingShear, Fin.isValue, ↓reduceIte, h01, h10]; rw [← hexp t]; ring
  · rw [darcyDissipationDensity_def, (decayingShear_spatial_aux t x).1]
    simp only [StokesDarcyParams.isotropic_g, StokesDarcyParams.isotropic_K, one_smul, one_mul,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, toLin_one, LinearMap.id_apply,
      real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left]; simp [hexp t]
  · rw [interfaceDissipationDensity_def, beaversJosephFriction_unit2, one_mul, hsub_if t x hx,
      real_inner_smul_right, EuclideanSpace.inner_single_left]
    simp only [PiLp.single_apply, ↓reduceIte, mul_one, conj_trivial, sq, hexp t]
  · exact energy_le_of_hasDerivAt_neg (E := fun s ↦ Real.exp (-2 * s))
      (D := fun s ↦ 2 * Real.exp (-2 * s)) hle
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      (fun t _ ↦ by simpa [mul_comm, neg_mul] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp)
      (fun t _ ↦ mul_nonneg (by norm_num) (Real.exp_pos _).le)

/-- Separation witness: the decaying shear solution satisfies full Beavers–Joseph (`u_D ≠ 0`)
but fails Beavers–Joseph–Saffman at every time `t`. -/
theorem not_satisfiesBeaversJosephSaffman_decayingShear (t : ℝ) :
    ¬ SatisfiesBeaversJosephSaffman Ω0 P0 (uS t) (φD t) := by
  intro hbjs
  have hx : (0 : E2) ∈ (Ω0).interface := by simp
  have horth : ⟪e0, (Ω0).unitNormal 0⟫_ℝ = 0 := by
    simp [planarSlabDomain_unitNormal, EuclideanSpace.inner_single_left]
  have hnorm : ‖e0‖ = 1 := by rw [PiLp.norm_single]; norm_num
  have heq := hbjs 0 hx e0 horth hnorm
  rw [decaying_stokesDarcy_witness.2.2.2.2.2.2.2.1 t 0 hx e0 horth hnorm,
    beaversJosephFriction_unit2, one_mul, one_mul, inner_sub_right] at heq
  have hval : ⟪e0, uD t 0⟫_ℝ = Real.exp (-t) := by
    simp [decayingDarcyVelocity, EuclideanSpace.inner_single_left]
  linarith [Real.exp_pos (-t)]
end Witnesses
end TauCeti.PDE
