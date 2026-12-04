module

public import PaperLib.Dynamics.Monotone.ConeOrder
public import PaperLib.Dynamics.Semigroup.EventualSemiflow
public import PaperLib.Dynamics.Semigroup.LyapunovFunction
public import PaperLib.Dynamics.Semigroup.OmegaLimit

import Mathlib.Topology.Connected.Basic

/-!
# Strongly Cone-Monotone Semiflows, Basins, and Smith's Non-Ordering Principle

Order-preserving (`Dynamics.IsConeMonotoneOn`) and strongly order-preserving
(`Dynamics.IsStronglyConeMonotoneOn`) continuous-time semiflows relative to `(K, V)`, openness of
local attraction basins, conditional local attraction of order-interval endpoints, Smith's
Non-Ordering Principle forbidding comparable distinct points in any $\omega$-limit set, global
convergence under a unique stationary point, and global convergence for totally cone-ordered
compact domains in arbitrary Hausdorff real topological vector spaces.

## Main declarations

- `Dynamics.IsConeMonotoneOn`, `Dynamics.IsStronglyConeMonotoneOn`,
  `Dynamics.IsLocallyAttractingOn`, `Dynamics.attractionBasinOn`, `Dynamics.convergentSetOn`:
  cone monotonicity, strong `(K, V)`-monotonicity, local attraction, basins, and convergent initial
  condition sets.
- `Dynamics.isForwardInvariant_coneIcc`, `Dynamics.isStationaryPoint_of_tendsto_orbit`,
  `Dynamics.isOpen_subtype_attractionBasinOn`, `Dynamics.isLocallyAttractingOn_left_coneIcc`,
  `Dynamics.isLocallyAttractingOn_right_coneIcc`:
  forward invariance of cone order intervals between stationary points, openness of subtype basins,
  and monotone-orbit criteria for local endpoint attraction.
- `Dynamics.mem_omegaLimit_singleton_apply`, `Dynamics.eq_of_mem_omegaLimit_of_sub_mem_cone`:
  forward invariance of $\omega$-limit points in `D` and **Smith's Non-Ordering Principle**.
- `Dynamics.tendsto_unique_stationaryPoint_of_coneIcc`,
  `Dynamics.exists_tendsto_stationaryPoint_of_cone_total`:
  global convergence under a unique stationary point on a bounded cone interval and global
  convergence on totally cone-comparable compact domains.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise
open Dynamics.Semigroup PaperLib.Dynamics.Semigroup

namespace Dynamics

section PureTopologicalBasins

variable {X : Type*} [TopologicalSpace X]

/-- A point `e ∈ X` is locally attracting for `S` relative to `A ⊆ X` if an ambient open
neighborhood `U` of `e` has all forward trajectories from `U ∩ A` converging to `e`. -/
def IsLocallyAttractingOn (S : ℝ → X → X) (A : Set X) (e : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ e ∈ U ∧ ∀ z ∈ U ∩ A, Tendsto (fun t ↦ S t z) atTop (nhds e)

@[simp, grind =]
theorem isLocallyAttractingOn_iff {S : ℝ → X → X} {A : Set X} {e : X} :
    IsLocallyAttractingOn S A e ↔
      ∃ U : Set X, IsOpen U ∧ e ∈ U ∧ ∀ z ∈ U ∩ A, Tendsto (fun t ↦ S t z) atTop (nhds e) :=
  Iff.rfl

/-- Basin of attraction of `e` on `A ⊆ X` under `S`. -/
def attractionBasinOn (S : ℝ → X → X) (A : Set X) (e : X) : Set X :=
  {z ∈ A | Tendsto (fun t ↦ S t z) atTop (nhds e)}

@[simp, grind =]
theorem mem_attractionBasinOn_iff {S : ℝ → X → X} {A : Set X} {e z : X} :
    z ∈ attractionBasinOn S A e ↔ z ∈ A ∧ Tendsto (fun t ↦ S t z) atTop (nhds e) :=
  Iff.rfl

/-- Set of initial states in `D` whose forward trajectory under `S` converges to a limit in `D`. -/
def convergentSetOn (S : ℝ → X → X) (D : Set X) : Set X :=
  {x ∈ D | ∃ e ∈ D, Tendsto (fun t ↦ S t x) atTop (nhds e)}

@[simp, grind =]
theorem mem_convergentSetOn_iff {S : ℝ → X → X} {D : Set X} {x : X} :
    x ∈ convergentSetOn S D ↔ x ∈ D ∧ ∃ e ∈ D, Tendsto (fun t ↦ S t x) atTop (nhds e) :=
  Iff.rfl

/-- Any limit `e ∈ D` in a Hausdorff space of a forward orbit starting in forward-invariant `D`
under a semiflow `S` on `D` is a stationary point of `S`. -/
theorem isStationaryPoint_of_tendsto_orbit [T2Space X] {S : ℝ → X → X} {D : Set X}
    (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    {x e : X} (hxD : x ∈ D) (heD : e ∈ D)
    (htend : Tendsto (fun s ↦ S s x) atTop (nhds e)) :
    IsStationaryPoint S e := by
  intro t ht
  have htend_within : Tendsto (fun s ↦ S s x) atTop (nhdsWithin e D) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend, (eventually_ge_atTop (0 : ℝ)).mono (fun s hs ↦ hinv hs hxD)⟩
  have hcomp : Tendsto (fun s ↦ S t (S s x)) atTop (nhds (S t e)) :=
    ((hsem.2.2 ht) e heD).tendsto.comp htend_within
  have hshift : Tendsto (fun s ↦ S (t + s) x) atTop (nhds e) := by
    simpa [Function.comp_def, add_comm] using
      htend.comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  have heq : (fun s ↦ S t (S s x)) =ᶠ[atTop] (fun s ↦ S (t + s) x) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ (hsem.2.1 ht hs x hxD).symm
  exact tendsto_nhds_unique (hcomp.congr' heq) hshift

/-- On a forward-invariant subset `A`, the basin of attraction of any locally attracting point `e`
is open in the subspace topology on `↥A`. -/
theorem isOpen_subtype_attractionBasinOn {S : ℝ → X → X} {A : Set X}
    (hsem : IsSemiflowOn S A) (hinv : IsForwardInvariant S A) {e : X}
    (hatt : IsLocallyAttractingOn S A e) :
    IsOpen {z : ↥A | (z : X) ∈ attractionBasinOn S A e} := by
  rcases hatt with ⟨U, hU, heU, hU_att⟩
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨z, hzA⟩ ⟨-, hz_tend⟩
  rcases eventually_atTop.mp (hz_tend.eventually (hU.mem_nhds heU)) with ⟨T₀, hT₀⟩
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right T₀ 0
  have hzT_mem : S T z ∈ U := hT₀ T (le_max_left T₀ 0)
  have hcontT : Continuous (fun w : ↥A ↦ S T w.1) :=
    (hsem.2.2 hT_nonneg).comp_continuous continuous_subtype_val (fun w ↦ w.2)
  refine ⟨(fun w : ↥A ↦ S T w.1) ⁻¹' U, ?_, hU.preimage hcontT, hzT_mem⟩
  rintro ⟨w, hwA⟩ hwTU
  refine ⟨hwA, ?_⟩
  have hwT_tend : Tendsto (fun s ↦ S s (S T w)) atTop (nhds e) :=
    hU_att (S T w) ⟨hwTU, hinv hT_nonneg hwA⟩
  have hshift : Tendsto (fun t ↦ S (t - T) (S T w)) atTop (nhds e) := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      hwT_tend.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
  refine hshift.congr' ((eventually_ge_atTop T).mono fun t ht ↦ ?_)
  have hsub_nonneg : 0 ≤ t - T := sub_nonneg.mpr ht
  simpa [sub_add_cancel] using (hsem.2.1 hsub_nonneg hT_nonneg w hwA).symm

/-- Forward invariance of `omegaLimit atTop S {x} ∩ D` under a semiflow `S` on forward-invariant
`D`. -/
theorem mem_omegaLimit_singleton_apply {S : ℝ → X → X} {D : Set X}
    (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    {x p : X} (hxD : x ∈ D) (hpD : p ∈ D) (hp_om : p ∈ omegaLimit atTop S {x})
    {t : ℝ} (ht : 0 ≤ t) :
    S t p ∈ omegaLimit atTop S {x} ∧ S t p ∈ D := by
  refine ⟨?_, hinv ht hpD⟩
  rw [omegaLimit_atTop_eq_biInter_tailOrbit]
  refine mem_iInter₂.mpr fun T hT ↦ mem_closure_iff.mpr fun U hU hStpU ↦ ?_
  have hcont : ContinuousOn (S t) D := hsem.2.2 ht
  rcases continuousOn_iff.mp hcont p hpD U hU hStpU with ⟨W, hW, hpW, hWD⟩
  have hp_cl : p ∈ closure (tailOrbit S {x} T) :=
    omegaLimit_subset_closure_tailOrbit S {x} hT hp_om
  rcases mem_closure_iff.mp hp_cl W hW hpW with ⟨w, hwW, hw_tail⟩
  rcases mem_iUnion₂.mp hw_tail with ⟨τ, hτ, z, hz_eq, hSt_eq⟩
  rw [mem_singleton_iff.mp hz_eq] at hSt_eq
  subst hSt_eq
  have hτ0 : 0 ≤ τ := hT.trans hτ
  have hwD : S τ x ∈ D := hinv hτ0 hxD
  refine ⟨S (t + τ) x, ?_, ?_⟩
  · rw [hsem.2.1 ht hτ0 x hxD]
    exact hWD ⟨hwW, hwD⟩
  · exact mem_iUnion₂.mpr ⟨t + τ, by linarith, x, mem_singleton x, rfl⟩

end PureTopologicalBasins

section ConeMonotonicity

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A continuous-time family `S : ℝ → E → E` is $K$-monotone (order-preserving) on `D ⊆ E` if
`y - x ∈ K` implies `S t y - S t x ∈ K` for all `t ≥ 0` and `x, y ∈ D`. -/
def IsConeMonotoneOn (K : PointedCone ℝ E) (S : ℝ → E → E) (D : Set E) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃x y : E⦄, x ∈ D → y ∈ D → y - x ∈ K → S t y - S t x ∈ K

@[simp, grind =]
theorem isConeMonotoneOn_iff {K : PointedCone ℝ E} {S : ℝ → E → E} {D : Set E} :
    IsConeMonotoneOn K S D ↔
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃x y : E⦄, x ∈ D → y ∈ D → y - x ∈ K → S t y - S t x ∈ K :=
  Iff.rfl

theorem IsConeMonotoneOn.mono_set {K : PointedCone ℝ E} {S : ℝ → E → E} {D₁ D₂ : Set E}
    (h : IsConeMonotoneOn K S D₂) (hsub : D₁ ⊆ D₂) : IsConeMonotoneOn K S D₁ :=
  fun _ ht _ _ hx hy hxy ↦ h ht (hsub hx) (hsub hy) hxy

/-- A cone order interval `[x, y]_{K, D}` between stationary points `x, y ∈ D` of a $K$-monotone
family `S` on forward-invariant `D` is forward invariant under `S`. -/
theorem isForwardInvariant_coneIcc {K : PointedCone ℝ E} {S : ℝ → E → E} {D : Set E}
    (hinv : IsForwardInvariant S D) (hmono : IsConeMonotoneOn K S D)
    {x y : E} (hxD : x ∈ D) (hyD : y ∈ D)
    (hx_stat : IsStationaryPoint S x) (hy_stat : IsStationaryPoint S y) :
    IsForwardInvariant S (coneIcc K D x y) := by
  intro t ht z hz
  rcases mem_coneIcc_iff.mp hz with ⟨hzD, hzx, hyz⟩
  refine mem_coneIcc_iff.mpr ⟨hinv ht hzD, ?_, ?_⟩
  · simpa [hx_stat ht] using hmono ht hxD hzD hzx
  · simpa [hy_stat ht] using hmono ht hzD hyD hyz

section TopologicalConeMonotonicity

variable [TopologicalSpace E]

/-- A continuous-time family `S : ℝ → E → E` is strongly `(K, V)`-monotone on `D ⊆ E` if it is
$K$-monotone on `D` and maps every distinct ordered pair `x ≠ y` (`y - x ∈ K`) into
`relConeInterior K V` at every positive time `t > 0`. -/
def IsStronglyConeMonotoneOn (K : PointedCone ℝ E) (V : Submodule ℝ E) (S : ℝ → E → E)
    (D : Set E) : Prop :=
  IsConeMonotoneOn K S D ∧
    ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃x y : E⦄, x ∈ D → y ∈ D → y - x ∈ K → x ≠ y →
      S t y - S t x ∈ relConeInterior K V

@[simp, grind =]
theorem isStronglyConeMonotoneOn_iff {K : PointedCone ℝ E} {V : Submodule ℝ E}
    {S : ℝ → E → E} {D : Set E} :
    IsStronglyConeMonotoneOn K V S D ↔
      IsConeMonotoneOn K S D ∧
        ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃x y : E⦄, x ∈ D → y ∈ D → y - x ∈ K → x ≠ y →
          S t y - S t x ∈ relConeInterior K V :=
  Iff.rfl

theorem IsStronglyConeMonotoneOn.mono_set {K : PointedCone ℝ E} {V : Submodule ℝ E}
    {S : ℝ → E → E} {D₁ D₂ : Set E}
    (h : IsStronglyConeMonotoneOn K V S D₂) (hsub : D₁ ⊆ D₂) :
    IsStronglyConeMonotoneOn K V S D₁ :=
  ⟨h.1.mono_set hsub, fun _ ht _ _ hx hy hxy hne ↦ h.2 ht (hsub hx) (hsub hy) hxy hne⟩

section EndpointAttraction

variable [IsTopologicalAddGroup E]

/-- If a strongly `(K, V)`-monotone semiflow on `[x, y]_{K, D}` has a trajectory from
`z₀ ∈ [x, y]_{K, D} \ {x}` converging to `x`, then `x` is locally attracting on `[x, y]_{K, D}`. -/
theorem isLocallyAttractingOn_left_coneIcc {K : PointedCone ℝ E} (hK_closed : IsClosed (K : Set E))
    (hK_proper : K ⊓ -K = ⊥) {V : Submodule ℝ E} {D : Set E}
    (hDV : ∀ a ∈ D, ∀ b ∈ D, b - a ∈ V) {S : ℝ → E → E} {x y : E}
    (hxD : x ∈ D) (hxy : y - x ∈ K)
    (hI_comp : IsCompact (coneIcc K D x y))
    (hsem : IsSemiflowOn S (coneIcc K D x y))
    (hinv : IsForwardInvariant S (coneIcc K D x y))
    (hstrong : IsStronglyConeMonotoneOn K V S (coneIcc K D x y))
    (hx_stat : IsStationaryPoint S x)
    {z₀ : E} (hz₀I : z₀ ∈ coneIcc K D x y) (hz₀_ne : z₀ ≠ x)
    (hz₀_tend : Tendsto (fun t ↦ S t z₀) atTop (nhds x)) :
    IsLocallyAttractingOn S (coneIcc K D x y) x := by
  have hxI : x ∈ coneIcc K D x y := left_mem_coneIcc hxD hxy
  have h1_pos : (0 : ℝ) < 1 := zero_lt_one
  have h1_nonneg : (0 : ℝ) ≤ 1 := zero_le_one
  have hrel : S 1 z₀ - x ∈ relConeInterior K V := by
    simpa [hx_stat h1_nonneg] using
      hstrong.2 h1_pos hxI hz₀I (mem_coneIcc_iff.mp hz₀I).2.1 (Ne.symm hz₀_ne)
  rcases mem_relConeInterior_iff.mp hrel with ⟨-, W, hW, hmemW, hWV⟩
  let U : Set E := (fun u ↦ S 1 z₀ - u) ⁻¹' W
  refine ⟨U, hW.preimage (continuous_const.sub continuous_id), hmemW, ?_⟩
  rintro u ⟨huU, huI⟩
  have hz₀_D : S 1 z₀ ∈ D := (mem_coneIcc_iff.mp (hinv h1_nonneg hz₀I)).1
  have hu_le : S 1 z₀ - u ∈ K := hWV ⟨huU, hDV u (mem_coneIcc_iff.mp huI).1 (S 1 z₀) hz₀_D⟩
  have hupper_tend : Tendsto (fun t ↦ S t (S 1 z₀)) atTop (nhds x) := by
    have hsh : Tendsto (fun t ↦ S (t + 1) z₀) atTop (nhds x) := by
      simpa [Function.comp_def] using
        hz₀_tend.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    exact hsh.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      hsem.2.1 ht h1_nonneg z₀ hz₀I)
  refine tendsto_of_cone_squeeze hK_closed hK_proper hI_comp tendsto_const_nhds hupper_tend
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hinv ht huI)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (mem_coneIcc_iff.mp (hinv ht huI)).2.1)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      hstrong.1 ht huI (hinv h1_nonneg hz₀I) hu_le)

/-- Dual endpoint local-attraction criterion: if a trajectory from `w₀ ∈ [x, y]_{K, D} \ {y}`
converges to `y`, then `y` is locally attracting on `[x, y]_{K, D}`. -/
theorem isLocallyAttractingOn_right_coneIcc {K : PointedCone ℝ E} (hK_closed : IsClosed (K : Set E))
    (hK_proper : K ⊓ -K = ⊥) {V : Submodule ℝ E} {D : Set E}
    (hDV : ∀ a ∈ D, ∀ b ∈ D, b - a ∈ V) {S : ℝ → E → E} {x y : E}
    (hyD : y ∈ D) (hxy : y - x ∈ K)
    (hI_comp : IsCompact (coneIcc K D x y))
    (hsem : IsSemiflowOn S (coneIcc K D x y))
    (hinv : IsForwardInvariant S (coneIcc K D x y))
    (hstrong : IsStronglyConeMonotoneOn K V S (coneIcc K D x y))
    (hy_stat : IsStationaryPoint S y)
    {w₀ : E} (hw₀I : w₀ ∈ coneIcc K D x y) (hw₀_ne : w₀ ≠ y)
    (hw₀_tend : Tendsto (fun t ↦ S t w₀) atTop (nhds y)) :
    IsLocallyAttractingOn S (coneIcc K D x y) y := by
  have hyI : y ∈ coneIcc K D x y := right_mem_coneIcc hyD hxy
  have h1_pos : (0 : ℝ) < 1 := zero_lt_one
  have h1_nonneg : (0 : ℝ) ≤ 1 := zero_le_one
  have hrel : y - S 1 w₀ ∈ relConeInterior K V := by
    simpa [hy_stat h1_nonneg] using
      hstrong.2 h1_pos hw₀I hyI (mem_coneIcc_iff.mp hw₀I).2.2 hw₀_ne
  rcases mem_relConeInterior_iff.mp hrel with ⟨-, W, hW, hmemW, hWV⟩
  let U : Set E := (fun u ↦ u - S 1 w₀) ⁻¹' W
  refine ⟨U, hW.preimage (continuous_id.sub continuous_const), hmemW, ?_⟩
  rintro u ⟨huU, huI⟩
  have hw₀_D : S 1 w₀ ∈ D := (mem_coneIcc_iff.mp (hinv h1_nonneg hw₀I)).1
  have hu_ge : u - S 1 w₀ ∈ K := hWV ⟨huU, hDV (S 1 w₀) hw₀_D u (mem_coneIcc_iff.mp huI).1⟩
  have hlower_tend : Tendsto (fun t ↦ S t (S 1 w₀)) atTop (nhds y) := by
    have hsh : Tendsto (fun t ↦ S (t + 1) w₀) atTop (nhds y) := by
      simpa [Function.comp_def] using
        hw₀_tend.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    exact hsh.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      hsem.2.1 ht h1_nonneg w₀ hw₀I)
  refine tendsto_of_cone_squeeze hK_closed hK_proper hI_comp hlower_tend tendsto_const_nhds
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hinv ht huI)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      hstrong.1 ht (hinv h1_nonneg hw₀I) huI hu_ge)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (mem_coneIcc_iff.mp (hinv ht huI)).2.2)

section SmithNonOrdering

variable [ContinuousSMul ℝ E]

/-- **Smith's Non-Ordering Principle**: for a strongly `(K, V)`-monotone semiflow `S` on a
forward-invariant domain `D` (`D - D ⊆ V`) with time-continuous orbits on `[0, +∞)`, no two
distinct points of `omegaLimit atTop S {x} ∩ D` are comparable under the closed proper pointed cone
`K`. -/
theorem eq_of_mem_omegaLimit_of_sub_mem_cone {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥)
    {V : Submodule ℝ E} {D : Set E} (hDV : ∀ a ∈ D, ∀ b ∈ D, b - a ∈ V)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (htime : ∀ z ∈ D, ContinuousOn (fun t ↦ S t z) (Ici 0))
    (hstrong : IsStronglyConeMonotoneOn K V S D)
    {x p q : E} (hxD : x ∈ D) (hpD : p ∈ D) (hqD : q ∈ D)
    (hp_om : p ∈ omegaLimit atTop S {x}) (hq_om : q ∈ omegaLimit atTop S {x})
    (hpq : q - p ∈ K) : p = q := by
  by_contra hne
  have hV_ne : ∃ w ∈ V, w ≠ 0 := ⟨q - p, hDV p hpD q hqD, sub_ne_zero.mpr (Ne.symm hne)⟩
  have h1_pos : (0 : ℝ) < 1 := zero_lt_one
  have h1_nonneg : (0 : ℝ) ≤ 1 := zero_le_one
  obtain ⟨hp1_om, hp1_D⟩ := mem_omegaLimit_singleton_apply hsem hinv hxD hpD hp_om h1_nonneg
  obtain ⟨hq1_om, _⟩ := mem_omegaLimit_singleton_apply hsem hinv hxD hqD hq_om h1_nonneg
  set p' : E := S 1 p
  set q' : E := S 1 q
  have hrel : q' - p' ∈ relConeInterior K V := hstrong.2 h1_pos hpD hqD hpq hne
  obtain ⟨W, hW_open, hdiffW, hWV⟩ := exists_open_subset_relConeInterior hrel
  have hsub_cont : Continuous (fun uv : E × E ↦ uv.2 - uv.1) := continuous_snd.sub continuous_fst
  rcases isOpen_prod_iff.mp (hW_open.preimage hsub_cont) p' q' hdiffW with
    ⟨Up, Uq, hUp, hUq, hpUp, hqUq, hprodW⟩
  obtain ⟨_, ⟨ht₀_U, ht₀_tail⟩⟩ := mem_closure_iff.mp
    (omegaLimit_subset_closure_tailOrbit S {x} le_rfl hp1_om) Up hUp hpUp
  rcases mem_iUnion₂.mp ht₀_tail with ⟨t₀, ht₀, z₀, hz₀_eq, hSt₀_eq⟩
  rw [mem_singleton_iff.mp hz₀_eq] at hSt₀_eq
  have ht₀_mem : S t₀ x ∈ Up := hSt₀_eq.symm ▸ ht₀_U
  obtain ⟨_, ⟨ht₁_U, ht₁_tail⟩⟩ := mem_closure_iff.mp
    (omegaLimit_subset_closure_tailOrbit S {x} (by linarith : (0 : ℝ) ≤ t₀ + 1) hq1_om) Uq hUq hqUq
  rcases mem_iUnion₂.mp ht₁_tail with ⟨t₁, ht₁, z₁, hz₁_eq, hSt₁_eq⟩
  rw [mem_singleton_iff.mp hz₁_eq] at hSt₁_eq
  have ht₁_mem : S t₁ x ∈ Uq := hSt₁_eq.symm ▸ ht₁_U
  set τ : ℝ := t₁ - t₀
  have hτ_pos : 0 < τ := by linarith
  have ht₀_D : S t₀ x ∈ D := hinv ht₀ hxD
  have hcont_σ : ContinuousAt (fun σ : ℝ ↦ S σ (S t₀ x) - S t₀ x) τ := by
    have hnhds : Ici (0 : ℝ) ∈ nhds τ := Ici_mem_nhds hτ_pos
    exact ((htime (S t₀ x) ht₀_D).continuousAt hnhds).sub continuousAt_const
  have hτ_in_W : S τ (S t₀ x) - S t₀ x ∈ W := by
    have hsum : S τ (S t₀ x) = S t₁ x := by
      rw [← hsem.2.1 hτ_pos.le ht₀ x hxD]
      congr 1
      linarith
    rw [hsum]
    exact mem_preimage.mp (hprodW (mk_mem_prod ht₀_mem ht₁_mem))
  rcases Metric.eventually_nhds_iff.mp (hcont_σ.eventually (hW_open.mem_nhds hτ_in_W)) with
    ⟨ε, hε, hball⟩
  let δ : ℝ := min (ε / 2) (τ / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
  have hτ_sub_pos : 0 < τ - δ := by
    have : δ ≤ τ / 4 := min_le_right _ _
    linarith
  have hband : ∀ σ ∈ Icc (τ - δ) (τ + δ), S (t₀ + σ) x - S t₀ x ∈ K := by
    intro σ ⟨hσ_lo, hσ_hi⟩
    have hσ_nonneg : 0 ≤ σ := hτ_sub_pos.le.trans hσ_lo
    have hdist : dist σ τ < ε := by
      rw [Real.dist_eq]
      have h1 : |σ - τ| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have h2 : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      exact h1.trans_lt h2
    have hWσ : S (t₀ + σ) x - S t₀ x ∈ W := by
      have heq : S (t₀ + σ) x = S σ (S t₀ x) := by
        simpa [add_comm] using hsem.2.1 hσ_nonneg ht₀ x hxD
      simpa [heq] using hball hdist
    have hVσ : S (t₀ + σ) x - S t₀ x ∈ V :=
      hDV (S t₀ x) ht₀_D (S (t₀ + σ) x) (hinv (add_nonneg ht₀ hσ_nonneg) hxD)
    exact relConeInterior_subset_cone K V (hWV ⟨hWσ, hVσ⟩)
  have hiter : ∀ k : ℕ, 1 ≤ k → ∀ σ ∈ Icc (τ - δ) (τ + δ),
      S (t₀ + (k : ℝ) * σ) x - S t₀ x ∈ K := by
    intro k hk σ hσ
    have hσ_pos : 0 ≤ σ := hτ_sub_pos.le.trans hσ.1
    induction k, hk using Nat.le_induction with
    | base => simpa using hband σ hσ
    | succ m hm ih =>
      have hm_nonneg : 0 ≤ (m : ℝ) * σ := mul_nonneg (Nat.cast_nonneg m) hσ_pos
      have hstep : S (t₀ + ((m + 1 : ℕ) : ℝ) * σ) x - S (t₀ + (m : ℝ) * σ) x ∈ K := by
        have h1 : S (t₀ + ((m + 1 : ℕ) : ℝ) * σ) x = S ((m : ℝ) * σ) (S (t₀ + σ) x) := by
          rw [← hsem.2.1 hm_nonneg (add_nonneg ht₀ hσ_pos) x hxD]
          congr 1
          push_cast
          ring
        have h2 : S (t₀ + (m : ℝ) * σ) x = S ((m : ℝ) * σ) (S t₀ x) := by
          rw [← hsem.2.1 hm_nonneg ht₀ x hxD]
          congr 1
          ring
        rw [h1, h2]
        exact hstrong.1 hm_nonneg ht₀_D (hinv (add_nonneg ht₀ hσ_pos) hxD) (hband σ hσ)
      simpa [sub_add_sub_cancel] using K.add_mem hstep ih
  let M : ℕ := ⌈(τ + δ) / (2 * δ)⌉₊
  have hM_bound : τ + δ ≤ 2 * (M : ℝ) * δ := by
    have hceil : (τ + δ) / (2 * δ) ≤ (M : ℝ) := Nat.le_ceil _
    have hmul : τ + δ ≤ (M : ℝ) * (2 * δ) := (div_le_iff₀ (by linarith)).mp hceil
    linarith
  have hτδ_pos : 0 < τ + δ := by linarith
  have hray : ∀ r ≥ (M : ℝ) * (τ + δ), S (t₀ + r) x - S t₀ x ∈ K := by
    intro r hr
    have hr_nonneg : 0 ≤ r := (mul_nonneg (Nat.cast_nonneg M) hτδ_pos.le).trans hr
    let k : ℕ := ⌊r / (τ + δ)⌋₊ + 1
    have hk_pos : 1 ≤ k := Nat.le_add_left 1 _
    have hk_cast_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have hk_cast_eq : (k : ℝ) = (⌊r / (τ + δ)⌋₊ : ℝ) + 1 := by simp [k]
    have hM_le_fl : M ≤ ⌊r / (τ + δ)⌋₊ := Nat.le_floor ((le_div_iff₀ hτδ_pos).mpr hr)
    have hM_le_cast : (M : ℝ) ≤ (⌊r / (τ + δ)⌋₊ : ℝ) := by exact_mod_cast hM_le_fl
    let σ : ℝ := r / (k : ℝ)
    have hkr_eq : (k : ℝ) * σ = r := mul_div_cancel₀ r hk_cast_pos.ne'
    have hσ_hi : σ ≤ τ + δ := by
      rw [div_le_iff₀ hk_cast_pos]
      have hlt : r < ((⌊r / (τ + δ)⌋₊ : ℝ) + 1) * (τ + δ) :=
        (div_lt_iff₀ hτδ_pos).mp (Nat.lt_floor_add_one (r / (τ + δ)))
      nlinarith
    have hσ_lo : τ - δ ≤ σ := by
      rw [le_div_iff₀ hk_cast_pos]
      have hr_lo : (⌊r / (τ + δ)⌋₊ : ℝ) * (τ + δ) ≤ r :=
        (le_div_iff₀ hτδ_pos).mp (Nat.floor_le (div_nonneg hr_nonneg hτδ_pos.le))
      nlinarith
    rw [← hkr_eq]
    exact hiter k hk_pos σ ⟨hσ_lo, hσ_hi⟩
  let T₁ : ℝ := t₀ + (M : ℝ) * (τ + δ) + τ
  have hT₁_nonneg : 0 ≤ T₁ := by
    have : 0 ≤ (M : ℝ) * (τ + δ) := mul_nonneg (Nat.cast_nonneg M) hτδ_pos.le
    linarith
  have htail_ge_t₁ : ∀ t ≥ T₁, S t x - S t₁ x ∈ K := by
    intro t ht
    have hr_ge : (M : ℝ) * (τ + δ) ≤ t - τ - t₀ := by linarith
    have hr_nonneg : 0 ≤ t - τ - t₀ :=
      (mul_nonneg (Nat.cast_nonneg M) hτδ_pos.le).trans hr_ge
    have h1 : S t x = S τ (S (t₀ + (t - τ - t₀)) x) := by
      rw [← hsem.2.1 hτ_pos.le (add_nonneg ht₀ hr_nonneg) x hxD]
      congr 1
      linarith
    have h2 : S t₁ x = S τ (S t₀ x) := by
      rw [← hsem.2.1 hτ_pos.le ht₀ x hxD]
      congr 1
      linarith
    rw [h1, h2]
    exact hstrong.1 hτ_pos.le ht₀_D (hinv (add_nonneg ht₀ hr_nonneg) hxD) (hray _ hr_ge)
  have hp'_ge_St₁ : p' - S t₁ x ∈ K := by
    have hcl_set : IsClosed {z : E | z - S t₁ x ∈ (K : Set E)} :=
      hK_closed.preimage (continuous_id.sub continuous_const)
    have hsub_cl : closure (tailOrbit S {x} T₁) ⊆ {z : E | z - S t₁ x ∈ (K : Set E)} := by
      refine closure_minimal (fun z hz ↦ ?_) hcl_set
      rcases mem_iUnion₂.mp hz with ⟨s, hs, y, hy, rfl⟩
      rw [mem_singleton_iff.mp hy]
      exact htail_ge_t₁ s hs
    exact hsub_cl (omegaLimit_subset_closure_tailOrbit S {x} hT₁_nonneg hp1_om)
  have hSt₁_W : S t₁ x - p' ∈ W := mem_preimage.mp (hprodW (mk_mem_prod hpUp ht₁_mem))
  have hSt₁_gt_p' : S t₁ x - p' ∈ relConeInterior K V :=
    hWV ⟨hSt₁_W, hDV p' hp1_D (S t₁ x) (hinv (by linarith) hxD)⟩
  have heq : p' = S t₁ x :=
    eq_of_sub_mem_of_inf_neg_eq_bot hK_proper (relConeInterior_subset_cone K V hSt₁_gt_p')
      hp'_ge_St₁
  have hzero_in : (0 : E) ∈ relConeInterior K V := by
    simpa [heq] using hSt₁_gt_p'
  exact not_zero_mem_relConeInterior hK_proper hV_ne hzero_in

end SmithNonOrdering

section GlobalConvergenceBaseCases

variable [T2Space E]

/-- **Unique-stationary-point global convergence**: if a compact domain `D = [a, b]_{K, D}` has
cone minimum `a` and cone maximum `b`, and a $K$-monotone semiflow `S` on forward-invariant `D` has
`e_* ∈ D` as its unique stationary point in `D`, then every orbit in `D` converges to `e_*`. -/
theorem tendsto_unique_stationaryPoint_of_coneIcc {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥)
    {D : Set E} (hD_comp : IsCompact D) {a b e : E}
    (haD : a ∈ D) (hbD : b ∈ D)
    (hmin : ∀ z ∈ D, z - a ∈ K) (hmax : ∀ z ∈ D, b - z ∈ K)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (hmono : IsConeMonotoneOn K S D)
    (huniq : ∀ z ∈ D, IsStationaryPoint S z → z = e) :
    ∀ x ∈ D, Tendsto (fun t ↦ S t x) atTop (nhds e) := by
  have ha_mono : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → S t a - S s a ∈ K := by
    intro s t hs hst
    have hdiff : 0 ≤ t - s := sub_nonneg.mpr hst
    have heq : S t a = S s (S (t - s) a) := by
      rw [← hsem.2.1 hs hdiff a haD]
      congr 1
      linarith
    rw [heq]
    exact hmono hs haD (hinv hdiff haD) (hmin (S (t - s) a) (hinv hdiff haD))
  obtain ⟨ea, heaD, ha_tend, -⟩ :=
    exists_tendsto_of_cone_monotone hK_closed hK_proper hD_comp (fun t ht ↦ hinv ht haD) ha_mono
  have hea_eq : ea = e :=
    huniq ea heaD (isStationaryPoint_of_tendsto_orbit hsem hinv haD heaD ha_tend)
  subst hea_eq
  have hb_anti : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → S s b - S t b ∈ K := by
    intro s t hs hst
    have hdiff : 0 ≤ t - s := sub_nonneg.mpr hst
    have heq : S t b = S s (S (t - s) b) := by
      rw [← hsem.2.1 hs hdiff b hbD]
      congr 1
      linarith
    rw [heq]
    exact hmono hs (hinv hdiff hbD) hbD (hmax (S (t - s) b) (hinv hdiff hbD))
  obtain ⟨eb, hebD, hb_tend, -⟩ :=
    exists_tendsto_of_cone_antitone hK_closed hK_proper hD_comp (fun t ht ↦ hinv ht hbD) hb_anti
  have heb_eq : eb = ea :=
    huniq eb hebD (isStationaryPoint_of_tendsto_orbit hsem hinv hbD hebD hb_tend)
  subst heb_eq
  intro x hxD
  refine tendsto_of_cone_squeeze hK_closed hK_proper hD_comp ha_tend hb_tend
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hinv ht hxD)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hmono ht haD hxD (hmin x hxD))
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hmono ht hxD hbD (hmax x hxD))

/-- **One-dimensional / totally cone-ordered global convergence**: if a closed proper pointed cone
`K` totally orders a compact forward-invariant domain `D`, then every time-continuous trajectory of
a $K$-monotone semiflow on `D` is monotone and converges to a stationary point in `D`. -/
theorem exists_tendsto_stationaryPoint_of_cone_total {K : PointedCone ℝ E}
    (hK_closed : IsClosed (K : Set E)) (hK_proper : K ⊓ -K = ⊥)
    {D : Set E} (hD_comp : IsCompact D)
    (htotal : ∀ u ∈ D, ∀ v ∈ D, v - u ∈ K ∨ u - v ∈ K)
    {S : ℝ → E → E} (hsem : IsSemiflowOn S D) (hinv : IsForwardInvariant S D)
    (htime : ∀ z ∈ D, ContinuousOn (fun t ↦ S t z) (Ici 0))
    (hmono : IsConeMonotoneOn K S D)
    {x : E} (hxD : x ∈ D) :
    ∃ e ∈ D, IsStationaryPoint S e ∧ Tendsto (fun t ↦ S t x) atTop (nhds e) := by
  have hdichot : ∀ z ∈ D, (∀ t ≥ 0, S t z - z ∈ K) ∨ (∀ t ≥ 0, z - S t z ∈ K) := by
    intro z hzD
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨t₁, ht₁_ge, ht₁_not⟩, ⟨t₂, ht₂_ge, ht₂_not⟩⟩
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_ge fun h ↦ by
      subst h
      exact ht₁_not (by simp [hsem.1 z hzD])
    have hSt₁_lt : z - S t₁ z ∈ K :=
      (htotal z hzD (S t₁ z) (hinv ht₁_ge hzD)).resolve_left ht₁_not
    have hSt₁_ne : S t₁ z ≠ z := fun h ↦ ht₁_not (by simp [h])
    have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂_ge fun h ↦ by
      subst h
      exact ht₂_not (by simp [hsem.1 z hzD])
    have hSt₂_gt : S t₂ z - z ∈ K :=
      (htotal z hzD (S t₂ z) (hinv ht₂_ge hzD)).resolve_right ht₂_not
    have hno_period : ∀ p > 0, S p z ≠ z := by
      intro p hp hper
      have hper_nat : ∀ k : ℕ, S ((k : ℝ) * p) z = z := by
        intro k
        induction k with
        | zero => simpa using hsem.1 z hzD
        | succ k ih =>
          have hk0 : 0 ≤ (k : ℝ) * p := mul_nonneg (Nat.cast_nonneg k) hp.le
          rw [Nat.cast_succ, add_one_mul, hsem.2.1 hk0 hp.le z hzD, hper, ih]
      let O : Set E := (fun s ↦ S s z) '' Icc 0 p
      have hO_comp : IsCompact O :=
        isCompact_Icc.image_of_continuousOn ((htime z hzD).mono Icc_subset_Ici_self)
      have hO_sub_D : O ⊆ D := by
        rintro _ ⟨s, ⟨hs0, -⟩, rfl⟩
        exact hinv hs0 hzD
      let F : ↥O → Set E := fun w ↦ {y : E | w.1 - y ∈ (K : Set E)}
      have hF_closed : ∀ w : ↥O, IsClosed (F w) :=
        fun _ ↦ hK_closed.preimage (continuous_const.sub continuous_id)
      have hF_fin : ∀ s : Finset ↥O, (O ∩ ⋂ w ∈ s, F w).Nonempty := by
        classical
        intro s
        induction s using Finset.induction with
        | empty => exact ⟨z, ⟨0, ⟨le_rfl, hp.le⟩, hsem.1 z hzD⟩, by simp⟩
        | @insert w₀ s₀ _ ih =>
          rcases ih with ⟨y₀, hy₀O, hy₀F⟩
          rcases htotal y₀ (hO_sub_D hy₀O) w₀.1 (hO_sub_D w₀.2) with hle | hge
          · refine ⟨y₀, hy₀O, mem_iInter₂.mpr fun w hw ↦ ?_⟩
            rcases Finset.mem_insert.mp hw with rfl | hws₀
            · exact hle
            · exact mem_iInter₂.mp hy₀F w hws₀
          · refine ⟨w₀.1, w₀.2, mem_iInter₂.mpr fun w hw ↦ ?_⟩
            rcases Finset.mem_insert.mp hw with rfl | hws₀
            · change w.1 - w.1 ∈ K
              simp
            · have hwy₀ : w.1 - y₀ ∈ K := mem_iInter₂.mp hy₀F w hws₀
              change w.1 - w₀.1 ∈ K
              simpa [sub_add_sub_cancel] using K.add_mem hwy₀ hge
      obtain ⟨ymin, hyminO, hymin_le⟩ := hO_comp.inter_iInter_nonempty F hF_closed hF_fin
      rcases hyminO with ⟨rmin, ⟨hrmin0, hrminp⟩, hrmin_eq⟩
      dsimp only at hrmin_eq
      have hyminD : ymin ∈ D := hO_sub_D ⟨rmin, ⟨hrmin0, hrminp⟩, hrmin_eq⟩
      have hsurj : ∀ h ≥ 0, ∃ w ∈ O, S h w = ymin := by
        intro h hh
        let k : ℕ := ⌈h / p⌉₊ + 1
        have hk_ge : h ≤ (k : ℝ) * p + rmin := by
          have h1 : h ≤ (⌈h / p⌉₊ : ℝ) * p := (div_le_iff₀ hp).mp (Nat.le_ceil _)
          have h2 : (⌈h / p⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_succ _
          have h3 : (⌈h / p⌉₊ : ℝ) * p ≤ (k : ℝ) * p := mul_le_mul_of_nonneg_right h2 hp.le
          linarith
        let u : ℝ := (k : ℝ) * p + rmin - h
        have hu0 : 0 ≤ u := sub_nonneg.mpr hk_ge
        let m : ℕ := ⌊u / p⌋₊
        let rem : ℝ := u - (m : ℝ) * p
        have hrem0 : 0 ≤ rem :=
          sub_nonneg.mpr ((le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hu0 hp.le)))
        have hremp : rem ≤ p := by
          have : u < ((m : ℝ) + 1) * p := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
          linarith
        refine ⟨S rem z, ⟨rem, ⟨hrem0, hremp⟩, rfl⟩, ?_⟩
        have hrem_eq : S u z = S rem z := by
          have hu_split : u = rem + (m : ℝ) * p := by ring
          rw [hu_split, hsem.2.1 hrem0 (mul_nonneg (Nat.cast_nonneg m) hp.le) z hzD, hper_nat m]
        rw [← hrem_eq, ← hsem.2.1 hh hu0 z hzD]
        have hsum_eq : h + u = rmin + (k : ℝ) * p := by
          dsimp [u]
          ring
        rw [hsum_eq, hsem.2.1 hrmin0 (mul_nonneg (Nat.cast_nonneg k) hp.le) z hzD, hper_nat k,
          hrmin_eq]
      have hymin_stat : IsStationaryPoint S ymin := by
        intro h hh
        obtain ⟨w, hwO, hw_eq⟩ := hsurj h hh
        have h1 : ymin - S h ymin ∈ K := by
          have hstep : S h w - S h ymin ∈ K :=
            hmono hh hyminD (hO_sub_D hwO) (mem_iInter.mp hymin_le ⟨w, hwO⟩)
          simpa [hw_eq] using hstep
        have h2 : S h ymin - ymin ∈ K := by
          have hSh_O : S h ymin ∈ O := by
            let m : ℕ := ⌊(h + rmin) / p⌋₊
            let rem : ℝ := (h + rmin) - (m : ℝ) * p
            have hrem0 : 0 ≤ rem := sub_nonneg.mpr
              ((le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (add_nonneg hh hrmin0) hp.le)))
            have hremp : rem ≤ p := by
              have : h + rmin < ((m : ℝ) + 1) * p :=
                (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
              linarith
            refine ⟨rem, ⟨hrem0, hremp⟩, ?_⟩
            dsimp only
            have hsplit : h + rmin = rem + (m : ℝ) * p := by ring
            rw [← hrmin_eq, ← hsem.2.1 hh hrmin0 z hzD, hsplit,
              hsem.2.1 hrem0 (mul_nonneg (Nat.cast_nonneg m) hp.le) z hzD, hper_nat m]
          exact mem_iInter.mp hymin_le ⟨S h ymin, hSh_O⟩
        exact eq_of_sub_mem_of_inf_neg_eq_bot hK_proper h1 h2
      have hz_eq_ymin : z = ymin := by
        have hpr : 0 ≤ p - rmin := sub_nonneg.mpr hrminp
        calc
          z = S p z := hper.symm
          _ = S (p - rmin + rmin) z := by ring_nf
          _ = S (p - rmin) (S rmin z) := hsem.2.1 hpr hrmin0 z hzD
          _ = S (p - rmin) ymin := by rw [hrmin_eq]
          _ = ymin := hymin_stat hpr
      have hz_stat : IsStationaryPoint S z := hz_eq_ymin ▸ hymin_stat
      exact hSt₁_ne (hz_stat ht₁_ge)
    let V₁ : Set ℝ := {t : ℝ | 0 < t ∧ z - S t z ∉ (K : Set E)}
    let V₂ : Set ℝ := {t : ℝ | 0 < t ∧ S t z - z ∉ (K : Set E)}
    have hV₁_open : IsOpen V₁ := isOpen_iff_mem_nhds.mpr fun t ⟨ht, hnot⟩ ↦
      Filter.eventually_and.mpr ⟨Ioi_mem_nhds ht,
        (continuousAt_const.sub ((htime z hzD).continuousAt (Ici_mem_nhds ht))).eventually
          (hK_closed.isOpen_compl.mem_nhds hnot)⟩
    have hV₂_open : IsOpen V₂ := isOpen_iff_mem_nhds.mpr fun t ⟨ht, hnot⟩ ↦
      Filter.eventually_and.mpr ⟨Ioi_mem_nhds ht,
        (((htime z hzD).continuousAt (Ici_mem_nhds ht)).sub continuousAt_const).eventually
          (hK_closed.isOpen_compl.mem_nhds hnot)⟩
    have hcovV : Ioi (0 : ℝ) ⊆ V₁ ∪ V₂ := fun t ht ↦ by
      rcases htotal z hzD (S t z) (hinv (le_of_lt ht) hzD) with h1 | h2
      · exact Or.inl ⟨ht, fun h2 ↦ hno_period t ht
          (eq_of_sub_mem_of_inf_neg_eq_bot hK_proper h1 h2).symm⟩
      · exact Or.inr ⟨ht, fun h1 ↦ hno_period t ht
          (eq_of_sub_mem_of_inf_neg_eq_bot hK_proper h1 h2).symm⟩
    obtain ⟨t₀, ht₀, ⟨-, hn2⟩, ⟨-, hn1⟩⟩ := isPreconnected_Ioi V₁ V₂ hV₁_open hV₂_open hcovV
      ⟨t₂, ht₂_pos, ht₂_pos, ht₂_not⟩ ⟨t₁, ht₁_pos, ht₁_pos, ht₁_not⟩
    rcases htotal z hzD (S t₀ z) (hinv (le_of_lt ht₀) hzD) with h1 | h2
    · exact hn1 h1
    · exact hn2 h2
  rcases hdichot x hxD with hup | hdown
  · have hmono_orb : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → S t x - S s x ∈ K := by
      intro s t hs hst
      have hd : 0 ≤ t - s := sub_nonneg.mpr hst
      have heq : S t x = S s (S (t - s) x) := by
        rw [← hsem.2.1 hs hd x hxD]
        congr 1
        linarith
      rw [heq]
      exact hmono hs hxD (hinv hd hxD) (hup (t - s) hd)
    obtain ⟨e, heD, htend, -⟩ :=
      exists_tendsto_of_cone_monotone hK_closed hK_proper hD_comp (fun t ht ↦ hinv ht hxD)
        hmono_orb
    exact ⟨e, heD, isStationaryPoint_of_tendsto_orbit hsem hinv hxD heD htend, htend⟩
  · have hanti_orb : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → S s x - S t x ∈ K := by
      intro s t hs hst
      have hd : 0 ≤ t - s := sub_nonneg.mpr hst
      have heq : S t x = S s (S (t - s) x) := by
        rw [← hsem.2.1 hs hd x hxD]
        congr 1
        linarith
      rw [heq]
      exact hmono hs (hinv hd hxD) hxD (hdown (t - s) hd)
    obtain ⟨e, heD, htend, -⟩ :=
      exists_tendsto_of_cone_antitone hK_closed hK_proper hD_comp (fun t ht ↦ hinv ht hxD)
        hanti_orb
    exact ⟨e, heD, isStationaryPoint_of_tendsto_orbit hsem hinv hxD heD htend, htend⟩

end GlobalConvergenceBaseCases

end EndpointAttraction

end TopologicalConeMonotonicity

end ConeMonotonicity

end Dynamics
