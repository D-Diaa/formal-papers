module

public import PaperLib.Analysis.Normed.GeneralizedProjection.UniformConvexNorm
public import PaperLib.Optimization.VariationalAnalysis.EquilibriumProblem.Defs

import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Equilibrium Problem Resolvents in Banach and Hilbert Spaces

Blum–Oettli / Takahashi–Zembayashi resolvent sets, canonical single-valued resolvent operators
$T_r^f(x)$, existence and uniqueness on smooth strictly convex reflexive Banach spaces (in
particular uniformly convex smooth Banach spaces), fixed-point equivalence with $\mathrm{EP}(C, f)$,
Lyapunov functional firm-type inequalities, specializations to Stampacchia variational inequalities
and Hilbert spaces, and concrete positive and non-convexity/non-closedness sharpness witnesses.

## Main declarations

- `PaperLib.Optimization.equilibriumResolventSet`,
  `PaperLib.Optimization.equilibriumResolventSet_def`,
  `PaperLib.Optimization.mem_equilibriumResolventSet_iff`,
  `PaperLib.Optimization.equilibriumResolventSet_subset`,
  `PaperLib.Optimization.equilibriumResolventSet_empty`: resolvent set
  $T_r^f(x) = \{z \in C \mid \forall y \in C,\, 0 \le f(z, y) + \frac{1}{r}
  \langle J z - J x, y - z \rangle\}$ on smooth real spaces.
- `PaperLib.Optimization.equilibriumResolvent`, `PaperLib.Optimization.equilibriumResolvent_def`,
  `PaperLib.Optimization.equilibriumResolvent_eq_of_not_exists`,
  `PaperLib.Optimization.equilibriumResolvent_spec_of_exists`: chosen resolvent operator
  $T_r^f(x)$ with totalized-value guard (`0` when empty).
- `PaperLib.Optimization.equilibriumResolventSet_subsingleton`,
  `PaperLib.Optimization.existsUnique_mem_equilibriumResolventSet`,
  `PaperLib.Optimization.existsUnique_mem_equilibriumResolventSet_of_uniformConvex`: uniqueness and
  unconditional existence under standard Lean axioms of the equilibrium resolvent on smooth
  strictly convex reflexive (or uniformly convex complete) Banach spaces via Hahn–Banach
  coercivity, weak compactness, and KKM intersection.
- `PaperLib.Optimization.equilibriumResolvent_mem`,
  `PaperLib.Optimization.mem_equilibriumResolventSet_equilibriumResolvent`,
  `PaperLib.Optimization.eq_equilibriumResolvent_iff`,
  `PaperLib.Optimization.isFixedPt_equilibriumResolvent_iff`,
  `PaperLib.Optimization.fixedPoints_equilibriumResolvent`,
  `PaperLib.Optimization.lyapunovFunctional_equilibriumResolvent_add_le`,
  `PaperLib.Optimization.lyapunovFunctional_equilibriumResolvent_add_le_of_uniformConvex`: core
  resolvent API, fixed-point characterization $\mathrm{Fix}(T_r^f) = \mathrm{EP}(C, f)$, and
  Lyapunov three-point contraction inequality.
- `PaperLib.Optimization.viResolventSet`, `PaperLib.Optimization.viResolvent`,
  `PaperLib.Optimization.existsUnique_mem_viResolventSet`,
  `PaperLib.Optimization.existsUnique_mem_viResolventSet_of_uniformConvex`,
  `PaperLib.Optimization.viResolvent_mem`,
  `PaperLib.Optimization.mem_viResolventSet_viResolvent`,
  `PaperLib.Optimization.eq_viResolvent_iff`,
  `PaperLib.Optimization.isFixedPt_viResolvent_iff`,
  `PaperLib.Optimization.fixedPoints_viResolvent`,
  `PaperLib.Optimization.lyapunovFunctional_viResolvent_add_le`,
  `PaperLib.Optimization.lyapunovFunctional_viResolvent_add_le_of_uniformConvex`: Stampacchia
  variational inequality resolvent API.
- `PaperLib.InnerProductSpace.mem_equilibriumResolventSet_hilbert_iff`,
  `PaperLib.InnerProductSpace.existsUnique_mem_equilibriumResolventSet_hilbert`,
  `PaperLib.InnerProductSpace.norm_sub_equilibriumResolvent_sq_add_le`,
  `PaperLib.InnerProductSpace.mem_viResolventSet_comp_toDual_iff`,
  `PaperLib.InnerProductSpace.existsUnique_mem_viResolventSet_hilbert`: Hilbert-space inner-product
  specializations.
- `PaperLib.Optimization.equilibriumResolvent_Ici_mul_sub`,
  `PaperLib.Optimization.viResolventSet_pair_zero_empty`,
  `PaperLib.Optimization.equilibriumResolventSet_Ioo_zero_empty`: positive witness on `[0, ∞)` and
  sharpness counterexamples when convexity or closedness of `C` is dropped.

## References

- E. Blum and W. Oettli, *From optimization and variational inequalities to equilibrium problems*,
  Mathematics Student 63 (1994), 123–145.
- D. S. Kinderlehrer and G. Stampacchia, *An Introduction to Variational Inequalities and Their
  Applications*, Society for Industrial and Applied Mathematics, 2000,
  doi:10.1137/1.9780898719451.
- F. Facchinei and J.-S. Pang, *Finite-Dimensional Variational Inequalities and Complementarity
  Problems*, Springer, 2004, doi:10.1007/b97544.
- A. Tada and W. Takahashi, *Weak and strong convergence theorems for a nonexpansive mapping and an
  equilibrium problem*, Journal of Optimization Theory and Applications 133 (2007), 359–370,
  doi:10.1007/s10957-007-9187-z.
- S. Takahashi and W. Takahashi, *Strong convergence theorem for a generalized equilibrium problem
  and a nonexpansive mapping in a Hilbert space*, Nonlinear Analysis 69 (2008), 1025–1033,
  doi:10.1016/j.na.2008.02.042.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham, 2017, doi:10.1007/978-3-319-48311-5.
-/

public section

open Filter Set NormedSpace
open PaperLib.NormedSpace (lyapunovFunctional lyapunovFunctional_three_point)
open scoped InnerProductSpace Topology

namespace PaperLib.Optimization

/-! ### Equilibrium Resolvent Sets and Choice Operator -/

section ResolventDefs

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]

/-- The resolvent set $T_r^f(x)$ of a bifunction $f : E \to E \to \mathbb{R}$ on $C \subseteq E$
with step parameter $r$: points $z \in C$ such that
$0 \le f(z, y) + \frac{1}{r} \langle J z - J x, y - z \rangle$ for all $y \in C$. -/
@[expose]
def equilibriumResolventSet (C : Set E) (f : E → E → ℝ) (r : ℝ) (x : E) : Set E :=
  {z ∈ C | ∀ y ∈ C, 0 ≤ f z y + (1 / r) * (dualityMap ℝ z - dualityMap ℝ x) (y - z)}

/-- Definitional unfolding of `PaperLib.Optimization.equilibriumResolventSet`. -/
lemma equilibriumResolventSet_def (C : Set E) (f : E → E → ℝ) (r : ℝ) (x : E) :
    equilibriumResolventSet C f r x =
      {z ∈ C | ∀ y ∈ C, 0 ≤ f z y + (1 / r) * (dualityMap ℝ z - dualityMap ℝ x) (y - z)} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.equilibriumResolventSet`. -/
@[grind =]
lemma mem_equilibriumResolventSet_iff {C : Set E} {f : E → E → ℝ} {r : ℝ} {x z : E} :
    z ∈ equilibriumResolventSet C f r x ↔
      z ∈ C ∧ ∀ y ∈ C, 0 ≤ f z y + (1 / r) * (dualityMap ℝ z - dualityMap ℝ x) (y - z) :=
  Iff.rfl

/-- Every element of `equilibriumResolventSet C f r x` belongs to `C`. -/
lemma equilibriumResolventSet_subset (C : Set E) (f : E → E → ℝ) (r : ℝ) (x : E) :
    equilibriumResolventSet C f r x ⊆ C :=
  fun _ hz ↦ hz.1

/-- On the empty domain, `equilibriumResolventSet` is empty. -/
@[simp]
lemma equilibriumResolventSet_empty (f : E → E → ℝ) (r : ℝ) (x : E) :
    equilibriumResolventSet (∅ : Set E) f r x = ∅ := by
  ext z; simp [mem_equilibriumResolventSet_iff]

/-- The chosen equilibrium resolvent $T_r^f(x)$ on a smooth real space, returning an element of
`equilibriumResolventSet C f r x` when one exists and `0` otherwise. -/
noncomputable def equilibriumResolvent (C : Set E) (f : E → E → ℝ) (r : ℝ) (x : E) : E := by
  classical
  exact if h : ∃ z, z ∈ equilibriumResolventSet C f r x then h.choose else 0

/-- Definitional unfolding of `PaperLib.Optimization.equilibriumResolvent`. -/
lemma equilibriumResolvent_def (C : Set E) (f : E → E → ℝ) (r : ℝ) (x : E) :
    equilibriumResolvent C f r x = by
      classical
      exact if h : ∃ z, z ∈ equilibriumResolventSet C f r x then h.choose else 0 := by
  rw [equilibriumResolvent]

/-- Totalized-value guard: when `equilibriumResolventSet C f r x` is empty,
`equilibriumResolvent C f r x` equals `0`. -/
lemma equilibriumResolvent_eq_of_not_exists {C : Set E} {f : E → E → ℝ} {r : ℝ} {x : E}
    (h : ¬ ∃ z, z ∈ equilibriumResolventSet C f r x) :
    equilibriumResolvent C f r x = 0 := by
  classical
  rw [equilibriumResolvent_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Whenever `equilibriumResolventSet C f r x` is nonempty, `equilibriumResolvent C f r x`
belongs to it. -/
lemma equilibriumResolvent_spec_of_exists {C : Set E} {f : E → E → ℝ} {r : ℝ} {x : E}
    (h : ∃ z, z ∈ equilibriumResolventSet C f r x) :
    equilibriumResolvent C f r x ∈ equilibriumResolventSet C f r x := by
  classical
  have heq : equilibriumResolvent C f r x = h.choose := by
    simp only [equilibriumResolvent_def, h, ↓reduceDIte]
  rw [heq]
  exact h.choose_spec

/-- On the empty domain, `equilibriumResolvent` returns `0`. -/
@[simp]
lemma equilibriumResolvent_empty (f : E → E → ℝ) (r : ℝ) (x : E) :
    equilibriumResolvent (∅ : Set E) f r x = 0 :=
  equilibriumResolvent_eq_of_not_exists fun ⟨_, h⟩ ↦ by
    simp at h

end ResolventDefs

/-! ### Uniqueness, Coercivity, and Existence of the Equilibrium Resolvent -/

section ExistenceAndUniqueness

private lemma dualityMap_strictMono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsSmoothNorm E] [StrictConvexSpace ℝ E] {x y : E} (hxy : x ≠ y) :
    0 < (dualityMap ℝ x - dualityMap ℝ y) (x - y) := by
  simpa only [dualityMapP_two] using dualityMapP_strictMono one_lt_two hxy

private lemma dualityMap_mono_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsSmoothNorm E] [StrictConvexSpace ℝ E] (x y : E) :
    0 ≤ (dualityMap ℝ x - dualityMap ℝ y) (x - y) := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · exact (dualityMap_strictMono hne).le

private lemma continuous_dualityMap_eval {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [IsSmoothNorm E] (y : E) :
    Continuous (fun x : E ↦ dualityMap ℝ x y) := by
  simpa only [dualityMapP_two] using continuous_dualityMapP_eval one_lt_two y

/-- Uniqueness of the equilibrium resolvent on a smooth strictly convex real normed space:
if $r > 0$ and $f(z, y) + f(y, z) \le 0$ on $C$, then `equilibriumResolventSet C f r x` is a
subsingleton. -/
theorem equilibriumResolventSet_subsingleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsSmoothNorm E] [StrictConvexSpace ℝ E] {C : Set E} {f : E → E → ℝ}
    (hmono : ∀ z ∈ C, ∀ y ∈ C, f z y + f y z ≤ 0) {r : ℝ} (hr : 0 < r) (x : E) :
    (equilibriumResolventSet C f r x).Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  rw [mem_equilibriumResolventSet_iff] at hz₁ hz₂
  by_contra hne
  have h1 := hz₁.2 z₂ hz₂.1
  have h2 := hz₂.2 z₁ hz₁.1
  have hm := hmono z₁ hz₁.1 z₂ hz₂.1
  have hd : 0 < (dualityMap ℝ z₁ - dualityMap ℝ z₂) (z₁ - z₂) := dualityMap_strictMono hne
  have hpair :
      (dualityMap ℝ z₁ - dualityMap ℝ x) (z₂ - z₁) +
        (dualityMap ℝ z₂ - dualityMap ℝ x) (z₁ - z₂) =
      -((dualityMap ℝ z₁ - dualityMap ℝ z₂) (z₁ - z₂)) := by
    have hrev : z₂ - z₁ = -(z₁ - z₂) := by abel
    rw [hrev, map_neg]
    simp only [sub_apply]
    ring
  have hcomb :
      0 ≤ (f z₁ z₂ + f z₂ z₁) +
        (1 / r) * ((dualityMap ℝ z₁ - dualityMap ℝ x) (z₂ - z₁) +
          (dualityMap ℝ z₂ - dualityMap ℝ x) (z₁ - z₂)) := by
    linarith
  rw [hpair] at hcomb
  have hpos : 0 < (1 / r) * (dualityMap ℝ z₁ - dualityMap ℝ z₂) (z₁ - z₂) :=
    mul_pos (one_div_pos.mpr hr) hd
  linarith

private lemma isEquilibriumBifunction_mono_subset {E : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] {C K : Set E} {f : E → E → ℝ}
    (hf : IsEquilibriumBifunction C f) (hKC : K ⊆ C) (hK_conv : Convex ℝ K) :
    IsEquilibriumBifunction K f := by
  rw [isEquilibriumBifunction_iff]
  refine ⟨fun x hx ↦ hf.self_eq_zero (hKC hx),
    fun x hx y hy ↦ hf.mono_add_le (hKC hx) (hKC hy),
    fun x hx y hy z hz ↦ hf.limsup_le (hKC hx) (hKC hy) (hKC hz),
    fun x hx ↦ (hf.convexOn (hKC hx)).subset hKC hK_conv,
    fun x hx ↦ (hf.lowerSemicontinuousOn (hKC hx)).mono hKC⟩

private lemma isEquilibriumBifunction_resolventPerturb {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [IsSmoothNorm E] [StrictConvexSpace ℝ E] {C : Set E}
    (hC_conv : Convex ℝ C) {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f)
    {r : ℝ} (hr : 0 < r) (x : E) :
    IsEquilibriumBifunction C
      (fun z y ↦ f z y + (1 / r) * (dualityMap ℝ z - dualityMap ℝ x) (y - z)) := by
  rw [isEquilibriumBifunction_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp [hf.self_eq_zero hz]
  · intro z hz y hy
    have hpair :
        (dualityMap ℝ z - dualityMap ℝ x) (y - z) +
          (dualityMap ℝ y - dualityMap ℝ x) (z - y) =
        -((dualityMap ℝ z - dualityMap ℝ y) (z - y)) := by
      have hrev : y - z = -(z - y) := by abel
      rw [hrev, map_neg]
      simp only [sub_apply]
      ring
    have hm := hf.mono_add_le hz hy
    have hd := dualityMap_mono_nonneg z y
    have hmul :
        (1 / r) * (dualityMap ℝ z - dualityMap ℝ x) (y - z) +
          (1 / r) * (dualityMap ℝ y - dualityMap ℝ x) (z - y) =
        -((1 / r) * (dualityMap ℝ z - dualityMap ℝ y) (z - y)) := by
      rw [← mul_add, hpair, mul_neg]
    have hr_nonneg : 0 ≤ (1 / r) * (dualityMap ℝ z - dualityMap ℝ y) (z - y) :=
      mul_nonneg (one_div_pos.mpr hr).le hd
    linarith [hmul]
  · intro z hz y hy w hw
    let γ : ℝ → E := fun t ↦ t • w + (1 - t) • z
    let p : E → ℝ := fun u ↦ (1 / r) * (dualityMap ℝ u - dualityMap ℝ x) (y - u)
    have hp_eq : ∀ u : E,
        p u = (1 / r) * (dualityMap ℝ u y - ‖u‖ ^ 2 - dualityMap ℝ x (y - u)) := fun u ↦ by
      simp only [p, sub_apply, map_sub, dualityMap_apply_self, RCLike.ofReal_real_eq_id, id_eq]
      ring
    have hp_cont : Continuous p := by
      have heq : p = fun u : E ↦
          (1 / r) * (dualityMap ℝ u y - ‖u‖ ^ 2 - dualityMap ℝ x (y - u)) := funext hp_eq
      rw [heq]
      exact continuous_const.mul
        (((continuous_dualityMap_eval y).sub (continuous_norm.pow 2)).sub
          ((dualityMap ℝ x).continuous.comp (continuous_const.sub continuous_id)))
    have hγ_cont : Continuous γ :=
      (continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)
    have hγ_zero : γ 0 = z := by simp [γ]
    have hcomp : Continuous (fun t : ℝ ↦ p (γ t)) := hp_cont.comp hγ_cont
    have hp_tendsto : Tendsto (fun t : ℝ ↦ p (γ t)) (𝓝[>] (0 : ℝ)) (𝓝 (p z)) := by
      have h0 : Tendsto (fun t : ℝ ↦ p (γ t)) (𝓝 (0 : ℝ)) (𝓝 (p z)) := by
        simpa [hγ_zero] using hcomp.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    have hp_ereal :
        Tendsto (fun t : ℝ ↦ (p (γ t) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (p z : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp hp_tendsto
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    have hp_limsup : Filter.limsup (fun t : ℝ ↦ (p (γ t) : EReal)) (𝓝[>] 0) = (p z : EReal) :=
      hp_ereal.limsup_eq
    have hp_ne_top : Filter.limsup (fun t : ℝ ↦ (p (γ t) : EReal)) (𝓝[>] 0) ≠ ⊤ := by
      rw [hp_limsup]; exact EReal.coe_ne_top _
    have hp_ne_bot : Filter.limsup (fun t : ℝ ↦ (p (γ t) : EReal)) (𝓝[>] 0) ≠ ⊥ := by
      rw [hp_limsup]; exact EReal.coe_ne_bot _
    have hf_lim := hf.limsup_le hz hy hw
    have hsum_fun :
        (fun t : ℝ ↦ ((f (γ t) y + p (γ t) : ℝ) : EReal)) =
          (fun t : ℝ ↦ (f (γ t) y : EReal)) + (fun t : ℝ ↦ (p (γ t) : EReal)) := by
      ext t
      simp [EReal.coe_add]
    calc Filter.limsup (fun t : ℝ ↦ ((f (γ t) y + p (γ t) : ℝ) : EReal)) (𝓝[>] 0)
        = Filter.limsup ((fun t : ℝ ↦ (f (γ t) y : EReal)) +
            (fun t : ℝ ↦ (p (γ t) : EReal))) (𝓝[>] 0) := by rw [hsum_fun]
      _ ≤ Filter.limsup (fun t : ℝ ↦ (f (γ t) y : EReal)) (𝓝[>] 0) +
            Filter.limsup (fun t : ℝ ↦ (p (γ t) : EReal)) (𝓝[>] 0) :=
          EReal.limsup_add_le (Or.inr hp_ne_top) (Or.inr hp_ne_bot)
      _ ≤ (f z y : EReal) + (p z : EReal) := add_le_add hf_lim hp_limsup.le
      _ = ((f z y + p z : ℝ) : EReal) := by simp
  · intro z hz
    have hlin : ConvexOn ℝ C (fun y : E ↦ (1 / r) * (dualityMap ℝ z - dualityMap ℝ x) y) :=
      ((1 / r) • (dualityMap ℝ z - dualityMap ℝ x)).toLinearMap.convexOn hC_conv
    have haff : ConvexOn ℝ C (fun y : E ↦ (1 / r) * (dualityMap ℝ z - dualityMap ℝ x) (y - z)) := by
      refine (hlin.add_const (-(1 / r) * (dualityMap ℝ z - dualityMap ℝ x) z)).congr fun y _ ↦ ?_
      simp only [Pi.add_apply, map_sub]
      ring
    exact (hf.convexOn hz).add haff
  · intro z hz
    have hcont : Continuous (fun y : E ↦ (1 / r) * (dualityMap ℝ z - dualityMap ℝ x) (y - z)) :=
      continuous_const.mul
        ((dualityMap ℝ z - dualityMap ℝ x).continuous.comp (continuous_id.sub continuous_const))
    exact (hf.lowerSemicontinuousOn hz).add
      (hcont.lowerSemicontinuous.lowerSemicontinuousOn C)

private lemma norm_lt_of_resolvent_coercive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsSmoothNorm E] {C : Set E} {f : E → E → ℝ} (hmono : ∀ z ∈ C, ∀ y ∈ C, f z y + f y z ≤ 0)
    {r : ℝ} (hr : 0 < r) (x y₀ : E) (hy₀ : y₀ ∈ C) {ℓ : E →L[ℝ] ℝ} {c : ℝ}
    (haff : ∀ z ∈ C, ℓ z + c ≤ f y₀ z) :
    let R : ℝ := max ‖y₀‖ (‖y₀‖ + ‖x‖ + r * ‖ℓ‖ + (‖x‖ * ‖y₀‖ + r * |c|)) + 1
    ‖y₀‖ < R ∧
    ∀ z ∈ C, 0 ≤ f z y₀ + (1 / r) * (dualityMap ℝ z - dualityMap ℝ x) (y₀ - z) → ‖z‖ < R := by
  intro R
  let A : ℝ := ‖y₀‖ + ‖x‖ + r * ‖ℓ‖
  let B : ℝ := ‖x‖ * ‖y₀‖ + r * |c|
  have hA_nonneg : 0 ≤ A := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  have hR_y₀ : ‖y₀‖ < R := by
    have h1 : ‖y₀‖ ≤ max ‖y₀‖ (A + B) := le_max_left _ _
    dsimp only [R, A, B]
    linarith
  refine ⟨hR_y₀, fun z hz hgz ↦ ?_⟩
  have hfz : f z y₀ ≤ -(ℓ z + c) := by
    have hm := hmono z hz y₀ hy₀
    have ha := haff z hz
    linarith
  have hpair_le : (dualityMap ℝ z - dualityMap ℝ x) (z - y₀) ≤ -r * (ℓ z + c) := by
    have hmul : 0 ≤ r * f z y₀ + (dualityMap ℝ z - dualityMap ℝ x) (y₀ - z) := by
      have h1 := mul_le_mul_of_nonneg_left hgz hr.le
      have h2 : r * (f z y₀ + (1 / r) * (dualityMap ℝ z - dualityMap ℝ x) (y₀ - z)) =
          r * f z y₀ + (dualityMap ℝ z - dualityMap ℝ x) (y₀ - z) := by
        field_simp [hr.ne']
      linarith
    have hrev : y₀ - z = -(z - y₀) := by abel
    rw [hrev, map_neg] at hmul
    have hrfz : r * f z y₀ ≤ -r * (ℓ z + c) := by
      nlinarith [mul_le_mul_of_nonneg_left hfz hr.le]
    linarith
  have hzy₀ : dualityMap ℝ z y₀ ≤ ‖z‖ * ‖y₀‖ :=
    (le_abs_self _).trans (((dualityMap ℝ z).le_opNorm y₀).trans_eq (by rw [norm_dualityMap]))
  have hxz : dualityMap ℝ x z ≤ ‖x‖ * ‖z‖ :=
    (le_abs_self _).trans (((dualityMap ℝ x).le_opNorm z).trans_eq (by rw [norm_dualityMap]))
  have hxy₀ : -dualityMap ℝ x y₀ ≤ ‖x‖ * ‖y₀‖ := by
    have h1 : |dualityMap ℝ x y₀| ≤ ‖x‖ * ‖y₀‖ := by
      simpa [Real.norm_eq_abs, norm_dualityMap] using (dualityMap ℝ x).le_opNorm y₀
    exact (neg_le_abs _).trans h1
  have hℓz : -ℓ z ≤ ‖ℓ‖ * ‖z‖ := by
    have h1 : |ℓ z| ≤ ‖ℓ‖ * ‖z‖ := ℓ.le_opNorm z
    exact (neg_le_abs _).trans h1
  have hc_abs : -c ≤ |c| := neg_le_abs c
  have hquad : ‖z‖ ^ 2 ≤ A * ‖z‖ + B := by
    have hexp : (dualityMap ℝ z - dualityMap ℝ x) (z - y₀) =
        ‖z‖ ^ 2 - dualityMap ℝ z y₀ - dualityMap ℝ x z + dualityMap ℝ x y₀ := by
      simp only [sub_apply, map_sub, dualityMap_apply_self, RCLike.ofReal_real_eq_id, id_eq]
      ring
    have hrℓ : -r * ℓ z ≤ r * ‖ℓ‖ * ‖z‖ := by nlinarith
    have hrc : -r * c ≤ r * |c| := by nlinarith
    have hrc_sum : -r * (ℓ z + c) = -r * ℓ z + -r * c := by ring
    have hdist :
        (‖y₀‖ + ‖x‖ + r * ‖ℓ‖) * ‖z‖ = ‖z‖ * ‖y₀‖ + ‖x‖ * ‖z‖ + r * ‖ℓ‖ * ‖z‖ := by ring
    dsimp only [A, B]
    linarith [hexp, hrc_sum, hdist]
  by_contra! hge
  have hR_ge : A + B + 1 ≤ R := by
    have h1 : A + B ≤ max ‖y₀‖ (A + B) := le_max_right _ _
    dsimp only [R, A, B]
    linarith
  have hz_ge : A + B + 1 ≤ ‖z‖ := hR_ge.trans hge
  have hz_pos : 0 < ‖z‖ := by linarith [hA_nonneg, hB_nonneg, hz_ge]
  have h1_le : 1 ≤ ‖z‖ := by linarith [hA_nonneg, hB_nonneg, hz_ge]
  have hB_le : B ≤ B * ‖z‖ := le_mul_of_one_le_right hB_nonneg h1_le
  have hstrict : (A + B) * ‖z‖ < (A + B + 1) * ‖z‖ := by nlinarith [hz_pos]
  have hsq_ge : (A + B + 1) * ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith [hz_ge, hz_pos]
  linarith [hquad, hB_le, hstrict, hsq_ge]

/-- **Blum–Oettli / Takahashi–Zembayashi existence and uniqueness theorem**: in a smooth, strictly
convex, reflexive real Banach space, for every nonempty closed convex set $C$, equilibrium
bifunction $f$ on $C$, $r > 0$, and $x \in E$, there exists a unique point $z \in C$ such that
$0 \le f(z, y) + \frac{1}{r} \langle J z - J x, y - z \rangle$ for all $y \in C$. -/
theorem existsUnique_mem_equilibriumResolventSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [IsSmoothNorm E] [StrictConvexSpace ℝ E]
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) {r : ℝ} (hr : 0 < r) (x : E) :
    ∃! z : E, z ∈ equilibriumResolventSet C f r x := by
  obtain ⟨y₀, hy₀⟩ := hC_ne
  let g : E → E → ℝ := fun z y ↦ f z y + (1 / r) * (dualityMap ℝ z - dualityMap ℝ x) (y - z)
  have hg : IsEquilibriumBifunction C g :=
    isEquilibriumBifunction_resolventPerturb hC_conv hf hr x
  have hloc : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' ℝ
  obtain ⟨ℓ, c, hℓ_le, _⟩ :=
    (hf.convexOn hy₀).exists_affine_le_of_lt (𝕜 := ℝ) hy₀
      (by rw [hf.self_eq_zero hy₀]; norm_num : (-1 : ℝ) < f y₀ y₀)
      hC_closed (hf.lowerSemicontinuousOn hy₀)
  have haff : ∀ z ∈ C, ℓ z + c ≤ f y₀ z := fun z hz ↦ by
    simpa using hℓ_le ⟨z, hz⟩
  let R : ℝ := max ‖y₀‖ (‖y₀‖ + ‖x‖ + r * ‖ℓ‖ + (‖x‖ * ‖y₀‖ + r * |c|)) + 1
  obtain ⟨hR_y₀, hcoerc⟩ :=
    norm_lt_of_resolvent_coercive (fun _ hz _ hy ↦ hf.mono_add_le hz hy) hr x y₀ hy₀ haff
  let K : Set E := C ∩ Metric.closedBall 0 R
  have hy₀K : y₀ ∈ K := ⟨hy₀, mem_closedBall_zero_iff.mpr hR_y₀.le⟩
  have hK_closed : IsClosed K := hC_closed.inter Metric.isClosed_closedBall
  have hK_conv : Convex ℝ K := hC_conv.inter (convex_closedBall 0 R)
  have hK_bdd : Bornology.IsBounded K := Metric.isBounded_closedBall.subset Set.inter_subset_right
  let Kw : Set (WeakSpace ℝ E) := toWeakSpace ℝ E '' K
  have hKw_ne : Kw.Nonempty := ⟨toWeakSpace ℝ E y₀, y₀, hy₀K, rfl⟩
  have hKw_comp : IsCompact Kw :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      h_refl hK_closed hK_conv hK_bdd
  have hKw_conv : Convex ℝ Kw := hK_conv.linear_image (toWeakSpace ℝ E).toLinearMap
  let F : WeakSpace ℝ E → Set (WeakSpace ℝ E) :=
    fun w ↦ toWeakSpace ℝ E '' {z ∈ K | g ((toWeakSpace ℝ E).symm w) z ≤ 0}
  have hKKM : IsKKMMapOn Kw F := by
    rw [isKKMMapOn_iff]
    intro A hAK _ _ wbar hwbar
    have hwbar_Kw : wbar ∈ Kw := convexHull_min hAK hKw_conv hwbar
    by_contra hnot
    let zbar : E := (toWeakSpace ℝ E).symm wbar
    have hzbar_K : zbar ∈ K := by
      rcases hwbar_Kw with ⟨u, huK, huw⟩
      have hu_eq : u = zbar := by
        simpa [zbar] using congrArg (toWeakSpace ℝ E).symm huw
      exact hu_eq ▸ huK
    have hA_sub : A ⊆ {w ∈ Kw | g zbar ((toWeakSpace ℝ E).symm w) < 0} := by
      intro w hwA
      have hw_Kw : w ∈ Kw := hAK hwA
      have hyw_K : (toWeakSpace ℝ E).symm w ∈ K := by
        rcases hw_Kw with ⟨u, huK, huw⟩
        have hu_eq : u = (toWeakSpace ℝ E).symm w := by
          simpa using congrArg (toWeakSpace ℝ E).symm huw
        exact hu_eq ▸ huK
      have hnmem : wbar ∉ F w := fun hmem ↦ hnot (Set.mem_biUnion hwA hmem)
      have hgt : 0 < g ((toWeakSpace ℝ E).symm w) zbar := by
        by_contra hle
        push Not at hle
        exact hnmem ⟨zbar, ⟨hzbar_K, hle⟩, by simp [zbar]⟩
      have hm := hg.mono_add_le hyw_K.1 hzbar_K.1
      exact ⟨hw_Kw, by linarith⟩
    have hg_conv_w : ConvexOn ℝ Kw (fun w : WeakSpace ℝ E ↦ g zbar ((toWeakSpace ℝ E).symm w)) := by
      have h1 : ConvexOn ℝ ((toWeakSpace ℝ E).symm ⁻¹' C)
          (g zbar ∘ (toWeakSpace ℝ E).symm.toLinearMap) :=
        (hg.convexOn hzbar_K.1).comp_linearMap (toWeakSpace ℝ E).symm.toLinearMap
      refine h1.subset (fun w hw ↦ ?_) hKw_conv
      rcases hw with ⟨u, huK, rfl⟩
      simpa using huK.1
    have hwbar_lt : wbar ∈ {w ∈ Kw | g zbar ((toWeakSpace ℝ E).symm w) < 0} :=
      convexHull_min hA_sub (hg_conv_w.convex_lt 0) hwbar
    have hself := hg.self_eq_zero hzbar_K.1
    have hwbar_gt : g zbar zbar < 0 := hwbar_lt.2
    linarith
  have hF_closed : ∀ w ∈ Kw, IsClosed (((↑) : Kw → WeakSpace ℝ E) ⁻¹' F w) := by
    rintro w ⟨y, hyK, rfl⟩
    let S : Set E := {z ∈ K | g y z ≤ 0}
    have hS_eq : F (toWeakSpace ℝ E y) = toWeakSpace ℝ E '' S := by
      ext v
      simp [F, S]
    have hS_closed : IsClosed S := by
      obtain ⟨v, hv_closed, hv_eq⟩ :=
        lowerSemicontinuousOn_iff_preimage_Iic.mp
          ((hg.lowerSemicontinuousOn hyK.1).mono Set.inter_subset_left) 0
      have heq : S = K ∩ (g y) ⁻¹' Set.Iic 0 := rfl
      rw [heq, hv_eq]
      exact hK_closed.inter hv_closed
    have hS_conv : Convex ℝ S := by
      have hS_inter : S = K ∩ {z ∈ C | g y z ≤ 0} := by
        ext z
        simp only [S, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun ⟨hzK, hgz⟩ ↦ ⟨hzK, hzK.1, hgz⟩, fun ⟨hzK, _, hgz⟩ ↦ ⟨hzK, hgz⟩⟩
      rw [hS_inter]
      exact hK_conv.inter ((hg.convexOn hyK.1).convex_le 0)
    have hFw_closed : IsClosed (F (toWeakSpace ℝ E y)) := by
      rw [hS_eq, ← hS_closed.closure_eq, hS_conv.toWeakSpace_closure ℝ]
      exact isClosed_closure
    exact hFw_closed.preimage continuous_subtype_val
  obtain ⟨wstar, hwstar_Kw, hwstar_all⟩ :=
    hKKM.exists_mem_forall_mem_of_isCompact Set.Subset.rfl hKw_ne hKw_comp hKw_conv hF_closed
  let z : E := (toWeakSpace ℝ E).symm wstar
  have hzK : z ∈ K := by
    rcases hwstar_Kw with ⟨u, huK, huw⟩
    have hu_eq : u = z := by
      simpa [z] using congrArg (toWeakSpace ℝ E).symm huw
    exact hu_eq ▸ huK
  have hminty : ∀ y ∈ K, g y z ≤ 0 := fun y hyK ↦ by
    have hmem := hwstar_all (toWeakSpace ℝ E y) ⟨y, hyK, rfl⟩
    rcases hmem with ⟨u, ⟨-, hgu⟩, huw⟩
    have hu_eq : u = z := by
      simpa [z] using congrArg (toWeakSpace ℝ E).symm huw
    simpa [hu_eq] using hgu
  have hep_K : ∀ y ∈ K, 0 ≤ g z y :=
    (mem_equilibriumSet_iff_forall_le_zero hK_conv
      (isEquilibriumBifunction_mono_subset hg Set.inter_subset_left hK_conv) hzK).mpr hminty
  have hz_lt_R : ‖z‖ < R := hcoerc z hzK.1 (hep_K y₀ hy₀K)
  have hz_res : z ∈ equilibriumResolventSet C f r x := by
    rw [mem_equilibriumResolventSet_iff]
    refine ⟨hzK.1, fun y hy ↦ ?_⟩
    let t : ℝ := min 1 ((R - ‖z‖) / (‖y - z‖ + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (sub_pos.mpr hz_lt_R) (by positivity))
    have ht_le : t ≤ 1 := min_le_left _ _
    let w : E := t • y + (1 - t) • z
    have hwC : w ∈ C :=
      hC_conv hy hzK.1 ht_pos.le (sub_nonneg.mpr ht_le) (add_sub_cancel t 1)
    have hw_norm : ‖w‖ ≤ R := by
      have hw_eq : w = z + t • (y - z) := by
        dsimp only [w]
        rw [sub_smul, one_smul, smul_sub]
        abel
      have ht_bd : t * ‖y - z‖ ≤ R - ‖z‖ := by
        have h1 : t * ‖y - z‖ ≤ ((R - ‖z‖) / (‖y - z‖ + 1)) * ‖y - z‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        have h2 : ((R - ‖z‖) / (‖y - z‖ + 1)) * ‖y - z‖ ≤ R - ‖z‖ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < ‖y - z‖ + 1)]
          nlinarith [sub_nonneg.mpr hz_lt_R.le]
        exact h1.trans h2
      calc ‖w‖ = ‖z + t • (y - z)‖ := by rw [hw_eq]
        _ ≤ ‖z‖ + ‖t • (y - z)‖ := norm_add_le _ _
        _ = ‖z‖ + t * ‖y - z‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ ≤ R := by linarith
    have hwK : w ∈ K := ⟨hwC, mem_closedBall_zero_iff.mpr hw_norm⟩
    have hgz_w : 0 ≤ g z w := hep_K w hwK
    have hconv := (hg.convexOn hzK.1).2 hy hzK.1 ht_pos.le
      (sub_nonneg.mpr ht_le) (add_sub_cancel t 1)
    rw [hg.self_eq_zero hzK.1] at hconv
    have hmul : 0 ≤ t * g z y := by
      simp only [smul_eq_mul] at hconv
      linarith
    exact nonneg_of_mul_nonneg_right hmul ht_pos
  exact ⟨z, hz_res, fun z' hz' ↦
    equilibriumResolventSet_subsingleton (fun _ hz₁ _ hz₂ ↦ hf.mono_add_le hz₁ hz₂)
      hr x hz' hz_res⟩

/-- Uniformly convex Banach space specialization of `existsUnique_mem_equilibriumResolventSet`:
on a smooth uniformly convex real Banach space, `equilibriumResolventSet C f r x` is a
unique singleton for every nonempty closed convex set $C$, equilibrium bifunction $f$, and
$r > 0$. -/
theorem existsUnique_mem_equilibriumResolventSet_of_uniformConvex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsSmoothNorm E] [UniformConvexSpace E] {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) {r : ℝ} (hr : 0 < r) (x : E) :
    ∃! z : E, z ∈ equilibriumResolventSet C f r x :=
  existsUnique_mem_equilibriumResolventSet
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hC_ne hC_closed hC_conv hf hr x

end ExistenceAndUniqueness

/-! ### Core API of `equilibriumResolvent` -/

section CoreAPI

section SmoothBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]
  [StrictConvexSpace ℝ E]

/-- Under reflexivity and Blum–Oettli hypotheses, `equilibriumResolvent C f r x` belongs to
`equilibriumResolventSet C f r x`. -/
theorem mem_equilibriumResolventSet_equilibriumResolvent
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) {r : ℝ} (hr : 0 < r) (x : E) :
    equilibriumResolvent C f r x ∈ equilibriumResolventSet C f r x :=
  equilibriumResolvent_spec_of_exists
    (existsUnique_mem_equilibriumResolventSet h_refl hC_ne hC_closed hC_conv hf hr x).exists

/-- Under reflexivity and Blum–Oettli hypotheses, `equilibriumResolvent C f r x ∈ C`. -/
theorem equilibriumResolvent_mem
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) {r : ℝ} (hr : 0 < r) (x : E) :
    equilibriumResolvent C f r x ∈ C :=
  equilibriumResolventSet_subset C f r x
    (mem_equilibriumResolventSet_equilibriumResolvent h_refl hC_ne hC_closed hC_conv hf hr x)

/-- Unique characterization: `z = equilibriumResolvent C f r x` if and only if
`z ∈ equilibriumResolventSet C f r x`. -/
theorem eq_equilibriumResolvent_iff
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) {r : ℝ} (hr : 0 < r) {x z : E} :
    z = equilibriumResolvent C f r x ↔ z ∈ equilibriumResolventSet C f r x := by
  refine ⟨fun h ↦ h ▸ mem_equilibriumResolventSet_equilibriumResolvent
    h_refl hC_ne hC_closed hC_conv hf hr x, fun hz ↦ ?_⟩
  exact equilibriumResolventSet_subsingleton (fun _ hz₁ _ hz₂ ↦ hf.mono_add_le hz₁ hz₂) hr x hz
    (mem_equilibriumResolventSet_equilibriumResolvent h_refl hC_ne hC_closed hC_conv hf hr x)

/-- Fixed points of `equilibriumResolvent C f r` ($r > 0$) are precisely the solutions in
`equilibriumSet C f`. -/
theorem isFixedPt_equilibriumResolvent_iff
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) {r : ℝ} (hr : 0 < r) {x : E} :
    Function.IsFixedPt (equilibriumResolvent C f r) x ↔ x ∈ equilibriumSet C f := by
  change equilibriumResolvent C f r x = x ↔ x ∈ equilibriumSet C f
  rw [eq_comm, eq_equilibriumResolvent_iff h_refl hC_ne hC_closed hC_conv hf hr,
    mem_equilibriumResolventSet_iff, mem_equilibriumSet_iff]
  simp

/-- The fixed-point set `Function.fixedPoints (equilibriumResolvent C f r)` equals
`equilibriumSet C f`. -/
theorem fixedPoints_equilibriumResolvent
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) {r : ℝ} (hr : 0 < r) :
    Function.fixedPoints (equilibriumResolvent C f r) = equilibriumSet C f :=
  Set.ext fun _ ↦ isFixedPt_equilibriumResolvent_iff h_refl hC_ne hC_closed hC_conv hf hr

end SmoothBanach

/-- Fundamental Lyapunov inequality for any member of `equilibriumResolventSet C f r x`:
if $p \in \mathrm{EP}(C, f)$ and $z \in T_r^f(x)$, then
$\phi(p, z) + \phi(z, x) \le \phi(p, x)$. -/
theorem lyapunovFunctional_add_le_of_mem_equilibriumResolventSet {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E] {C : Set E} {f : E → E → ℝ}
    (hmono : ∀ z ∈ C, ∀ y ∈ C, f z y + f y z ≤ 0) {r : ℝ} (hr : 0 < r) {x z p : E}
    (hz : z ∈ equilibriumResolventSet C f r x) (hp : p ∈ equilibriumSet C f) :
    lyapunovFunctional p z + lyapunovFunctional z x ≤ lyapunovFunctional p x := by
  rw [mem_equilibriumResolventSet_iff] at hz
  rw [mem_equilibriumSet_iff] at hp
  have h1 : 0 ≤ f z p + (1 / r) * (dualityMap ℝ z - dualityMap ℝ x) (p - z) := hz.2 p hp.1
  have h2 : 0 ≤ f p z := hp.2 z hz.1
  have hm : f z p + f p z ≤ 0 := hmono z hz.1 p hp.1
  have hpair_nonneg : 0 ≤ (dualityMap ℝ z - dualityMap ℝ x) (p - z) := by
    have hmul : 0 ≤ (1 / r) * (dualityMap ℝ z - dualityMap ℝ x) (p - z) := by linarith
    exact nonneg_of_mul_nonneg_right hmul (one_div_pos.mpr hr)
  have h3pt := lyapunovFunctional_three_point p z x
  have hswap : (dualityMap ℝ x - dualityMap ℝ z) (p - z) =
      -((dualityMap ℝ z - dualityMap ℝ x) (p - z)) := by
    simp only [sub_apply]
    ring
  rw [hswap] at h3pt
  linarith

/-- Fundamental Lyapunov inequality for `equilibriumResolvent`: on a smooth strictly convex
reflexive Banach space, for every $p \in \mathrm{EP}(C, f)$,
$\phi(p, T_r^f x) + \phi(T_r^f x, x) \le \phi(p, x)$. -/
theorem lyapunovFunctional_equilibriumResolvent_add_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [IsSmoothNorm E] [StrictConvexSpace ℝ E]
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) {r : ℝ} (hr : 0 < r) (x : E) :
    ∀ p ∈ equilibriumSet C f,
      lyapunovFunctional p (equilibriumResolvent C f r x) +
        lyapunovFunctional (equilibriumResolvent C f r x) x ≤ lyapunovFunctional p x :=
  fun _ hp ↦ lyapunovFunctional_add_le_of_mem_equilibriumResolventSet
    (fun _ hz _ hy ↦ hf.mono_add_le hz hy) hr
    (mem_equilibriumResolventSet_equilibriumResolvent h_refl hC_ne hC_closed hC_conv hf hr x) hp

section UniformConvexAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [IsSmoothNorm E]
  [UniformConvexSpace E]

/-- On a smooth uniformly convex Banach space, `equilibriumResolvent C f r x` belongs to
`equilibriumResolventSet C f r x`. -/
theorem mem_equilibriumResolventSet_equilibriumResolvent_of_uniformConvex {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) {r : ℝ} (hr : 0 < r) (x : E) :
    equilibriumResolvent C f r x ∈ equilibriumResolventSet C f r x :=
  mem_equilibriumResolventSet_equilibriumResolvent
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hC_ne hC_closed hC_conv hf hr x

/-- On a smooth uniformly convex Banach space, `equilibriumResolvent C f r x ∈ C`. -/
theorem equilibriumResolvent_mem_of_uniformConvex {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) {r : ℝ} (hr : 0 < r) (x : E) :
    equilibriumResolvent C f r x ∈ C :=
  equilibriumResolvent_mem
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hC_ne hC_closed hC_conv hf hr x

/-- On a smooth uniformly convex Banach space, `z = equilibriumResolvent C f r x` iff
`z ∈ equilibriumResolventSet C f r x`. -/
theorem eq_equilibriumResolvent_iff_of_uniformConvex {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) {r : ℝ} (hr : 0 < r) {x z : E} :
    z = equilibriumResolvent C f r x ↔ z ∈ equilibriumResolventSet C f r x :=
  eq_equilibriumResolvent_iff
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hC_ne hC_closed hC_conv hf hr

/-- On a smooth uniformly convex Banach space, fixed points of `equilibriumResolvent C f r` equal
solutions in `equilibriumSet C f`. -/
theorem isFixedPt_equilibriumResolvent_iff_of_uniformConvex {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) {r : ℝ} (hr : 0 < r) {x : E} :
    Function.IsFixedPt (equilibriumResolvent C f r) x ↔ x ∈ equilibriumSet C f :=
  isFixedPt_equilibriumResolvent_iff
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hC_ne hC_closed hC_conv hf hr

/-- On a smooth uniformly convex Banach space,
`Function.fixedPoints (equilibriumResolvent C f r) = equilibriumSet C f`. -/
theorem fixedPoints_equilibriumResolvent_of_uniformConvex {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) {r : ℝ} (hr : 0 < r) :
    Function.fixedPoints (equilibriumResolvent C f r) = equilibriumSet C f :=
  fixedPoints_equilibriumResolvent
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hC_ne hC_closed hC_conv hf hr

/-- Fundamental Lyapunov inequality on a smooth uniformly convex Banach space: for all
$p \in \mathrm{EP}(C, f)$, $\phi(p, T_r^f x) + \phi(T_r^f x, x) \le \phi(p, x)$. -/
theorem lyapunovFunctional_equilibriumResolvent_add_le_of_uniformConvex {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : E → E → ℝ} (hf : IsEquilibriumBifunction C f) {r : ℝ} (hr : 0 < r) (x : E) :
    ∀ p ∈ equilibriumSet C f,
      lyapunovFunctional p (equilibriumResolvent C f r x) +
        lyapunovFunctional (equilibriumResolvent C f r x) x ≤ lyapunovFunctional p x :=
  lyapunovFunctional_equilibriumResolvent_add_le
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hC_ne hC_closed hC_conv hf hr x

end UniformConvexAPI

end CoreAPI

/-! ### Variational Inequality Resolvents -/

section VIResolvent

section Defs

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]

/-- The resolvent set for the Stampacchia variational inequality of a dual-valued operator
$A : E \to E^*$ on $C \subseteq E$ with step parameter $r$:
$\{z \in C \mid \forall y \in C,\; 0 \le A(z)(y - z) + \frac{1}{r} \langle J z - J x, y - z
\rangle\}$. -/
@[expose]
def viResolventSet (C : Set E) (A : E → StrongDual ℝ E) (r : ℝ) (x : E) : Set E :=
  equilibriumResolventSet C (viBifunction A) r x

/-- Definitional unfolding of `PaperLib.Optimization.viResolventSet`. -/
lemma viResolventSet_def (C : Set E) (A : E → StrongDual ℝ E) (r : ℝ) (x : E) :
    viResolventSet C A r x = equilibriumResolventSet C (viBifunction A) r x :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.viResolventSet`. -/
@[grind =]
lemma mem_viResolventSet_iff {C : Set E} {A : E → StrongDual ℝ E} {r : ℝ} {x z : E} :
    z ∈ viResolventSet C A r x ↔
      z ∈ C ∧ ∀ y ∈ C, 0 ≤ A z (y - z) + (1 / r) * (dualityMap ℝ z - dualityMap ℝ x) (y - z) := by
  simp [viResolventSet, mem_equilibriumResolventSet_iff, viBifunction_apply]

/-- Every element of `viResolventSet C A r x` belongs to `C`. -/
lemma viResolventSet_subset (C : Set E) (A : E → StrongDual ℝ E) (r : ℝ) (x : E) :
    viResolventSet C A r x ⊆ C :=
  fun _ hz ↦ hz.1

/-- On the empty domain, `viResolventSet` is empty. -/
@[simp]
lemma viResolventSet_empty (A : E → StrongDual ℝ E) (r : ℝ) (x : E) :
    viResolventSet (∅ : Set E) A r x = ∅ := by
  ext z; simp [mem_viResolventSet_iff]

/-- The chosen resolvent operator for the Stampacchia variational inequality of `A` on `C` with
parameter `r`: `viResolvent C A r x = equilibriumResolvent C (viBifunction A) r x`. -/
noncomputable def viResolvent (C : Set E) (A : E → StrongDual ℝ E) (r : ℝ) (x : E) : E :=
  equilibriumResolvent C (viBifunction A) r x

/-- Definitional unfolding of `PaperLib.Optimization.viResolvent`. -/
lemma viResolvent_def (C : Set E) (A : E → StrongDual ℝ E) (r : ℝ) (x : E) :
    viResolvent C A r x = equilibriumResolvent C (viBifunction A) r x := by
  rw [viResolvent]

/-- Totalized-value guard: when `viResolventSet C A r x` is empty, `viResolvent C A r x = 0`. -/
lemma viResolvent_eq_of_not_exists {C : Set E} {A : E → StrongDual ℝ E} {r : ℝ} {x : E}
    (h : ¬ ∃ z, z ∈ viResolventSet C A r x) :
    viResolvent C A r x = 0 := by
  rw [viResolvent_def]
  exact equilibriumResolvent_eq_of_not_exists h

/-- On the empty domain, `viResolvent` returns `0`. -/
@[simp]
lemma viResolvent_empty (A : E → StrongDual ℝ E) (r : ℝ) (x : E) :
    viResolvent (∅ : Set E) A r x = 0 := by
  rw [viResolvent_def]
  exact equilibriumResolvent_empty (viBifunction A) r x

end Defs

section ReflexiveVI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsSmoothNorm E]
  [StrictConvexSpace ℝ E]

/-- Existence and uniqueness of the variational inequality resolvent on a smooth strictly convex
reflexive Banach space for a continuous dual-monotone operator `A` on a nonempty closed convex
set `C`. -/
theorem existsUnique_mem_viResolventSet
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : E → StrongDual ℝ E} (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A)
    {r : ℝ} (hr : 0 < r) (x : E) :
    ∃! z : E, z ∈ viResolventSet C A r x :=
  existsUnique_mem_equilibriumResolventSet h_refl hC_ne hC_closed hC_conv
    (isEquilibriumBifunction_viBifunction hC_conv hA_cont hA_mono) hr x

/-- Under reflexivity, continuity, and dual monotonicity, `viResolvent C A r x` belongs to
`viResolventSet C A r x`. -/
theorem mem_viResolventSet_viResolvent
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : E → StrongDual ℝ E} (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A)
    {r : ℝ} (hr : 0 < r) (x : E) :
    viResolvent C A r x ∈ viResolventSet C A r x := by
  rw [viResolvent_def, viResolventSet_def]
  exact mem_equilibriumResolventSet_equilibriumResolvent h_refl hC_ne hC_closed hC_conv
    (isEquilibriumBifunction_viBifunction hC_conv hA_cont hA_mono) hr x

/-- Under reflexivity, continuity, and dual monotonicity, `viResolvent C A r x ∈ C`. -/
theorem viResolvent_mem
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : E → StrongDual ℝ E} (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A)
    {r : ℝ} (hr : 0 < r) (x : E) :
    viResolvent C A r x ∈ C := by
  rw [viResolvent_def]
  exact equilibriumResolvent_mem h_refl hC_ne hC_closed hC_conv
    (isEquilibriumBifunction_viBifunction hC_conv hA_cont hA_mono) hr x

/-- Unique characterization: `z = viResolvent C A r x` iff `z ∈ viResolventSet C A r x`. -/
theorem eq_viResolvent_iff
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : E → StrongDual ℝ E} (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A)
    {r : ℝ} (hr : 0 < r) {x z : E} :
    z = viResolvent C A r x ↔ z ∈ viResolventSet C A r x := by
  rw [viResolvent_def, viResolventSet_def]
  exact eq_equilibriumResolvent_iff h_refl hC_ne hC_closed hC_conv
    (isEquilibriumBifunction_viBifunction hC_conv hA_cont hA_mono) hr

/-- Fixed points of `viResolvent C A r` ($r > 0$) are precisely the variational inequality
solutions in `variationalInequalitySet C A`. -/
theorem isFixedPt_viResolvent_iff
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : E → StrongDual ℝ E} (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A)
    {r : ℝ} (hr : 0 < r) {x : E} :
    Function.IsFixedPt (viResolvent C A r) x ↔ x ∈ variationalInequalitySet C A := by
  have hfun : viResolvent C A r = equilibriumResolvent C (viBifunction A) r :=
    funext (viResolvent_def C A r)
  rw [hfun, ← equilibriumSet_viBifunction]
  exact isFixedPt_equilibriumResolvent_iff h_refl hC_ne hC_closed hC_conv
    (isEquilibriumBifunction_viBifunction hC_conv hA_cont hA_mono) hr

/-- The fixed-point set `Function.fixedPoints (viResolvent C A r)` equals
`variationalInequalitySet C A`. -/
theorem fixedPoints_viResolvent
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : E → StrongDual ℝ E} (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A)
    {r : ℝ} (hr : 0 < r) :
    Function.fixedPoints (viResolvent C A r) = variationalInequalitySet C A :=
  Set.ext fun _ ↦ isFixedPt_viResolvent_iff h_refl hC_ne hC_closed hC_conv hA_cont hA_mono hr

/-- Fundamental Lyapunov inequality for `viResolvent`: for every
$p \in \mathrm{VI}(C, A)$, $\phi(p, z) + \phi(z, x) \le \phi(p, x)$ where $z$ is the VI
resolvent at $x$. -/
theorem lyapunovFunctional_viResolvent_add_le
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : E → StrongDual ℝ E} (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A)
    {r : ℝ} (hr : 0 < r) (x : E) :
    ∀ p ∈ variationalInequalitySet C A,
      lyapunovFunctional p (viResolvent C A r x) +
        lyapunovFunctional (viResolvent C A r x) x ≤ lyapunovFunctional p x := by
  rw [← equilibriumSet_viBifunction]
  intro p hp
  rw [viResolvent_def]
  exact lyapunovFunctional_equilibriumResolvent_add_le h_refl hC_ne hC_closed hC_conv
    (isEquilibriumBifunction_viBifunction hC_conv hA_cont hA_mono) hr x p hp

end ReflexiveVI

section UniformConvexVI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [IsSmoothNorm E]
  [UniformConvexSpace E]

/-- On a smooth uniformly convex Banach space, `viResolventSet C A r x` is a unique singleton. -/
theorem existsUnique_mem_viResolventSet_of_uniformConvex {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : E → StrongDual ℝ E} (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A)
    {r : ℝ} (hr : 0 < r) (x : E) :
    ∃! z : E, z ∈ viResolventSet C A r x :=
  existsUnique_mem_viResolventSet
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hC_ne hC_closed hC_conv hA_cont hA_mono hr x

/-- On a smooth uniformly convex Banach space, `viResolvent C A r x ∈ viResolventSet C A r x`. -/
theorem mem_viResolventSet_viResolvent_of_uniformConvex {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : E → StrongDual ℝ E} (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A)
    {r : ℝ} (hr : 0 < r) (x : E) :
    viResolvent C A r x ∈ viResolventSet C A r x :=
  mem_viResolventSet_viResolvent
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hC_ne hC_closed hC_conv hA_cont hA_mono hr x

/-- On a smooth uniformly convex Banach space, `viResolvent C A r x ∈ C`. -/
theorem viResolvent_mem_of_uniformConvex {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : E → StrongDual ℝ E} (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A)
    {r : ℝ} (hr : 0 < r) (x : E) :
    viResolvent C A r x ∈ C :=
  viResolvent_mem
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hC_ne hC_closed hC_conv hA_cont hA_mono hr x

/-- On a smooth uniformly convex Banach space, `z = viResolvent C A r x` iff
`z ∈ viResolventSet C A r x`. -/
theorem eq_viResolvent_iff_of_uniformConvex {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : E → StrongDual ℝ E} (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A)
    {r : ℝ} (hr : 0 < r) {x z : E} :
    z = viResolvent C A r x ↔ z ∈ viResolventSet C A r x :=
  eq_viResolvent_iff
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hC_ne hC_closed hC_conv hA_cont hA_mono hr

/-- On a smooth uniformly convex Banach space, fixed points of `viResolvent C A r` coincide with
`variationalInequalitySet C A`. -/
theorem isFixedPt_viResolvent_iff_of_uniformConvex {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : E → StrongDual ℝ E} (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A)
    {r : ℝ} (hr : 0 < r) {x : E} :
    Function.IsFixedPt (viResolvent C A r) x ↔ x ∈ variationalInequalitySet C A :=
  isFixedPt_viResolvent_iff
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hC_ne hC_closed hC_conv hA_cont hA_mono hr

/-- On a smooth uniformly convex Banach space,
`Function.fixedPoints (viResolvent C A r) = variationalInequalitySet C A`. -/
theorem fixedPoints_viResolvent_of_uniformConvex {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : E → StrongDual ℝ E} (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A)
    {r : ℝ} (hr : 0 < r) :
    Function.fixedPoints (viResolvent C A r) = variationalInequalitySet C A :=
  fixedPoints_viResolvent
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hC_ne hC_closed hC_conv hA_cont hA_mono hr

/-- Fundamental Lyapunov inequality for `viResolvent` on a smooth uniformly convex Banach space.
-/
theorem lyapunovFunctional_viResolvent_add_le_of_uniformConvex {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : E → StrongDual ℝ E} (hA_cont : ContinuousOn A C) (hA_mono : IsDualMonotoneOn C A)
    {r : ℝ} (hr : 0 < r) (x : E) :
    ∀ p ∈ variationalInequalitySet C A,
      lyapunovFunctional p (viResolvent C A r x) +
        lyapunovFunctional (viResolvent C A r x) x ≤ lyapunovFunctional p x :=
  lyapunovFunctional_viResolvent_add_le
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    hC_ne hC_closed hC_conv hA_cont hA_mono hr x

end UniformConvexVI

end VIResolvent

end PaperLib.Optimization

/-! ### Hilbert Space Specializations -/

section HilbertSpecializations

open InnerProductSpace

namespace PaperLib.InnerProductSpace

/-- Hilbert-space characterization of `PaperLib.Optimization.equilibriumResolventSet`: on a real
inner product space, $z \in T_r^f(x)$ iff $z \in C$ and
$0 \le f(z, y) + \frac{1}{r} \langle z - x, y - z \rangle$ for all $y \in C$. -/
theorem mem_equilibriumResolventSet_hilbert_iff {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : Set H} {f : H → H → ℝ} {r : ℝ} {x z : H} :
    z ∈ Optimization.equilibriumResolventSet C f r x ↔
      z ∈ C ∧ ∀ y ∈ C, 0 ≤ f z y + (1 / r) * ⟪z - x, y - z⟫_ℝ := by
  rw [Optimization.mem_equilibriumResolventSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  have hz : NormedSpace.dualityMap ℝ z = toDualMap ℝ H z := by
    rw [← NormedSpace.dualityMapP_two, dualityMapP_two_eq_toDualMap]
  have hx : NormedSpace.dualityMap ℝ x = toDualMap ℝ H x := by
    rw [← NormedSpace.dualityMapP_two, dualityMapP_two_eq_toDualMap]
  rw [hz, hx, sub_apply, toDualMap_apply_apply, toDualMap_apply_apply,
    inner_sub_left]

/-- Hilbert-space existence and uniqueness for the equilibrium resolvent on a nonempty closed
convex set $C$. -/
theorem existsUnique_mem_equilibriumResolventSet_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : H → H → ℝ} (hf : Optimization.IsEquilibriumBifunction C f)
    {r : ℝ} (hr : 0 < r) (x : H) :
    ∃! z : H, z ∈ C ∧ ∀ y ∈ C, 0 ≤ f z y + (1 / r) * ⟪z - x, y - z⟫_ℝ := by
  obtain ⟨z, hz, huniq⟩ :=
    Optimization.existsUnique_mem_equilibriumResolventSet_of_uniformConvex
      hC_ne hC_closed hC_conv hf hr x
  refine ⟨z, mem_equilibriumResolventSet_hilbert_iff.mp hz, fun z' hz' ↦ ?_⟩
  exact huniq z' (mem_equilibriumResolventSet_hilbert_iff.mpr hz')

/-- Hilbert-space squared-norm firm-type inequality for
`PaperLib.Optimization.equilibriumResolvent`:
$\|p - T_r^f x\|^2 + \|T_r^f x - x\|^2 \le \|p - x\|^2$ for every $p \in \mathrm{EP}(C, f)$. -/
theorem norm_sub_equilibriumResolvent_sq_add_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : H → H → ℝ} (hf : Optimization.IsEquilibriumBifunction C f)
    {r : ℝ} (hr : 0 < r) (x : H) :
    ∀ p ∈ Optimization.equilibriumSet C f,
      ‖p - Optimization.equilibriumResolvent C f r x‖ ^ 2 +
        ‖Optimization.equilibriumResolvent C f r x - x‖ ^ 2 ≤ ‖p - x‖ ^ 2 := by
  intro p hp
  have h := Optimization.lyapunovFunctional_equilibriumResolvent_add_le_of_uniformConvex
    hC_ne hC_closed hC_conv hf hr x p hp
  simpa only [lyapunovFunctional_eq] using h

/-- Hilbert-space characterization of `PaperLib.Optimization.viResolventSet` for
`toDual ℝ H ∘ A`. -/
theorem mem_viResolventSet_comp_toDual_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} {A : H → H} {r : ℝ} {x z : H} :
    z ∈ Optimization.viResolventSet C (⇑(toDual ℝ H) ∘ A) r x ↔
      z ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪A z, y - z⟫_ℝ + (1 / r) * ⟪z - x, y - z⟫_ℝ := by
  rw [Optimization.viResolventSet_def, mem_equilibriumResolventSet_hilbert_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [Optimization.viBifunction_comp_toDual]

/-- Hilbert-space existence and uniqueness for the variational inequality resolvent of a
continuous monotone operator $A : H \to H$ on a nonempty closed convex set $C$. -/
theorem existsUnique_mem_viResolventSet_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {A : H → H} (hA_cont : ContinuousOn A C)
    (hA_mono : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ ⟪A x - A y, x - y⟫_ℝ)
    {r : ℝ} (hr : 0 < r) (x : H) :
    ∃! z : H, z ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪A z, y - z⟫_ℝ + (1 / r) * ⟪z - x, y - z⟫_ℝ := by
  have hcont : ContinuousOn (⇑(toDual ℝ H) ∘ A) C :=
    (toDual ℝ H).continuous.comp_continuousOn hA_cont
  have hmono : Optimization.IsDualMonotoneOn C (⇑(toDual ℝ H) ∘ A) :=
    Optimization.isDualMonotoneOn_comp_toDual_iff.mpr hA_mono
  obtain ⟨z, hz, huniq⟩ :=
    Optimization.existsUnique_mem_viResolventSet_of_uniformConvex
      hC_ne hC_closed hC_conv hcont hmono hr x
  refine ⟨z, mem_viResolventSet_comp_toDual_iff.mp hz, fun z' hz' ↦ ?_⟩
  exact huniq z' (mem_viResolventSet_comp_toDual_iff.mpr hz')

end PaperLib.InnerProductSpace

end HilbertSpecializations

/-! ### Positive and Sharpness Witnesses -/

namespace PaperLib.Optimization

section Witnesses

/-- Positive witness: on $C = [0, \infty) \subseteq \mathbb{R}$ with $f(x, y) = x(y - x)$,
the resolvent at step $r = 1$ and point $x = 1$ is $1 / 2$. -/
theorem equilibriumResolvent_Ici_mul_sub :
    equilibriumResolvent (Set.Ici (0 : ℝ)) (fun x y : ℝ ↦ x * (y - x)) 1 1 = 1 / 2 := by
  symm
  refine eq_equilibriumResolvent_iff_of_uniformConvex
    ⟨0, Set.mem_Ici.mpr le_rfl⟩ isClosed_Ici (convex_Ici 0) isEquilibriumBifunction_Ici_mul_sub
    zero_lt_one |>.mpr ?_
  rw [InnerProductSpace.mem_equilibriumResolventSet_hilbert_iff]
  refine ⟨by norm_num, fun y _ ↦ ?_⟩
  simp only [RCLike.inner_apply, conj_trivial]
  linarith

/-- Sharpness witness for convexity of $C$: on the non-convex closed bounded set
$C = \{-1, 1\} \subseteq \mathbb{R}$ with $A = 0$, $r = 1$, and $x = 0$, the variational
inequality resolvent set is empty. -/
theorem viResolventSet_pair_zero_empty :
    viResolventSet ({-1, 1} : Set ℝ) (0 : ℝ → StrongDual ℝ ℝ) 1 0 = ∅ := by
  ext z
  simp only [mem_empty_iff_false, iff_false]
  rw [viResolventSet_def, InnerProductSpace.mem_equilibriumResolventSet_hilbert_iff]
  rintro ⟨hz, hall⟩
  simp only [viBifunction_apply, Pi.zero_apply, zero_apply, zero_add,
    one_div, inv_one, one_mul, sub_zero, RCLike.inner_apply, conj_trivial] at hall
  rcases hz with rfl | rfl
  · have h1 := hall 1 (Or.inr rfl)
    norm_num at h1
  · have hm1 := hall (-1) (Or.inl rfl)
    norm_num at hm1

/-- Sharpness witness for closedness of $C$: on the non-closed convex set
$C = (0, 1) \subseteq \mathbb{R}$ with $f = 0$, $r = 1$, and $x = 0$, the equilibrium resolvent
set is empty. -/
theorem equilibriumResolventSet_Ioo_zero_empty :
    equilibriumResolventSet (Set.Ioo (0 : ℝ) 1) (0 : ℝ → ℝ → ℝ) 1 0 = ∅ := by
  ext z
  simp only [mem_empty_iff_false, iff_false]
  rw [InnerProductSpace.mem_equilibriumResolventSet_hilbert_iff]
  rintro ⟨hz, hall⟩
  have hhalf : z / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have h := hall (z / 2) hhalf
  simp only [Pi.zero_apply, zero_add, one_div, inv_one, one_mul, sub_zero, RCLike.inner_apply,
    conj_trivial] at h
  nlinarith [sq_pos_of_pos hz.1]

end Witnesses

end PaperLib.Optimization
