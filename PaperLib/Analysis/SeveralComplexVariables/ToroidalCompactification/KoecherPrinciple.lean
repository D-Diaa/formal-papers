module

public import PaperLib.Analysis.SeveralComplexVariables.ToroidalCompactification.CuspIdeal
public import PaperLib.Analysis.SeveralComplexVariables.ToroidalCompactification.TubeUniformization

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Fourier–Jacobi Series, Cuspidal Ray Decay, and the Toroidal Koecher Principle

For an integral lattice `i : N →+ V` (`TauCeti.Toric.IsIntegralLattice i`), complex functions on
Siegel tube regions `IsIntegralLattice.siegelTube hi ((y₀ + ·) '' σ) ⊆ ComplexTorus N` and on their
tube uniformizations in `V × V` admit formal Fourier–Jacobi expansions
`fourierJacobiTorusSeries a t = ∑' m, a m * t(m)` and
`fourierJacobiTubeSeries hi a z = fourierJacobiTorusSeries a (IsIntegralLattice.tubeExp hi z)`
indexed by the character group `IntegralCharacter N`.

This module establishes the analytic convergence, cuspidal decay, and automatic holomorphicity
(Koecher) principles governing Fourier–Jacobi series on toroidal cones:

1. **Fourier–Jacobi series and $N$-periodicity**: guarded `HasSum` evaluation and invariance under
   real lattice translations `(z.1 + i n, z.2)`.
2. **Siegel-tube absolute convergence and uniform cuspidal ray decay**: uniform norm bounds across
   `IsIntegralLattice.siegelTube hi ((y₀ + ·) '' σ)` and exponential decay along rays `y₀ + s • v`
   (`v ∈ σ`, `v ≠ 0`) both via `TendstoUniformly` on `V` and in guarded `sSup` norm over `x : V`.
3. **Toroidal Koecher Principle and Siegel vs. Elliptic Dichotomy**: under
   `HasKoecherOrbit hi C U ρ`, `Γ`-norm-invariant series converging on `U ⊆ V` (for instance
   `U = interior (C : Set V)`, avoiding the trivial point `0 ∈ C` and boundary rays) are supported
   in `dualSemigroup hi C`. On the full real rank-1 PSD cone `siegelSym2Cone ⊆ ℝ³`, `SL(2, ℤ)`
   acts by cone-preserving congruences, its integral dual semigroup is cut out by integer rank-1
   vectors, `HasKoecherOrbit` holds on `interior (siegelSym2Cone : Set (Fin 3 → ℝ))` (with
   explicit non-constant `SL(2, ℤ)`-invariant witness), whereas in rank 1 `HasKoecherOrbit` fails
   for every locus `U` and polar `q⁻¹` series persist.

## Main declarations

* `PaperLib.Toric.fourierJacobiTorusSeries`,
  `PaperLib.Toric.fourierJacobiTubeSeries`,
  `PaperLib.Toric.fourierJacobiTubeSeries_add_lattice_fst`,
  `PaperLib.Toric.dualCharAction`, `PaperLib.Toric.HasKoecherOrbit`,
  `PaperLib.Toric.hasKoecherOrbit_iff`, `PaperLib.Toric.hasKoecherOrbit_of_subset`.
* `PaperLib.Toric.summable_norm_fourierJacobiTorus_of_mem_siegelTube`,
  `PaperLib.Toric.norm_fourierJacobiTorusSeries_le_of_mem_siegelTube`,
  `PaperLib.Toric.norm_fourierJacobiTubeSeries_le`,
  `PaperLib.Toric.bddAbove_range_norm_fourierJacobiTubeSeries`,
  `PaperLib.Toric.tendsto_tsum_norm_fourierJacobi_ray`,
  `PaperLib.Toric.tendstoUniformly_fourierJacobiTubeSeries_ray`,
  `PaperLib.Toric.tendsto_sSup_norm_fourierJacobiTubeSeries_ray`,
  `PaperLib.Toric.tendsto_fourierJacobiTubeSeries_ray`.
* `PaperLib.Toric.toroidal_koecher_principle`,
  `PaperLib.Toric.toroidal_koecher_principle_of_unit_multiplier`,
  `PaperLib.Toric.support_subset_dualSemigroup_of_le`.
* `PaperLib.Toric.sym2RankOneVec`, `PaperLib.Toric.sym2RankOneRealVec`,
  `PaperLib.Toric.cast_sym2RankOneVec`, `PaperLib.Toric.siegelSym2Cone`,
  `PaperLib.Toric.sym2OpenPosDefCone`,
  `PaperLib.Toric.sym2OpenPosDefCone_subset_interior_siegelSym2Cone`,
  `PaperLib.Toric.sl2Sym2Action`,
  `PaperLib.Toric.mapsTo_extend_sl2Sym2Action_siegelSym2Cone`,
  `PaperLib.Toric.mem_dualSemigroup_siegelSym2Cone_iff`,
  `PaperLib.Toric.hasKoecherOrbit_siegelSym2`,
  `PaperLib.Toric.siegelSym2_koecher_principle`.
* `PaperLib.Toric.rankOneRayCone`, `PaperLib.Toric.rankOneOpenRayCone`,
  `PaperLib.Toric.rankOneOpenRayCone_subset_interior_rankOneRayCone`,
  `PaperLib.Toric.negRankOneChar`,
  `PaperLib.Toric.not_hasKoecherOrbit_rankOneRayCone`,
  `PaperLib.Toric.exists_rankOne_counterexample_to_koecher`.
-/

public section

namespace PaperLib.Toric

open TauCeti.Toric

/-! ### Fourier–Jacobi series and the Koecher orbit interface -/

section FourierJacobiDefs

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The formal Fourier–Jacobi series `∑' m, a m * t(m)` of a coefficient function
`a : IntegralCharacter N → ℂ` evaluated at a torus point `t : ComplexTorus N`. -/
noncomputable def fourierJacobiTorusSeries (a : IntegralCharacter N → ℂ)
    (t : ComplexTorus N) : ℂ :=
  ∑' m : IntegralCharacter N, a m * ((t m : ℂˣ) : ℂ)

/-- Explicit `tsum` characterization of `fourierJacobiTorusSeries`. -/
theorem fourierJacobiTorusSeries_def (a : IntegralCharacter N → ℂ) (t : ComplexTorus N) :
    fourierJacobiTorusSeries a t = ∑' m : IntegralCharacter N, a m * ((t m : ℂˣ) : ℂ) := (rfl)

/-- When `m ↦ a m * t(m)` is summable, it has sum `fourierJacobiTorusSeries a t`. -/
theorem hasSum_fourierJacobiTorusSeries {a : IntegralCharacter N → ℂ} {t : ComplexTorus N}
    (hsum : Summable fun m : IntegralCharacter N ↦ a m * ((t m : ℂˣ) : ℂ)) :
    HasSum (fun m : IntegralCharacter N ↦ a m * ((t m : ℂˣ) : ℂ))
      (fourierJacobiTorusSeries a t) :=
  hsum.hasSum

/-- When `a` vanishes outside a finite set `s` of characters, `fourierJacobiTorusSeries a t`
reduces to the finite sum over `s`. -/
theorem fourierJacobiTorusSeries_eq_sum {a : IntegralCharacter N → ℂ} (t : ComplexTorus N)
    {s : Finset (IntegralCharacter N)} (hs : ∀ m ∉ s, a m = 0) :
    fourierJacobiTorusSeries a t = ∑ m ∈ s, a m * ((t m : ℂˣ) : ℂ) :=
  tsum_eq_sum fun m hm ↦ by simp [hs m hm]

/-- Pullback of `fourierJacobiTorusSeries a` to tube coordinates `z = (x, y) ∈ V × V` along the
exponential covering `IsIntegralLattice.tubeExp hi`. -/
noncomputable def fourierJacobiTubeSeries (hi : IsIntegralLattice i)
    (a : IntegralCharacter N → ℂ) (z : V × V) : ℂ :=
  fourierJacobiTorusSeries a (IsIntegralLattice.tubeExp hi z)

/-- Explicit unfolding of `fourierJacobiTubeSeries` via `IsIntegralLattice.tubeExp hi`. -/
theorem fourierJacobiTubeSeries_def (hi : IsIntegralLattice i)
    (a : IntegralCharacter N → ℂ) (z : V × V) :
    fourierJacobiTubeSeries hi a z =
      fourierJacobiTorusSeries a (IsIntegralLattice.tubeExp hi z) := (rfl)

/-- When `m ↦ a m * (IsIntegralLattice.tubeExp hi z)(m)` is summable, it has sum
`fourierJacobiTubeSeries hi a z`. -/
theorem hasSum_fourierJacobiTubeSeries (hi : IsIntegralLattice i)
    {a : IntegralCharacter N → ℂ} {z : V × V}
    (hsum : Summable fun m : IntegralCharacter N ↦
      a m * ((IsIntegralLattice.tubeExp hi z m : ℂˣ) : ℂ)) :
    HasSum (fun m : IntegralCharacter N ↦
        a m * ((IsIntegralLattice.tubeExp hi z m : ℂˣ) : ℂ))
      (fourierJacobiTubeSeries hi a z) :=
  hsum.hasSum

/-- **Real lattice periodicity**: translating the real coordinate `z.1` by any lattice vector
`i n` (`n : N`) leaves `fourierJacobiTubeSeries hi a` invariant. -/
@[simp]
theorem fourierJacobiTubeSeries_add_lattice_fst (hi : IsIntegralLattice i)
    (a : IntegralCharacter N → ℂ) (z : V × V) (n : N) :
    fourierJacobiTubeSeries hi a (z.1 + i n, z.2) = fourierJacobiTubeSeries hi a z := by
  rw [fourierJacobiTubeSeries_def, fourierJacobiTubeSeries_def,
    IsIntegralLattice.tubeExp_add_lattice_fst]

/-- Contravariant pullback of an integral character `m : IntegralCharacter N` along an additive
automorphism `g : AddAut N` of the lattice `N`. -/
def dualCharAction (g : AddAut N) (m : IntegralCharacter N) : IntegralCharacter N :=
  m.comp g.toAddMonoidHom

/-- Definitional unfolding of `dualCharAction` as precomposition with `g.toAddMonoidHom`. -/
theorem dualCharAction_def (g : AddAut N) (m : IntegralCharacter N) :
    dualCharAction g m = m.comp g.toAddMonoidHom := (rfl)

/-- Evaluating `dualCharAction g m` at `n : N` yields `m (g n)`. -/
@[simp, grind =]
theorem dualCharAction_apply (g : AddAut N) (m : IntegralCharacter N) (n : N) :
    dualCharAction g m n = m (g n) := (rfl)

/-- The identity automorphism `(0 : AddAut N)` acts trivially under `dualCharAction`. -/
@[simp]
theorem dualCharAction_zero (m : IntegralCharacter N) : dualCharAction (0 : AddAut N) m = m := by
  ext n; rfl

/-- Contravariant composition law for `dualCharAction` with respect to addition in `AddAut N`. -/
theorem dualCharAction_add (g h : AddAut N) (m : IntegralCharacter N) :
    dualCharAction (g + h) m = dualCharAction h (dualCharAction g m) := by ext n; rfl

/-- **Koecher orbit condition** for an integral lattice `i : N →+ V`, a pointed cone
`C : PointedCone ℝ V`, a convergence locus `U : Set V` (typically `interior (C : Set V)`, which
excludes `0 ∈ C`), and a group action `ρ : Γ →* Multiplicative (AddAut N)` by lattice
automorphisms: every character `m ∉ dualSemigroup hi C` admits a point `y₀ ∈ U` on which
infinitely many `Γ`-conjugates `dualCharAction (Multiplicative.toAdd (ρ γ)) m` take nonpositive
values. -/
def HasKoecherOrbit (hi : IsIntegralLattice i) (C : PointedCone ℝ V) (U : Set V)
    {Γ : Type*} [Group Γ] (ρ : Γ →* Multiplicative (AddAut N)) : Prop :=
  ∀ m : IntegralCharacter N, m ∉ dualSemigroup hi C →
    ∃ y₀ ∈ U, {m' : IntegralCharacter N |
      ∃ γ : Γ, dualCharAction (Multiplicative.toAdd (ρ γ)) m = m' ∧
        hi.realCharacter m' y₀ ≤ 0}.Infinite

/-- Defining equivalence for `HasKoecherOrbit`. -/
@[grind =]
theorem hasKoecherOrbit_iff (hi : IsIntegralLattice i) (C : PointedCone ℝ V) (U : Set V)
    {Γ : Type*} [Group Γ] (ρ : Γ →* Multiplicative (AddAut N)) :
    HasKoecherOrbit hi C U ρ ↔
      ∀ m : IntegralCharacter N, m ∉ dualSemigroup hi C →
        ∃ y₀ ∈ U, {m' : IntegralCharacter N |
          ∃ γ : Γ, dualCharAction (Multiplicative.toAdd (ρ γ)) m = m' ∧
            hi.realCharacter m' y₀ ≤ 0}.Infinite :=
  (Iff.rfl)

/-- Monotonicity of `HasKoecherOrbit` in the convergence locus `U`. -/
theorem hasKoecherOrbit_of_subset (hi : IsIntegralLattice i) (C : PointedCone ℝ V)
    {U V' : Set V} (hUV : U ⊆ V') {Γ : Type*} [Group Γ]
    {ρ : Γ →* Multiplicative (AddAut N)} (hK : HasKoecherOrbit hi C U ρ) :
    HasKoecherOrbit hi C V' ρ := fun m hm ↦
  let ⟨y₀, hy₀, hinf⟩ := hK m hm
  ⟨y₀, hUV hy₀, hinf⟩

end FourierJacobiDefs

/-! ### Siegel-tube convergence and cuspidal exponential ray decay -/

section ConvergenceAndDecay

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- **Siegel-tube absolute convergence**: if `a` is supported in `dualSemigroup hi σ` and the
majorant `∑' m, ‖a m‖ * exp (-2π ⟨m, y₀⟩)` converges, then `∑' m, a m * t(m)` converges absolutely
at every point `t` of the translated Siegel tube
`IsIntegralLattice.siegelTube hi ((y₀ + ·) '' σ)`. -/
theorem summable_norm_fourierJacobiTorus_of_mem_siegelTube (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} {y₀ : V} {a : IntegralCharacter N → ℂ}
    (hsupp : Function.support a ⊆ (dualSemigroup hi σ : Set (IntegralCharacter N)))
    (hsum : Summable fun m : IntegralCharacter N ↦
      ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m y₀))
    {t : ComplexTorus N}
    (ht : t ∈ IsIntegralLattice.siegelTube hi ((y₀ + ·) '' (σ : Set V))) :
    Summable (fun m : IntegralCharacter N ↦ ‖a m * ((t m : ℂˣ) : ℂ)‖) ∧
      Summable (fun m : IntegralCharacter N ↦ a m * ((t m : ℂˣ) : ℂ)) := by
  have hbound (m : IntegralCharacter N) :
      ‖a m * ((t m : ℂˣ) : ℂ)‖ ≤ ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m y₀) := by
    rcases eq_or_ne (a m) 0 with hm0 | hm0
    · simp [hm0]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (IsIntegralLattice.norm_apply_le_of_mem_siegelTube_translate hi (hsupp hm0) ht)
        (norm_nonneg _)
  have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum
  exact ⟨hsn, hsn.of_norm⟩

/-- **Uniform norm bound on Siegel tubes**: under the support and majorant hypotheses at `y₀`,
`‖fourierJacobiTorusSeries a t‖` is uniformly bounded by `∑' m, ‖a m‖ * exp (-2π ⟨m, y₀⟩)` across
all `t ∈ IsIntegralLattice.siegelTube hi ((y₀ + ·) '' σ)`. -/
theorem norm_fourierJacobiTorusSeries_le_of_mem_siegelTube (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} {y₀ : V} {a : IntegralCharacter N → ℂ}
    (hsupp : Function.support a ⊆ (dualSemigroup hi σ : Set (IntegralCharacter N)))
    (hsum : Summable fun m : IntegralCharacter N ↦
      ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m y₀))
    {t : ComplexTorus N}
    (ht : t ∈ IsIntegralLattice.siegelTube hi ((y₀ + ·) '' (σ : Set V))) :
    ‖fourierJacobiTorusSeries a t‖ ≤
      ∑' m : IntegralCharacter N, ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m y₀) := by
  have hsn := (summable_norm_fourierJacobiTorus_of_mem_siegelTube hi hsupp hsum ht).1
  rw [fourierJacobiTorusSeries_def]
  refine (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun m ↦ ?_) hsum)
  rcases eq_or_ne (a m) 0 with hm0 | hm0
  · simp [hm0]
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (IsIntegralLattice.norm_apply_le_of_mem_siegelTube_translate hi (hsupp hm0) ht)
      (norm_nonneg _)

/-- **Pointwise radial bound in tube coordinates**: for `x : V` and `v ∈ σ`,
`‖fourierJacobiTubeSeries hi a (x, y₀ + v)‖ ≤ ∑' m, ‖a m‖ * exp (-2π ⟨m, y₀ + v⟩)`. -/
theorem norm_fourierJacobiTubeSeries_le (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} {y₀ : V} {a : IntegralCharacter N → ℂ}
    (hsupp : Function.support a ⊆ (dualSemigroup hi σ : Set (IntegralCharacter N)))
    (hsum : Summable fun m : IntegralCharacter N ↦
      ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m y₀))
    (x : V) {v : V} (hv : v ∈ σ) :
    ‖fourierJacobiTubeSeries hi a (x, y₀ + v)‖ ≤
      ∑' m : IntegralCharacter N,
        ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m (y₀ + v)) := by
  have hsum_v : Summable fun m : IntegralCharacter N ↦
      ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m (y₀ + v)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hsum
    rcases eq_or_ne (a m) 0 with hm0 | hm0
    · simp [hm0]
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      rw [map_add]
      have hmv : 0 ≤ hi.realCharacter m v := (mem_dualSemigroup hi m).1 (hsupp hm0) hv
      nlinarith [Real.pi_pos]
  have ht_v : IsIntegralLattice.tubeExp hi (x, y₀ + v) ∈
      IsIntegralLattice.siegelTube hi (((y₀ + v) + ·) '' (σ : Set V)) :=
    (IsIntegralLattice.tubeExp_mem_siegelTube_iff hi _ _).2 ⟨0, σ.zero_mem, add_zero _⟩
  rw [fourierJacobiTubeSeries_def hi]
  exact norm_fourierJacobiTorusSeries_le_of_mem_siegelTube hi hsupp hsum_v ht_v

/-- **Uniform basepoint bound in tube coordinates**: for `x : V` and `v ∈ σ`,
`‖fourierJacobiTubeSeries hi a (x, y₀ + v)‖ ≤ ∑' m, ‖a m‖ * exp (-2π ⟨m, y₀⟩)`. -/
theorem norm_fourierJacobiTubeSeries_le_base (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} {y₀ : V} {a : IntegralCharacter N → ℂ}
    (hsupp : Function.support a ⊆ (dualSemigroup hi σ : Set (IntegralCharacter N)))
    (hsum : Summable fun m : IntegralCharacter N ↦
      ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m y₀))
    (x : V) {v : V} (hv : v ∈ σ) :
    ‖fourierJacobiTubeSeries hi a (x, y₀ + v)‖ ≤
      ∑' m : IntegralCharacter N,
        ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m y₀) := by
  have ht : IsIntegralLattice.tubeExp hi (x, y₀ + v) ∈
      IsIntegralLattice.siegelTube hi ((y₀ + ·) '' (σ : Set V)) :=
    (IsIntegralLattice.tubeExp_mem_siegelTube_iff hi _ _).2 ⟨v, hv, rfl⟩
  rw [fourierJacobiTubeSeries_def hi]
  exact norm_fourierJacobiTorusSeries_le_of_mem_siegelTube hi hsupp hsum ht

/-- **Cuspidal majorant ray decay**: when every nonzero Fourier–Jacobi coefficient `a m ≠ 0` lies
in `cuspDualSet hi σ`, the radial majorant `∑' m, ‖a m‖ * exp (-2π ⟨m, y₀ + s • v⟩)` tends to `0`
as `s → +∞` along every nonzero ray vector `v ∈ σ`. -/
theorem tendsto_tsum_norm_fourierJacobi_ray (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} {y₀ : V} {a : IntegralCharacter N → ℂ}
    (hsum : Summable fun m : IntegralCharacter N ↦
      ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m y₀))
    (hcusp : ∀ m : IntegralCharacter N, a m ≠ 0 →
      ∃ hm : m ∈ dualSemigroup hi σ, (⟨m, hm⟩ : dualSemigroup hi σ) ∈ cuspDualSet hi σ)
    {v : V} (hv : v ∈ σ) (hv0 : v ≠ 0) :
    Filter.Tendsto
      (fun s : ℝ ↦ ∑' m : IntegralCharacter N,
        ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m (y₀ + s • v)))
      Filter.atTop (nhds 0) := by
  have hzero : (0 : ℝ) = ∑' _ : IntegralCharacter N, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_tsum_of_dominated_convergence hsum (fun m ↦ ?_) ?_
  · rcases eq_or_ne (a m) 0 with hm0 | hm0
    · simp [hm0]
    · obtain ⟨_, hmc⟩ := hcusp m hm0
      have hpos : 0 < hi.realCharacter m v := mem_cuspDualSet_iff.1 hmc hv hv0
      have hlin : Filter.Tendsto
          (fun s : ℝ ↦ -2 * Real.pi * hi.realCharacter m (y₀ + s • v))
          Filter.atTop Filter.atBot := by
        have hslope : -2 * Real.pi * hi.realCharacter m v < 0 := by nlinarith [Real.pi_pos]
        have heq : (fun s : ℝ ↦ -2 * Real.pi * hi.realCharacter m (y₀ + s • v)) =
            fun s : ℝ ↦ (-2 * Real.pi * hi.realCharacter m v) * s +
              (-2 * Real.pi * hi.realCharacter m y₀) := by
          ext s; rw [map_add, map_smul, smul_eq_mul]; ring
        rw [heq]
        exact Filter.tendsto_atBot_add_const_right _ (-2 * Real.pi * hi.realCharacter m y₀)
          (Filter.tendsto_id.const_mul_atTop_of_neg hslope)
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul ‖a m‖
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs m
    rw [Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne (a m) 0 with hm0 | hm0
    · simp [hm0]
    · obtain ⟨hm, _⟩ := hcusp m hm0
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      rw [map_add, map_smul, smul_eq_mul]
      have hmv : 0 ≤ hi.realCharacter m v := (mem_dualSemigroup hi m).1 hm hv
      have hsmv : 0 ≤ s * hi.realCharacter m v := mul_nonneg hs hmv
      nlinarith [Real.pi_pos]

/-- **Boundedness of real-slice norms along a cone ray**: for `v ∈ σ` and `0 ≤ s`, the set of norms
`{‖fourierJacobiTubeSeries hi a (x, y₀ + s • v)‖ | x : V}` is bounded above by the radial majorant
`∑' m, ‖a m‖ * exp (-2π ⟨m, y₀ + s • v⟩)`. -/
theorem bddAbove_range_norm_fourierJacobiTubeSeries (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} {y₀ : V} {a : IntegralCharacter N → ℂ}
    (hsupp : Function.support a ⊆ (dualSemigroup hi σ : Set (IntegralCharacter N)))
    (hsum : Summable fun m : IntegralCharacter N ↦
      ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m y₀))
    {v : V} (hv : v ∈ σ) {s : ℝ} (hs : 0 ≤ s) :
    BddAbove (Set.range fun x : V ↦ ‖fourierJacobiTubeSeries hi a (x, y₀ + s • v)‖) :=
  ⟨∑' m : IntegralCharacter N,
      ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m (y₀ + s • v)),
    by rintro _ ⟨x, rfl⟩; exact norm_fourierJacobiTubeSeries_le hi hsupp hsum x (σ.smul_mem hs hv)⟩

/-- **Uniform cuspidal Fourier–Jacobi ray decay**: when every nonzero Fourier–Jacobi coefficient
`a m ≠ 0` lies in `cuspDualSet hi σ`, `x ↦ fourierJacobiTubeSeries hi a (x, y₀ + s • v)` converges
uniformly on `V` to `0` as `s → +∞` along every nonzero ray vector `v ∈ σ`. -/
theorem tendstoUniformly_fourierJacobiTubeSeries_ray (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} {y₀ : V} {a : IntegralCharacter N → ℂ}
    (hsum : Summable fun m : IntegralCharacter N ↦
      ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m y₀))
    (hcusp : ∀ m : IntegralCharacter N, a m ≠ 0 →
      ∃ hm : m ∈ dualSemigroup hi σ, (⟨m, hm⟩ : dualSemigroup hi σ) ∈ cuspDualSet hi σ)
    {v : V} (hv : v ∈ σ) (hv0 : v ≠ 0) :
    TendstoUniformly (fun (s : ℝ) (x : V) ↦ fourierJacobiTubeSeries hi a (x, y₀ + s • v)) 0
      Filter.atTop := by
  have hsupp : Function.support a ⊆ (dualSemigroup hi σ : Set (IntegralCharacter N)) :=
    fun m hm ↦ (hcusp m hm).1
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hmaj := (tendsto_tsum_norm_fourierJacobi_ray hi hsum hcusp hv hv0).eventually
    (gt_mem_nhds hε)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ), hmaj] with s hs hlt x
  rw [Pi.zero_apply, dist_zero_left]
  exact (norm_fourierJacobiTubeSeries_le hi hsupp hsum x (σ.smul_mem hs hv)).trans_lt hlt

/-- **Supremum-norm cuspidal Fourier–Jacobi ray decay**: when every nonzero Fourier–Jacobi
coefficient `a m ≠ 0` lies in `cuspDualSet hi σ`, the slice supremum norm
`sSup {‖fourierJacobiTubeSeries hi a (x, y₀ + s • v)‖ | x : V}` tends to `0` as `s → +∞` along
every nonzero ray vector `v ∈ σ`. -/
theorem tendsto_sSup_norm_fourierJacobiTubeSeries_ray (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} {y₀ : V} {a : IntegralCharacter N → ℂ}
    (hsum : Summable fun m : IntegralCharacter N ↦
      ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m y₀))
    (hcusp : ∀ m : IntegralCharacter N, a m ≠ 0 →
      ∃ hm : m ∈ dualSemigroup hi σ, (⟨m, hm⟩ : dualSemigroup hi σ) ∈ cuspDualSet hi σ)
    {v : V} (hv : v ∈ σ) (hv0 : v ≠ 0) :
    Filter.Tendsto
      (fun s : ℝ ↦ sSup (Set.range fun x : V ↦ ‖fourierJacobiTubeSeries hi a (x, y₀ + s • v)‖))
      Filter.atTop (nhds 0) := by
  have hsupp : Function.support a ⊆ (dualSemigroup hi σ : Set (IntegralCharacter N)) :=
    fun m hm ↦ (hcusp m hm).1
  refine squeeze_zero' ?_ ?_ (tendsto_tsum_norm_fourierJacobi_ray hi hsum hcusp hv hv0)
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
    exact (norm_nonneg (fourierJacobiTubeSeries hi a (0, y₀ + s • v))).trans
      (le_csSup (bddAbove_range_norm_fourierJacobiTubeSeries hi hsupp hsum hv hs)
        (Set.mem_range_self 0))
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact norm_fourierJacobiTubeSeries_le hi hsupp hsum x (σ.smul_mem hs hv)

/-- **Cuspidal Fourier–Jacobi ray decay along moving real parts**: when every nonzero Fourier–Jacobi
coefficient `a m ≠ 0` lies in `cuspDualSet hi σ`, `fourierJacobiTubeSeries hi a (x s, y₀ + s • v)`
tends to `0` as `s → +∞` along every nonzero ray vector `v ∈ σ` for any path `x : ℝ → V`. -/
theorem tendsto_fourierJacobiTubeSeries_ray (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} {y₀ : V} {a : IntegralCharacter N → ℂ}
    (hsum : Summable fun m : IntegralCharacter N ↦
      ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m y₀))
    (hcusp : ∀ m : IntegralCharacter N, a m ≠ 0 →
      ∃ hm : m ∈ dualSemigroup hi σ, (⟨m, hm⟩ : dualSemigroup hi σ) ∈ cuspDualSet hi σ)
    (x : ℝ → V) {v : V} (hv : v ∈ σ) (hv0 : v ≠ 0) :
    Filter.Tendsto
      (fun s : ℝ ↦ fourierJacobiTubeSeries hi a (x s, y₀ + s • v))
      Filter.atTop (nhds 0) :=
by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.1
    (tendstoUniformly_fourierJacobiTubeSeries_ray hi hsum hcusp hv hv0)) ε hε] with s hs
  simpa [dist_eq_norm] using hs (x s)

end ConvergenceAndDecay

/-! ### Abstract Toroidal Koecher Principle -/

section AbstractKoecher

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- **Abstract Toroidal Koecher Principle**: if `ρ : Γ →* Multiplicative (AddAut N)` satisfies
`HasKoecherOrbit hi C U ρ`, then any Fourier–Jacobi coefficient function `a` with `Γ`-invariant
coefficient norms whose radial majorant converges at every point of `U` (e.g.
`U = interior (C : Set V)`) is automatically supported inside `dualSemigroup hi C`. -/
theorem toroidal_koecher_principle (hi : IsIntegralLattice i) (C : PointedCone ℝ V)
    (U : Set V) {Γ : Type*} [Group Γ] {ρ : Γ →* Multiplicative (AddAut N)}
    (hK : HasKoecherOrbit hi C U ρ) {a : IntegralCharacter N → ℂ}
    (hinv : ∀ (γ : Γ) (m : IntegralCharacter N),
      ‖a (dualCharAction (Multiplicative.toAdd (ρ γ)) m)‖ = ‖a m‖)
    (hsum : ∀ y ∈ U, Summable fun m : IntegralCharacter N ↦
      ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m y)) :
    Function.support a ⊆ (dualSemigroup hi C : Set (IntegralCharacter N)) := by
  intro m₀ hm₀
  by_contra hnot
  obtain ⟨y₀, hy₀, hinf⟩ := (hasKoecherOrbit_iff hi C U ρ).1 hK m₀ hnot
  have hpos : 0 < ‖a m₀‖ := norm_pos_iff.2 hm₀
  have hfin : {m' : IntegralCharacter N |
      ‖a m₀‖ ≤ ‖a m'‖ * Real.exp (-2 * Real.pi * hi.realCharacter m' y₀)}.Finite := by
    have hev := (hsum y₀ hy₀).tendsto_cofinite_zero.eventually (gt_mem_nhds hpos)
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun _ hm' ↦ not_lt.2 hm'
  refine hinf (hfin.subset ?_)
  rintro m' ⟨γ, rfl, hle⟩
  change ‖a m₀‖ ≤ ‖a (dualCharAction (Multiplicative.toAdd (ρ γ)) m₀)‖ *
    Real.exp (-2 * Real.pi *
      hi.realCharacter (dualCharAction (Multiplicative.toAdd (ρ γ)) m₀) y₀)
  rw [hinv γ m₀]
  have hexp : 1 ≤ Real.exp (-2 * Real.pi *
      hi.realCharacter (dualCharAction (Multiplicative.toAdd (ρ γ)) m₀) y₀) := by
    rw [Real.one_le_exp_iff]
    nlinarith [Real.pi_pos]
  nlinarith

/-- **Unit-multiplier Toroidal Koecher Principle**: if `a` transforms under `Γ` by a unitary
character/multiplier `χ : Γ → ℂ` (`‖χ γ‖ = 1`) and its radial majorant converges on `U`, then
`HasKoecherOrbit hi C U ρ` forces `Function.support a ⊆ dualSemigroup hi C`. -/
theorem toroidal_koecher_principle_of_unit_multiplier (hi : IsIntegralLattice i)
    (C : PointedCone ℝ V) (U : Set V) {Γ : Type*} [Group Γ]
    {ρ : Γ →* Multiplicative (AddAut N)} (hK : HasKoecherOrbit hi C U ρ)
    {a : IntegralCharacter N → ℂ} {χ : Γ → ℂ} (hχ : ∀ γ : Γ, ‖χ γ‖ = 1)
    (hmul : ∀ (γ : Γ) (m : IntegralCharacter N),
      a (dualCharAction (Multiplicative.toAdd (ρ γ)) m) = χ γ * a m)
    (hsum : ∀ y ∈ U, Summable fun m : IntegralCharacter N ↦
      ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m y)) :
    Function.support a ⊆ (dualSemigroup hi C : Set (IntegralCharacter N)) :=
  toroidal_koecher_principle hi C U hK
    (fun γ m ↦ by rw [hmul γ m, norm_mul, hχ γ, one_mul]) hsum

/-- **Toroidal fan cone-refinement corollary**: under the hypotheses of the Toroidal Koecher
Principle on an ambient symmetric cone `C` and locus `U`, the support of `a` lies in
`dualSemigroup hi σ` for every toroidal cone `σ ≤ C` of a polyhedral decomposition. -/
theorem support_subset_dualSemigroup_of_le (hi : IsIntegralLattice i) {σ C : PointedCone ℝ V}
    (hσC : σ ≤ C) (U : Set V) {Γ : Type*} [Group Γ] {ρ : Γ →* Multiplicative (AddAut N)}
    (hK : HasKoecherOrbit hi C U ρ) {a : IntegralCharacter N → ℂ}
    (hinv : ∀ (γ : Γ) (m : IntegralCharacter N),
      ‖a (dualCharAction (Multiplicative.toAdd (ρ γ)) m)‖ = ‖a m‖)
    (hsum : ∀ y ∈ U, Summable fun m : IntegralCharacter N ↦
      ‖a m‖ * Real.exp (-2 * Real.pi * hi.realCharacter m y)) :
    Function.support a ⊆ (dualSemigroup hi σ : Set (IntegralCharacter N)) :=
  (toroidal_koecher_principle hi C U hK hinv hsum).trans (dualSemigroup_anti hi hσC)

end AbstractKoecher

/-! ### Degree-2 Siegel modular Koecher instance (`SL(2, ℤ)` on `Sym₂(ℤ) ≅ ℤ³`) -/

section SiegelDegreeTwo

/-- The rank-one symmetric `2 × 2` integral matrix `v · vᵀ` for `v = (p, q) ∈ ℤ²`, encoded in
standard coordinates `(x₀, x₁, x₂) = (p², p q, q²)` on `Fin 3 → ℤ`. -/
def sym2RankOneVec (p q : ℤ) : Fin 3 → ℤ := ![p ^ 2, p * q, q ^ 2]

/-- Explicit coordinate unfolding of `sym2RankOneVec`. -/
theorem sym2RankOneVec_def (p q : ℤ) : sym2RankOneVec p q = ![p ^ 2, p * q, q ^ 2] := (rfl)

/-- The real rank-one symmetric `2 × 2` positive semidefinite matrix `v · vᵀ` for `v = (p, q) ∈ ℝ²`,
encoded in standard coordinates `(x₀, x₁, x₂) = (p², p q, q²)` on `Fin 3 → ℝ`. -/
def sym2RankOneRealVec (p q : ℝ) : Fin 3 → ℝ := ![p ^ 2, p * q, q ^ 2]

/-- Explicit coordinate unfolding of `sym2RankOneRealVec`. -/
theorem sym2RankOneRealVec_def (p q : ℝ) : sym2RankOneRealVec p q = ![p ^ 2, p * q, q ^ 2] := (rfl)

/-- Casting `sym2RankOneVec p q` from `Fin 3 → ℤ` to `Fin 3 → ℝ` yields
`sym2RankOneRealVec p q`. -/
@[simp]
theorem cast_sym2RankOneVec (p q : ℤ) :
    ((Int.castAddHom ℝ).compLeft (Fin 3)) (sym2RankOneVec p q) = sym2RankOneRealVec p q := by
  ext j; fin_cases j <;> simp [sym2RankOneVec_def, sym2RankOneRealVec_def]

/-- The positive semidefinite cone in `Sym₂(ℝ) ≅ (Fin 3 → ℝ)`, generated as the real pointed-cone
hull of all real rank-one symmetric matrices `sym2RankOneRealVec p q` for `p, q ∈ ℝ`. -/
noncomputable def siegelSym2Cone : PointedCone ℝ (Fin 3 → ℝ) :=
  PointedCone.hull ℝ {v | ∃ p q : ℝ, sym2RankOneRealVec p q = v}

/-- Explicit cone-hull characterization of `siegelSym2Cone`. -/
theorem siegelSym2Cone_def :
    siegelSym2Cone = PointedCone.hull ℝ {v | ∃ p q : ℝ, sym2RankOneRealVec p q = v} := (rfl)

/-- The open positive definite cone `{y ∈ ℝ³ | y₀ > 0 ∧ y₀ y₂ - y₁² > 0}` inside
`Sym₂(ℝ) ≅ (Fin 3 → ℝ)`. -/
def sym2OpenPosDefCone : Set (Fin 3 → ℝ) :=
  {y : Fin 3 → ℝ | 0 < y 0 ∧ 0 < y 0 * y 2 - y 1 ^ 2}

/-- Explicit defining set comprehension for `sym2OpenPosDefCone`. -/
theorem sym2OpenPosDefCone_def :
    sym2OpenPosDefCone = {y : Fin 3 → ℝ | 0 < y 0 ∧ 0 < y 0 * y 2 - y 1 ^ 2} := (rfl)

/-- Membership criterion in `sym2OpenPosDefCone`. -/
@[simp, grind =]
theorem mem_sym2OpenPosDefCone_iff {y : Fin 3 → ℝ} :
    y ∈ sym2OpenPosDefCone ↔ 0 < y 0 ∧ 0 < y 0 * y 2 - y 1 ^ 2 :=
  Iff.rfl

/-- `sym2OpenPosDefCone` is open in `Fin 3 → ℝ`. -/
theorem isOpen_sym2OpenPosDefCone : IsOpen sym2OpenPosDefCone := by
  have h1 : IsOpen {y : Fin 3 → ℝ | 0 < y 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have h2 : IsOpen {y : Fin 3 → ℝ | 0 < y 0 * y 2 - y 1 ^ 2} :=
    isOpen_lt continuous_const
      (((continuous_apply 0).mul (continuous_apply 2)).sub ((continuous_apply 1).pow 2))
  exact h1.inter h2

/-- Every strictly positive definite symmetric `2 × 2` matrix in `sym2OpenPosDefCone` is a sum of
two real rank-one symmetric matrices and hence lies in `siegelSym2Cone`. -/
theorem sym2OpenPosDefCone_subset_siegelSym2Cone :
    sym2OpenPosDefCone ⊆ (siegelSym2Cone : Set (Fin 3 → ℝ)) := by
  intro y hy
  obtain ⟨hy0, hdet⟩ := mem_sym2OpenPosDefCone_iff.mp hy
  let p₁ : ℝ := Real.sqrt (y 0)
  let q₁ : ℝ := y 1 / Real.sqrt (y 0)
  let q₂ : ℝ := Real.sqrt ((y 0 * y 2 - y 1 ^ 2) / y 0)
  have hp₁2 : p₁ ^ 2 = y 0 := Real.sq_sqrt hy0.le
  have hp₁_ne : p₁ ≠ 0 := (Real.sqrt_pos.2 hy0).ne'
  have hq₂2 : q₂ ^ 2 = (y 0 * y 2 - y 1 ^ 2) / y 0 :=
    Real.sq_sqrt (div_nonneg hdet.le hy0.le)
  have hdecomp : y = sym2RankOneRealVec p₁ q₁ + sym2RankOneRealVec 0 q₂ := by
    ext j
    fin_cases j
    · change y 0 = p₁ ^ 2 + (0 : ℝ) ^ 2
      rw [hp₁2]; ring
    · change y 1 = p₁ * q₁ + 0 * q₂
      rw [zero_mul, add_zero]
      exact (mul_div_cancel₀ (y 1) hp₁_ne).symm
    · change y 2 = q₁ ^ 2 + q₂ ^ 2
      rw [div_pow, hp₁2, hq₂2]
      field_simp [hy0.ne']
      ring
  rw [hdecomp, siegelSym2Cone_def]
  exact add_mem (PointedCone.subset_hull ⟨p₁, q₁, rfl⟩)
    (PointedCone.subset_hull ⟨0, q₂, rfl⟩)

/-- Every strictly positive definite symmetric `2 × 2` matrix in `sym2OpenPosDefCone` belongs to
the topological interior of `siegelSym2Cone`. -/
theorem sym2OpenPosDefCone_subset_interior_siegelSym2Cone :
    sym2OpenPosDefCone ⊆ interior (siegelSym2Cone : Set (Fin 3 → ℝ)) :=
  interior_maximal sym2OpenPosDefCone_subset_siegelSym2Cone isOpen_sym2OpenPosDefCone

private def sym2Congr {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (x : Fin 3 → R) :
    Fin 3 → R :=
  ![A 0 0 ^ 2 * x 0 + 2 * A 0 0 * A 0 1 * x 1 + A 0 1 ^ 2 * x 2,
    A 0 0 * A 1 0 * x 0 + (A 0 0 * A 1 1 + A 0 1 * A 1 0) * x 1 + A 0 1 * A 1 1 * x 2,
    A 1 0 ^ 2 * x 0 + 2 * A 1 0 * A 1 1 * x 1 + A 1 1 ^ 2 * x 2]

private theorem sym2Congr_comp {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R)
    (x : Fin 3 → R) : sym2Congr (A * B) x = sym2Congr A (sym2Congr B x) := by
  ext j
  fin_cases j <;>
    (simp only [sym2Congr, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val];
      ring)

private theorem sym2Congr_one {R : Type*} [CommRing R] (x : Fin 3 → R) : sym2Congr 1 x = x := by
  ext j; fin_cases j <;> simp [sym2Congr]

private theorem sym2Congr_add {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (x y : Fin 3 → R) : sym2Congr A (x + y) = sym2Congr A x + sym2Congr A y := by
  ext j
  fin_cases j <;>
    (simp only [sym2Congr, Pi.add_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]; ring)

/-- The congruence action `(g, X) ↦ g X gᵀ` of `SL(2, ℤ)` on `Sym₂(ℤ) ≅ (Fin 3 → ℤ)` in coordinates
`(x₀, x₁, x₂)` representing `[[x₀, x₁], [x₁, x₂]]`. -/
def sl2Sym2Action :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* Multiplicative (AddAut (Fin 3 → ℤ)) where
  toFun g := Multiplicative.ofAdd
    { toFun := sym2Congr g.1
      invFun := sym2Congr (g⁻¹).1
      left_inv := fun x ↦ by
        rw [← sym2Congr_comp, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, sym2Congr_one]
      right_inv := fun x ↦ by
        rw [← sym2Congr_comp, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, sym2Congr_one]
      map_add' := sym2Congr_add g.1 }
  map_one' := Multiplicative.toAdd.injective <| by
    ext x j; simp [Matrix.SpecialLinearGroup.coe_one, sym2Congr_one]
  map_mul' g h := Multiplicative.toAdd.injective <| by
    ext x j; simp [Matrix.SpecialLinearGroup.coe_mul, sym2Congr_comp]

/-- Explicit coordinate formula for the congruence action `sl2Sym2Action g` on `x : Fin 3 → ℤ`. -/
@[simp, grind =]
theorem toAdd_sl2Sym2Action_apply (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : Fin 3 → ℤ) :
    Multiplicative.toAdd (sl2Sym2Action g) x =
      ![g.1 0 0 ^ 2 * x 0 + 2 * g.1 0 0 * g.1 0 1 * x 1 + g.1 0 1 ^ 2 * x 2,
        g.1 0 0 * g.1 1 0 * x 0 + (g.1 0 0 * g.1 1 1 + g.1 0 1 * g.1 1 0) * x 1 +
          g.1 0 1 * g.1 1 1 * x 2,
        g.1 1 0 ^ 2 * x 0 + 2 * g.1 1 0 * g.1 1 1 * x 1 + g.1 1 1 ^ 2 * x 2] := (rfl)

/-- Congruence action of `SL(2, ℤ)` on rank-one symmetric matrices acts linearly on `(p, q)`. -/
theorem toAdd_sl2Sym2Action_sym2RankOneVec (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p q : ℤ) :
    Multiplicative.toAdd (sl2Sym2Action g) (sym2RankOneVec p q) =
      sym2RankOneVec (g.1 0 0 * p + g.1 0 1 * q) (g.1 1 0 * p + g.1 1 1 * q) := by
  ext j
  fin_cases j <;>
    (simp only [toAdd_sl2Sym2Action_apply, sym2RankOneVec_def, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val];
      ring)

private def sl2Sym2RealLinear (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := sym2Congr (g.1.map Int.cast)
  map_add' := sym2Congr_add _
  map_smul' r x := by
    ext j
    fin_cases j <;>
      (simp only [sym2Congr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.zero_eta,
        Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
        Matrix.cons_val]; ring)

/-- **Congruence cone-preservation on `Sym₂(ℝ)`**: the real-linear extension of `sl2Sym2Action g`
along `ℤ³ ↪ ℝ³` maps the real positive semidefinite cone `siegelSym2Cone` into itself. -/
theorem mapsTo_extend_sl2Sym2Action_siegelSym2Cone (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Set.MapsTo
      ((isIntegralLattice_intCast 3).extend ((Int.castAddHom ℝ).compLeft (Fin 3))
        (Multiplicative.toAdd (sl2Sym2Action g)).toAddMonoidHom)
      siegelSym2Cone siegelSym2Cone := by
  have hext : sl2Sym2RealLinear g =
      (isIntegralLattice_intCast 3).extend ((Int.castAddHom ℝ).compLeft (Fin 3))
        (Multiplicative.toAdd (sl2Sym2Action g)).toAddMonoidHom :=
    (isIntegralLattice_intCast 3).eq_extend fun n ↦ by
      ext j; fin_cases j <;> simp [sl2Sym2RealLinear, sym2Congr]
  rw [← hext, siegelSym2Cone_def]
  intro v hv
  refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun r x _ hx ↦ by rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ r hx) hv
  obtain ⟨p, q, rfl⟩ := hw
  refine PointedCone.subset_hull ⟨(g.1 0 0 : ℝ) * p + (g.1 0 1 : ℝ) * q,
    (g.1 1 0 : ℝ) * p + (g.1 1 1 : ℝ) * q, ?_⟩
  ext j
  fin_cases j <;>
    (simp only [sl2Sym2RealLinear, sym2Congr, sym2RankOneRealVec_def, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.map_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]; ring)

private theorem realCharacter_intCast3_apply (m : IntegralCharacter (Fin 3 → ℤ))
    (x : Fin 3 → ℝ) :
    (isIntegralLattice_intCast 3).realCharacter m x =
      (m ![1, 0, 0] : ℝ) * x 0 + (m ![0, 1, 0] : ℝ) * x 1 + (m ![0, 0, 1] : ℝ) * x 2 := by
  let φ : Module.Dual ℝ (Fin 3 → ℝ) :=
    { toFun := fun y ↦
        (m ![1, 0, 0] : ℝ) * y 0 + (m ![0, 1, 0] : ℝ) * y 1 + (m ![0, 0, 1] : ℝ) * y 2
      map_add' := fun y z ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun r y ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hφ : φ = (isIntegralLattice_intCast 3).realCharacter m :=
    (isIntegralLattice_intCast 3).eq_realCharacter fun n ↦ by
      have hn : n = n 0 • (![1, 0, 0] : Fin 3 → ℤ) + n 1 • (![0, 1, 0] : Fin 3 → ℤ) +
          n 2 • (![0, 0, 1] : Fin 3 → ℤ) := by ext j; fin_cases j <;> simp
      have hmn : m n = m ![1, 0, 0] * n 0 + m ![0, 1, 0] * n 1 + m ![0, 0, 1] * n 2 := by
        conv_lhs => rw [hn]
        rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul]
        change n 0 * m ![1, 0, 0] + n 1 * m ![0, 1, 0] + n 2 * m ![0, 0, 1] = _
        ring
      simp [φ, hmn]
  exact DFunLike.congr_fun hφ.symm x

/-- **Integral dual characterization of `siegelSym2Cone`**: an integral character `m` on `ℤ³`
belongs to the dual semigroup of the full real positive semidefinite cone `siegelSym2Cone` if and
only if `0 ≤ m (sym2RankOneVec p q)` for all integers `p, q : ℤ`. -/
theorem mem_dualSemigroup_siegelSym2Cone_iff (m : IntegralCharacter (Fin 3 → ℤ)) :
    m ∈ dualSemigroup (isIntegralLattice_intCast 3) siegelSym2Cone ↔
      ∀ p q : ℤ, 0 ≤ m (sym2RankOneVec p q) := by
  refine ⟨fun hm p q ↦ ?_, fun hm ↦ ?_⟩
  · have hmem : ((Int.castAddHom ℝ).compLeft (Fin 3)) (sym2RankOneVec p q) ∈ siegelSym2Cone := by
      rw [cast_sym2RankOneVec]; exact PointedCone.subset_hull ⟨p, q, rfl⟩
    have hnn := (mem_dualSemigroup (isIntegralLattice_intCast 3) m).1 hm hmem
    rw [(isIntegralLattice_intCast 3).realCharacter_apply] at hnn
    exact_mod_cast hnn
  · have hrat (r s : ℚ) :
        0 ≤ (isIntegralLattice_intCast 3).realCharacter m (sym2RankOneRealVec r s) := by
      let D : ℕ := r.den * s.den
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.mul_pos r.pos s.pos
      let a : ℤ := r.num * s.den
      let b : ℤ := s.num * r.den
      have hra : (r : ℝ) * (D : ℝ) = (a : ℝ) := by
        have hq : r * (D : ℚ) = (a : ℚ) := by
          dsimp only [D, a]
          calc r * (r.den * s.den : ℕ) = (r * r.den) * s.den := by push_cast; ring
          _ = r.num * s.den := by rw [Rat.mul_den_eq_num]
          _ = ((r.num * s.den : ℤ) : ℚ) := by push_cast; ring
        exact_mod_cast hq
      have hsb : (s : ℝ) * (D : ℝ) = (b : ℝ) := by
        have hq : s * (D : ℚ) = (b : ℚ) := by
          dsimp only [D, b]
          calc s * (r.den * s.den : ℕ) = (s * s.den) * r.den := by push_cast; ring
          _ = s.num * r.den := by rw [Rat.mul_den_eq_num]
          _ = ((s.num * r.den : ℤ) : ℚ) := by push_cast; ring
        exact_mod_cast hq
      have hscale : ((D : ℝ) ^ 2) • sym2RankOneRealVec (r : ℝ) (s : ℝ) =
          sym2RankOneRealVec (a : ℝ) (b : ℝ) := by
        ext j
        fin_cases j <;>
          (simp only [sym2RankOneRealVec_def, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
            Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
            Matrix.cons_val, ← hra, ← hsb]; ring)
      have hab : 0 ≤ (isIntegralLattice_intCast 3).realCharacter m
          (sym2RankOneRealVec (a : ℝ) (b : ℝ)) := by
        rw [← cast_sym2RankOneVec, (isIntegralLattice_intCast 3).realCharacter_apply]
        exact_mod_cast hm a b
      rw [← hscale, map_smul, smul_eq_mul] at hab
      exact nonneg_of_mul_nonneg_right hab (pow_pos hD_pos 2)
    have hreal (p q : ℝ) :
        0 ≤ (isIntegralLattice_intCast 3).realCharacter m (sym2RankOneRealVec p q) := by
      let f : ℝ × ℝ → ℝ := fun z ↦
        (m ![1, 0, 0] : ℝ) * z.1 ^ 2 + (m ![0, 1, 0] : ℝ) * (z.1 * z.2) +
          (m ![0, 0, 1] : ℝ) * z.2 ^ 2
      have hf_val (z : ℝ × ℝ) :
          (isIntegralLattice_intCast 3).realCharacter m (sym2RankOneRealVec z.1 z.2) = f z := by
        have h0 : sym2RankOneRealVec z.1 z.2 0 = z.1 ^ 2 := rfl
        have h1 : sym2RankOneRealVec z.1 z.2 1 = z.1 * z.2 := rfl
        have h2 : sym2RankOneRealVec z.1 z.2 2 = z.2 ^ 2 := rfl
        rw [realCharacter_intCast3_apply, h0, h1, h2]
      have hf_cont : Continuous f :=
        ((continuous_const.mul (continuous_fst.pow 2)).add
          (continuous_const.mul (continuous_fst.mul continuous_snd))).add
          (continuous_const.mul (continuous_snd.pow 2))
      have hdense : DenseRange (Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ)) :=
        Rat.denseRange_cast.prodMap Rat.denseRange_cast
      have hsub : Set.range (Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ)) ⊆
          f ⁻¹' Set.Ici 0 := by
        rintro _ ⟨⟨r, s⟩, rfl⟩; change 0 ≤ f (r, s); rw [← hf_val]; exact hrat r s
      have hpq : 0 ≤ f (p, q) :=
        (isClosed_Ici.preimage hf_cont).closure_subset_iff.2 hsub (hdense (p, q))
      rwa [← hf_val] at hpq
    rw [mem_dualSemigroup, siegelSym2Cone_def]
    intro v hv
    refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_nonneg hx hy)
      (fun r x _ hx ↦ by
        change 0 ≤ (isIntegralLattice_intCast 3).realCharacter m (r.1 • x)
        rw [map_smul, smul_eq_mul]; exact mul_nonneg r.2 hx) hv
    obtain ⟨p, q, rfl⟩ := hw; exact hreal p q

private def sl2FromCoprime (p q : ℤ) (hpq : Int.gcd p q = 1) :
    Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of fun | 0, 0 => p | 0, 1 => -Int.gcdB p q | 1, 0 => q | 1, 1 => Int.gcdA p q, by
    have hbez := Int.gcd_eq_gcd_ab p q
    rw [hpq, Nat.cast_one] at hbez
    rw [Matrix.det_fin_two]; dsimp [Matrix.of_apply]; linarith⟩

private def sl2UpperShear (k : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of fun | 0, 0 => 1 | 0, 1 => k | 1, 0 => 0 | 1, 1 => 1, by
    rw [Matrix.det_fin_two]; simp⟩

private theorem sl2UpperShear_entries (k : ℤ) :
    (sl2UpperShear k).1 0 0 = 1 ∧ (sl2UpperShear k).1 0 1 = k ∧
      (sl2UpperShear k).1 1 0 = 0 ∧ (sl2UpperShear k).1 1 1 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Degree-2 Siegel Koecher Orbit Theorem**: the congruence action `sl2Sym2Action` of `SL(2, ℤ)`
on `Sym₂(ℤ) ≅ ℤ³` satisfies `HasKoecherOrbit` on the open positive definite cone
`interior (siegelSym2Cone : Set (Fin 3 → ℝ))` (witnessed at `y₀ = I₂ = ![1, 0, 1]`). -/
theorem hasKoecherOrbit_siegelSym2 :
    HasKoecherOrbit (isIntegralLattice_intCast 3) siegelSym2Cone
      (interior (siegelSym2Cone : Set (Fin 3 → ℝ))) sl2Sym2Action := by
  intro m hm
  rw [mem_dualSemigroup_siegelSym2Cone_iff] at hm
  push Not at hm
  obtain ⟨p₀, q₀, hneg₀⟩ := hm
  have hpq_ne : ¬(p₀ = 0 ∧ q₀ = 0) := by
    rintro ⟨rfl, rfl⟩
    have hz : sym2RankOneVec 0 0 = 0 := by ext j; fin_cases j <;> simp [sym2RankOneVec_def]
    simp [hz] at hneg₀
  let dnat : ℕ := Int.gcd p₀ q₀
  have hd_nat_pos : 0 < dnat := Int.gcd_pos_iff.2 (not_and_or.1 hpq_ne)
  obtain ⟨p, hp⟩ := Int.gcd_dvd_left p₀ q₀
  obtain ⟨q, hq⟩ := Int.gcd_dvd_right p₀ q₀
  have hvec : sym2RankOneVec p₀ q₀ = (dnat ^ 2 : ℕ) • sym2RankOneVec p q := by
    have h0 : p₀ ^ 2 = (dnat : ℤ) ^ 2 * p ^ 2 := by
      conv_lhs => rw [hp]
      ring
    have h1 : p₀ * q₀ = (dnat : ℤ) ^ 2 * (p * q) := by
      conv_lhs => rw [hp]; rhs; rw [hq]
      ring
    have h2 : q₀ ^ 2 = (dnat : ℤ) ^ 2 * q ^ 2 := by
      conv_lhs => rw [hq]
      ring
    ext j; fin_cases j <;> simp [sym2RankOneVec_def, h0, h1, h2]
  have hmpq : m (sym2RankOneVec p q) < 0 := by
    rw [hvec, map_nsmul, nsmul_eq_mul] at hneg₀
    have hd2_pos : (0 : ℤ) < ((dnat ^ 2 : ℕ) : ℤ) := Nat.cast_pos.2 (pow_pos hd_nat_pos 2)
    nlinarith
  have hpq_gcd : Int.gcd p q = 1 := by
    have hmul : Int.gcd ((dnat : ℤ) * p) ((dnat : ℤ) * q) = dnat := by
      change Int.gcd (↑(Int.gcd p₀ q₀) * p) (↑(Int.gcd p₀ q₀) * q) = dnat
      rw [← hp, ← hq]
    rw [Int.gcd_mul_left, Int.natAbs_natCast] at hmul
    exact Nat.eq_of_mul_eq_mul_left hd_nat_pos (hmul.trans (mul_one _).symm)
  let g₀ := sl2FromCoprime p q hpq_gcd
  let m₁ := dualCharAction (Multiplicative.toAdd (sl2Sym2Action g₀)) m
  have hm₁_e0 : m₁ ![1, 0, 0] = m (sym2RankOneVec p q) := by
    have he0 : (![1, 0, 0] : Fin 3 → ℤ) = sym2RankOneVec 1 0 := by
      ext j; fin_cases j <;> simp [sym2RankOneVec_def]
    rw [he0, dualCharAction_apply, toAdd_sl2Sym2Action_sym2RankOneVec]
    have hp' : g₀.1 0 0 * 1 + g₀.1 0 1 * 0 = p := by simp [g₀, sl2FromCoprime]
    have hq' : g₀.1 1 0 * 1 + g₀.1 1 1 * 0 = q := by simp [g₀, sl2FromCoprime]
    rw [hp', hq']
  let a := m₁ ![1, 0, 0]
  let b := m₁ ![0, 1, 0]
  let c := m₁ ![0, 0, 1]
  have ha_neg : a < 0 := hm₁_e0.trans_lt hmpq
  have hm₁_decomp (x : Fin 3 → ℤ) : m₁ x = a * x 0 + b * x 1 + c * x 2 := by
    have hx : x = x 0 • (![1, 0, 0] : Fin 3 → ℤ) + x 1 • (![0, 1, 0] : Fin 3 → ℤ) +
        x 2 • (![0, 0, 1] : Fin 3 → ℤ) := by ext j; fin_cases j <;> simp
    conv_lhs => rw [hx]
    rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    dsimp [a, b, c]; ring
  let i3 := (Int.castAddHom ℝ).compLeft (Fin 3)
  let y₀ : Fin 3 → ℝ := i3 (sym2RankOneVec 1 0) + i3 (sym2RankOneVec 0 1)
  have hy₀_mem : y₀ ∈ interior (siegelSym2Cone : Set (Fin 3 → ℝ)) := by
    refine sym2OpenPosDefCone_subset_interior_siegelSym2Cone ?_
    rw [mem_sym2OpenPosDefCone_iff]
    have h0 : y₀ 0 = 1 := by simp [y₀, i3, sym2RankOneVec_def]
    have h1 : y₀ 1 = 0 := by simp [y₀, i3, sym2RankOneVec_def]
    have h2 : y₀ 2 = 1 := by simp [y₀, i3, sym2RankOneVec_def]
    rw [h0, h1, h2]
    norm_num
  refine ⟨y₀, hy₀_mem, ?_⟩
  have hshear_val (k : ℤ) (x : Fin 3 → ℤ) :
      dualCharAction (Multiplicative.toAdd (sl2Sym2Action (g₀ * sl2UpperShear k))) m x =
        a * x 0 + (b + 2 * a * k) * x 1 + (a * k ^ 2 + b * k + c) * x 2 := by
    have hact : dualCharAction (Multiplicative.toAdd (sl2Sym2Action (g₀ * sl2UpperShear k))) m x =
        m₁ (Multiplicative.toAdd (sl2Sym2Action (sl2UpperShear k)) x) := by
      simp [m₁, dualCharAction_apply, map_mul]
    obtain ⟨hs00, hs01, hs10, hs11⟩ := sl2UpperShear_entries k
    rw [hact, hm₁_decomp, toAdd_sl2Sym2Action_apply]
    have hvec_idx (u v w : ℤ) :
        (![u, v, w] : Fin 3 → ℤ) 0 = u ∧
          (![u, v, w] : Fin 3 → ℤ) 1 = v ∧
            (![u, v, w] : Fin 3 → ℤ) 2 = w := ⟨rfl, rfl, rfl⟩
    obtain ⟨h0, h1, h2⟩ := hvec_idx _ _ _
    rw [h0, h1, h2, hs00, hs01, hs10, hs11]; ring
  let K₀ : ℕ := (|b| + |c| + 1).toNat
  let f : ℕ → IntegralCharacter (Fin 3 → ℤ) := fun n ↦
    dualCharAction (Multiplicative.toAdd (sl2Sym2Action (g₀ * sl2UpperShear (K₀ + n : ℤ)))) m
  have hf_inj : Function.Injective f := by
    intro n₁ n₂ hfn
    have hval := DFunLike.congr_fun hfn ![0, 1, 0]
    have he2 : (![0, 1, 0] : Fin 3 → ℤ) 2 = 0 := rfl
    simp only [f, hshear_val, Matrix.cons_val_zero, Matrix.cons_val_one, he2] at hval
    have ha0 : a ≠ 0 := ha_neg.ne
    have hlin : (K₀ + n₁ : ℤ) = (K₀ + n₂ : ℤ) := by nlinarith
    omega
  refine Set.infinite_of_injective_forall_mem hf_inj fun n ↦ ⟨_, rfl, ?_⟩
  change (isIntegralLattice_intCast 3).realCharacter (f n)
      (i3 (sym2RankOneVec 1 0) + i3 (sym2RankOneVec 0 1)) ≤ 0
  rw [map_add, (isIntegralLattice_intCast 3).realCharacter_apply,
    (isIntegralLattice_intCast 3).realCharacter_apply, ← Int.cast_add]
  refine Int.cast_nonpos.2 ?_
  set k : ℤ := (K₀ : ℤ) + n
  have hk_ge : |b| + |c| + 1 ≤ k := by
    have hK : (K₀ : ℤ) = |b| + |c| + 1 := Int.toNat_of_nonneg (by positivity); omega
  have hk_pos : 1 ≤ k := by linarith [abs_nonneg b, abs_nonneg c]
  have hf10 : f n (sym2RankOneVec 1 0) = a := by
    have h2 : sym2RankOneVec 1 0 2 = 0 := rfl
    simpa [f, k, sym2RankOneVec_def, h2] using hshear_val k (sym2RankOneVec 1 0)
  have hf01 : f n (sym2RankOneVec 0 1) = a * k ^ 2 + b * k + c := by
    have h2 : sym2RankOneVec 0 1 2 = 1 := rfl
    simpa [f, k, sym2RankOneVec_def, h2] using hshear_val k (sym2RankOneVec 0 1)
  rw [hf10, hf01]
  have ha_le : a ≤ -1 := by omega
  have hb_le : b * k ≤ |b| * k := mul_le_mul_of_nonneg_right (le_abs_self b) (by omega)
  have hc_le : c ≤ |c| * k := by
    linarith [le_abs_self c, mul_le_mul_of_nonneg_left hk_pos (abs_nonneg c)]
  have hak2 : a * k ^ 2 ≤ -k ^ 2 := by nlinarith [sq_nonneg k]
  have hk2 : (|b| + |c| + 1) * k ≤ k ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hk_ge (show 0 ≤ k by omega), sq k]
  linarith

/-- **Degree-2 Siegel Modular Koecher Principle**: any Fourier–Jacobi expansion on `Sym₂(ℤ) ≅ ℤ³`
with `SL(2, ℤ)`-invariant coefficient norms whose radial majorant converges on the open positive
definite cone `interior (siegelSym2Cone : Set (Fin 3 → ℝ))` is supported in the positive
semidefinite dual semigroup `dualSemigroup (isIntegralLattice_intCast 3) siegelSym2Cone`. -/
theorem siegelSym2_koecher_principle {a : IntegralCharacter (Fin 3 → ℤ) → ℂ}
    (hinv : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : IntegralCharacter (Fin 3 → ℤ)),
      ‖a (dualCharAction (Multiplicative.toAdd (sl2Sym2Action γ)) m)‖ = ‖a m‖)
    (hsum : ∀ y ∈ interior (siegelSym2Cone : Set (Fin 3 → ℝ)),
      Summable fun m : IntegralCharacter (Fin 3 → ℤ) ↦
        ‖a m‖ * Real.exp (-2 * Real.pi * (isIntegralLattice_intCast 3).realCharacter m y)) :
    Function.support a ⊆
      (dualSemigroup (isIntegralLattice_intCast 3) siegelSym2Cone : Set _) :=
  toroidal_koecher_principle (isIntegralLattice_intCast 3) siegelSym2Cone
    (interior (siegelSym2Cone : Set (Fin 3 → ℝ))) hasKoecherOrbit_siegelSym2 hinv hsum

/-- The trace character `x ↦ x 0 + x 2` on `Sym₂(ℤ) ≅ (Fin 3 → ℤ)`, representing `tr(X)` for
symmetric `2 × 2` matrices `[[x₀, x₁], [x₁, x₂]]`. -/
def sym2TraceChar : IntegralCharacter (Fin 3 → ℤ) where
  toFun x := x 0 + x 2
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply]; ring

/-- Explicit unfolding of `sym2TraceChar`. -/
theorem sym2TraceChar_def :
    sym2TraceChar =
      { toFun := fun x : Fin 3 → ℤ ↦ x 0 + x 2, map_zero' := by simp,
        map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring } := (rfl)

/-- Evaluating `sym2TraceChar` at `x : Fin 3 → ℤ` gives `x 0 + x 2`. -/
@[simp, grind =]
theorem sym2TraceChar_apply (x : Fin 3 → ℤ) : sym2TraceChar x = x 0 + x 2 := (rfl)

/-- `sym2TraceChar` is a nonzero integral character on `Fin 3 → ℤ`. -/
theorem sym2TraceChar_ne_zero : sym2TraceChar ≠ 0 := by
  intro h
  have h1 : sym2TraceChar ![1, 0, 0] = 0 := by simp [h]
  simp at h1

private theorem quad_nonneg_of_mem_siegelSym2Cone {v : Fin 3 → ℝ}
    (hv : v ∈ siegelSym2Cone) (p q : ℝ) :
    0 ≤ p ^ 2 * v 0 + 2 * (p * q) * v 1 + q ^ 2 * v 2 := by
  rw [siegelSym2Cone_def] at hv
  refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
    (fun u v' _ _ hu hv' ↦ by simp only [Pi.add_apply]; linarith)
    (fun r u _ hu ↦ by
      change 0 ≤ p ^ 2 * (r.1 * u 0) + 2 * (p * q) * (r.1 * u 1) + q ^ 2 * (r.1 * u 2)
      have hmul : 0 ≤ r.1 * (p ^ 2 * u 0 + 2 * (p * q) * u 1 + q ^ 2 * u 2) := mul_nonneg r.2 hu
      linarith) hv
  obtain ⟨p', q', rfl⟩ := hw
  have hsq : 0 ≤ (p * p' + q * q') ^ 2 := sq_nonneg _
  change 0 ≤ p ^ 2 * (p' ^ 2) + 2 * (p * q) * (p' * q') + q ^ 2 * (q' ^ 2)
  linarith

private theorem interior_siegelSym2Cone_posDef {y : Fin 3 → ℝ}
    (hy : y ∈ interior (siegelSym2Cone : Set (Fin 3 → ℝ))) :
    0 < y 0 ∧ 0 < y 2 ∧ y 1 ^ 2 < y 0 * y 2 := by
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  have hdist_sub (a b : ℝ) (hab : |a - b| < ε) : dist a b < ε := by rwa [Real.dist_eq]
  have hy0_pos : 0 < y 0 := by
    have hy'_ball : (![y 0 - ε / 2, y 1, y 2] : Fin 3 → ℝ) ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
      intro j; fin_cases j
      · exact hdist_sub _ _ (by simp [abs_of_pos (half_pos hε_pos), half_lt_self hε_pos])
      · simpa using hε_pos
      · simpa using hε_pos
    have hy'0 := quad_nonneg_of_mem_siegelSym2Cone (hball hy'_ball) 1 0
    change 0 ≤ (1 : ℝ) ^ 2 * (y 0 - ε / 2) + 2 * (1 * 0) * y 1 + 0 ^ 2 * y 2 at hy'0
    linarith [half_pos hε_pos]
  have hy2_pos : 0 < y 2 := by
    have hy'_ball : (![y 0, y 1, y 2 - ε / 2] : Fin 3 → ℝ) ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
      intro j; fin_cases j
      · simpa using hε_pos
      · simpa using hε_pos
      · exact hdist_sub _ _ (by simp [abs_of_pos (half_pos hε_pos), half_lt_self hε_pos])
    have hy'2 := quad_nonneg_of_mem_siegelSym2Cone (hball hy'_ball) 0 1
    change 0 ≤ (0 : ℝ) ^ 2 * y 0 + 2 * (0 * 1) * y 1 + 1 ^ 2 * (y 2 - ε / 2) at hy'2
    linarith [half_pos hε_pos]
  have hdet_pos : y 1 ^ 2 < y 0 * y 2 := by
    set δ : ℝ := min (ε / 2) (y 2 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos hy2_pos)
    have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε_pos)
    have hy'_ball : (![y 0, y 1, y 2 - δ] : Fin 3 → ℝ) ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
      intro j; fin_cases j
      · simpa using hε_pos
      · simpa using hε_pos
      · exact hdist_sub _ _ (by
          change |(y 2 - δ) - y 2| < ε
          rwa [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos])
    have hy'2_pos : 0 < y 2 - δ := by linarith [min_le_right (ε / 2) (y 2 / 2)]
    have hquad := quad_nonneg_of_mem_siegelSym2Cone (hball hy'_ball) (y 2 - δ) (-y 1)
    change 0 ≤ (y 2 - δ) ^ 2 * y 0 + 2 * ((y 2 - δ) * (-y 1)) * y 1 +
      (-y 1) ^ 2 * (y 2 - δ) at hquad
    have hcalc : (y 2 - δ) * (y 0 * (y 2 - δ) - y 1 ^ 2) =
        (y 2 - δ) ^ 2 * y 0 + 2 * ((y 2 - δ) * (-y 1)) * y 1 + (-y 1) ^ 2 * (y 2 - δ) := by ring
    have hnonneg : 0 ≤ y 0 * (y 2 - δ) - y 1 ^ 2 :=
      nonneg_of_mul_nonneg_right (hcalc ▸ hquad) hy'2_pos
    nlinarith
  exact ⟨hy0_pos, hy2_pos, hdet_pos⟩

private theorem quad_lb_of_posDef {y₀ y₁ y₂ p q : ℝ}
    (hy0 : 0 < y₀) (hy2 : 0 < y₂) (_hdet : y₁ ^ 2 < y₀ * y₂) :
    min ((y₀ * y₂ - y₁ ^ 2) / (y₀ + y₂)) (min y₀ y₂) * (p ^ 2 + q ^ 2) ≤
      p ^ 2 * y₀ + 2 * (p * q) * y₁ + q ^ 2 * y₂ := by
  set c : ℝ := min ((y₀ * y₂ - y₁ ^ 2) / (y₀ + y₂)) (min y₀ y₂)
  have hc_div : c * (y₀ + y₂) ≤ y₀ * y₂ - y₁ ^ 2 :=
    (le_div_iff₀ (add_pos hy0 hy2)).1 (min_le_left _ _)
  have hdiff_nn : y₁ ^ 2 ≤ (y₀ - c) * (y₂ - c) := by nlinarith [sq_nonneg y₁, sq_nonneg c]
  have hy0c_pos : 0 < y₀ - c := by
    have hc_lt : c < y₀ := lt_of_le_of_lt (min_le_left _ _)
      ((div_lt_iff₀ (add_pos hy0 hy2)).2 (by nlinarith [sq_nonneg y₁]))
    linarith
  have hmul : 0 ≤ (y₀ - c) * ((y₀ - c) * p ^ 2 + 2 * p * q * y₁ + (y₂ - c) * q ^ 2) := by
    have hid : (y₀ - c) * ((y₀ - c) * p ^ 2 + 2 * p * q * y₁ + (y₂ - c) * q ^ 2) =
        ((y₀ - c) * p + y₁ * q) ^ 2 + ((y₀ - c) * (y₂ - c) - y₁ ^ 2) * q ^ 2 := by ring
    rw [hid]; exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 hdiff_nn) (sq_nonneg q))
  have hquad_nn : 0 ≤ (y₀ - c) * p ^ 2 + 2 * p * q * y₁ + (y₂ - c) * q ^ 2 :=
    nonneg_of_mul_nonneg_right hmul hy0c_pos
  linarith

private theorem summable_poly_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℤ ↦ (4 * (k.natAbs : ℝ) + 1) * r ^ k.natAbs := by
  let r' : ℝ := Real.sqrt r
  have hr'0 : 0 ≤ r' := Real.sqrt_nonneg r
  have hr'1 : r' < 1 := (Real.sqrt_lt' zero_lt_one).2 (by simpa using hr1)
  have hr_sq : r = r' * r' := (Real.mul_self_sqrt hr0).symm
  have hnat : Summable fun n : ℕ ↦ (4 * (n : ℝ) + 1) * r ^ n := by
    rcases eq_or_lt_of_le hr'0 with hr'z | hr'pos
    · have hrz : r = 0 := by rw [hr_sq, ← hr'z, mul_zero]
      exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        rw [hrz, zero_pow (by simpa using hn), mul_zero]
    · set α : ℝ := -Real.log r'
      have hα : 0 < α := neg_pos.2 (Real.log_neg hr'pos hr'1)
      refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (pow_nonneg hr0 n))
        (fun n ↦ ?_) ((summable_geometric_of_lt_one hr'0 hr'1).mul_left (4 / α + 1))
      have hpow : r ^ n = r' ^ n * r' ^ n := by rw [hr_sq, mul_pow]
      have hnr' : (n : ℝ) * r' ^ n ≤ 1 / α := by
        rcases eq_or_ne n 0 with rfl | hn0
        · rw [Nat.cast_zero, zero_mul]; exact one_div_nonneg.2 hα.le
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
          have hr'eq : r' ^ n = (Real.exp ((n : ℝ) * α))⁻¹ := by
            rw [← Real.exp_neg, show -((n : ℝ) * α) = (n : ℝ) * Real.log r' by dsimp [α]; ring,
              Real.exp_nat_mul, Real.exp_log hr'pos]
          have hexp : (n : ℝ) * α + 1 ≤ Real.exp ((n : ℝ) * α) := Real.add_one_le_exp _
          rw [hr'eq, one_div]
          have hinv : (Real.exp ((n : ℝ) * α))⁻¹ ≤ ((n : ℝ) * α)⁻¹ :=
            inv_anti₀ (mul_pos hn_pos hα) (by linarith)
          calc (n : ℝ) * (Real.exp ((n : ℝ) * α))⁻¹
              ≤ (n : ℝ) * ((n : ℝ) * α)⁻¹ := mul_le_mul_of_nonneg_left hinv hn_pos.le
            _ = α⁻¹ := by field_simp [hn_pos.ne']
      calc (4 * (n : ℝ) + 1) * r ^ n
          = 4 * ((n : ℝ) * r' ^ n) * r' ^ n + 1 * r' ^ n * r' ^ n := by rw [hpow]; ring
        _ ≤ 4 * (1 / α) * r' ^ n + 1 * 1 * r' ^ n := by gcongr; exact pow_le_one₀ hr'0 hr'1.le
        _ = (4 / α + 1) * r' ^ n := by ring
  exact Summable.of_nat_of_neg (by simpa using hnat) (by simpa using hnat)

/-- **Non-degenerate non-constant Siegel Koecher witness**: the `SL(2, ℤ)`-orbit indicator of the
trace character `sym2TraceChar` (`tr(X) = x₀ + x₂`) is nonzero at `sym2TraceChar ≠ 0` (hence
non-constant), strictly `SL(2, ℤ)`-invariant under `sl2Sym2Action`, and has summable radial
majorant at every point `y` of the open positive definite cone
`interior (siegelSym2Cone : Set (Fin 3 → ℝ))` (and hence satisfies `siegelSym2_koecher_principle`
with support contained in `dualSemigroup (isIntegralLattice_intCast 3) siegelSym2Cone`). -/
private theorem exists_nonconstant_siegelSym2_koecher_witness :
    ∃ a : IntegralCharacter (Fin 3 → ℤ) → ℂ,
      a sym2TraceChar ≠ 0 ∧
      (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : IntegralCharacter (Fin 3 → ℤ)),
        ‖a (dualCharAction (Multiplicative.toAdd (sl2Sym2Action γ)) m)‖ = ‖a m‖) ∧
      (∀ y ∈ interior (siegelSym2Cone : Set (Fin 3 → ℝ)),
        Summable fun m : IntegralCharacter (Fin 3 → ℤ) ↦
          ‖a m‖ * Real.exp (-2 * Real.pi * (isIntegralLattice_intCast 3).realCharacter m y)) ∧
      Function.support a ⊆
        (dualSemigroup (isIntegralLattice_intCast 3) siegelSym2Cone : Set _) := by
  classical
  let inOrb : IntegralCharacter (Fin 3 → ℤ) → Prop := fun m ↦
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      dualCharAction (Multiplicative.toAdd (sl2Sym2Action γ)) sym2TraceChar = m
  let a : IntegralCharacter (Fin 3 → ℤ) → ℂ := fun m ↦ if inOrb m then 1 else 0
  have ha_trace : a sym2TraceChar ≠ 0 := by
    have hmem : inOrb sym2TraceChar := ⟨1, by simp⟩
    simp [a, hmem]
  have hinv : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : IntegralCharacter (Fin 3 → ℤ)),
      ‖a (dualCharAction (Multiplicative.toAdd (sl2Sym2Action γ)) m)‖ = ‖a m‖ := by
    intro γ m
    have horb : inOrb (dualCharAction (Multiplicative.toAdd (sl2Sym2Action γ)) m) ↔ inOrb m := by
      refine ⟨?_, ?_⟩
      · rintro ⟨δ, hδ⟩; refine ⟨δ * γ⁻¹, AddMonoidHom.ext fun x ↦ ?_⟩
        have hδx := DFunLike.congr_fun hδ (Multiplicative.toAdd (sl2Sym2Action γ⁻¹) x)
        have h2 : Multiplicative.toAdd (sl2Sym2Action γ)
            (Multiplicative.toAdd (sl2Sym2Action γ⁻¹) x) = x := by
          have hm : Multiplicative.toAdd (sl2Sym2Action γ)
              (Multiplicative.toAdd (sl2Sym2Action γ⁻¹) x) =
              Multiplicative.toAdd (sl2Sym2Action (γ * γ⁻¹)) x := by simp
          rw [hm, mul_inv_cancel, map_one]; rfl
        simp only [dualCharAction_apply, map_mul] at hδx ⊢
        change sym2TraceChar ((Multiplicative.toAdd (sl2Sym2Action δ))
            ((Multiplicative.toAdd (sl2Sym2Action γ⁻¹)) x)) = m x
        rw [hδx, h2]
      · rintro ⟨δ, rfl⟩
        exact ⟨δ * γ, AddMonoidHom.ext fun x ↦ by simp [dualCharAction_apply, map_mul]⟩
    simp only [a, horb]
  have hsum : ∀ y ∈ interior (siegelSym2Cone : Set (Fin 3 → ℝ)),
      Summable fun m : IntegralCharacter (Fin 3 → ℤ) ↦
        ‖a m‖ * Real.exp (-2 * Real.pi * (isIntegralLattice_intCast 3).realCharacter m y) := by
    intro y hy
    obtain ⟨hy0, hy2, hdet⟩ := interior_siegelSym2Cone_posDef hy
    set c : ℝ := min ((y 0 * y 2 - y 1 ^ 2) / (y 0 + y 2)) (min (y 0) (y 2))
    have horb_coords (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
        dualCharAction (Multiplicative.toAdd (sl2Sym2Action γ)) sym2TraceChar ![1, 0, 0] =
          γ.1 0 0 ^ 2 + γ.1 1 0 ^ 2 ∧
        dualCharAction (Multiplicative.toAdd (sl2Sym2Action γ)) sym2TraceChar ![0, 1, 0] =
          2 * (γ.1 0 0 * γ.1 0 1 + γ.1 1 0 * γ.1 1 1) ∧
        dualCharAction (Multiplicative.toAdd (sl2Sym2Action γ)) sym2TraceChar ![0, 0, 1] =
          γ.1 0 1 ^ 2 + γ.1 1 1 ^ 2 :=
      ⟨by simp [dualCharAction_apply, sym2TraceChar_apply, toAdd_sl2Sym2Action_apply],
       by simp [dualCharAction_apply, sym2TraceChar_apply, toAdd_sl2Sym2Action_apply]; ring,
       by simp [dualCharAction_apply, sym2TraceChar_apply, toAdd_sl2Sym2Action_apply]⟩
    have hm_bound : ∀ m : IntegralCharacter (Fin 3 → ℤ),
        ‖a m‖ * Real.exp (-2 * Real.pi * (isIntegralLattice_intCast 3).realCharacter m y) ≤
          Real.exp (-2 * Real.pi * c *
            (((m ![1, 0, 0]).natAbs : ℝ) + ((m ![0, 0, 1]).natAbs : ℝ))) := by
      intro m; by_cases hm : inOrb m
      · obtain ⟨γ, rfl⟩ := hm
        have ha_norm :
            ‖a (dualCharAction (Multiplicative.toAdd (sl2Sym2Action γ)) sym2TraceChar)‖ = 1 := by
          have h1 : inOrb (dualCharAction (Multiplicative.toAdd (sl2Sym2Action γ)) sym2TraceChar) :=
            ⟨γ, rfl⟩
          simp [a, h1]
        rw [ha_norm, one_mul, Real.exp_le_exp]
        obtain ⟨hm0, hm1, hm2⟩ := horb_coords γ
        set A : ℤ := γ.1 0 0; set B : ℤ := γ.1 0 1; set C : ℤ := γ.1 1 0; set D : ℤ := γ.1 1 1
        rw [realCharacter_intCast3_apply, hm0, hm1, hm2]
        have habs0 : (((A ^ 2 + C ^ 2).natAbs : ℤ) : ℝ) = ((A ^ 2 + C ^ 2 : ℤ) : ℝ) := by
          rw [Int.natAbs_of_nonneg (by positivity)]
        have habs2 : (((B ^ 2 + D ^ 2).natAbs : ℤ) : ℝ) = ((B ^ 2 + D ^ 2 : ℤ) : ℝ) := by
          rw [Int.natAbs_of_nonneg (by positivity)]
        change -2 * Real.pi *
            (((A ^ 2 + C ^ 2 : ℤ) : ℝ) * y 0 + ((2 * (A * B + C * D) : ℤ) : ℝ) * y 1 +
              ((B ^ 2 + D ^ 2 : ℤ) : ℝ) * y 2) ≤
          -2 * Real.pi * c *
            ((((A ^ 2 + C ^ 2).natAbs : ℤ) : ℝ) + (((B ^ 2 + D ^ 2).natAbs : ℤ) : ℝ))
        rw [habs0, habs2]; push_cast
        have hq1 := quad_lb_of_posDef (p := (A : ℝ)) (q := (B : ℝ)) hy0 hy2 hdet
        have hq2 := quad_lb_of_posDef (p := (C : ℝ)) (q := (D : ℝ)) hy0 hy2 hdet
        have hsum_q : c * ((A : ℝ) ^ 2 + C ^ 2 + (B ^ 2 + D ^ 2)) ≤
            ((A : ℝ) ^ 2 + C ^ 2) * y 0 + 2 * (A * B + C * D) * y 1 + (B ^ 2 + D ^ 2) * y 2 := by
          have hid1 : c * ((A : ℝ) ^ 2 + C ^ 2 + (B ^ 2 + D ^ 2)) =
              c * ((A : ℝ) ^ 2 + B ^ 2) + c * ((C : ℝ) ^ 2 + D ^ 2) := by ring
          have hid2 : ((A : ℝ) ^ 2 + C ^ 2) * y 0 + 2 * (A * B + C * D) * y 1 +
              (B ^ 2 + D ^ 2) * y 2 =
              ((A : ℝ) ^ 2 * y 0 + 2 * (A * B) * y 1 + B ^ 2 * y 2) +
                ((C : ℝ) ^ 2 * y 0 + 2 * (C * D) * y 1 + D ^ 2 * y 2) := by ring
          rw [hid1, hid2]; exact add_le_add hq1 hq2
        have hmul := mul_le_mul_of_nonneg_left hsum_q (by positivity : 0 ≤ 2 * Real.pi)
        nlinarith
      · simp [a, hm, (Real.exp_pos _).le]
    have horb_bound : ∀ m : IntegralCharacter (Fin 3 → ℤ),
        inOrb m → |m ![0, 1, 0]| ≤ 2 * ((m ![1, 0, 0]).natAbs + (m ![0, 0, 1]).natAbs) := by
      rintro m ⟨γ, rfl⟩; obtain ⟨hm0, hm1, hm2⟩ := horb_coords γ
      set A : ℤ := γ.1 0 0; set B : ℤ := γ.1 0 1; set C : ℤ := γ.1 1 0; set D : ℤ := γ.1 1 1
      have h1 : 2 * (A * B + C * D) ≤ 2 * (A ^ 2 + C ^ 2 + (B ^ 2 + D ^ 2)) := by
        nlinarith [sq_nonneg (A - B), sq_nonneg (C - D), sq_nonneg A, sq_nonneg B,
          sq_nonneg C, sq_nonneg D]
      have h2 : -(2 * (A ^ 2 + C ^ 2 + (B ^ 2 + D ^ 2))) ≤ 2 * (A * B + C * D) := by
        nlinarith [sq_nonneg (A + B), sq_nonneg (C + D), sq_nonneg A, sq_nonneg B,
          sq_nonneg C, sq_nonneg D]
      have habs : |2 * (A * B + C * D)| ≤ 2 * (A ^ 2 + C ^ 2 + (B ^ 2 + D ^ 2)) :=
        abs_le.2 ⟨h2, h1⟩
      have hn0 : ((A ^ 2 + C ^ 2).natAbs : ℤ) = A ^ 2 + C ^ 2 :=
        Int.natAbs_of_nonneg (by positivity)
      have hn2 : ((B ^ 2 + D ^ 2).natAbs : ℤ) = B ^ 2 + D ^ 2 :=
        Int.natAbs_of_nonneg (by positivity)
      rw [hm0, hm1, hm2]; omega
    let g : IntegralCharacter (Fin 3 → ℤ) → ℝ := fun m ↦
      if |m ![0, 1, 0]| ≤ 2 * ((m ![1, 0, 0]).natAbs + (m ![0, 0, 1]).natAbs) then
        Real.exp (-2 * Real.pi * c *
          (((m ![1, 0, 0]).natAbs : ℝ) + ((m ![0, 0, 1]).natAbs : ℝ)))
      else 0
    have hle_g : ∀ m,
        ‖a m‖ * Real.exp (-2 * Real.pi * (isIntegralLattice_intCast 3).realCharacter m y) ≤
          g m := by
      intro m; by_cases hm : inOrb m
      · simp only [g, horb_bound m hm, ↓reduceIte]; exact hm_bound m
      · simp only [a, hm, ↓reduceIte, norm_zero, zero_mul, g]
        split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      hle_g ?_
    let e : IntegralCharacter (Fin 3 → ℤ) ≃ (ℤ × ℤ) × ℤ :=
      { toFun := fun m ↦ ((m ![1, 0, 0], m ![0, 0, 1]), m ![0, 1, 0])
        invFun := fun t ↦
          { toFun := fun x ↦ t.1.1 * x 0 + t.2 * x 1 + t.1.2 * x 2
            map_zero' := by simp
            map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring }
        left_inv := fun m ↦ AddMonoidHom.ext fun z ↦ by
          have hz : z = z 0 • (![1, 0, 0] : Fin 3 → ℤ) + z 1 • (![0, 1, 0] : Fin 3 → ℤ) +
              z 2 • (![0, 0, 1] : Fin 3 → ℤ) := by ext j; fin_cases j <;> simp
          conv_rhs => rw [hz]
          rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul]
          change m ![1, 0, 0] * z 0 + m ![0, 1, 0] * z 1 + m ![0, 0, 1] * z 2 =
            z 0 * m ![1, 0, 0] + z 1 * m ![0, 1, 0] + z 2 * m ![0, 0, 1]
          ring
        right_inv := fun ⟨⟨u, w⟩, v⟩ ↦ by ext <;> simp }
    rw [← Equiv.summable_iff e.symm]
    let fpair : (ℤ × ℤ) × ℤ → ℝ := fun t ↦
      if |t.2| ≤ 2 * (t.1.1.natAbs + t.1.2.natAbs) then
        Real.exp (-2 * Real.pi * c * ((t.1.1.natAbs : ℝ) + (t.1.2.natAbs : ℝ)))
      else 0
    have hfeq : g ∘ e.symm = fpair := by
      ext ⟨⟨u, w⟩, v⟩; dsimp [g, fpair, e]; simp
    rw [hfeq]
    let r : ℝ := Real.exp (-2 * Real.pi * c)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := by
      rw [Real.exp_lt_one_iff]
      have hc_pos : 0 < c := lt_min (div_pos (sub_pos.2 hdet) (add_pos hy0 hy2)) (lt_min hy0 hy2)
      nlinarith [Real.pi_pos]
    have hpoly_int := summable_poly_geom hr0 hr1
    have hbase_sum :
        Summable fun p : ℤ × ℤ ↦
          ((4 * (p.1.natAbs : ℝ) + 4 * (p.2.natAbs : ℝ) + 1) : ℝ) *
            r ^ (p.1.natAbs + p.2.natAbs) := by
      refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (by positivity) (pow_nonneg hr0 _))
        (fun p ↦ ?_) (hpoly_int.mul_of_nonneg hpoly_int
          (fun k ↦ mul_nonneg (by positivity) (pow_nonneg hr0 _))
          (fun k ↦ mul_nonneg (by positivity) (pow_nonneg hr0 _)))
      rw [pow_add]
      have hpow_nn : 0 ≤ r ^ p.1.natAbs * r ^ p.2.natAbs :=
        mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _)
      have h12 : (4 * (p.1.natAbs : ℝ) + 4 * (p.2.natAbs : ℝ) + 1) ≤
          (4 * (p.1.natAbs : ℝ) + 1) * (4 * (p.2.natAbs : ℝ) + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) p.1.natAbs, Nat.cast_nonneg (α := ℝ) p.2.natAbs]
      calc (4 * (p.1.natAbs : ℝ) + 4 * (p.2.natAbs : ℝ) + 1) * (r ^ p.1.natAbs * r ^ p.2.natAbs)
          ≤ ((4 * (p.1.natAbs : ℝ) + 1) * (4 * (p.2.natAbs : ℝ) + 1)) *
              (r ^ p.1.natAbs * r ^ p.2.natAbs) := mul_le_mul_of_nonneg_right h12 hpow_nn
        _ = ((4 * (p.1.natAbs : ℝ) + 1) * r ^ p.1.natAbs) *
              ((4 * (p.2.natAbs : ℝ) + 1) * r ^ p.2.natAbs) := by ring
    have hsigma : Summable (fun q : Σ _ : ℤ × ℤ, ℤ ↦ fpair (q.1, q.2)) := by
      rw [summable_sigma_of_nonneg (fun q ↦ by
        dsimp [fpair]; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl])]
      have hzero_out (p : ℤ × ℤ) (v : ℤ)
          (hv : v ∉ Finset.Icc (-(2 * (p.1.natAbs + p.2.natAbs : ℤ)))
            (2 * (p.1.natAbs + p.2.natAbs))) : fpair (p, v) = 0 := by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hv
        dsimp [fpair]; rw [ite_eq_right_iff]; intro hle
        rcases hv with hlt | hlt <;> [linarith [neg_le_abs v]; linarith [le_abs_self v]]
      refine ⟨fun p ↦ summable_of_ne_finset_zero (hzero_out p),
        Summable.of_nonneg_of_le (fun p ↦ tsum_nonneg fun v ↦ by
          dsimp [fpair]; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]) (fun p ↦ ?_)
          hbase_sum⟩
      set B : ℤ := 2 * (p.1.natAbs + p.2.natAbs)
      have htsum_le : (∑' v : ℤ, fpair (p, v)) ≤
          ∑ _v ∈ Finset.Icc (-B) B,
            Real.exp (-2 * Real.pi * c * ((p.1.natAbs : ℝ) + (p.2.natAbs : ℝ))) := by
        rw [tsum_eq_sum (hzero_out p)]; refine Finset.sum_le_sum fun v _ ↦ ?_
        dsimp [fpair]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]
      have hcard : ((Finset.Icc (-B) B).card : ℝ) =
          4 * (p.1.natAbs : ℝ) + 4 * (p.2.natAbs : ℝ) + 1 := by
        rw [Int.card_Icc]
        have hcard_real : ((B + 1 - (-B)).toNat : ℝ) = ((B + 1 - (-B) : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by dsimp [B]; omega)
        rw [hcard_real]; dsimp [B]
        simp only [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_mul,
          Int.cast_ofNat, Int.cast_natCast]; ring
      have hexp_pow :
          Real.exp (-2 * Real.pi * c * ((p.1.natAbs : ℝ) + (p.2.natAbs : ℝ))) =
            r ^ (p.1.natAbs + p.2.natAbs) := by
        dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [Finset.sum_const, nsmul_eq_mul, hcard, hexp_pow] at htsum_le
      exact htsum_le
    exact (Equiv.summable_iff (Equiv.sigmaEquivProd (ℤ × ℤ) ℤ)).1 hsigma
  exact ⟨a, ha_trace, hinv, hsum, siegelSym2_koecher_principle hinv hsum⟩

end SiegelDegreeTwo

/-! ### Degree-1 elliptic modular failure of Koecher (rank-1 counterexample) -/

section EllipticRankOne

/-- The positive ray cone in `Fin 1 → ℝ` generated by `fun _ ↦ 1`, modeling the imaginary-part
ray `y > 0` at a classical elliptic modular cusp. -/
noncomputable def rankOneRayCone : PointedCone ℝ (Fin 1 → ℝ) :=
  PointedCone.hull ℝ {fun _ ↦ (1 : ℝ)}

/-- Explicit singleton cone-hull characterization of `rankOneRayCone`. -/
theorem rankOneRayCone_def : rankOneRayCone = PointedCone.hull ℝ {fun _ ↦ (1 : ℝ)} := (rfl)

/-- The open positive ray `{y : Fin 1 → ℝ | 0 < y 0}` inside `Fin 1 → ℝ`. -/
def rankOneOpenRayCone : Set (Fin 1 → ℝ) := {y : Fin 1 → ℝ | 0 < y 0}

/-- Explicit defining set comprehension for `rankOneOpenRayCone`. -/
theorem rankOneOpenRayCone_def : rankOneOpenRayCone = {y : Fin 1 → ℝ | 0 < y 0} := (rfl)

/-- Membership criterion in `rankOneOpenRayCone`. -/
@[simp, grind =]
theorem mem_rankOneOpenRayCone_iff {y : Fin 1 → ℝ} : y ∈ rankOneOpenRayCone ↔ 0 < y 0 :=
  Iff.rfl

/-- `rankOneOpenRayCone` is open in `Fin 1 → ℝ`. -/
theorem isOpen_rankOneOpenRayCone : IsOpen rankOneOpenRayCone :=
  isOpen_lt continuous_const (continuous_apply 0)

/-- Every strictly positive point of `rankOneOpenRayCone` belongs to the topological interior of
`rankOneRayCone`. -/
theorem rankOneOpenRayCone_subset_interior_rankOneRayCone :
    rankOneOpenRayCone ⊆ interior (rankOneRayCone : Set (Fin 1 → ℝ)) := by
  refine interior_maximal (fun y hy ↦ ?_) isOpen_rankOneOpenRayCone
  have hy_eq : y = (⟨y 0, (mem_rankOneOpenRayCone_iff.mp hy).le⟩ : NNReal) •
      (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext j; simp [Subsingleton.elim j 0]
  rw [hy_eq]
  exact Submodule.smul_mem rankOneRayCone _ (PointedCone.subset_hull rfl)

/-- The negative unit integral character `n ↦ -n 0` on `Fin 1 → ℤ`, corresponding to the polar
Fourier term `q⁻¹`. -/
def negRankOneChar : IntegralCharacter (Fin 1 → ℤ) where
  toFun n := -n 0
  map_zero' := by simp
  map_add' a b := by simp only [Pi.add_apply]; ring

/-- Definitional unfolding of `negRankOneChar`. -/
theorem negRankOneChar_def :
    negRankOneChar =
      { toFun := fun n ↦ -n 0, map_zero' := by simp,
        map_add' := fun a b ↦ by simp only [Pi.add_apply]; ring } := (rfl)

/-- Evaluating `negRankOneChar` at `n : Fin 1 → ℤ` returns `-n 0`. -/
@[simp, grind =]
theorem negRankOneChar_apply (n : Fin 1 → ℤ) : negRankOneChar n = -n 0 := (rfl)

private theorem dualCharAction_negRankOneChar_eq_or_neg (g : AddAut (Fin 1 → ℤ)) :
    dualCharAction g negRankOneChar = negRankOneChar ∨
      dualCharAction g negRankOneChar = -negRankOneChar := by
  let e : Fin 1 → ℤ := fun _ ↦ 1
  let u : ℤ := g e 0
  let v : ℤ := g.symm e 0
  have huv : v * u = 1 := by
    have hdecomp : g.symm e = v • e := by ext j; simp [v, e, Subsingleton.elim j 0]
    have h1 : g (g.symm e) 0 = 1 := by simp [e]
    rw [hdecomp, map_zsmul] at h1; simpa [u, zsmul_eq_mul] using h1
  have hgx (x : Fin 1 → ℤ) : g x 0 = x 0 * u := by
    have hx : x = x 0 • e := by ext j; simp [e, Subsingleton.elim j 0]
    have hmap : g x = x 0 • g e := by conv_lhs => rw [hx]; exact map_zsmul g (x 0) e
    simpa [u, zsmul_eq_mul] using congrFun hmap 0
  rcases Int.eq_one_or_neg_one_of_mul_eq_one huv with hv1 | hv_neg1
  · have hu : u = 1 := by rw [hv1, one_mul] at huv; exact huv
    exact Or.inl <| AddMonoidHom.ext fun x ↦ by simp [dualCharAction_apply, hgx x, hu]
  · have hu : u = -1 := by rw [hv_neg1, neg_one_mul, neg_eq_iff_eq_neg] at huv; exact huv
    exact Or.inr <| AddMonoidHom.ext fun x ↦ by simp [dualCharAction_apply, hgx x, hu]

private theorem dualCharAction_negRankOneChar_of_mapsTo (g : AddAut (Fin 1 → ℤ))
    (hg : ∀ n : Fin 1 → ℤ,
      ((Int.castAddHom ℝ).compLeft (Fin 1)) n ∈ rankOneRayCone →
        ((Int.castAddHom ℝ).compLeft (Fin 1)) (g n) ∈ rankOneRayCone) :
    dualCharAction g negRankOneChar = negRankOneChar := by
  let e : Fin 1 → ℤ := fun _ ↦ 1
  have he_mem : ((Int.castAddHom ℝ).compLeft (Fin 1)) e ∈ rankOneRayCone := by
    have heq : ((Int.castAddHom ℝ).compLeft (Fin 1)) e = fun _ ↦ (1 : ℝ) := by ext; simp [e]
    rw [heq]; exact PointedCone.subset_hull rfl
  have hge_mem := hg e he_mem
  rw [rankOneRayCone_def, PointedCone.mem_hull_singleton] at hge_mem
  obtain ⟨r, hr0, hr_eq⟩ := hge_mem
  have hge0 : 0 ≤ g e 0 := by
    have hr_val : (g e 0 : ℝ) = r := by simpa using (congrFun hr_eq 0).symm
    exact Int.cast_nonneg_iff.1 (hr_val ▸ hr0)
  rcases dualCharAction_negRankOneChar_eq_or_neg g with hpos | hneg
  · exact hpos
  · have hval' : -(g e 0) = 1 := by simpa [e] using DFunLike.congr_fun hneg e
    omega

/-- **Failure of `HasKoecherOrbit` in rank 1**: for *every* group `Γ`, convergence locus
`U : Set (Fin 1 → ℝ)`, and action `ρ : Γ →* Multiplicative (AddAut (Fin 1 → ℤ))` (in particular
every cone-preserving action on `interior rankOneRayCone`), `HasKoecherOrbit` fails on
`rankOneRayCone` because `Aut(ℤ) ≅ {±1}` is finite. -/
theorem not_hasKoecherOrbit_rankOneRayCone {Γ : Type*} [Group Γ] (U : Set (Fin 1 → ℝ))
    (ρ : Γ →* Multiplicative (AddAut (Fin 1 → ℤ))) :
    ¬ HasKoecherOrbit (isIntegralLattice_intCast 1) rankOneRayCone U ρ := by
  intro hK
  have hm_not : negRankOneChar ∉ dualSemigroup (isIntegralLattice_intCast 1) rankOneRayCone := by
    have hone : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ rankOneRayCone := PointedCone.subset_hull rfl
    intro hm
    have hnn := (mem_dualSemigroup (isIntegralLattice_intCast 1) negRankOneChar).1 hm hone
    have heq : (fun _ : Fin 1 ↦ (1 : ℝ)) =
        ((Int.castAddHom ℝ).compLeft (Fin 1)) (fun _ ↦ (1 : ℤ)) := by ext; simp
    rw [heq, (isIntegralLattice_intCast 1).realCharacter_apply] at hnn
    norm_num [negRankOneChar_apply] at hnn
  obtain ⟨y₀, -, hinf⟩ := (hasKoecherOrbit_iff _ _ _ _).1 hK negRankOneChar hm_not
  have hsub : {m' : IntegralCharacter (Fin 1 → ℤ) |
      ∃ γ : Γ, dualCharAction (Multiplicative.toAdd (ρ γ)) negRankOneChar = m' ∧
        (isIntegralLattice_intCast 1).realCharacter m' y₀ ≤ 0} ⊆
      ({negRankOneChar, -negRankOneChar} : Set (IntegralCharacter (Fin 1 → ℤ))) := by
    rintro _ ⟨γ, rfl, -⟩
    exact dualCharAction_negRankOneChar_eq_or_neg (Multiplicative.toAdd (ρ γ))
  exact hinf ((Set.toFinite ({negRankOneChar, -negRankOneChar} : Set _)).subset hsub)

/-- **Rank-1 elliptic polar counterexample (`q⁻¹`)**: for every group `Γ` and cone-preserving
action `ρ : Γ →* Multiplicative (AddAut (Fin 1 → ℤ))`, the coefficient function supported on the
single negative character `negRankOneChar` (`q⁻¹`) is strictly `ρ`-invariant and summable at every
point of `interior (rankOneRayCone : Set (Fin 1 → ℝ))`, yet its support is *not* contained in
`dualSemigroup (isIntegralLattice_intCast 1) rankOneRayCone`. -/
theorem exists_rankOne_counterexample_to_koecher {Γ : Type*} [Group Γ]
    (ρ : Γ →* Multiplicative (AddAut (Fin 1 → ℤ)))
    (hcone : ∀ (γ : Γ) (n : Fin 1 → ℤ),
      ((Int.castAddHom ℝ).compLeft (Fin 1)) n ∈ rankOneRayCone →
        ((Int.castAddHom ℝ).compLeft (Fin 1)) (Multiplicative.toAdd (ρ γ) n) ∈ rankOneRayCone) :
    ∃ a : IntegralCharacter (Fin 1 → ℤ) → ℂ,
      Function.support a = {negRankOneChar} ∧
      (∀ (γ : Γ) (m : IntegralCharacter (Fin 1 → ℤ)),
        a (dualCharAction (Multiplicative.toAdd (ρ γ)) m) = a m) ∧
      (∀ y ∈ interior (rankOneRayCone : Set (Fin 1 → ℝ)),
        Summable fun m : IntegralCharacter (Fin 1 → ℤ) ↦
          ‖a m‖ * Real.exp (-2 * Real.pi * (isIntegralLattice_intCast 1).realCharacter m y)) ∧
      ¬ (Function.support a ⊆
        (dualSemigroup (isIntegralLattice_intCast 1) rankOneRayCone : Set _)) := by
  classical
  let a : IntegralCharacter (Fin 1 → ℤ) → ℂ :=
    fun m ↦ if m = negRankOneChar then 1 else 0
  refine ⟨a, ?_, fun γ m ↦ ?_, fun y _ ↦ ?_, fun hsub ↦ ?_⟩
  · ext m; simp [a]
  · have hfix : dualCharAction (Multiplicative.toAdd (ρ γ)) negRankOneChar = negRankOneChar :=
      dualCharAction_negRankOneChar_of_mapsTo (Multiplicative.toAdd (ρ γ)) (hcone γ)
    have hfix_inv : dualCharAction (Multiplicative.toAdd (ρ γ)).symm negRankOneChar =
        negRankOneChar := by
      have hsymm : (Multiplicative.toAdd (ρ γ)).symm = Multiplicative.toAdd (ρ γ⁻¹) := by
        rw [map_inv]; rfl
      rw [hsymm]; exact dualCharAction_negRankOneChar_of_mapsTo _ (hcone γ⁻¹)
    have heq_iff : dualCharAction (Multiplicative.toAdd (ρ γ)) m = negRankOneChar ↔
        m = negRankOneChar := by
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hfix⟩
      have h' := congrArg (dualCharAction (Multiplicative.toAdd (ρ γ)).symm) h
      have hcancel : dualCharAction (Multiplicative.toAdd (ρ γ)).symm
          (dualCharAction (Multiplicative.toAdd (ρ γ)) m) = m := by
        ext x; simp [dualCharAction_apply]
      rw [hcancel, hfix_inv] at h'
      exact h'
    simp only [a, heq_iff]
  · refine summable_of_ne_finset_zero (s := {negRankOneChar}) fun m hm ↦ ?_
    have hne : m ≠ negRankOneChar := by simpa using hm
    simp [a, hne]
  · have hmem : negRankOneChar ∈ Function.support a := by simp [a]
    have hd := hsub hmem
    have hone : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ rankOneRayCone := PointedCone.subset_hull rfl
    have hnn := (mem_dualSemigroup (isIntegralLattice_intCast 1) negRankOneChar).1 hd hone
    have heq : (fun _ : Fin 1 ↦ (1 : ℝ)) =
        ((Int.castAddHom ℝ).compLeft (Fin 1)) (fun _ ↦ (1 : ℤ)) := by ext; simp
    rw [heq, (isIntegralLattice_intCast 1).realCharacter_apply] at hnn
    norm_num [negRankOneChar_apply] at hnn

end EllipticRankOne

end PaperLib.Toric
