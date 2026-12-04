module

public import PaperLib.Dynamics.Ergodic.PesinLamination

import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.Topology.Connected.PathConnected

/-!
# Intrinsic Path-Connected Pesin Stable Manifolds and Endomorphism Laminations

This module builds on `PaperLib.Dynamics.Ergodic.PesinLamination` under standard Lean axioms to
develop intrinsic path-connected Pesin stable manifolds for smooth endomorphisms, plaque-union
path-global stable leaves, and path-connected Pesin lamination ergodicity on compact metric
probability spaces:

1. **Intrinsic and plaque-union path-connected Pesin stable manifolds (`PaperLib.Dynamics`)**:
   - `PaperLib.Dynamics.pesinStableManifold`: intrinsic path-connected exponentially contracting
     leaf `W^s(x, f)`, with reflexivity, path-connectedness, preconnectedness, Birkhoff basin
     invariance, bi-Lipschitz topological semiconjugacy functoriality, and exact iterate
     invariance `pesinStableManifold (f^[m]) x = pesinStableManifold f x` (`m ≥ 1`) for
     Lipschitz maps.
   - `PaperLib.Dynamics.pathGlobalStable`: path-connected union of pulled-back local stable
     plaques, with reflexivity, path-connectedness, inclusion into `MeasureTheory.globalStable`,
     exact iterate invariance under forward plaque invariance, and inclusion into
     `PaperLib.Dynamics.pesinStableManifold` under exponential plaque contraction.
2. **Path-connected Pesin laminations and endomorphism ergodicity (`PaperLib.MeasureTheory`)**:
   - `PaperLib.MeasureTheory.exists_mem_unstable_of_isPreconnected`: general preconnected
     topological exit across unstable boundary sides of an `su`-rectangle.
   - `PaperLib.MeasureTheory.HasPathStableExitAcrossUnstable` and
     `PaperLib.MeasureTheory.IsEndomorphismPesinLamination`: path-global stable exit across
     unstable boundaries and iterate-complete endomorphism Pesin laminations whose path-global
     stable leaves agree almost everywhere with `PaperLib.Dynamics.pesinStableManifold`.
   - `PaperLib.MeasureTheory.ergodic_of_pathPesinLamination`,
     `PaperLib.MeasureTheory.ergodic_of_endomorphismPesinLamination`, and
     `PaperLib.MeasureTheory.ergodic_iterate_of_endomorphismPesinLamination`: Hopf–Pesin
     ergodicity theorems under standard Lean axioms driven by uniformly positive diameter of
     `PaperLib.Dynamics.pesinStableManifold`.
3. **Separation examples (under standard Lean axioms)**:
   - An unnamed `example` on `ℝ` shows that `PaperLib.Dynamics.pesinStableManifold` at `0`
     equals `Set.univ` for `x ↦ x / 2`, whereas under `id` it equals `{0}`.

## Main definitions

- `PaperLib.Dynamics.pesinStableManifold`: intrinsic path-connected exponentially contracting
  Pesin stable manifold `W^s(x, f)`.
- `PaperLib.Dynamics.pathGlobalStable`: path-connected union of pulled-back local stable
  plaques.
- `PaperLib.MeasureTheory.HasPathStableExitAcrossUnstable`: topological exit of
  `PaperLib.Dynamics.pathGlobalStable` across unstable `su`-rectangle boundaries.
- `PaperLib.MeasureTheory.IsEndomorphismPesinLamination`: iterate-complete endomorphism Pesin
  lamination whose path-global leaves match `PaperLib.Dynamics.pesinStableManifold` a.e.

## Main results

- `PaperLib.Dynamics.pesinStableManifold_def`, `PaperLib.Dynamics.mem_pesinStableManifold_iff`,
  `PaperLib.Dynamics.self_mem_pesinStableManifold`,
  `PaperLib.Dynamics.isPathConnected_pesinStableManifold`,
  `PaperLib.Dynamics.isPreconnected_pesinStableManifold`,
  `PaperLib.Dynamics.tendsto_dist_of_mem_pesinStableManifold`,
  `PaperLib.Dynamics.mem_ergodicBasin_of_mem_pesinStableManifold`,
  `PaperLib.Dynamics.mapsTo_pesinStableManifold_of_lipschitz_semiconj`,
  `PaperLib.Dynamics.image_pesinStableManifold_of_biLipschitz_semiconj`,
  `PaperLib.Dynamics.pesinStableManifold_iterate_eq`.
- `PaperLib.Dynamics.pathGlobalStable_def`, `PaperLib.Dynamics.mem_pathGlobalStable_iff`,
  `PaperLib.Dynamics.self_mem_pathGlobalStable_of_refl`,
  `PaperLib.Dynamics.subset_pathGlobalStable_of_isPathConnected_Wsloc`,
  `PaperLib.Dynamics.isPathConnected_pathGlobalStable`,
  `PaperLib.Dynamics.isPreconnected_pathGlobalStable`,
  `PaperLib.Dynamics.pathGlobalStable_subset_globalStable`,
  `PaperLib.Dynamics.pathGlobalStable_iterate_eq_of_mapsTo`,
  `PaperLib.Dynamics.pathGlobalStable_subset_pesinStableManifold`.
- `PaperLib.MeasureTheory.exists_mem_unstable_of_isPreconnected`,
  `PaperLib.MeasureTheory.hasPathStableExitAcrossUnstable_def`,
  `PaperLib.MeasureTheory.hasPathStableExitAcrossUnstable_iff`,
  `PaperLib.MeasureTheory.hasPathStableExitAcrossUnstable_of_rect_geom`,
  `PaperLib.MeasureTheory.isEndomorphismPesinLamination_def`,
  `PaperLib.MeasureTheory.isEndomorphismPesinLamination_iff`,
  `PaperLib.MeasureTheory.ae_mem_ergodicBasin_of_regularSURectangle_path`,
  `PaperLib.MeasureTheory.ergodic_of_pathPesinLamination`,
  `PaperLib.MeasureTheory.ergodic_of_endomorphismPesinLamination`,
  `PaperLib.MeasureTheory.ergodic_iterate_of_endomorphismPesinLamination`.

## References

- Ya. B. Pesin (1977), *Characteristic Lyapunov exponents and smooth ergodic theory*,
  *Russian Mathematical Surveys* (DOI: `10.1070/rm1977v032n04abeh001639`).
- F. Ledrappier (1984), *Propriétés ergodiques des mesures de Sinaï*,
  *Publications Mathématiques de l'IHÉS* (DOI: `10.1007/bf02698772`).
- M. Qian and S. Zhu (2002), *SRB measures and Pesin's entropy formula for endomorphisms*,
  *Transactions of the American Mathematical Society* (DOI: `10.1090/s0002-9947-01-02792-1`).
- L. Barreira and Ya. B. Pesin (2007), *Nonuniform Hyperbolicity*, Encyclopedia of Mathematics and
  its Applications **115**, Cambridge University Press, Cambridge
  (DOI: `10.1017/cbo9781107326026`, ISBN `978-0-521-83258-8`).
- M. Qian, J.-S. Xie, and S. Zhu (2009), *Smooth Ergodic Theory for Endomorphisms*,
  Lecture Notes in Mathematics **1978**, Springer-Verlag, Berlin
  (DOI: `10.1007/978-3-642-01954-8`, ISBN `978-3-642-01953-1`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open _root_.Dynamics
open scoped ENNReal NNReal Topology unitInterval

namespace PaperLib

/-! ### 1. Intrinsic and path-global Pesin stable manifolds -/

namespace Dynamics

section PesinStableManifold

variable {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]

/-- **Intrinsic path-connected Pesin stable manifold `W^s(x, f)`**: the set of points `y : M`
joined to `x` by a continuous path `γ : Path x y` along which `f^[n]` contracts uniformly to
`f^[n] x` at an exponential rate `exp (-c * n)` (`c > 0`) for all sufficiently large `n`. -/
@[expose]
def pesinStableManifold (f : M → M) (x : M) : Set M :=
  {y : M | ∃ γ : Path x y, ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ t : unitInterval,
      dist (f^[n] x) (f^[n] (γ t)) ≤ Real.exp (-c * (n : ℝ))}

/-- Definitional unfolding of `PaperLib.Dynamics.pesinStableManifold`. -/
lemma pesinStableManifold_def (f : M → M) (x : M) :
    pesinStableManifold f x =
      {y : M | ∃ γ : Path x y, ∃ c : ℝ, 0 < c ∧
        ∀ᶠ n : ℕ in atTop, ∀ t : unitInterval,
          dist (f^[n] x) (f^[n] (γ t)) ≤ Real.exp (-c * (n : ℝ))} := rfl

@[grind =]
lemma mem_pesinStableManifold_iff {f : M → M} {x y : M} :
    y ∈ pesinStableManifold f x ↔
      ∃ γ : Path x y, ∃ c : ℝ, 0 < c ∧
        ∀ᶠ n : ℕ in atTop, ∀ t : unitInterval,
          dist (f^[n] x) (f^[n] (γ t)) ≤ Real.exp (-c * (n : ℝ)) := Iff.rfl

/-- Every basepoint belongs to its own Pesin stable manifold. -/
@[simp]
theorem self_mem_pesinStableManifold (f : M → M) (x : M) :
    x ∈ pesinStableManifold f x :=
  ⟨Path.refl x, 1, one_pos, Filter.Eventually.of_forall fun _ _ ↦ by
    simp [(Real.exp_pos _).le]⟩

/-- Prefix rescaling of a path `γ : Path x y` up to parameter `s ∈ [0, 1]`. -/
private def prefixPath {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y)
    (s : unitInterval) : Path x (γ s) where
  toFun t := γ ⟨(t : ℝ) * (s : ℝ), unitInterval.mul_mem t.2 s.2⟩
  continuous_toFun := γ.continuous.comp (by fun_prop)
  source' := by simp
  target' := by
    change γ ⟨1 * (s : ℝ), _⟩ = γ s
    congr 1
    ext
    simp

/-- `pesinStableManifold f x` is path-connected for every map `f` and basepoint `x`. -/
theorem isPathConnected_pesinStableManifold (f : M → M) (x : M) :
    IsPathConnected (pesinStableManifold f x) := by
  refine ⟨x, self_mem_pesinStableManifold f x, ?_⟩
  rintro y ⟨γ, c, hc, hγ⟩
  refine ⟨γ, fun s ↦ ⟨prefixPath γ s, c, hc, ?_⟩⟩
  filter_upwards [hγ] with n hn t
  exact hn ⟨(t : ℝ) * (s : ℝ), unitInterval.mul_mem t.2 s.2⟩

/-- `pesinStableManifold f x` is preconnected for every map `f` and basepoint `x`. -/
theorem isPreconnected_pesinStableManifold (f : M → M) (x : M) :
    IsPreconnected (pesinStableManifold f x) :=
  (isPathConnected_pesinStableManifold f x).isConnected.isPreconnected

/-- Forward iterates of any `y ∈ pesinStableManifold f x` converge to those of `x`. -/
theorem tendsto_dist_of_mem_pesinStableManifold {f : M → M} {x y : M}
    (hy : y ∈ pesinStableManifold f x) :
    Tendsto (fun n : ℕ ↦ dist (f^[n] x) (f^[n] y)) atTop (𝓝 0) := by
  obtain ⟨γ, c, hc, hγ⟩ := hy
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [hγ] with n hn
  simpa using hn 1

/-- On a compact space, points in `pesinStableManifold f x` share the Birkhoff basin of `x`. -/
theorem mem_ergodicBasin_of_mem_pesinStableManifold [CompactSpace M] [MeasurableSpace M]
    {f : M → M} {μ₀ : Measure M} {x y : M} (hy : y ∈ pesinStableManifold f x) :
    y ∈ MeasureTheory.ergodicBasin f μ₀ ↔ x ∈ MeasureTheory.ergodicBasin f μ₀ :=
  MeasureTheory.mem_ergodicBasin_of_tendsto_dist
    ((tendsto_dist_of_mem_pesinStableManifold hy).congr fun _ ↦ dist_comm _ _)

private lemma eventually_const_mul_exp_le_half {A c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, A * Real.exp (-c * (n : ℝ)) ≤ Real.exp (-(c / 2) * (n : ℝ)) := by
  set B : ℝ := max A 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right A 1)
  have hAB : A ≤ B := le_max_left A 1
  have hlim : Tendsto (fun n : ℕ ↦ (c / 2) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hc)
  filter_upwards [hlim.eventually_ge_atTop (Real.log B)] with n hn
  calc A * Real.exp (-c * (n : ℝ))
      ≤ B * Real.exp (-c * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hAB (Real.exp_pos _).le
    _ = Real.exp (Real.log B + (-c * (n : ℝ))) := by
        rw [Real.exp_add, Real.exp_log hB_pos]
    _ ≤ Real.exp (-(c / 2) * (n : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)

/-- **Lipschitz semiconjugacy functoriality of `pesinStableManifold`**: if `φ : M → N` is
Lipschitz and satisfies `φ ∘ f = g ∘ φ`, then `φ` maps `pesinStableManifold f x` into
`pesinStableManifold g (φ x)`. -/
theorem mapsTo_pesinStableManifold_of_lipschitz_semiconj {f : M → M} {g : N → N}
    {φ : M → N} {K : ℝ≥0} (hφ : LipschitzWith K φ) (hsemiconj : ∀ z : M, φ (f z) = g (φ z))
    (x : M) : MapsTo φ (pesinStableManifold f x) (pesinStableManifold g (φ x)) := by
  have hiter : ∀ (n : ℕ) (z : M), φ (f^[n] z) = g^[n] (φ z) := fun n ↦ by
    induction n with
    | zero => intro z; rfl
    | succ k ih => intro z; simp [Function.iterate_succ_apply', ih, hsemiconj]
  rintro y ⟨γ, c, hc, hγ⟩
  refine ⟨γ.map hφ.continuous, c / 2, half_pos hc, ?_⟩
  filter_upwards [hγ, eventually_const_mul_exp_le_half (A := K) hc] with n hn hK t
  calc dist (g^[n] (φ x)) (g^[n] (φ (γ t)))
      = dist (φ (f^[n] x)) (φ (f^[n] (γ t))) := by rw [hiter, hiter]
    _ ≤ (K : ℝ) * dist (f^[n] x) (f^[n] (γ t)) := hφ.dist_le_mul _ _
    _ ≤ (K : ℝ) * Real.exp (-c * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hn t) K.coe_nonneg
    _ ≤ Real.exp (-(c / 2) * (n : ℝ)) := hK

/-- **Bi-Lipschitz topological conjugacy invariance of `pesinStableManifold`**: if `e : M ≃ₜ N`
is bi-Lipschitz and intertwines `f` and `g` (`∀ z, e (f z) = g (e z)`), then
`e '' pesinStableManifold f x = pesinStableManifold g (e x)`. -/
theorem image_pesinStableManifold_of_biLipschitz_semiconj {f : M → M} {g : N → N}
    (e : M ≃ₜ N) {K₁ K₂ : ℝ≥0} (he₁ : LipschitzWith K₁ e) (he₂ : LipschitzWith K₂ e.symm)
    (hfg : ∀ z : M, e (f z) = g (e z)) (x : M) :
    e '' pesinStableManifold f x = pesinStableManifold g (e x) := by
  have hgf : ∀ w : N, e.symm (g w) = f (e.symm w) := fun w ↦ by
    apply e.injective
    rw [e.apply_symm_apply, hfg, e.apply_symm_apply]
  refine Subset.antisymm ?_ ?_
  · exact (mapsTo_pesinStableManifold_of_lipschitz_semiconj he₁ hfg x).image_subset
  · intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    have hmem := mapsTo_pesinStableManifold_of_lipschitz_semiconj he₂ hgf (e x) hw
    rwa [e.symm_apply_apply] at hmem

/-- **Exact iterate invariance of `pesinStableManifold` for Lipschitz maps**: if `f` is Lipschitz,
then `pesinStableManifold (f^[m]) x = pesinStableManifold f x` for every `m ≥ 1`. -/
theorem pesinStableManifold_iterate_eq {f : M → M} {K : ℝ≥0} (hf : LipschitzWith K f)
    {m : ℕ} (hm : 1 ≤ m) (x : M) :
    pesinStableManifold (f^[m]) x = pesinStableManifold f x := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨γ, c, hc, hγ⟩
    rw [Filter.eventually_atTop] at hγ
    obtain ⟨N₀, hN₀⟩ := hγ
    set L : ℝ := (max (K : ℝ) 1) ^ m
    have hL_nonneg : 0 ≤ L := by positivity
    have hlip_rem : ∀ r ≤ m, ∀ u v : M, dist (f^[r] u) (f^[r] v) ≤ L * dist u v := by
      intro r hr u v
      calc dist (f^[r] u) (f^[r] v)
          ≤ ((K ^ r : ℝ≥0) : ℝ) * dist u v := (hf.iterate r).dist_le_mul u v
        _ ≤ L * dist u v := by
            refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
            rw [NNReal.coe_pow]
            calc (K : ℝ) ^ r ≤ (max (K : ℝ) 1) ^ r :=
                  pow_le_pow_left₀ K.coe_nonneg (le_max_left _ _) r
              _ ≤ (max (K : ℝ) 1) ^ m :=
                  pow_le_pow_right₀ (le_max_right _ _) hr
    have hc' : 0 < c / (m : ℝ) := div_pos hc hm_pos
    refine ⟨γ, (c / (m : ℝ)) / 2, half_pos hc', ?_⟩
    filter_upwards [eventually_ge_atTop (m * N₀),
      eventually_const_mul_exp_le_half (A := L * Real.exp c) hc']
      with n hn hbound t
    set q : ℕ := n / m
    set r : ℕ := n % m
    have hq : N₀ ≤ q := (Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using hn)
    have hr_le : r ≤ m := (Nat.mod_lt n hm).le
    have hdecomp : f^[n] = f^[r] ∘ (f^[m])^[q] := by
      conv_lhs => rw [← Nat.div_add_mod n m]
      rw [add_comm, Function.iterate_add, Function.iterate_mul]
    have hdiv_ge : (n : ℝ) / (m : ℝ) - 1 ≤ (q : ℝ) := by
      have hlt : (n : ℝ) < (m : ℝ) * ((q : ℝ) + 1) := by
        exact_mod_cast (calc n = m * q + r := (Nat.div_add_mod n m).symm
          _ < m * q + m := Nat.add_lt_add_left (Nat.mod_lt n hm) (m * q)
          _ = m * (q + 1) := by ring)
      have hdiv := (div_lt_iff₀' hm_pos).mpr hlt
      linarith
    calc dist (f^[n] x) (f^[n] (γ t))
        = dist (f^[r] ((f^[m])^[q] x)) (f^[r] ((f^[m])^[q] (γ t))) := by
            simp [hdecomp]
      _ ≤ L * dist ((f^[m])^[q] x) ((f^[m])^[q] (γ t)) := hlip_rem r hr_le _ _
      _ ≤ L * Real.exp (-c * (q : ℝ)) :=
            mul_le_mul_of_nonneg_left (hN₀ q hq t) hL_nonneg
      _ ≤ L * Real.exp (-c * ((n : ℝ) / (m : ℝ) - 1)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hL_nonneg
            nlinarith
      _ = (L * Real.exp c) * Real.exp (-(c / (m : ℝ)) * (n : ℝ)) := by
            have hexp : -c * ((n : ℝ) / (m : ℝ) - 1) = c + (-(c / (m : ℝ)) * (n : ℝ)) := by ring
            rw [hexp, Real.exp_add, mul_assoc]
      _ ≤ Real.exp (-((c / (m : ℝ)) / 2) * (n : ℝ)) := hbound
  · rintro y ⟨γ, c, hc, hγ⟩
    refine ⟨γ, c * (m : ℝ), mul_pos hc hm_pos, ?_⟩
    have hmul_top : Tendsto (fun k : ℕ ↦ m * k) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k hm) tendsto_id
    filter_upwards [hmul_top.eventually hγ] with k hk t
    simpa [Function.iterate_mul, Nat.cast_mul, mul_assoc] using hk t

end PesinStableManifold

section PathGlobalStable

variable {M : Type*} [TopologicalSpace M]

/-- **Path-connected global stable leaf `pathGlobalStable f Wsloc x`**: the increasing union over
`n : ℕ` of points `y` joined to `x` by a continuous path `γ : Path x y` whose `n`-th forward image
`t ↦ f^[n] (γ t)` lies inside the local stable plaque `Wsloc (f^[n] x)`. -/
@[expose]
def pathGlobalStable (f : M → M) (Wsloc : M → Set M) (x : M) : Set M :=
  ⋃ n : ℕ, {y : M | ∃ γ : Path x y, ∀ t : unitInterval, f^[n] (γ t) ∈ Wsloc (f^[n] x)}

/-- Definitional unfolding of `PaperLib.Dynamics.pathGlobalStable`. -/
lemma pathGlobalStable_def (f : M → M) (Wsloc : M → Set M) (x : M) :
    pathGlobalStable f Wsloc x =
      ⋃ n : ℕ, {y : M | ∃ γ : Path x y, ∀ t : unitInterval, f^[n] (γ t) ∈ Wsloc (f^[n] x)} := rfl

@[grind =]
lemma mem_pathGlobalStable_iff {f : M → M} {Wsloc : M → Set M} {x y : M} :
    y ∈ pathGlobalStable f Wsloc x ↔
      ∃ n : ℕ, ∃ γ : Path x y, ∀ t : unitInterval, f^[n] (γ t) ∈ Wsloc (f^[n] x) :=
  Set.mem_iUnion

/-- If `x ∈ Wsloc x`, then `x ∈ pathGlobalStable f Wsloc x`. -/
theorem self_mem_pathGlobalStable_of_refl {f : M → M} {Wsloc : M → Set M} {x : M}
    (hx : x ∈ Wsloc x) : x ∈ pathGlobalStable f Wsloc x :=
  mem_pathGlobalStable_iff.mpr ⟨0, Path.refl x, fun _ ↦ hx⟩

/-- Any path-connected local stable plaque `Wsloc x` containing `x` is contained in
`pathGlobalStable f Wsloc x`. -/
theorem subset_pathGlobalStable_of_isPathConnected_Wsloc {f : M → M} {Wsloc : M → Set M} {x : M}
    (hconn : IsPathConnected (Wsloc x)) (hx : x ∈ Wsloc x) :
    Wsloc x ⊆ pathGlobalStable f Wsloc x := by
  intro y hy
  obtain ⟨γ, hγ⟩ := hconn.joinedIn x hx y hy
  exact mem_pathGlobalStable_iff.mpr ⟨0, γ, fun t ↦ hγ t⟩

/-- If `x ∈ Wsloc x`, then `pathGlobalStable f Wsloc x` is path-connected. -/
theorem isPathConnected_pathGlobalStable {f : M → M} {Wsloc : M → Set M} {x : M}
    (hx : x ∈ Wsloc x) : IsPathConnected (pathGlobalStable f Wsloc x) := by
  refine ⟨x, self_mem_pathGlobalStable_of_refl hx, ?_⟩
  intro y hy
  obtain ⟨n, γ, hγ⟩ := mem_pathGlobalStable_iff.mp hy
  refine ⟨γ, fun s ↦ mem_pathGlobalStable_iff.mpr ⟨n, prefixPath γ s, fun t ↦ ?_⟩⟩
  exact hγ ⟨(t : ℝ) * (s : ℝ), unitInterval.mul_mem t.2 s.2⟩

/-- If `x ∈ Wsloc x`, then `pathGlobalStable f Wsloc x` is preconnected. -/
theorem isPreconnected_pathGlobalStable {f : M → M} {Wsloc : M → Set M} {x : M}
    (hx : x ∈ Wsloc x) : IsPreconnected (pathGlobalStable f Wsloc x) :=
  (isPathConnected_pathGlobalStable hx).isConnected.isPreconnected

/-- `pathGlobalStable f Wsloc x` is contained in `MeasureTheory.globalStable f Wsloc x`. -/
theorem pathGlobalStable_subset_globalStable (f : M → M) (Wsloc : M → Set M) (x : M) :
    pathGlobalStable f Wsloc x ⊆ MeasureTheory.globalStable f Wsloc x := by
  intro y hy
  obtain ⟨n, γ, hγ⟩ := mem_pathGlobalStable_iff.mp hy
  exact MeasureTheory.mem_globalStable_iff.mpr ⟨n, by simpa using hγ 1⟩

/-- **Iterate invariance of `pathGlobalStable` under forward plaque invariance.** -/
theorem pathGlobalStable_iterate_eq_of_mapsTo {f : M → M} {Wsloc : M → Set M}
    (hmaps : ∀ z : M, MapsTo f (Wsloc z) (Wsloc (f z))) {m : ℕ} (hm : 1 ≤ m) (x : M) :
    pathGlobalStable (f^[m]) Wsloc x = pathGlobalStable f Wsloc x := by
  ext y
  simp only [mem_pathGlobalStable_iff]
  constructor
  · rintro ⟨k, γ, hγ⟩
    exact ⟨m * k, γ, fun t ↦ by simpa only [Function.iterate_mul] using hγ t⟩
  · rintro ⟨n, γ, hγ⟩
    refine ⟨n, γ, fun t ↦ ?_⟩
    have hle : n ≤ m * n := Nat.le_mul_of_pos_left n hm
    have hstep := MeasureTheory.mapsTo_Wsloc_iterate hmaps (m * n - n) (f^[n] x) (hγ t)
    simpa only [← Function.iterate_add_apply, Nat.sub_add_cancel hle, Function.iterate_mul]
      using hstep

/-- **Inclusion of `pathGlobalStable` into `pesinStableManifold` under exponential plaque
contraction.** -/
theorem pathGlobalStable_subset_pesinStableManifold {M : Type*} [PseudoMetricSpace M]
    {f : M → M} {Wsloc : M → Set M}
    (hexp : ∀ z : M, ∃ C > 0, ∃ c > 0, ∀ w ∈ Wsloc z, ∀ k : ℕ,
      dist (f^[k] z) (f^[k] w) ≤ C * Real.exp (-c * (k : ℝ)))
    (x : M) :
    pathGlobalStable f Wsloc x ⊆ pesinStableManifold f x := by
  intro y hy
  obtain ⟨n₀, γ, hγ⟩ := mem_pathGlobalStable_iff.mp hy
  obtain ⟨C, _, c, hc, hdist⟩ := hexp (f^[n₀] x)
  refine ⟨γ, c / 2, half_pos hc, ?_⟩
  set A : ℝ := C * Real.exp (c * (n₀ : ℝ))
  filter_upwards [eventually_ge_atTop n₀, eventually_const_mul_exp_le_half (A := A) hc]
    with n hn hbound t
  calc dist (f^[n] x) (f^[n] (γ t))
      = dist (f^[n - n₀] (f^[n₀] x)) (f^[n - n₀] (f^[n₀] (γ t))) := by
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hn]
    _ ≤ C * Real.exp (-c * ((n - n₀ : ℕ) : ℝ)) := hdist (f^[n₀] (γ t)) (hγ t) (n - n₀)
    _ = A * Real.exp (-c * (n : ℝ)) := by
          rw [Nat.cast_sub hn]
          have hexp_eq : -c * ((n : ℝ) - (n₀ : ℝ)) = c * (n₀ : ℝ) + (-c * (n : ℝ)) := by ring
          rw [hexp_eq, Real.exp_add, ← mul_assoc]
    _ ≤ Real.exp (-(c / 2) * (n : ℝ)) := hbound

end PathGlobalStable

end Dynamics

/-! ### 2. Path-connected Pesin laminations and endomorphism ergodicity -/

namespace MeasureTheory

section PathExit

/-- **General preconnected topological exit across unstable boundary pieces.** If a preconnected
set `W` contains `x ∈ R.interior`, has `Metric.diam R.box < Metric.diam W` (with `R.box` bounded),
is disjoint from `R.stable₁ ∪ R.stable₂`, and `frontier R.interior` is covered by the four boundary
sides of `R`, then `W` intersects `R.unstable₁ ∪ R.unstable₂`. -/
theorem exists_mem_unstable_of_isPreconnected {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] {W : Set M} {R : SURectangle M} {x : M}
    (hopen : IsOpen R.interior) (hxInt : x ∈ R.interior)
    (hxW : x ∈ W) (hconn : IsPreconnected W)
    (hbdd : Bornology.IsBounded R.box)
    (hdiam : Metric.diam R.box < Metric.diam W)
    (hfront : frontier R.interior ⊆ R.stable₁ ∪ R.stable₂ ∪ R.unstable₁ ∪ R.unstable₂)
    (hdisj₁ : Disjoint W R.stable₁) (hdisj₂ : Disjoint W R.stable₂) :
    ∃ y ∈ W, y ∈ R.unstable₁ ∨ y ∈ R.unstable₂ := by
  have hnot_sub : ¬ W ⊆ R.interior := fun hsub ↦
    hdiam.not_ge (Metric.diam_mono (hsub.trans R.interior_subset_box) hbdd)
  obtain ⟨z, hzW, hznot⟩ := Set.not_subset.mp hnot_sub
  have hinter_front : ¬ Disjoint (frontier R.interior) W := by
    intro hdisj
    have hclopen : IsClopen ((Subtype.val : W → M) ⁻¹' R.interior) :=
      isClopen_preimage_val hopen hdisj
    have _ : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hconn
    have heq : (Subtype.val : W → M) ⁻¹' R.interior = Set.univ :=
      hclopen.eq_univ ⟨⟨x, hxW⟩, hxInt⟩
    have hzmem : (⟨z, hzW⟩ : W) ∈ (Subtype.val : W → M) ⁻¹' R.interior := by rw [heq]; trivial
    exact hznot hzmem
  rw [Set.not_disjoint_iff] at hinter_front
  obtain ⟨y, hyF, hyW⟩ := hinter_front
  rcases hfront hyF with ((hyS1 | hyS2) | hyU1) | hyU2
  · exact absurd hyS1 (Set.disjoint_left.mp hdisj₁ hyW)
  · exact absurd hyS2 (Set.disjoint_left.mp hdisj₂ hyW)
  · exact ⟨y, hyW, Or.inl hyU1⟩
  · exact ⟨y, hyW, Or.inr hyU2⟩

/-- **Topological exit property of `PaperLib.Dynamics.pathGlobalStable` across unstable boundary
pieces:** whenever an admissible `su`-rectangle `R` has `Metric.diam R.box < δ` and
`x ∈ block k ∩ R.interior` has `δ < Metric.diam (PaperLib.Dynamics.pathGlobalStable f Wsloc x)`,
`PaperLib.Dynamics.pathGlobalStable f Wsloc x` intersects `R.unstable₁ ∪ R.unstable₂`. -/
@[expose]
def HasPathStableExitAcrossUnstable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (f : M → M) (isRect : SURectangle M → Prop) (block : ℕ → Set M)
    (Wsloc : M → Set M) : Prop :=
  ∀ (R : SURectangle M) (k : ℕ) (δ : ℝ),
    isRect R → Metric.diam R.box < δ →
    ∀ x ∈ block k ∩ R.interior, δ < Metric.diam (Dynamics.pathGlobalStable f Wsloc x) →
      ∃ y ∈ Dynamics.pathGlobalStable f Wsloc x, y ∈ R.unstable₁ ∨ y ∈ R.unstable₂

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasPathStableExitAcrossUnstable`. -/
lemma hasPathStableExitAcrossUnstable_def {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (f : M → M) (isRect : SURectangle M → Prop) (block : ℕ → Set M)
    (Wsloc : M → Set M) :
    HasPathStableExitAcrossUnstable f isRect block Wsloc =
      (∀ (R : SURectangle M) (k : ℕ) (δ : ℝ),
        isRect R → Metric.diam R.box < δ →
        ∀ x ∈ block k ∩ R.interior, δ < Metric.diam (Dynamics.pathGlobalStable f Wsloc x) →
          ∃ y ∈ Dynamics.pathGlobalStable f Wsloc x, y ∈ R.unstable₁ ∨ y ∈ R.unstable₂) := rfl

@[grind =]
lemma hasPathStableExitAcrossUnstable_iff {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {f : M → M} {isRect : SURectangle M → Prop} {block : ℕ → Set M}
    {Wsloc : M → Set M} :
    HasPathStableExitAcrossUnstable f isRect block Wsloc ↔
      ∀ (R : SURectangle M) (k : ℕ) (δ : ℝ),
        isRect R → Metric.diam R.box < δ →
        ∀ x ∈ block k ∩ R.interior, δ < Metric.diam (Dynamics.pathGlobalStable f Wsloc x) →
          ∃ y ∈ Dynamics.pathGlobalStable f Wsloc x, y ∈ R.unstable₁ ∨ y ∈ R.unstable₂ := Iff.rfl

/-- Derivation (under standard Lean axioms) of `HasPathStableExitAcrossUnstable` from plaque
reflexivity and rectangle boundary disjointness (using
`PaperLib.Dynamics.isPreconnected_pathGlobalStable` automatically). -/
theorem hasPathStableExitAcrossUnstable_of_rect_geom {M : Type*} [PseudoMetricSpace M]
    [CompactSpace M] [MeasurableSpace M] {f : M → M} {isRect : SURectangle M → Prop}
    {block : ℕ → Set M} {Wsloc : M → Set M}
    (hrefl : ∀ x : M, x ∈ Wsloc x)
    (hgeom : ∀ R : SURectangle M, isRect R →
      IsOpen R.interior ∧
      frontier R.interior ⊆ R.stable₁ ∪ R.stable₂ ∪ R.unstable₁ ∪ R.unstable₂ ∧
      ∀ x ∈ R.interior, Disjoint (Dynamics.pathGlobalStable f Wsloc x) R.stable₁ ∧
        Disjoint (Dynamics.pathGlobalStable f Wsloc x) R.stable₂) :
    HasPathStableExitAcrossUnstable f isRect block Wsloc := by
  intro R _ δ hR hdiam x ⟨_, hxInt⟩ hxLarge
  obtain ⟨hopen, hfront, hdisj⟩ := hgeom R hR
  obtain ⟨hd1, hd2⟩ := hdisj x hxInt
  exact exists_mem_unstable_of_isPreconnected hopen hxInt
    (Dynamics.self_mem_pathGlobalStable_of_refl (hrefl x))
    (Dynamics.isPreconnected_pathGlobalStable (hrefl x))
    (isCompact_univ.isBounded.subset (subset_univ _)) (hdiam.trans hxLarge) hfront hd1 hd2

/-- **Iterate-complete Pesin lamination for smooth endomorphisms**: `Wsloc` is reflexive and
forward `f`-invariant, its path-connected global stable leaves coincide `μ`-almost everywhere with
the intrinsic `PaperLib.Dynamics.pesinStableManifold f x`, and every positive iterate `f^[n]`
(`n ≥ 1`) carries a Pesin lamination with path-global stable exit across unstable boundaries and
local return transversal holonomy. -/
@[expose]
def IsEndomorphismPesinLamination {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (f : M → M) (μ : Measure M) (Wsloc : M → Set M) : Prop :=
  (∀ z : M, z ∈ Wsloc z) ∧
  (∀ z : M, MapsTo f (Wsloc z) (Wsloc (f z))) ∧
  (∀ᵐ x ∂μ, Dynamics.pesinStableManifold f x = Dynamics.pathGlobalStable f Wsloc x) ∧
  ∀ n : ℕ, 1 ≤ n →
    ∃ (isRect : SURectangle M → Prop) (block : ℕ → Set M),
      IsPesinLamination (f^[n]) μ isRect block Wsloc ∧
      HasPathStableExitAcrossUnstable (f^[n]) isRect block Wsloc ∧
      HasReturnTransversalHolonomy (f^[n]) μ isRect block Wsloc

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsEndomorphismPesinLamination`. -/
lemma isEndomorphismPesinLamination_def {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    (f : M → M) (μ : Measure M) (Wsloc : M → Set M) :
    IsEndomorphismPesinLamination f μ Wsloc =
      ((∀ z : M, z ∈ Wsloc z) ∧
      (∀ z : M, MapsTo f (Wsloc z) (Wsloc (f z))) ∧
      (∀ᵐ x ∂μ, Dynamics.pesinStableManifold f x = Dynamics.pathGlobalStable f Wsloc x) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ (isRect : SURectangle M → Prop) (block : ℕ → Set M),
          IsPesinLamination (f^[n]) μ isRect block Wsloc ∧
          HasPathStableExitAcrossUnstable (f^[n]) isRect block Wsloc ∧
          HasReturnTransversalHolonomy (f^[n]) μ isRect block Wsloc) := rfl

@[grind =]
lemma isEndomorphismPesinLamination_iff {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {f : M → M} {μ : Measure M} {Wsloc : M → Set M} :
    IsEndomorphismPesinLamination f μ Wsloc ↔
      (∀ z : M, z ∈ Wsloc z) ∧
      (∀ z : M, MapsTo f (Wsloc z) (Wsloc (f z))) ∧
      (∀ᵐ x ∂μ, Dynamics.pesinStableManifold f x = Dynamics.pathGlobalStable f Wsloc x) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ (isRect : SURectangle M → Prop) (block : ℕ → Set M),
          IsPesinLamination (f^[n]) μ isRect block Wsloc ∧
          HasPathStableExitAcrossUnstable (f^[n]) isRect block Wsloc ∧
          HasReturnTransversalHolonomy (f^[n]) μ isRect block Wsloc := Iff.rfl

end PathExit

section PathPesinTheorems

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {f : M → M} {μ : Measure M} [IsProbabilityMeasure μ] [IsUnifLocDoublingMeasure μ]
  {isRect : SURectangle M → Prop} {block : ℕ → Set M} {Wsloc : M → Set M}

/-- **Single-basin saturation on regular `su`-rectangles for path-global stable leaves**: if `R`
is `μ₀`-regular with `Metric.diam R.box < δ` and
`∀ᵐ x ∂μ, δ < Metric.diam (PaperLib.Dynamics.pathGlobalStable f Wsloc x)`, then `μ`-almost every
point of `R.interior` lies in `ergodicBasin f μ₀`. -/
theorem ae_mem_ergodicBasin_of_regularSURectangle_path
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ)
    (hP : IsPesinLamination f μ isRect block Wsloc)
    (hExit : HasPathStableExitAcrossUnstable f isRect block Wsloc)
    (hRet : HasReturnTransversalHolonomy f μ isRect block Wsloc) {δ : ℝ}
    (hLarge : ∀ᵐ x ∂μ, δ < Metric.diam (Dynamics.pathGlobalStable f Wsloc x))
    {R : SURectangle M} {μ₀ : Measure M}
    (hreg : IsRegularSURectangle f isRect R μ₀)
    (hdiam : Metric.diam R.box < δ) :
    μ (R.interior \ ergodicBasin f μ₀) = 0 := by
  by_contra hne
  obtain ⟨Idx, _, k, μi, hI, hcover⟩ := exists_countable_pos_ergodicPesinBlocks_cover hP
  rcases hP with ⟨hblk_meas, _, _, hmaps, htend, _⟩
  rcases hreg with ⟨hR, hopen, _, hprob₀, _, hnull₁, hnull₂⟩
  have hex : ∃ i : Idx, 0 < μ (ergodicPesinBlock block f (μi i) (k i) ∩
      (R.interior \ ergodicBasin f μ₀)) := by
    by_contra hall
    push Not at hall
    have hsub : R.interior \ ergodicBasin f μ₀ ⊆
        (⋃ i : Idx, ergodicPesinBlock block f (μi i) (k i))ᶜ ∪
          ⋃ i : Idx, (ergodicPesinBlock block f (μi i) (k i) ∩
            (R.interior \ ergodicBasin f μ₀)) := by
      intro x hx
      by_cases hU : x ∈ ⋃ i : Idx, ergodicPesinBlock block f (μi i) (k i)
      · rcases mem_iUnion.mp hU with ⟨i, hi⟩
        exact Or.inr (mem_iUnion.mpr ⟨i, hi, hx⟩)
      · exact Or.inl hU
    exact hne (measure_mono_null hsub (measure_union_null hcover
      (measure_iUnion_null fun i ↦ nonpos_iff_eq_zero.mp (hall i))))
  obtain ⟨i, hi_pos⟩ := hex
  have : IsProbabilityMeasure (μi i) := (hI i).1
  have hμ_ne : μi i ≠ μ₀ := by
    rintro heq
    have hemp : ergodicPesinBlock block f (μi i) (k i) ∩ (R.interior \ ergodicBasin f μ₀) = ∅ := by
      ext x
      simp only [mem_ergodicPesinBlock_iff, mem_inter_iff, Set.mem_sdiff, heq,
        mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hx⟩, ⟨_, hnx⟩⟩
      exact hnx hx
    rw [hemp, measure_empty] at hi_pos
    exact lt_irrefl (0 : ℝ≥0∞) hi_pos
  let B : Set M := ergodicPesinBlock block f (μi i) (k i) ∩ R.interior
  have hB_pos : 0 < μ B := hi_pos.trans_le (measure_mono fun _ ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)
  have hB_meas : MeasurableSet B :=
    ((hblk_meas (k i)).inter (measurableSet_ergodicBasin hf (μi i))).inter hopen.measurableSet
  let Bd : Set M := B ∩ densityPoints μ B
  have hBd_ae : Bd =ᵐ[μ] B := inter_eventuallyEqSet_left.mpr (ae_mem_densityPoints_of_mem μ B)
  have hBd_pos : 0 < μ Bd := by rwa [measure_congr hBd_ae]
  let Brec : Set M := Bd ∩ {x | ∃ᶠ n in atTop, f^[n] x ∈ Bd}
  have hBrec_pos : 0 < μ Brec := by
    rw [hmp.conservative.measure_inter_frequently_image_mem_eq
      (hB_meas.nullMeasurableSet.congr hBd_ae.symm)]
    exact hBd_pos
  have hpick : (Brec ∩ {x | δ < Metric.diam (Dynamics.pathGlobalStable f Wsloc x)}).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : Brec ⊆ {x | ¬ δ < Metric.diam (Dynamics.pathGlobalStable f Wsloc x)} :=
      fun x hx hlt ↦ by
        have : x ∈ Brec ∩ {x | δ < Metric.diam (Dynamics.pathGlobalStable f Wsloc x)} := ⟨hx, hlt⟩
        rw [hemp] at this
        exact this
    exact (hBrec_pos.trans_eq (measure_mono_null hsub (ae_iff.mp hLarge))).false
  obtain ⟨x, ⟨⟨hxB, _⟩, hx_rec⟩, hx_diam⟩ := hpick
  obtain ⟨y, hyWs_path, hyU⟩ := hExit R (k i) δ hR hdiam x ⟨hxB.1.1, hxB.2⟩ hx_diam
  have hyWs : y ∈ globalStable f Wsloc x :=
    Dynamics.pathGlobalStable_subset_globalStable f Wsloc x hyWs_path
  obtain ⟨N, hN⟩ := exists_forall_ge_iterate_mem_Wsloc hmaps hyWs
  obtain ⟨n, hfnB, hnN⟩ := (hx_rec.and_eventually (eventually_ge_atTop N)).exists
  have hfn_ws : f^[n] y ∈ Wsloc (f^[n] x) := hN n hnN
  have hret := hRet R (k i) n x y hR hxB.1.1 hfnB.1.1.1 hfn_ws
  have contra {νu : Measure M} {U : Set M}
      (hU_null : νu (U \ ergodicBasin f μ₀) = 0)
      (hU_pos : 0 < νu {u ∈ U | f^[n] u ∈ ⋃ w ∈ B, Wsloc w}) : False := by
    have hsub : {u ∈ U | f^[n] u ∈ ⋃ w ∈ B, Wsloc w} ⊆ U \ ergodicBasin f μ₀ := by
      rintro u ⟨huU, huW⟩
      refine ⟨huU, fun huμ₀ ↦ ?_⟩
      rcases mem_iUnion₂.mp huW with ⟨w, hwB, hfu⟩
      have hfuμ₀ : f^[n] u ∈ ergodicBasin f μ₀ := (mem_ergodicBasin_iterate_iff n).mpr huμ₀
      exact hμ_ne (eq_of_mem_ergodicBasin hwB.1.2
        ((mem_ergodicBasin_of_mem_Wsloc htend hfu).mpr hfuμ₀))
    exact (hU_pos.trans_eq (measure_mono_null hsub hU_null)).false
  rcases hyU with hy1 | hy2
  · obtain ⟨r, hr, ν, hluzin, hhol⟩ := hret.1 hy1
    exact contra hnull₁
      (pos_leafMeasure_return_of_holonomy_of_luzinN hfnB.2 hr
        (inter_subset_inter_right _ fun _ hw ↦ hw.1.1) hhol hluzin)
  · obtain ⟨r, hr, ν, hluzin, hhol⟩ := hret.2 hy2
    exact contra hnull₂
      (pos_leafMeasure_return_of_holonomy_of_luzinN hfnB.2 hr
        (inter_subset_inter_right _ fun _ hw ↦ hw.1.1) hhol hluzin)

/-- **Path-laminated Pesin ergodicity theorem on compact metric probability spaces.** -/
theorem ergodic_of_pathPesinLamination [Measure.IsOpenPosMeasure μ]
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ)
    (htrans : _root_.Dynamics.IsTopologicallyTransitive f)
    (hP : IsPesinLamination f μ isRect block Wsloc)
    (hExit : HasPathStableExitAcrossUnstable f isRect block Wsloc)
    (hRet : HasReturnTransversalHolonomy f μ isRect block Wsloc)
    {δ : ℝ} (hδ : 0 < δ)
    (hLarge : ∀ᵐ x ∂μ, δ < Metric.diam (Dynamics.pathGlobalStable f Wsloc x)) :
    Ergodic f μ := by
  have hsame : ∀ {R₁ R₂ : SURectangle M} {μ₁ μ₂ : Measure M},
      IsRegularSURectangle f isRect R₁ μ₁ → Metric.diam R₁.box < δ →
      IsRegularSURectangle f isRect R₂ μ₂ → Metric.diam R₂.box < δ →
      μ₁ = μ₂ := by
    intro R₁ R₂ μ₁ μ₂ hreg₁ hd₁ hreg₂ hd₂
    have hnull₁ :=
      ae_mem_ergodicBasin_of_regularSURectangle_path hf hmp hP hExit hRet hLarge hreg₁ hd₁
    have hnull₂ :=
      ae_mem_ergodicBasin_of_regularSURectangle_path hf hmp hP hExit hRet hLarge hreg₂ hd₂
    rcases hreg₁ with ⟨_, hopen₁, hne₁, hprob₁, _⟩
    rcases hreg₂ with ⟨_, hopen₂, hne₂, hprob₂, _⟩
    obtain ⟨n, hW_pos⟩ := exists_measure_inter_preimage_iterate_pos (μ := μ) hf htrans
      hopen₁ hne₁ hopen₂ hne₂
    let W := R₁.interior ∩ f^[n] ⁻¹' R₂.interior
    have hW_diff1 : μ (W \ ergodicBasin f μ₁) = 0 :=
      measure_mono_null (t := R₁.interior \ ergodicBasin f μ₁)
        (fun _ ⟨⟨h1, _⟩, hn⟩ ↦ ⟨h1, hn⟩) hnull₁
    have hW_diff2 : μ (W \ ergodicBasin f μ₂) = 0 := by
      refine measure_mono_null (t := f^[n] ⁻¹' (R₂.interior \ ergodicBasin f μ₂))
        (fun _ ⟨⟨_, hz2⟩, hznot⟩ ↦
          ⟨hz2, fun hfn ↦ hznot ((mem_ergodicBasin_iterate_iff n).mp hfn)⟩) ?_
      have hmeas2 : MeasurableSet (R₂.interior \ ergodicBasin f μ₂) :=
        hopen₂.measurableSet.diff (measurableSet_ergodicBasin hf μ₂)
      rw [(hmp.iterate n).measure_preimage hmeas2.nullMeasurableSet]
      exact hnull₂
    have hinter_ne : (W ∩ ergodicBasin f μ₁ ∩ ergodicBasin f μ₂).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have hsub : W ⊆ (W \ ergodicBasin f μ₁) ∪ (W \ ergodicBasin f μ₂) := fun w hw ↦ by
        by_cases h1 : w ∈ ergodicBasin f μ₁
        · refine Or.inr ⟨hw, fun h2 ↦ ?_⟩
          have : w ∈ W ∩ ergodicBasin f μ₁ ∩ ergodicBasin f μ₂ := ⟨⟨hw, h1⟩, h2⟩
          rw [hemp] at this
          exact this
        · exact Or.inl ⟨hw, h1⟩
      exact (hW_pos.trans_eq
        (measure_mono_null hsub (measure_union_null hW_diff1 hW_diff2))).false
    obtain ⟨w, ⟨_, hw1⟩, hw2⟩ := hinter_ne
    exact eq_of_mem_ergodicBasin hw1 hw2
  have hrect := ae_mem_small_regularSURectangle hP hδ
  obtain ⟨_, R₀, μ₀, hreg₀, _, hdiam₀⟩ := hrect.exists
  rcases hreg₀ with ⟨hR₀, hopen₀, hne₀, hprob₀, herg₀, hnull₀₁, hnull₀₂⟩
  have hreg₀' : IsRegularSURectangle f isRect R₀ μ₀ :=
    ⟨hR₀, hopen₀, hne₀, hprob₀, herg₀, hnull₀₁, hnull₀₂⟩
  let RegSmall := {R : SURectangle M //
    ∃ μ₁, IsRegularSURectangle f isRect R μ₁ ∧ Metric.diam R.box < δ}
  obtain ⟨S, hS_count, hS_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun R : RegSmall ↦ R.1.interior)
      fun R ↦ by rcases R.2 with ⟨_, ⟨_, hopen, _⟩, _⟩; exact hopen
  have hU_full : μ (⋃ R : RegSmall, R.1.interior)ᶜ = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hrect)
    intro x hx ⟨R, μ₁, hreg₁, hxR, hd₁⟩
    exact hx (mem_iUnion.mpr ⟨⟨R, μ₁, hreg₁, hd₁⟩, hxR⟩)
  have hae_basin : ∀ᵐ x ∂μ, x ∈ ergodicBasin f μ₀ := by
    rw [ae_iff]
    have hsub : {x : M | x ∉ ergodicBasin f μ₀} ⊆
        (⋃ R : RegSmall, R.1.interior)ᶜ ∪ ⋃ R ∈ S, (R.1.interior \ ergodicBasin f μ₀) := by
      intro x hx
      by_cases hU : x ∈ ⋃ R : RegSmall, R.1.interior
      · rw [← hS_eq] at hU
        rcases mem_iUnion₂.mp hU with ⟨R, hRS, hxR⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨R, hRS, hxR, hx⟩)
      · exact Or.inl hU
    refine measure_mono_null hsub (measure_union_null hU_full
      ((measure_biUnion_null_iff hS_count).mpr fun R _ ↦ ?_))
    obtain ⟨μ₁, hreg₁, hd₁⟩ := R.2
    rw [← hsame hreg₁ hd₁ hreg₀' hdiam₀]
    exact ae_mem_ergodicBasin_of_regularSURectangle_path hf hmp hP hExit hRet hLarge hreg₁ hd₁
  exact ergodic_of_ae_mem_ergodicBasin hf hmp herg₀ hae_basin

/-- **Single-map Pesin ergodicity from `IsEndomorphismPesinLamination` and large intrinsic Pesin
stable manifolds (`PaperLib.Dynamics.pesinStableManifold`).** -/
theorem ergodic_of_endomorphismPesinLamination [Measure.IsOpenPosMeasure μ]
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ)
    (htrans : _root_.Dynamics.IsTopologicallyTransitive f)
    {Wsloc : M → Set M} (hPesin : IsEndomorphismPesinLamination f μ Wsloc)
    {δ : ℝ} (hδ : 0 < δ)
    (hLarge : ∀ᵐ x ∂μ, δ < Metric.diam (Dynamics.pesinStableManifold f x)) :
    Ergodic f μ := by
  obtain ⟨_, _, hae_eq, hP_n⟩ := hPesin
  obtain ⟨isRect, block, hP, hExit, hRet⟩ := hP_n 1 le_rfl
  simp only [Function.iterate_one] at hP hExit hRet
  refine ergodic_of_pathPesinLamination hf hmp htrans hP hExit hRet hδ ?_
  filter_upwards [hLarge, hae_eq] with x hx heq
  rwa [← heq]

/-- **All-iterates Pesin ergodicity from `IsEndomorphismPesinLamination` and large intrinsic Pesin
stable manifolds (`PaperLib.Dynamics.pesinStableManifold`).** -/
theorem ergodic_iterate_of_endomorphismPesinLamination [Measure.IsOpenPosMeasure μ]
    (hf : Continuous f) (hmp : MeasurePreserving f μ μ)
    (htrans : ∀ n : ℕ, 1 ≤ n → _root_.Dynamics.IsTopologicallyTransitive (f^[n]))
    {Wsloc : M → Set M} (hPesin : IsEndomorphismPesinLamination f μ Wsloc)
    {δ : ℝ} (hδ : 0 < δ)
    (hLarge : ∀ᵐ x ∂μ, δ < Metric.diam (Dynamics.pesinStableManifold f x)) :
    ∀ n : ℕ, 1 ≤ n → Ergodic (f^[n]) μ := by
  obtain ⟨_, hmaps, hae_eq, hP_n⟩ := hPesin
  intro n hn
  obtain ⟨isRect, block, hP, hExit, hRet⟩ := hP_n n hn
  refine ergodic_of_pathPesinLamination (hf.iterate n) (hmp.iterate n) (htrans n hn)
    hP hExit hRet hδ ?_
  filter_upwards [hLarge, hae_eq] with x hx heq
  rwa [Dynamics.pathGlobalStable_iterate_eq_of_mapsTo hmaps hn x, ← heq]

end PathPesinTheorems

end MeasureTheory

/-! ### 3. `[Nontrivial]` separation examples for `pesinStableManifold` (under standard Lean
  axioms) -/

namespace Dynamics

/- **Non-vacuity and separation example for `PaperLib.Dynamics.pesinStableManifold` on `ℝ`**:
under the linear contraction `x ↦ x / 2`, the intrinsic Pesin stable manifold of `0` is all of `ℝ`,
whereas under the identity map `id : ℝ → ℝ` it reduces to `{0}`. -/
example :
    pesinStableManifold (fun x : ℝ ↦ x / 2) 0 = Set.univ ∧
      pesinStableManifold (id : ℝ → ℝ) 0 = {0} := by
  have hiter : ∀ (n : ℕ) (z : ℝ), (fun x : ℝ ↦ x / 2)^[n] z = z / (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => intro z; simp
    | succ k ih => intro z; rw [Function.iterate_succ_apply', ih]; ring
  constructor
  · ext y
    simp only [mem_univ, iff_true, mem_pesinStableManifold_iff]
    let γ : Path (0 : ℝ) y :=
      { toFun := fun t : unitInterval ↦ (t : ℝ) * y
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨γ, Real.log 2 / 2, half_pos hlog2, ?_⟩
    filter_upwards [eventually_const_mul_exp_le_half (A := |y|) hlog2] with n hn t
    have ht_le : |(t : ℝ) * y| ≤ |y| := by
      rw [abs_mul, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (abs_nonneg y) t.2.2
    have hpow_exp : ((2 : ℝ) ^ n)⁻¹ = Real.exp (-Real.log 2 * (n : ℝ)) := by
      rw [show -Real.log 2 * (n : ℝ) = (n : ℝ) * (-Real.log 2) by ring,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos, inv_pow]
    calc dist ((fun x : ℝ ↦ x / 2)^[n] 0) ((fun x : ℝ ↦ x / 2)^[n] (γ t))
        = |(t : ℝ) * y| * ((2 : ℝ) ^ n)⁻¹ := by
          dsimp [γ]
          rw [hiter, hiter, zero_div, dist_zero_left, Real.norm_eq_abs, abs_div,
            abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n), div_eq_mul_inv]
      _ ≤ |y| * Real.exp (-Real.log 2 * (n : ℝ)) := by
          rw [hpow_exp]; exact mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
      _ ≤ Real.exp (-(Real.log 2 / 2) * (n : ℝ)) := hn
  · ext y
    simp only [mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ self_mem_pesinStableManifold (id : ℝ → ℝ) 0⟩
    have htend := tendsto_dist_of_mem_pesinStableManifold hy
    simp only [Function.iterate_id, id_eq] at htend
    have heq : dist (0 : ℝ) y = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds (x := dist (0 : ℝ) y)) htend
    exact (dist_eq_zero.mp heq).symm

end Dynamics

end PaperLib
