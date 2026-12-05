module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Order.Filter.ENNReal

/-!
# Constant-Twist Lipschitz Bounds and Continuity of Arithmetic Volume

On a projective arithmetic variety of arithmetic dimension $n \ge 1$ over $\mathbb{Z}$, a hermitian
line bundle determines a graded tower of section lattices $M_m$ with archimedean seminorms
$\lVert \cdot \rVert_m$, small-section counts $\widehat{h}^0(m, c) = \log \#\{s : \lVert s \rVert_m
\le e^{m c}\}$, and volume $\widehat{\mathrm{vol}}(c) = \limsup_{m \to \infty} \widehat{h}^0(m, c)
n! / m^n$. A coordinate-grid pigeonhole covering yields the sharp Lipschitz constant
$n \cdot \overline{\mathrm{vol}}_{\mathrm{geom}}$ under constant twists and continuity across
arithmetic positivity cones, proved unconditionally under standard Lean axioms.

## Main declarations

- `ArithmeticSectionTower`, `smallSections`, `arithH0`, `upperGeomVol`, `arithVolume`, `twist`,
  `tensorPower`, `arithVolume_tensorPower_eq`, `natCard_smallSections_add_le`, `arithH0_add_sub_le`,
  `arithVolume_add_sub_bounds`, `abs_arithVolume_sub_le`, `lipschitzWith_arithVolume`.
- `arithCone_le_and_le_of_closedBall_subset`, `locallyLipschitzOn_bigCone`,
  `tendsto_right_perturbation_of_mem_interior`, `abs_sub_le_of_twist_slice`,
  `locallyLipschitz_of_twist_slice`, `continuous_of_twist_slice`.
- `specZSectionTower`, `mahlerBoxTower`, `powerRankBoxTower`,
  `not_differentiableAt_arithVolume_specZ_zero`, `not_lipschitzWith_lt_dim_mul_upperGeomVol`.
-/

@[expose] public section

open Filter TopologicalSpace
open scoped ENNReal NNReal Topology

namespace AlgebraicGeometry.Arakelov
universe u

private lemma tendsto_inv_nat_real_atTop :
    Filter.Tendsto (fun m : ℕ ↦ 1 / (m : ℝ)) Filter.atTop (nhds 0) := by
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- Scalar rescaling of an additive coordinate map `M →+ (Fin k → ℝ)`. -/
def scaleCoordHom {M : Type u} [AddCommGroup M] {k : ℕ} (a : ℝ)
    (f : M →+ (Fin k → ℝ)) : M →+ (Fin k → ℝ) where
  toFun s i := a * f s i
  map_zero' := funext fun _ ↦ by simp
  map_add' s t := funext fun _ ↦ by simp [mul_add]

@[scoped simp]
theorem scaleCoordHom_apply {M : Type u} [AddCommGroup M] {k : ℕ} (a : ℝ)
    (f : M →+ (Fin k → ℝ)) (s : M) (i : Fin k) : scaleCoordHom a f s i = a * f s i := rfl

/-! ### Part 1: Graded Normed Lattice Section Towers and Basic Volume Laws -/

/-- A graded normed lattice section tower of arithmetic dimension `n` over an indexed family of
additive section groups `sec : ℕ → Type u` (representing $H^0(\mathcal{X}, L^{\otimes m})$),
equipped with archimedean seminorms `archNorm m`, generic ranks `rank m`, additive coordinate
embeddings `coord m : sec m →+ (Fin (rank m) → ℝ)` controlled up to subexponential distortion
`distortion m ≥ 1`, finiteness of bounded-norm balls, and polynomial $O(m^{n-1})$ rank growth. -/
structure ArithmeticSectionTower (n : ℕ) (sec : ℕ → Type u) [∀ m, AddCommGroup (sec m)] where
  /-- Archimedean norm (or seminorm) at tensor level `m`. -/
  archNorm : ∀ m, sec m → ℝ
  /-- Generic $\mathbb{Z}$-rank $r_m$ of the section lattice at level `m`. -/
  rank : ℕ → ℕ
  /-- Additive coordinate map into $\mathbb{R}^{r_m}$ realizing the real generic fiber. -/
  coord : ∀ m, sec m →+ (Fin (rank m) → ℝ)
  /-- Coordinate-to-archimedean norm distortion factor $D_m \ge 1$ at level `m`. -/
  distortion : ℕ → ℝ
  /-- The zero section has archimedean norm zero. -/
  archNorm_zero : ∀ m, archNorm m 0 = 0
  /-- Archimedean norms are nonnegative. -/
  archNorm_nonneg : ∀ m s, 0 ≤ archNorm m s
  /-- Archimedean norms are symmetric under negation. -/
  archNorm_neg : ∀ m s, archNorm m (-s) = archNorm m s
  /-- Triangle inequality for the archimedean norm at each level `m`. -/
  archNorm_add_le : ∀ m s t, archNorm m (s + t) ≤ archNorm m s + archNorm m t
  /-- Every bounded archimedean ball in `sec m` is finite. -/
  finite_smallSections : ∀ (m : ℕ) (R : ℝ), {s : sec m | archNorm m s ≤ R}.Finite
  /-- Each distortion factor satisfies `1 ≤ distortion m`. -/
  one_le_distortion : ∀ m, 1 ≤ distortion m
  /-- Every coordinate of `coord m s` is bounded in absolute value by `archNorm m s`. -/
  abs_coord_le : ∀ m s i, |coord m s i| ≤ archNorm m s
  /-- Bounding all coordinates by `B ≥ 0` bounds `archNorm m s` by `distortion m * B`. -/
  archNorm_le_of_abs_coord_le :
    ∀ m s {B : ℝ}, 0 ≤ B → (∀ i, |coord m s i| ≤ B) → archNorm m s ≤ distortion m * B
  /-- Subexponential distortion condition $\lim_{m \to \infty} r_m \log D_m / m^n = 0$. -/
  tendsto_distortion :
    Filter.Tendsto (fun m : ℕ ↦ (rank m : ℝ) * Real.log (distortion m) / (m : ℝ) ^ n)
      Filter.atTop (nhds 0)
  /-- Normalized generic ranks $r_m (n - 1)! / m^{n - 1}$ are bounded above on $\mathbb{N}$. -/
  bddAbove_geomRank :
    BddAbove (Set.range fun m : ℕ ↦ (rank m : ℝ) * ((n - 1).factorial : ℝ) / (m : ℝ) ^ (n - 1))

namespace ArithmeticSectionTower

section BasicAPI
variable {n : ℕ} {sec : ℕ → Type u} [∀ m, AddCommGroup (sec m)] (T : ArithmeticSectionTower n sec)

theorem distortion_pos (m : ℕ) : 0 < T.distortion m :=
  lt_of_lt_of_le zero_lt_one (T.one_le_distortion m)

/-- The finite set of $e^{m c}$-small global sections at level `m` and twist `c`. -/
def smallSections (m : ℕ) (c : ℝ) : Set (sec m) :=
  {s : sec m | T.archNorm m s ≤ Real.exp ((m : ℝ) * c)}

@[scoped simp]
theorem mem_smallSections_iff {m : ℕ} {c : ℝ} {s : sec m} :
    s ∈ T.smallSections m c ↔ T.archNorm m s ≤ Real.exp ((m : ℝ) * c) := Iff.rfl

theorem zero_mem_smallSections (m : ℕ) (c : ℝ) : (0 : sec m) ∈ T.smallSections m c := by
  rw [mem_smallSections_iff, T.archNorm_zero]
  exact (Real.exp_pos _).le

theorem finite_smallSections_at (m : ℕ) (c : ℝ) : (T.smallSections m c).Finite :=
  T.finite_smallSections m (Real.exp ((m : ℝ) * c))

theorem smallSections_mono {m : ℕ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    T.smallSections m c₁ ⊆ T.smallSections m c₂ := fun _ hs ↦
  hs.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m)))

theorem one_le_natCard_smallSections (m : ℕ) (c : ℝ) : 1 ≤ Nat.card (T.smallSections m c) := by
  have _ : Finite (T.smallSections m c) := (T.finite_smallSections_at m c).to_subtype
  have _ : Nonempty (T.smallSections m c) := ⟨⟨0, T.zero_mem_smallSections m c⟩⟩
  exact Nat.succ_le_of_lt Nat.card_pos

theorem natCard_smallSections_mono {m : ℕ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    Nat.card (T.smallSections m c₁) ≤ Nat.card (T.smallSections m c₂) :=
  Nat.card_mono (T.finite_smallSections_at m c₂) (T.smallSections_mono hc)

/-- Logarithmic small-section count $\widehat{h}^0(m, c) := \log \# S_m(T, c)$. -/
noncomputable def arithH0 (m : ℕ) (c : ℝ) : ℝ := Real.log (Nat.card (T.smallSections m c) : ℝ)

theorem arithH0_def (m : ℕ) (c : ℝ) :
    T.arithH0 m c = Real.log (Nat.card (T.smallSections m c) : ℝ) := rfl

theorem arithH0_nonneg (m : ℕ) (c : ℝ) : 0 ≤ T.arithH0 m c :=
  Real.log_nonneg (by exact_mod_cast T.one_le_natCard_smallSections m c)

theorem arithH0_mono {m : ℕ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) : T.arithH0 m c₁ ≤ T.arithH0 m c₂ :=
  Real.log_le_log (by exact_mod_cast T.one_le_natCard_smallSections m c₁)
    (by exact_mod_cast T.natCard_smallSections_mono hc)

theorem smallSections_eq_singleton_zero_of_lt_floor {m : ℕ} (hm : 1 ≤ m) {γ c : ℝ} (hc : c < γ)
    (hfloor : ∀ s : sec m, s ≠ 0 → Real.exp ((m : ℝ) * γ) ≤ T.archNorm m s) :
    T.smallSections m c = {0} := by
  ext s
  simp only [mem_smallSections_iff, Set.mem_singleton_iff]
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs ▸ (T.archNorm_zero m ▸ (Real.exp_pos _).le)⟩
  by_contra hs0
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  linarith [hfloor s hs0, Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hc hm_pos)]

theorem arithH0_eq_zero_of_lt_floor {m : ℕ} (hm : 1 ≤ m) {γ c : ℝ} (hc : c < γ)
    (hfloor : ∀ s : sec m, s ≠ 0 → Real.exp ((m : ℝ) * γ) ≤ T.archNorm m s) :
    T.arithH0 m c = 0 := by
  rw [arithH0, T.smallSections_eq_singleton_zero_of_lt_floor hm hc hfloor]
  simp

/-- Normalized generic rank ratio $r_m (n - 1)! / m^{n - 1}$ at level `m`. -/
noncomputable def geomRankRatio (m : ℕ) : ℝ :=
  (T.rank m : ℝ) * ((n - 1).factorial : ℝ) / (m : ℝ) ^ (n - 1)

theorem geomRankRatio_def (m : ℕ) :
    T.geomRankRatio m = (T.rank m : ℝ) * ((n - 1).factorial : ℝ) / (m : ℝ) ^ (n - 1) := rfl

theorem geomRankRatio_nonneg (m : ℕ) : 0 ≤ T.geomRankRatio m :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)

/-- Extended upper geometric volume in $\mathbb{R}_{\ge 0}^{\infty}$. -/
noncomputable def ennrealGeomVol : ℝ≥0∞ :=
  Filter.limsup (fun m : ℕ ↦ ENNReal.ofReal (T.geomRankRatio m)) Filter.atTop

theorem ennrealGeomVol_ne_top : T.ennrealGeomVol ≠ ⊤ := by
  obtain ⟨B, hB⟩ := T.bddAbove_geomRank
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun m ↦
      ENNReal.ofReal_le_ofReal ((hB ⟨m, rfl⟩).trans (le_max_left B 0))))

/-- Real asymptotic upper geometric volume $\overline{\mathrm{vol}}_{\mathrm{geom}}(T)$. -/
noncomputable def upperGeomVol : ℝ := T.ennrealGeomVol.toReal

theorem upperGeomVol_nonneg : 0 ≤ T.upperGeomVol := ENNReal.toReal_nonneg

theorem ofReal_upperGeomVol : ENNReal.ofReal T.upperGeomVol = T.ennrealGeomVol :=
  ENNReal.ofReal_toReal T.ennrealGeomVol_ne_top

theorem upperGeomVol_eq_of_tendsto {v : ℝ}
    (hv : Filter.Tendsto T.geomRankRatio Filter.atTop (nhds v)) : T.upperGeomVol = v := by
  have hv0 : 0 ≤ v := ge_of_tendsto hv (Filter.Eventually.of_forall T.geomRankRatio_nonneg)
  have hlim : T.ennrealGeomVol = ENNReal.ofReal v :=
    ((ENNReal.continuous_ofReal.tendsto v).comp hv).limsup_eq
  rw [upperGeomVol, hlim, ENNReal.toReal_ofReal hv0]

/-- Extended arithmetic volume in $\mathbb{R}_{\ge 0}^{\infty}$. -/
noncomputable def ennrealArithVolume (c : ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun m : ℕ ↦ ENNReal.ofReal (T.arithH0 m c * (n.factorial : ℝ) / (m : ℝ) ^ n))
    Filter.atTop

/-- Real continuous arithmetic volume $\widehat{\mathrm{vol}}(T, c) \in \mathbb{R}_{\ge 0}$. -/
noncomputable def arithVolume (c : ℝ) : ℝ := (T.ennrealArithVolume c).toReal

theorem arithVolume_nonneg (c : ℝ) : 0 ≤ T.arithVolume c := ENNReal.toReal_nonneg

theorem ennrealArithVolume_mono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    T.ennrealArithVolume c₁ ≤ T.ennrealArithVolume c₂ := by
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun m ↦ ENNReal.ofReal_le_ofReal ?_)
  have := T.arithH0_mono (m := m) hc
  gcongr

theorem arithVolume_mono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (htop : T.ennrealArithVolume c₂ ≠ ⊤) :
    T.arithVolume c₁ ≤ T.arithVolume c₂ :=
  ENNReal.toReal_mono htop (T.ennrealArithVolume_mono hc)

theorem arithVolume_eq_of_tendsto {c v : ℝ}
    (hv : Filter.Tendsto
      (fun m : ℕ ↦ T.arithH0 m c * (n.factorial : ℝ) / (m : ℝ) ^ n) Filter.atTop (nhds v)) :
    T.ennrealArithVolume c = ENNReal.ofReal v ∧ T.arithVolume c = v := by
  have hv0 : 0 ≤ v := ge_of_tendsto hv (Filter.Eventually.of_forall fun m ↦ by
    have := T.arithH0_nonneg m c
    positivity)
  have hlim : T.ennrealArithVolume c = ENNReal.ofReal v :=
    ((ENNReal.continuous_ofReal.tendsto v).comp hv).limsup_eq
  exact ⟨hlim, by rw [arithVolume, hlim, ENNReal.toReal_ofReal hv0]⟩

theorem ennrealArithVolume_eq_zero_of_lt_floor {γ c : ℝ} (hc : c < γ)
    (hfloor : ∀ m : ℕ, 1 ≤ m → ∀ s : sec m, s ≠ 0 → Real.exp ((m : ℝ) * γ) ≤ T.archNorm m s) :
    T.ennrealArithVolume c = 0 := by
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      ENNReal.ofReal (T.arithH0 m c * (n.factorial : ℝ) / (m : ℝ) ^ n) = 0 :=
    (Filter.eventually_ge_atTop 1).mono fun m hm ↦ by
      rw [T.arithH0_eq_zero_of_lt_floor hm hc (hfloor m hm), zero_mul, zero_div]
      exact ENNReal.ofReal_zero
  rw [ennrealArithVolume, Filter.limsup_congr hev, Filter.limsup_const]

theorem arithVolume_eq_zero_of_lt_floor {γ c : ℝ} (hc : c < γ)
    (hfloor : ∀ m : ℕ, 1 ≤ m → ∀ s : sec m, s ≠ 0 → Real.exp ((m : ℝ) * γ) ≤ T.archNorm m s) :
    T.arithVolume c = 0 := by
  rw [arithVolume, T.ennrealArithVolume_eq_zero_of_lt_floor hc hfloor, ENNReal.toReal_zero]

end BasicAPI

/-! ### Part 2: Constant Archimedean Metric Twists and Tensor-Power Homogeneity -/

section TwistsAndPowers
variable {n : ℕ} {sec : ℕ → Type u} [∀ m, AddCommGroup (sec m)] (T : ArithmeticSectionTower n sec)

/-- Constant archimedean metric twist $\overline{L}(\tau)$ rescaling norms by $e^{-m \tau}$. -/
noncomputable def twist (τ : ℝ) : ArithmeticSectionTower n sec where
  archNorm m s := Real.exp (-(m : ℝ) * τ) * T.archNorm m s
  rank := T.rank
  coord m := scaleCoordHom (Real.exp (-(m : ℝ) * τ)) (T.coord m)
  distortion := T.distortion
  archNorm_zero m := by simp [T.archNorm_zero]
  archNorm_nonneg m s := mul_nonneg (Real.exp_pos _).le (T.archNorm_nonneg m s)
  archNorm_neg m s := by simp [T.archNorm_neg]
  archNorm_add_le m s t := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (T.archNorm_add_le m s t) (Real.exp_pos _).le
  finite_smallSections m R :=
    (T.finite_smallSections m (Real.exp ((m : ℝ) * τ) * R)).subset fun s hs ↦ by
      have hs' : Real.exp (-(m : ℝ) * τ) * T.archNorm m s ≤ R := hs
      simpa [← mul_assoc, ← Real.exp_add] using
        mul_le_mul_of_nonneg_left hs' (Real.exp_pos ((m : ℝ) * τ)).le
  one_le_distortion := T.one_le_distortion
  abs_coord_le m s i := by
    rw [scaleCoordHom_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (T.abs_coord_le m s i) (Real.exp_pos _).le
  archNorm_le_of_abs_coord_le m s {B} hB hcoord := by
    have hscaled : ∀ i, |T.coord m s i| ≤ Real.exp ((m : ℝ) * τ) * B := fun i ↦ by
      have hi := hcoord i
      rw [scaleCoordHom_apply, abs_mul, abs_of_pos (Real.exp_pos _)] at hi
      simpa [← mul_assoc, ← Real.exp_add] using
        mul_le_mul_of_nonneg_left hi (Real.exp_pos ((m : ℝ) * τ)).le
    refine (mul_le_mul_of_nonneg_left
      (T.archNorm_le_of_abs_coord_le m s (mul_nonneg (Real.exp_pos _).le hB) hscaled)
      (Real.exp_pos (-(m : ℝ) * τ)).le).trans_eq ?_
    rw [show Real.exp (-(m : ℝ) * τ) * (T.distortion m * (Real.exp ((m : ℝ) * τ) * B)) =
      T.distortion m * (Real.exp (-(m : ℝ) * τ) * Real.exp ((m : ℝ) * τ)) * B by ring,
      ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  tendsto_distortion := T.tendsto_distortion
  bddAbove_geomRank := T.bddAbove_geomRank

@[scoped simp]
theorem smallSections_twist (τ : ℝ) (m : ℕ) (c : ℝ) :
    (T.twist τ).smallSections m c = T.smallSections m (c + τ) := by
  ext s
  change Real.exp (-(m : ℝ) * τ) * T.archNorm m s ≤ Real.exp ((m : ℝ) * c) ↔
    T.archNorm m s ≤ Real.exp ((m : ℝ) * (c + τ))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos ((m : ℝ) * τ)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul,
      ← Real.exp_add, show (m : ℝ) * τ + (m : ℝ) * c = (m : ℝ) * (c + τ) by ring] at hmul
  · have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(m : ℝ) * τ)).le
    rwa [← Real.exp_add, show -(m : ℝ) * τ + (m : ℝ) * (c + τ) = (m : ℝ) * c by ring] at hmul

@[scoped simp] theorem arithH0_twist (τ : ℝ) (m : ℕ) (c : ℝ) :
    (T.twist τ).arithH0 m c = T.arithH0 m (c + τ) := by simp [arithH0, smallSections_twist]

@[scoped simp] theorem upperGeomVol_twist (τ : ℝ) : (T.twist τ).upperGeomVol = T.upperGeomVol := rfl

@[scoped simp] theorem ennrealArithVolume_twist (τ c : ℝ) :
    (T.twist τ).ennrealArithVolume c = T.ennrealArithVolume (c + τ) := by
  simp [ennrealArithVolume, arithH0_twist]

@[scoped simp] theorem arithVolume_twist (τ c : ℝ) :
    (T.twist τ).arithVolume c = T.arithVolume (c + τ) := by
  simp [arithVolume, ennrealArithVolume_twist]

/-- Positive tensor-power tower $T^{\otimes p}$ ($p \ge 1$) sampling levels `p * m`. -/
noncomputable def tensorPower (p : ℕ) (hp : 1 ≤ p) :
    ArithmeticSectionTower n (fun m ↦ sec (p * m)) where
  archNorm m := T.archNorm (p * m)
  rank m := T.rank (p * m)
  coord m := T.coord (p * m)
  distortion m := T.distortion (p * m)
  archNorm_zero m := T.archNorm_zero (p * m)
  archNorm_nonneg m := T.archNorm_nonneg (p * m)
  archNorm_neg m := T.archNorm_neg (p * m)
  archNorm_add_le m := T.archNorm_add_le (p * m)
  finite_smallSections m R := T.finite_smallSections (p * m) R
  one_le_distortion m := T.one_le_distortion (p * m)
  abs_coord_le m := T.abs_coord_le (p * m)
  archNorm_le_of_abs_coord_le m := T.archNorm_le_of_abs_coord_le (p * m)
  tendsto_distortion := by
    have htend : Filter.Tendsto (fun m : ℕ ↦ p * m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left p h)
        fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hp⟩
    have hmul := (T.tendsto_distortion.comp htend).const_mul ((p : ℝ) ^ n)
    rw [mul_zero] at hmul
    refine hmul.congr' ((Filter.eventually_ge_atTop 1).mono fun m _ ↦ ?_)
    dsimp only [Function.comp_def]
    push_cast
    rw [mul_pow, ← mul_div_assoc]
    exact mul_div_mul_left _ _ (pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega)))
  bddAbove_geomRank := by
    obtain ⟨B, hB⟩ := T.bddAbove_geomRank
    refine ⟨max (T.geomRankRatio 0) ((p : ℝ) ^ (n - 1) * max B 0), ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    by_cases hm : m = 0
    · subst hm
      rw [Nat.mul_zero]
      exact le_max_left _ _
    · have hp_ne : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) (Nat.cast_ne_zero.mpr (by omega))
      have hid : (T.rank (p * m) : ℝ) * ((n - 1).factorial : ℝ) / (m : ℝ) ^ (n - 1) =
          (p : ℝ) ^ (n - 1) *
            ((T.rank (p * m) : ℝ) * ((n - 1).factorial : ℝ) / ((p * m : ℕ) : ℝ) ^ (n - 1)) := by
        push_cast
        rw [mul_pow, ← mul_div_assoc]
        exact (mul_div_mul_left _ _ hp_ne).symm
      rw [hid]
      exact (mul_le_mul_of_nonneg_left ((hB ⟨p * m, rfl⟩).trans (le_max_left B 0))
        (by positivity)).trans (le_max_right _ _)

@[scoped simp]
theorem smallSections_tensorPower (p : ℕ) (hp : 1 ≤ p) (m : ℕ) (c : ℝ) :
    (T.tensorPower p hp).smallSections m ((p : ℝ) * c) = T.smallSections (p * m) c := by
  ext s
  change T.archNorm (p * m) s ≤ Real.exp ((m : ℝ) * ((p : ℝ) * c)) ↔
    T.archNorm (p * m) s ≤ Real.exp (((p * m : ℕ) : ℝ) * c)
  have hid : (m : ℝ) * ((p : ℝ) * c) = ((p * m : ℕ) : ℝ) * c := by
    push_cast
    ring
  rw [hid]

@[scoped simp]
theorem arithH0_tensorPower (p : ℕ) (hp : 1 ≤ p) (m : ℕ) (c : ℝ) :
    (T.tensorPower p hp).arithH0 m ((p : ℝ) * c) = T.arithH0 (p * m) c := by
  simp [arithH0, smallSections_tensorPower]

theorem ennrealArithVolume_tensorPower_le (p : ℕ) (hp : 1 ≤ p) (c : ℝ) :
    (T.tensorPower p hp).ennrealArithVolume ((p : ℝ) * c) ≤
      ((p : ℝ≥0∞) ^ n) * T.ennrealArithVolume c := by
  let u : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (T.arithH0 k c * (n.factorial : ℝ) / (k : ℝ) ^ n)
  have hterm : ∀ᶠ m : ℕ in Filter.atTop,
      ENNReal.ofReal ((T.tensorPower p hp).arithH0 m ((p : ℝ) * c) *
        (n.factorial : ℝ) / (m : ℝ) ^ n) = ((p : ℝ≥0∞) ^ n) * u (p * m) :=
    (Filter.eventually_ge_atTop 1).mono fun m _ ↦ by
      rw [T.arithH0_tensorPower p hp m c]
      have hp_ne : (p : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
      have hreal : T.arithH0 (p * m) c * (n.factorial : ℝ) / (m : ℝ) ^ n =
          (p : ℝ) ^ n * (T.arithH0 (p * m) c * (n.factorial : ℝ) / ((p * m : ℕ) : ℝ) ^ n) := by
        push_cast
        rw [mul_pow, ← mul_div_assoc]
        exact (mul_div_mul_left _ _ hp_ne).symm
      rw [hreal, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg p),
        ENNReal.ofReal_natCast]
  have htend : Filter.Tendsto (fun m : ℕ ↦ p * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left p h)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hp⟩
  rw [ennrealArithVolume, ennrealArithVolume, Filter.limsup_congr hterm,
    ENNReal.limsup_const_mul_of_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p))]
  exact mul_le_mul_right (Filter.limsup_le_limsup_of_le htend) _

theorem arithVolume_tensorPower_le (p : ℕ) (hp : 1 ≤ p) {c : ℝ}
    (htop : T.ennrealArithVolume c ≠ ⊤) :
    (T.tensorPower p hp).arithVolume ((p : ℝ) * c) ≤ (p : ℝ) ^ n * T.arithVolume c := by
  have hrhs : ((p : ℝ≥0∞) ^ n) * T.ennrealArithVolume c ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)) htop
  simpa [arithVolume, ENNReal.toReal_mul, ENNReal.toReal_pow] using
    ENNReal.toReal_mono hrhs (T.ennrealArithVolume_tensorPower_le p hp c)

/-- Exact extended tensor-power homogeneity under eventual small-section shift bounds. -/
theorem ennrealArithVolume_tensorPower_eq (p : ℕ) (hp : 1 ≤ p) (c : ℝ)
    (hshift : T.ennrealArithVolume c = 0 ∨
      ∃ N₀ : ℕ, ∀ m : ℕ, ∀ r ≥ N₀,
        Nat.card (T.smallSections m c) ≤ Nat.card (T.smallSections (m + r) c)) :
    (T.tensorPower p hp).ennrealArithVolume ((p : ℝ) * c) =
      ((p : ℝ≥0∞) ^ n) * T.ennrealArithVolume c := by
  refine le_antisymm (T.ennrealArithVolume_tensorPower_le p hp c) ?_
  rcases hshift with h0 | ⟨N₀, hcard_le⟩
  · simp [h0]
  by_cases htop : (T.tensorPower p hp).ennrealArithVolume ((p : ℝ) * c) = ⊤
  · exact htop ▸ le_top
  let q : ℕ → ℕ := fun m ↦ m / p + N₀ + 1
  have hq_atTop : Filter.Tendsto q Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨p * b, fun m hm ↦ by
      have h1 := Nat.div_le_div_right (c := p) hm
      rw [Nat.mul_div_cancel_left b hp] at h1
      dsimp only [q]
      omega⟩
  let u_p : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal ((T.tensorPower p hp).arithH0 k ((p : ℝ) * c) * (n.factorial : ℝ) / (k : ℝ) ^ n)
  have hbound (ε : ℝ) (hε : 0 < ε) :
      T.ennrealArithVolume c ≤
        ENNReal.ofReal ((1 / (p : ℝ) + ε) ^ n) *
          (T.tensorPower p hp).ennrealArithVolume ((p : ℝ) * c) := by
    have htend_bound : Filter.Tendsto (fun m : ℕ ↦ 1 / (p : ℝ) + (N₀ + 1 : ℝ) * (1 / (m : ℝ)))
        Filter.atTop (nhds (1 / (p : ℝ))) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_nat_real_atTop.const_mul (N₀ + 1 : ℝ))
    have hev_ε := htend_bound.eventually (gt_mem_nhds (by linarith : 1 / (p : ℝ) < 1 / (p : ℝ) + ε))
    have hev : ∀ᶠ m : ℕ in Filter.atTop,
        ENNReal.ofReal (T.arithH0 m c * (n.factorial : ℝ) / (m : ℝ) ^ n) ≤
          ENNReal.ofReal ((1 / (p : ℝ) + ε) ^ n) * u_p (q m) :=
      (hev_ε.and (Filter.eventually_ge_atTop 1)).mono fun m ⟨hm_ε, hm1⟩ ↦ by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
        have hgt : m + N₀ < p * q m := by
          have := Nat.div_add_mod m p
          have := Nat.mod_lt m hp
          have := Nat.le_mul_of_pos_left N₀ hp
          have : p * q m = p * (m / p) + p * N₀ + p := by
            dsimp only [q]
            ring
          omega
        have hmr : m + (p * q m - m) = p * q m := by omega
        have hH0_le : T.arithH0 m c ≤ (T.tensorPower p hp).arithH0 (q m) ((p : ℝ) * c) := by
          rw [T.arithH0_tensorPower p hp (q m) c, ← hmr, arithH0, arithH0]
          exact Real.log_le_log (by exact_mod_cast T.one_le_natCard_smallSections m c)
            (by exact_mod_cast hcard_le m (p * q m - m) (by omega))
        have hdiv_le : ((m / p : ℕ) : ℝ) / (m : ℝ) ≤ 1 / (p : ℝ) := by
          have h1 : ((m / p : ℕ) : ℝ) ≤ (m : ℝ) / (p : ℝ) :=
            (le_div_iff₀ hp_pos).mpr (by exact_mod_cast Nat.div_mul_le_self m p)
          have h2 := div_le_div_of_nonneg_right h1 hm_pos.le
          rwa [div_right_comm, div_self hm_pos.ne'] at h2
        have hq_split : (q m : ℝ) / (m : ℝ) =
            ((m / p : ℕ) : ℝ) / (m : ℝ) + (N₀ + 1 : ℝ) * (1 / (m : ℝ)) := by
          dsimp only [q]
          push_cast
          ring
        have hratio : (q m : ℝ) / (m : ℝ) ≤ 1 / (p : ℝ) + ε := by linarith [hm_ε.le]
        have hqm_pos : (0 : ℝ) < (q m : ℝ) ^ n := pow_pos (by exact_mod_cast Nat.succ_pos _) n
        have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ n := by positivity
        have hid : T.arithH0 m c * (n.factorial : ℝ) / (m : ℝ) ^ n =
            ((q m : ℝ) / (m : ℝ)) ^ n * (T.arithH0 m c * (n.factorial : ℝ) / (q m : ℝ) ^ n) := by
          rw [div_pow]
          field_simp [hqm_pos.ne', hm_pow_pos.ne']
        have := T.arithH0_nonneg m c
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hid]
        gcongr
    refine (Filter.limsup_le_limsup hev).trans ?_
    rw [ENNReal.limsup_const_mul_of_ne_top (f := Filter.atTop) ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (Filter.limsup_le_limsup_of_le hq_atTop) _
  let V : ℝ := ((T.tensorPower p hp).ennrealArithVolume ((p : ℝ) * c)).toReal
  have hV : (T.tensorPower p hp).ennrealArithVolume ((p : ℝ) * c) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal htop).symm
  have h0 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hreal_tend : Filter.Tendsto
      (fun k : ℕ ↦ (1 / (p : ℝ) + 1 / ((k : ℝ) + 1)) ^ n * V)
      Filter.atTop (nhds ((1 / (p : ℝ)) ^ n * V)) := by
    simpa only [add_zero] using ((tendsto_const_nhds.add h0).pow n).mul_const V
  have hle_lim : T.ennrealArithVolume c ≤ ENNReal.ofReal ((1 / (p : ℝ)) ^ n * V) :=
    ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hreal_tend)
      (Filter.Eventually.of_forall fun k ↦ by
        have hb := hbound (1 / ((k : ℝ) + 1))
          (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one))
        rwa [hV, ← ENNReal.ofReal_mul (by positivity)] at hb)
  have hmul := mul_le_mul_right hle_lim ((p : ℝ≥0∞) ^ n)
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcancel : ((p : ℝ≥0∞) ^ n) * ENNReal.ofReal ((1 / (p : ℝ)) ^ n * V) = ENNReal.ofReal V := by
    rw [← ENNReal.ofReal_natCast p, ← ENNReal.ofReal_pow (Nat.cast_nonneg p),
      ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_pow, mul_one_div_cancel hp_ne,
      one_pow, one_mul]
  rwa [hcancel, ← hV] at hmul

theorem arithVolume_tensorPower_eq (p : ℕ) (hp : 1 ≤ p) (c : ℝ)
    (hshift : T.ennrealArithVolume c = 0 ∨
      ∃ N₀ : ℕ, ∀ m : ℕ, ∀ r ≥ N₀,
        Nat.card (T.smallSections m c) ≤ Nat.card (T.smallSections (m + r) c)) :
    (T.tensorPower p hp).arithVolume ((p : ℝ) * c) = (p : ℝ) ^ n * T.arithVolume c := by
  rw [arithVolume, T.ennrealArithVolume_tensorPower_eq p hp c hshift, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, ← arithVolume]

end TwistsAndPowers

/-! ### Part 3: Moriwaki's Box-Covering Shift Bound and Global Lipschitz Continuity -/

section MoriwakiShiftLipschitz
variable {n : ℕ} {sec : ℕ → Type u} [∀ m, AddCommGroup (sec m)] (T : ArithmeticSectionTower n sec)

/-- Quantitative finite-$m$ coordinate-grid pigeonhole inequality. -/
theorem natCard_smallSections_add_le (m : ℕ) (c δ : ℝ) :
    Nat.card (T.smallSections m (c + δ)) ≤
      (Nat.floor (2 * T.distortion m * Real.exp ((m : ℝ) * δ)) + 1) ^ T.rank m *
        Nat.card (T.smallSections m c) := by
  classical
  let R' : ℝ := Real.exp ((m : ℝ) * (c + δ))
  let B : ℝ := Real.exp ((m : ℝ) * c) / T.distortion m
  have hD_pos : 0 < T.distortion m := T.distortion_pos m
  have hB_pos : 0 < B := div_pos (Real.exp_pos _) hD_pos
  have hratio : 2 * R' / B = 2 * T.distortion m * Real.exp ((m : ℝ) * δ) := by
    dsimp only [R', B]
    rw [mul_add, Real.exp_add]
    have hc_ne : Real.exp ((m : ℝ) * c) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hc_ne, hD_pos.ne']
  let K : ℕ := Nat.floor (2 * T.distortion m * Real.exp ((m : ℝ) * δ)) + 1
  let binOf : T.smallSections m (c + δ) → (Fin (T.rank m) → Fin K) := fun s i ↦
    ⟨Nat.floor ((T.coord m s.1 i + R') / B), Nat.lt_succ_of_le <| Nat.floor_le_floor <|
      hratio ▸ div_le_div_of_nonneg_right
        (by linarith [abs_le.mp ((T.abs_coord_le m s.1 i).trans s.2)]) hB_pos.le⟩
  have hdiff_mem : ∀ s t : T.smallSections m (c + δ),
      binOf s = binOf t → s.1 - t.1 ∈ T.smallSections m c := fun s t hbin ↦ by
    rw [mem_smallSections_iff]
    have hcoord_le : ∀ i : Fin (T.rank m), |T.coord m (s.1 - t.1) i| ≤ B := fun i ↦ by
      have hbi : (binOf s i).1 = (binOf t i).1 := congrArg Fin.val (congrFun hbin i)
      dsimp only [binOf] at hbi
      have hs_abs := abs_le.mp ((T.abs_coord_le m s.1 i).trans s.2)
      have ht_abs := abs_le.mp ((T.abs_coord_le m t.1 i).trans t.2)
      have hs_lo := Nat.floor_le (div_nonneg (by linarith) hB_pos.le :
        0 ≤ (T.coord m s.1 i + R') / B)
      have hs_hi := Nat.lt_floor_add_one ((T.coord m s.1 i + R') / B)
      have ht_lo := Nat.floor_le (div_nonneg (by linarith) hB_pos.le :
        0 ≤ (T.coord m t.1 i + R') / B)
      have ht_hi := Nat.lt_floor_add_one ((T.coord m t.1 i + R') / B)
      rw [hbi] at hs_lo hs_hi
      have hdiff_div : |(T.coord m s.1 i - T.coord m t.1 i) / B| ≤ 1 := by
        rw [show (T.coord m s.1 i - T.coord m t.1 i) / B =
            (T.coord m s.1 i + R') / B - (T.coord m t.1 i + R') / B by ring, abs_le]
        exact ⟨by linarith, by linarith⟩
      have hmul := mul_le_mul_of_nonneg_right hdiff_div hB_pos.le
      rw [abs_div, abs_of_pos hB_pos, div_mul_cancel₀ _ hB_pos.ne', one_mul] at hmul
      rwa [map_sub]
    have hnorm := T.archNorm_le_of_abs_coord_le m (s.1 - t.1) hB_pos.le hcoord_le
    rwa [mul_div_cancel₀ _ hD_pos.ne'] at hnorm
  let rep : (Fin (T.rank m) → Fin K) → sec m := fun b ↦
    if h : ∃ t : T.smallSections m (c + δ), binOf t = b then (Classical.choose h).1 else 0
  let φ : T.smallSections m (c + δ) → (Fin (T.rank m) → Fin K) × T.smallSections m c := fun s ↦
    have hex : ∃ t : T.smallSections m (c + δ), binOf t = binOf s := ⟨s, rfl⟩
    ⟨binOf s, ⟨s.1 - rep (binOf s), by
      simp only [rep, hex, ↓reduceDIte]
      exact hdiff_mem s (Classical.choose hex) (Classical.choose_spec hex).symm⟩⟩
  have hφ_inj : Function.Injective φ := fun s₁ s₂ hφ ↦ by
    have hb : binOf s₁ = binOf s₂ := congrArg Prod.fst hφ
    have hval : s₁.1 - rep (binOf s₁) = s₂.1 - rep (binOf s₂) :=
      congrArg (Subtype.val ∘ Prod.snd) hφ
    rw [hb] at hval
    exact Subtype.ext (sub_left_inj.mp hval)
  have _ : Finite (T.smallSections m c) := (T.finite_smallSections_at m c).to_subtype
  have hcard := Nat.card_le_card_of_injective φ hφ_inj
  rw [Nat.card_prod, Nat.card_pi] at hcard
  simpa [K] using hcard

/-- Quantitative finite-$m$ logarithmic shift bound (`0 ≤ δ`). -/
theorem arithH0_add_sub_le (m : ℕ) (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    T.arithH0 m (c + δ) - T.arithH0 m c ≤
      (T.rank m : ℝ) * ((m : ℝ) * δ + Real.log 3 + Real.log (T.distortion m)) := by
  let K : ℕ := Nat.floor (2 * T.distortion m * Real.exp ((m : ℝ) * δ)) + 1
  have h1_c : (0 : ℝ) < (Nat.card (T.smallSections m c) : ℝ) := by
    exact_mod_cast T.one_le_natCard_smallSections m c
  have h1_cd : (0 : ℝ) < (Nat.card (T.smallSections m (c + δ)) : ℝ) := by
    exact_mod_cast T.one_le_natCard_smallSections m (c + δ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hcast : (Nat.card (T.smallSections m (c + δ)) : ℝ) ≤
      (K : ℝ) ^ T.rank m * (Nat.card (T.smallSections m c) : ℝ) := by
    exact_mod_cast T.natCard_smallSections_add_le m c δ
  have hlog_le := Real.log_le_log h1_cd hcast
  rw [Real.log_mul (pow_pos hK_pos _).ne' h1_c.ne', Real.log_pow] at hlog_le
  have hD_pos : 0 < T.distortion m := T.distortion_pos m
  have hfl := Nat.floor_le (by positivity : 0 ≤ 2 * T.distortion m * Real.exp ((m : ℝ) * δ))
  have h1_le : 1 ≤ T.distortion m * Real.exp ((m : ℝ) * δ) := by
    nlinarith [T.one_le_distortion m, Real.one_le_exp (mul_nonneg (Nat.cast_nonneg m) hδ)]
  have hK_real_le : (K : ℝ) ≤ 3 * T.distortion m * Real.exp ((m : ℝ) * δ) := by
    dsimp only [K]
    push_cast
    linarith
  have h3D_pos : 0 < 3 * T.distortion m := by positivity
  have hle := Real.log_le_log hK_pos hK_real_le
  rw [Real.log_mul h3D_pos.ne' (Real.exp_pos _).ne',
    Real.log_mul (by norm_num) hD_pos.ne', Real.log_exp] at hle
  rw [arithH0, arithH0]
  linarith [mul_le_mul_of_nonneg_left
    (by linarith : Real.log (K : ℝ) ≤ (m : ℝ) * δ + Real.log 3 + Real.log (T.distortion m))
    (Nat.cast_nonneg (T.rank m))]

/-- Extended volume constant-twist upper shift inequality ($n \ge 1$, $\delta \ge 0$). -/
theorem ennrealArithVolume_add_le (hn : 1 ≤ n) (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    T.ennrealArithVolume (c + δ) ≤
      T.ennrealArithVolume c + ENNReal.ofReal ((n : ℝ) * T.upperGeomVol * δ) := by
  let u : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (T.arithH0 m c * (n.factorial : ℝ) / (m : ℝ) ^ n)
  let g : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (T.geomRankRatio m)
  let err : ℕ → ℝ := fun m ↦
    (n : ℝ) * T.geomRankRatio m * (Real.log 3 / (m : ℝ)) +
      (n.factorial : ℝ) * ((T.rank m : ℝ) * Real.log (T.distortion m) / (m : ℝ) ^ n)
  have herr_tend : Filter.Tendsto err Filter.atTop (nhds 0) := by
    obtain ⟨B, hB⟩ := T.bddAbove_geomRank
    have hm_inv : Filter.Tendsto (fun m : ℕ ↦ Real.log 3 / (m : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_nat_real_atTop.const_mul (Real.log 3)
    have h1_tend : Filter.Tendsto
        (fun m : ℕ ↦ (n : ℝ) * max B 0 * (Real.log 3 / (m : ℝ))) Filter.atTop (nhds 0) := by
      simpa using hm_inv.const_mul ((n : ℝ) * max B 0)
    have h1 : Filter.Tendsto
        (fun m : ℕ ↦ (n : ℝ) * T.geomRankRatio m * (Real.log 3 / (m : ℝ)))
        Filter.atTop (nhds 0) :=
      squeeze_zero (fun m ↦ by
          have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
          have := T.geomRankRatio_nonneg m
          positivity)
        (fun m ↦ by
          have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
          have hle_B : T.geomRankRatio m ≤ max B 0 := (hB ⟨m, rfl⟩).trans (le_max_left B 0)
          gcongr) h1_tend
    have h2 : Filter.Tendsto (fun m : ℕ ↦ (n.factorial : ℝ) *
        ((T.rank m : ℝ) * Real.log (T.distortion m) / (m : ℝ) ^ n)) Filter.atTop (nhds 0) := by
      simpa using T.tendsto_distortion.const_mul (n.factorial : ℝ)
    simpa [err] using h1.add h2
  have herr_enn : Filter.Tendsto (fun m : ℕ ↦ ENNReal.ofReal (err m)) Filter.atTop (nhds 0) := by
    have hc0 := (ENNReal.continuous_ofReal.tendsto 0).comp herr_tend
    rwa [ENNReal.ofReal_zero] at hc0
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      ENNReal.ofReal (T.arithH0 m (c + δ) * (n.factorial : ℝ) / (m : ℝ) ^ n) ≤
        u m + (ENNReal.ofReal ((n : ℝ) * δ) * g m + ENNReal.ofReal (err m)) :=
    (Filter.eventually_ge_atTop 1).mono fun m hm1 ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hshift := T.arithH0_add_sub_le m c hδ
      have hfac_eq : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (Nat.ne_zero_of_lt hn)).symm
      have hpow_eq : (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      have hnum : T.arithH0 m (c + δ) ≤
          T.arithH0 m c +
            (T.rank m : ℝ) * ((m : ℝ) * δ + Real.log 3 + Real.log (T.distortion m)) := by linarith
      have hdiv1 : T.arithH0 m (c + δ) * (n.factorial : ℝ) / (m : ℝ) ^ n ≤
          (T.arithH0 m c + (T.rank m : ℝ) *
            ((m : ℝ) * δ + Real.log 3 + Real.log (T.distortion m))) *
              (n.factorial : ℝ) / (m : ℝ) ^ n := by gcongr
      have hid : (T.rank m : ℝ) * ((m : ℝ) * δ + Real.log 3 + Real.log (T.distortion m)) *
            (n.factorial : ℝ) / (m : ℝ) ^ n =
          (n : ℝ) * δ * T.geomRankRatio m + err m := by
        dsimp only [geomRankRatio, err]
        rw [hfac_eq, hpow_eq]
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        have hmp_ne : (m : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hm_ne
        field_simp [hm_ne, hmp_ne]
        ring
      rw [add_mul, add_div, hid] at hdiv1
      have herr_nonneg : 0 ≤ err m := by
        dsimp only [err]
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
        have := Real.log_nonneg (T.one_le_distortion m)
        have := T.geomRankRatio_nonneg m
        positivity
      have hgr_nonneg := T.geomRankRatio_nonneg m
      have hu_nonneg : 0 ≤ T.arithH0 m c * (n.factorial : ℝ) / (m : ℝ) ^ n := by
        have := T.arithH0_nonneg m c
        positivity
      refine (ENNReal.ofReal_le_ofReal hdiv1).trans_eq ?_
      rw [ENNReal.ofReal_add hu_nonneg (by positivity),
        ENNReal.ofReal_add (by positivity) herr_nonneg, ENNReal.ofReal_mul (by positivity)]
  have hsup1 := (Filter.limsup_le_limsup hev).trans
    (ENNReal.limsup_add_le' (f := Filter.atTop) u
      fun m ↦ ENNReal.ofReal ((n : ℝ) * δ) * g m + ENNReal.ofReal (err m))
  have hsup2 := ENNReal.limsup_add_le' (f := Filter.atTop)
    (fun m ↦ ENNReal.ofReal ((n : ℝ) * δ) * g m) (fun m ↦ ENNReal.ofReal (err m))
  have hmul_lim :
      Filter.limsup (fun m : ℕ ↦ ENNReal.ofReal ((n : ℝ) * δ) * g m) Filter.atTop =
        ENNReal.ofReal ((n : ℝ) * δ) * T.ennrealGeomVol :=
    ENNReal.limsup_const_mul_of_ne_top (f := Filter.atTop) (u := g) ENNReal.ofReal_ne_top
  change Filter.limsup (fun m : ℕ ↦ ENNReal.ofReal ((n : ℝ) * δ) * g m + ENNReal.ofReal (err m))
      Filter.atTop ≤
    Filter.limsup (fun m : ℕ ↦ ENNReal.ofReal ((n : ℝ) * δ) * g m) Filter.atTop +
      Filter.limsup (fun m : ℕ ↦ ENNReal.ofReal (err m)) Filter.atTop at hsup2
  rw [herr_enn.limsup_eq, add_zero, hmul_lim] at hsup2
  have hprod : ENNReal.ofReal ((n : ℝ) * δ) * T.ennrealGeomVol =
      ENNReal.ofReal ((n : ℝ) * T.upperGeomVol * δ) := by
    rw [← T.ofReal_upperGeomVol, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  exact hsup1.trans (add_le_add le_rfl (hsup2.trans_eq hprod))

theorem ennrealArithVolume_ne_top_of_exists (hn : 1 ≤ n) {c₀ : ℝ}
    (hc₀ : T.ennrealArithVolume c₀ ≠ ⊤) (c : ℝ) : T.ennrealArithVolume c ≠ ⊤ := by
  have hc_le : c ≤ c₀ + max (c - c₀) 0 := by linarith [le_max_left (c - c₀) 0]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hc₀, ENNReal.ofReal_ne_top⟩) <|
    (T.ennrealArithVolume_mono hc_le).trans (T.ennrealArithVolume_add_le hn c₀ (le_max_right _ _))

theorem ennrealArithVolume_ne_top_of_norm_floor (hn : 1 ≤ n) {γ : ℝ}
    (hfloor : ∀ m : ℕ, 1 ≤ m → ∀ s : sec m, s ≠ 0 → Real.exp ((m : ℝ) * γ) ≤ T.archNorm m s)
    (c : ℝ) : T.ennrealArithVolume c ≠ ⊤ := by
  refine T.ennrealArithVolume_ne_top_of_exists hn (c₀ := γ - 1) ?_ c
  rw [T.ennrealArithVolume_eq_zero_of_lt_floor (by linarith) hfloor]
  exact ENNReal.zero_ne_top

/-- **Moriwaki's Constant-Twist Shift Bounds** ($1 \le n$, $\delta \ge 0$). -/
theorem arithVolume_add_sub_bounds (hn : 1 ≤ n) (hfin : ∀ x : ℝ, T.ennrealArithVolume x ≠ ⊤)
    (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ T.arithVolume (c + δ) - T.arithVolume c ∧
      T.arithVolume (c + δ) - T.arithVolume c ≤ (n : ℝ) * T.upperGeomVol * δ := by
  refine ⟨sub_nonneg.mpr (T.arithVolume_mono (le_add_of_nonneg_right hδ) (hfin (c + δ))), ?_⟩
  have hrhs : T.ennrealArithVolume c + ENNReal.ofReal ((n : ℝ) * T.upperGeomVol * δ) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfin c, ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono hrhs (T.ennrealArithVolume_add_le hn c hδ)
  have hnonneg : 0 ≤ (n : ℝ) * T.upperGeomVol * δ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) T.upperGeomVol_nonneg) hδ
  rw [ENNReal.toReal_add (hfin c) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hnonneg] at hreal
  exact sub_le_iff_le_add'.mpr hreal

/-- **Uniform Constant-Twist Lipschitz Inequality** on `ℝ`. -/
theorem abs_arithVolume_sub_le (hn : 1 ≤ n) (hfin : ∀ x : ℝ, T.ennrealArithVolume x ≠ ⊤)
    (c₁ c₂ : ℝ) :
    |T.arithVolume c₁ - T.arithVolume c₂| ≤ (n : ℝ) * T.upperGeomVol * |c₁ - c₂| := by
  rcases le_total c₂ c₁ with hc | hc
  · obtain ⟨hlo, hhi⟩ := T.arithVolume_add_sub_bounds hn hfin c₂ (sub_nonneg.mpr hc)
    rw [add_sub_cancel] at hlo hhi
    rwa [abs_of_nonneg hlo, abs_of_nonneg (sub_nonneg.mpr hc)]
  · obtain ⟨hlo, hhi⟩ := T.arithVolume_add_sub_bounds hn hfin c₁ (sub_nonneg.mpr hc)
    rw [add_sub_cancel] at hlo hhi
    rwa [abs_sub_comm, abs_of_nonneg hlo, abs_sub_comm c₁ c₂, abs_of_nonneg (sub_nonneg.mpr hc)]

/-- **Global `LipschitzWith` Continuity of Arithmetic Volume Under Constant Twists**. -/
theorem lipschitzWith_arithVolume (hn : 1 ≤ n) (hfin : ∀ x : ℝ, T.ennrealArithVolume x ≠ ⊤) :
    LipschitzWith ⟨(n : ℝ) * T.upperGeomVol, mul_nonneg (Nat.cast_nonneg n) T.upperGeomVol_nonneg⟩
      T.arithVolume :=
  LipschitzWith.of_dist_le_mul fun c₁ c₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    exact T.abs_arithVolume_sub_le hn hfin c₁ c₂

theorem continuous_arithVolume (hn : 1 ≤ n) (hfin : ∀ x : ℝ, T.ennrealArithVolume x ≠ ⊤) :
    Continuous T.arithVolume :=
  (T.lipschitzWith_arithVolume hn hfin).continuous

theorem abs_arithVolume_sub_le_of_tendsto_geomRank (hn : 1 ≤ n)
    (hfin : ∀ x : ℝ, T.ennrealArithVolume x ≠ ⊤) {v_geom : ℝ}
    (hv : Filter.Tendsto T.geomRankRatio Filter.atTop (nhds v_geom)) (c₁ c₂ : ℝ) :
    |T.arithVolume c₁ - T.arithVolume c₂| ≤ (n : ℝ) * v_geom * |c₁ - c₂| := by
  rw [← T.upperGeomVol_eq_of_tendsto hv]
  exact T.abs_arithVolume_sub_le hn hfin c₁ c₂

theorem lipschitzWith_arithVolume_of_tendsto_geomRank (hn : 1 ≤ n)
    (hfin : ∀ x : ℝ, T.ennrealArithVolume x ≠ ⊤) {v_geom : ℝ}
    (hv : Filter.Tendsto T.geomRankRatio Filter.atTop (nhds v_geom)) :
    LipschitzWith ⟨(n : ℝ) * v_geom, by
      rw [← T.upperGeomVol_eq_of_tendsto hv]
      exact mul_nonneg (Nat.cast_nonneg n) T.upperGeomVol_nonneg⟩ T.arithVolume :=
  LipschitzWith.of_dist_le_mul fun c₁ c₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    exact T.abs_arithVolume_sub_le_of_tendsto_geomRank hn hfin hv c₁ c₂

end MoriwakiShiftLipschitz
end ArithmeticSectionTower

/-! ### Part 4: Big-Cone Perturbation & Continuity Across Arithmetic Positivity Cones -/

section ConeContinuity

private lemma two_le_binomial_sum_aux {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) :
    2 ≤ (1 + α) ^ n + (1 - α) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hpow : (1 - α) ^ k ≤ (1 + α) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have hdiff : 0 ≤ α * ((1 + α) ^ k - (1 - α) ^ k) := mul_nonneg hα0 (sub_nonneg.mpr hpow)
    have hid : (1 + α) ^ (k + 1) + (1 - α) ^ (k + 1) =
        ((1 + α) ^ k + (1 - α) ^ k) + α * ((1 + α) ^ k - (1 - α) ^ k) := by
      simp only [pow_succ]
      ring
    linarith

private lemma one_add_pow_sub_one_le_aux {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) :
    (1 + α) ^ n - 1 ≤ 2 ^ n * (n : ℝ) * α := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 + α) * ((1 + α) ^ k - 1) ≤ 2 * (2 ^ k * (k : ℝ) * α) :=
      (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (one_le_pow₀ (by linarith)))).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))
    have h4 : α ≤ 2 ^ (k + 1) * α := le_mul_of_one_le_left hα0 (one_le_pow₀ (by norm_num))
    have hid : 2 * (2 ^ k * (k : ℝ) * α) + 2 ^ (k + 1) * α =
        2 ^ (k + 1) * ((k + 1 : ℕ) : ℝ) * α := by
      rw [pow_succ']
      push_cast
      ring
    have hstep : (1 + α) ^ (k + 1) - 1 = (1 + α) * ((1 + α) ^ k - 1) + α := by
      rw [pow_succ]
      ring
    linarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Interior Ball Sandwich Inequality** on an arithmetic positivity cone `C : PointedCone ℝ V`. -/
theorem arithCone_le_and_le_of_closedBall_subset (C : PointedCone ℝ V) {n : ℕ} {vol : V → ℝ}
    (hmono : ∀ ⦃x y : V⦄, y - x ∈ C → vol x ≤ vol y)
    (hhomog : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : V, vol (t • x) = t ^ n * vol x)
    {x : V} {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall x r ⊆ (C : Set V))
    {u : V} (hu : ‖u‖ ≤ r) :
    (1 - ‖u‖ / r) ^ n * vol x ≤ vol (x + u) ∧ vol (x + u) ≤ (1 + ‖u‖ / r) ^ n * vol x := by
  rcases eq_or_ne u 0 with rfl | hu_ne
  · simp
  · let t : ℝ := ‖u‖ / r
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have ht0 : 0 < t := div_pos hu_pos hr
    have ht1 : t ≤ 1 := (div_le_one hr).mpr hu
    have hnorm : ‖t⁻¹ • u‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
      dsimp only [t]
      rw [inv_div, div_mul_cancel₀ r hu_pos.ne']
    have hz_add : x + t⁻¹ • u ∈ C := hball <| by
      simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hnorm
    have hz_sub : x - t⁻¹ • u ∈ C := hball <| by
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hnorm
    have hlow : (x + u) - (1 - t) • x ∈ C := by
      have heq : t • (x + t⁻¹ • u) = (x + u) - (1 - t) • x := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, sub_smul, one_smul]
        abel
      exact heq ▸ C.smul_mem ht0.le hz_add
    have hhigh : (1 + t) • x - (x + u) ∈ C := by
      have heq : t • (x - t⁻¹ • u) = (1 + t) • x - (x + u) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, add_smul, one_smul]
        abel
      exact heq ▸ C.smul_mem ht0.le hz_sub
    exact ⟨hhomog (sub_nonneg.mpr ht1) x ▸ hmono hlow,
      hhomog (by linarith : 0 ≤ 1 + t) x ▸ hmono hhigh⟩

section InteriorCone
variable (C : PointedCone ℝ V) {n : ℕ} {vol : V → ℝ}
  (hnonneg : ∀ z, 0 ≤ vol z) (hmono : ∀ ⦃x y : V⦄, y - x ∈ C → vol x ≤ vol y)
  (hhomog : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x : V, vol (t • x) = t ^ n * vol x)

include hnonneg hmono hhomog in
theorem arithCone_abs_sub_le_of_closedBall_subset {x : V} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ (C : Set V)) {u : V} (hu : ‖u‖ ≤ r) :
    |vol (x + u) - vol x| ≤ (2 ^ n * (n : ℝ) * vol x / r) * ‖u‖ := by
  obtain ⟨hlow, hhigh⟩ := arithCone_le_and_le_of_closedBall_subset C hmono hhomog hr hball hu
  have h2 := two_le_binomial_sum_aux (div_nonneg (norm_nonneg u) hr.le) ((div_le_one hr).mpr hu) n
  have hsymm := mul_le_mul_of_nonneg_right
    (by linarith : 1 - (1 - ‖u‖ / r) ^ n ≤ (1 + ‖u‖ / r) ^ n - 1) (hnonneg x)
  have habs : |vol (x + u) - vol x| ≤ ((1 + ‖u‖ / r) ^ n - 1) * vol x :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hlin := one_add_pow_sub_one_le_aux (div_nonneg (norm_nonneg u) hr.le)
    ((div_le_one hr).mpr hu) n
  exact habs.trans ((mul_le_mul_of_nonneg_right hlin (hnonneg x)).trans_eq (by ring))

include hnonneg hmono hhomog in
/-- **Local Lipschitz Continuity Across the Arithmetic Big Cone** (`interior C`). -/
theorem locallyLipschitzOn_bigCone : LocallyLipschitzOn (interior (C : Set V)) vol := by
  intro x₀ hx₀
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  let r₁ : ℝ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  have hcball₁ : Metric.closedBall x₀ r₁ ⊆ (C : Set V) :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  let K_real : ℝ := 2 ^ n * (n : ℝ) * (2 ^ n * vol x₀) / (2 * r₁ / 3)
  have hK_nonneg : 0 ≤ K_real := by
    have := hnonneg x₀
    dsimp only [K_real]
    positivity
  refine ⟨⟨K_real, hK_nonneg⟩, Metric.closedBall x₀ (r₁ / 3),
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x₀ (by positivity)),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  rw [Metric.mem_closedBall] at hy hz
  have hy_sub : Metric.closedBall y (2 * r₁ / 3) ⊆ (C : Set V) := fun w hw ↦ hcball₁ <| by
    rw [Metric.mem_closedBall] at hw ⊢
    exact (dist_triangle w y x₀).trans (by linarith)
  have hzy_le : ‖z - y‖ ≤ 2 * r₁ / 3 := by
    rw [← dist_eq_norm, dist_comm y x₀] at *
    exact (dist_triangle z x₀ y).trans (by linarith)
  have hyx₀_le : ‖y - x₀‖ ≤ r₁ := by linarith [dist_eq_norm y x₀]
  have hVy : vol y ≤ 2 ^ n * vol x₀ := by
    have hup := (arithCone_le_and_le_of_closedBall_subset C hmono hhomog hr₁ hcball₁ hyx₀_le).2
    rw [add_sub_cancel] at hup
    exact hup.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith [(div_le_one hr₁).mpr hyx₀_le]) n) (hnonneg _))
  have hstep := arithCone_abs_sub_le_of_closedBall_subset C hnonneg hmono hhomog
    (by positivity : 0 < 2 * r₁ / 3) hy_sub hzy_le
  rw [add_sub_cancel] at hstep
  change dist (vol y) (vol z) ≤ K_real * dist y z
  rw [Real.dist_eq, abs_sub_comm, dist_eq_norm, norm_sub_rev y z]
  refine hstep.trans ?_
  dsimp only [K_real]
  gcongr

include hnonneg hmono hhomog in
theorem continuousOn_bigCone : ContinuousOn vol (interior (C : Set V)) :=
  (locallyLipschitzOn_bigCone C hnonneg hmono hhomog).continuousOn

include hnonneg hmono hhomog in
/-- **Fujita / Perturbation Continuity on the Arithmetic Big Cone**. -/
theorem tendsto_right_perturbation_of_mem_interior {x : V} (hx : x ∈ interior (C : Set V))
    (a : V) : Filter.Tendsto (fun ε : ℝ ↦ vol (x + ε • a)) (𝓝[>] 0) (𝓝 (vol x)) := by
  have hcontAt := (continuousOn_bigCone C hnonneg hmono hhomog).continuousAt
    (isOpen_interior.mem_nhds hx)
  have hpath : Continuous (fun ε : ℝ ↦ x + ε • a) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (hcontAt.tendsto.comp (by simpa using hpath.tendsto 0)).mono_left nhdsWithin_le_nhds

end InteriorCone

section TwistSlice
variable (C : PointedCone ℝ V) {n : ℕ} {vol : V → ℝ}
  (hmono : ∀ ⦃x y : V⦄, y - x ∈ C → vol x ≤ vol y)
  {τ : V} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
  (hball : Metric.closedBall τ r ⊆ (C : Set V))
  (hslice : ∀ (ξ : V) (δ : ℝ), 0 ≤ δ → vol (ξ + δ • τ) - vol ξ ≤ M * δ * (‖ξ‖ + δ) ^ (n - 1))

include hmono hr hM hball hslice in
/-- **Global Polynomial Lipschitz Estimate from Constant-Twist / Ample Slice Bounds**. -/
theorem abs_sub_le_of_twist_slice {ξ ξ' : V} {R : ℝ} (hR : max ‖ξ‖ ‖ξ'‖ ≤ R) :
    |vol ξ - vol ξ'| ≤ (M / r) * (R + 2 * R / r) ^ (n - 1) * ‖ξ - ξ'‖ := by
  have one_side {x y : V} (hxyR : max ‖x‖ ‖y‖ ≤ R) :
      vol y - vol x ≤ (M / r) * (R + 2 * R / r) ^ (n - 1) * ‖x - y‖ := by
    have hxR : ‖x‖ ≤ R := (le_max_left ‖x‖ ‖y‖).trans hxyR
    have hyR : ‖y‖ ≤ R := (le_max_right ‖x‖ ‖y‖).trans hxyR
    have hR0 : 0 ≤ R := (norm_nonneg x).trans hxR
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · have hnorm_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
      let t : ℝ := ‖x - y‖ / r
      have ht_pos : 0 < t := div_pos hnorm_pos hr
      have hsn : ‖t⁻¹ • (y - x)‖ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), norm_sub_rev]
        dsimp only [t]
        rw [inv_div, div_mul_cancel₀ r hnorm_pos.ne']
      have hz : τ - t⁻¹ • (y - x) ∈ C := hball <| by
        simpa only [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hsn
      have hmem : (x + t • τ) - y ∈ C := by
        have heq : t • (τ - t⁻¹ • (y - x)) = (x + t • τ) - y := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
          abel
        exact heq ▸ C.smul_mem ht_pos.le hz
      have ht_bound : t ≤ 2 * R / r :=
        div_le_div_of_nonneg_right ((norm_sub_le x y).trans (by linarith)) hr.le
      refine (sub_le_sub_right (hmono hmem) (vol x)).trans ((hslice x t ht_pos.le).trans ?_)
      refine (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add hxR ht_bound) (n - 1))
        (mul_nonneg hM ht_pos.le)).trans_eq ?_
      dsimp only [t]
      ring
  rw [abs_sub_le_iff]
  exact ⟨norm_sub_rev ξ ξ' ▸ one_side (max_comm ‖ξ'‖ ‖ξ‖ ▸ hR), one_side hR⟩

include hmono hr hM hball hslice in
theorem lipschitzOnWith_closedBall_of_twist_slice {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith ⟨(M / r) * (R + 2 * R / r) ^ (n - 1), by positivity⟩ vol
      (Metric.closedBall 0 R) :=
  LipschitzOnWith.of_dist_le_mul fun ξ hξ ξ' hξ' ↦ by
    change dist (vol ξ) (vol ξ') ≤ ((M / r) * (R + 2 * R / r) ^ (n - 1)) * dist ξ ξ'
    rw [Real.dist_eq, dist_eq_norm]
    refine abs_sub_le_of_twist_slice C hmono hr hM hball hslice (max_le ?_ ?_)
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hξ
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hξ'

include hmono hr hM hball hslice in
theorem locallyLipschitz_of_twist_slice : LocallyLipschitz vol := fun x ↦
  ⟨_, Metric.closedBall 0 (‖x‖ + 1),
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball]))
      Metric.ball_subset_closedBall,
    lipschitzOnWith_closedBall_of_twist_slice C hmono hr hM hball hslice (by positivity)⟩

include hmono hr hM hball hslice in
/-- **Moriwaki's Global Continuity Theorem** on `V`. -/
theorem continuous_of_twist_slice : Continuous vol :=
  (locallyLipschitz_of_twist_slice C hmono hr hM hball hslice).continuous

include hmono hr hM hball hslice in
theorem continuousOn_pseudoEffective_of_twist_slice : ContinuousOn vol (C : Set V) :=
  (continuous_of_twist_slice C hmono hr hM hball hslice).continuousOn

include hmono hr hM hball hslice in
theorem tendsto_perturbation_of_twist_slice (x a : V) :
    Filter.Tendsto (fun ε : ℝ ↦ vol (x + ε • a)) (𝓝[>] 0) (𝓝 (vol x)) := by
  have hcont := continuous_of_twist_slice C hmono hr hM hball hslice
  have hpath : Continuous (fun ε : ℝ ↦ x + ε • a) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (hcont.continuousAt.tendsto.comp (by simpa using hpath.tendsto 0)).mono_left
    nhdsWithin_le_nhds

include hmono hr hM hball hslice in
theorem eq_zero_of_mem_frontier_of_twist_slice (hvan : ∀ x, x ∉ (C : Set V) → vol x = 0)
    {z : V} (hz : z ∈ frontier (C : Set V)) : vol z = 0 := by
  rw [frontier_eq_closure_inter_closure] at hz
  exact (Set.EqOn.closure (fun x hx ↦ hvan x hx)
    (continuous_of_twist_slice C hmono hr hM hball hslice) continuous_const) hz.2

end TwistSlice
end ConeContinuity

/-! ### Part 5: Concrete Ground Producers and Sharpness of the Moriwaki Constant -/

section GroundProducersAndSharpness

private lemma int_abs_le_iff_mem_Icc_aux {B : ℝ} (hB : 0 ≤ B) (k : ℤ) :
    |(k : ℝ)| ≤ B ↔ k ∈ Finset.Icc (-(Nat.floor B : ℤ)) (Nat.floor B : ℤ) := by
  rw [Finset.mem_Icc, ← abs_le, ← Int.cast_abs]
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (abs_nonneg k)
    rw [ha] at hk ⊢
    exact_mod_cast Nat.le_floor (by exact_mod_cast hk : (a : ℝ) ≤ B)
  · exact (by exact_mod_cast hk : ((|k| : ℤ) : ℝ) ≤ (Nat.floor B : ℝ)).trans (Nat.floor_le hB)

/-- Finiteness of $\{k \in \mathbb{Z} : |k| \le R\}$ for all `R : ℝ`. -/
theorem finite_int_abs_le (R : ℝ) : {k : ℤ | |(k : ℝ)| ≤ R}.Finite := by
  by_cases hR : 0 ≤ R
  · exact (Finset.finite_toSet (Finset.Icc (-(Nat.floor R : ℤ)) (Nat.floor R : ℤ))).subset
      fun k hk ↦ Finset.mem_coe.mpr ((int_abs_le_iff_mem_Icc_aux hR k).mp hk)
  · exact Set.finite_empty.subset fun k hk ↦ by
      have hk' : |(k : ℝ)| ≤ R := hk
      linarith [abs_nonneg (k : ℝ)]

/-- Exact cardinality `# {k : ℤ | |k| ≤ B} = 2 * ⌊B⌋₊ + 1` for `0 ≤ B`. -/
theorem natCard_int_abs_le {B : ℝ} (hB : 0 ≤ B) :
    Nat.card {k : ℤ | |(k : ℝ)| ≤ B} = 2 * Nat.floor B + 1 := by
  have heq : {k : ℤ | |(k : ℝ)| ≤ B} =
      (Finset.Icc (-(Nat.floor B : ℤ)) (Nat.floor B : ℤ) : Set ℤ) :=
    Set.ext fun k ↦ ⟨fun hk ↦ Finset.mem_coe.mpr ((int_abs_le_iff_mem_Icc_aux hB k).mp hk),
      fun hk ↦ (int_abs_le_iff_mem_Icc_aux hB k).mpr (Finset.mem_coe.mp hk)⟩
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset, Int.card_Icc]
  omega

/-- Two-sided logarithmic bounds for `2 * ⌊e^x⌋₊ + 1` when `0 ≤ x`. -/
theorem log_two_mul_floor_exp_bounds {x : ℝ} (hx : 0 ≤ x) :
    x ≤ Real.log ((2 * Nat.floor (Real.exp x) + 1 : ℕ) : ℝ) ∧
      Real.log ((2 * Nat.floor (Real.exp x) + 1 : ℕ) : ℝ) ≤ x + Real.log 3 := by
  have hexp_ge : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have hfl1 : (1 : ℝ) ≤ (Nat.floor (Real.exp x) : ℝ) := by
    exact_mod_cast Nat.le_floor (by exact_mod_cast hexp_ge)
  have hlt := (Nat.lt_floor_add_one (Real.exp x)).le
  have hfl_le := Nat.floor_le (Real.exp_pos x).le
  have hgt : Real.exp x ≤ ((2 * Nat.floor (Real.exp x) + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hle3 : ((2 * Nat.floor (Real.exp x) + 1 : ℕ) : ℝ) ≤ 3 * Real.exp x := by
    push_cast
    linarith
  have hlog_lo := Real.log_le_log (Real.exp_pos x) hgt
  have hlog_hi := Real.log_le_log (by positivity) hle3
  rw [Real.log_exp] at hlog_lo
  rw [Real.log_mul (by norm_num) (Real.exp_pos x).ne', Real.log_exp] at hlog_hi
  exact ⟨hlog_lo, by linarith⟩

/-- Limit $\lim_{m \to \infty} \log(2 \lfloor e^{m c} \rfloor_+ + 1) / m = \max(c, 0)$. -/
theorem tendsto_log_two_mul_floor_exp_add_one_div (c : ℝ) :
    Filter.Tendsto
      (fun m : ℕ ↦ Real.log ((2 * Nat.floor (Real.exp ((m : ℝ) * c)) + 1 : ℕ) : ℝ) / (m : ℝ))
      Filter.atTop (nhds (max c 0)) := by
  rcases lt_or_ge c 0 with hc | hc
  · rw [max_eq_right hc.le]
    refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    dsimp only
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hm_pos hc))]
    simp
  · rw [max_eq_left hc]
    have h0 : Filter.Tendsto (fun m : ℕ ↦ Real.log 3 / (m : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_nat_real_atTop.const_mul (Real.log 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add h0)
      ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
      ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      exact (le_div_iff₀ hm_pos).mpr
        (by linarith [(log_two_mul_floor_exp_bounds (mul_nonneg (Nat.cast_nonneg m) hc)).1])
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hhi := div_le_div_of_nonneg_right
        (log_two_mul_floor_exp_bounds (mul_nonneg (Nat.cast_nonneg m) hc)).2 hm_pos.le
      have hsplit : ((m : ℝ) * c + Real.log 3) / (m : ℝ) = c + Real.log 3 / (m : ℝ) := by
        field_simp [hm_pos.ne']
      linarith

/-- Weighted $\mathbb{R}_{\ge 0}$-sup-norm on `Fin k → ℤ`. -/
def weightedSupNNNorm {k : ℕ} (w : Fin k → ℝ≥0) (s : Fin k → ℤ) : ℝ≥0 :=
  Finset.univ.sup fun i : Fin k ↦ w i * ‖s i‖₊

/-- Weighted additive coordinate embedding `(Fin k → ℤ) →+ (Fin k → ℝ)`. -/
def weightedCoordHom {k : ℕ} (w : Fin k → ℝ≥0) : (Fin k → ℤ) →+ (Fin k → ℝ) where
  toFun s i := (w i : ℝ) * (s i : ℝ)
  map_zero' := funext fun _ ↦ by simp
  map_add' s t := funext fun _ ↦ by simp [mul_add]

theorem weightedSupNNNorm_le_iff {k : ℕ} {w : Fin k → ℝ≥0} {s : Fin k → ℤ} {B : ℝ} (hB : 0 ≤ B) :
    (weightedSupNNNorm w s : ℝ) ≤ B ↔ ∀ i : Fin k, (w i : ℝ) * |(s i : ℝ)| ≤ B := by
  let B₀ : ℝ≥0 := ⟨B, hB⟩
  nth_rw 1 [show B = (B₀ : ℝ) from rfl]
  rw [NNReal.coe_le_coe, weightedSupNNNorm, Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi : ((w i * ‖s i‖₊ : ℝ≥0) : ℝ) ≤ B := h i (Finset.mem_univ i)
    simpa [NNReal.coe_mul, coe_nnNorm, Int.norm_eq_abs] using hi
  · have hi' : ((w i * ‖s i‖₊ : ℝ≥0) : ℝ) ≤ B := by
      simpa [NNReal.coe_mul, coe_nnNorm, Int.norm_eq_abs] using h i
    exact hi'

/-- Graded weighted-box lattice section tower on `Fin (r m) → ℤ`. -/
noncomputable def weightedBoxTower (n : ℕ) (r : ℕ → ℕ) (w : ∀ m, Fin (r m) → ℝ≥0)
    (hw_pos : ∀ m i, 0 < w m i)
    (hbdd : BddAbove (Set.range fun m : ℕ ↦
      (r m : ℝ) * ((n - 1).factorial : ℝ) / (m : ℝ) ^ (n - 1))) :
    ArithmeticSectionTower n (fun m ↦ Fin (r m) → ℤ) where
  archNorm m s := (weightedSupNNNorm (w m) s : ℝ)
  rank := r
  coord m := weightedCoordHom (w m)
  distortion _ := 1
  archNorm_zero m := by simp [weightedSupNNNorm]
  archNorm_nonneg _ _ := NNReal.coe_nonneg _
  archNorm_neg m s := by simp [weightedSupNNNorm]
  archNorm_add_le m s t := by
    rw [← NNReal.coe_add, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    have htri : w m i * ‖(s + t) i‖₊ ≤ w m i * ‖s i‖₊ + w m i * ‖t i‖₊ := by
      rw [← mul_add, Pi.add_apply]
      gcongr
      exact nnNorm_add_le _ _
    exact htri.trans (add_le_add
      (Finset.le_sup (f := fun j ↦ w m j * ‖s j‖₊) (Finset.mem_univ i))
      (Finset.le_sup (f := fun j ↦ w m j * ‖t j‖₊) (Finset.mem_univ i)))
  finite_smallSections m R := by
    by_cases hR : 0 ≤ R
    · refine (Set.Finite.pi fun i : Fin (r m) ↦
        finite_int_abs_le (R / (w m i : ℝ))).subset fun s hs i _ ↦ ?_
      have hi := (weightedSupNNNorm_le_iff hR).mp hs i
      exact (le_div_iff₀ (NNReal.coe_pos.mpr (hw_pos m i))).mpr (by linarith)
    · exact Set.finite_empty.subset fun s hs ↦ by
        have hs' : (weightedSupNNNorm (w m) s : ℝ) ≤ R := hs
        linarith [NNReal.coe_nonneg (weightedSupNNNorm (w m) s)]
  one_le_distortion _ := le_rfl
  abs_coord_le m s i := by
    change |(w m i : ℝ) * (s i : ℝ)| ≤ (weightedSupNNNorm (w m) s : ℝ)
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact (weightedSupNNNorm_le_iff (NNReal.coe_nonneg _)).mp le_rfl i
  archNorm_le_of_abs_coord_le m s {B} hB hcoord := by
    rw [one_mul, weightedSupNNNorm_le_iff hB]
    intro i
    have hi : |(w m i : ℝ) * (s i : ℝ)| ≤ B := hcoord i
    rwa [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)] at hi
  tendsto_distortion := by simp [Real.log_one]
  bddAbove_geomRank := hbdd

private lemma natCard_smallSections_weightedBoxTower_aux {n : ℕ} {r : ℕ → ℕ}
    {w : ∀ m, Fin (r m) → ℝ≥0} {hw_pos : ∀ m i, 0 < w m i}
    {hbdd : BddAbove (Set.range fun m : ℕ ↦
      (r m : ℝ) * ((n - 1).factorial : ℝ) / (m : ℝ) ^ (n - 1))}
    (m : ℕ) (c : ℝ) :
    Nat.card ((weightedBoxTower n r w hw_pos hbdd).smallSections m c) =
      ∏ i : Fin (r m), (2 * Nat.floor (Real.exp ((m : ℝ) * c) / (w m i : ℝ)) + 1) := by
  let S_i : Fin (r m) → Set ℤ := fun i ↦
    {k : ℤ | |(k : ℝ)| ≤ Real.exp ((m : ℝ) * c) / (w m i : ℝ)}
  have hpi : (weightedBoxTower n r w hw_pos hbdd).smallSections m c = Set.univ.pi S_i := by
    ext s
    change (weightedSupNNNorm (w m) s : ℝ) ≤ Real.exp ((m : ℝ) * c) ↔ _
    rw [weightedSupNNNorm_le_iff (Real.exp_pos _).le, Set.mem_univ_pi]
    exact ⟨fun h i ↦ (le_div_iff₀ (NNReal.coe_pos.mpr (hw_pos m i))).mpr (by linarith [h i]),
      fun h i ↦ by linarith [(le_div_iff₀ (NNReal.coe_pos.mpr (hw_pos m i))).mp (h i)]⟩
  let e : Set.univ.pi S_i ≃ ∀ i : Fin (r m), S_i i :=
    ⟨fun s i ↦ ⟨s.1 i, s.2 i (Set.mem_univ i)⟩, fun f ↦ ⟨fun i ↦ (f i).1, fun i _ ↦ (f i).2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hpi, Nat.card_congr e, Nat.card_pi]
  exact Finset.prod_congr rfl fun _ _ ↦
    natCard_int_abs_le (div_nonneg (Real.exp_pos _).le (NNReal.coe_nonneg _))

/-- **Ground Producer 1 (`specZSectionTower`)**: $n = 1$ tower $M_m = \mathbb{Z}$. -/
noncomputable def specZSectionTower : ArithmeticSectionTower 1 (fun _ ↦ ℤ) where
  archNorm _ k := |(k : ℝ)|
  rank _ := 1
  coord _ :=
    { toFun := fun k _ ↦ (k : ℝ)
      map_zero' := funext fun _ ↦ Int.cast_zero (R := ℝ)
      map_add' := fun a b ↦ funext fun _ ↦ Int.cast_add (R := ℝ) a b }
  distortion _ := 1
  archNorm_zero _ := by simp
  archNorm_nonneg _ k := abs_nonneg (k : ℝ)
  archNorm_neg _ _ := by simp
  archNorm_add_le _ a b := (Int.cast_add (R := ℝ) a b).symm ▸ abs_add_le (a : ℝ) (b : ℝ)
  finite_smallSections _ R := finite_int_abs_le R
  one_le_distortion _ := le_rfl
  abs_coord_le _ _ _ := le_rfl
  archNorm_le_of_abs_coord_le _ _ {B} _ hcoord := (one_mul B).symm ▸ hcoord 0
  tendsto_distortion := by simp [Real.log_one]
  bddAbove_geomRank := ⟨1, fun _ ⟨_, h⟩ ↦ h ▸ by simp⟩

@[scoped simp]
theorem archNorm_specZSectionTower (m : ℕ) (k : ℤ) :
    specZSectionTower.archNorm m k = |(k : ℝ)| := rfl

theorem natCard_smallSections_specZ (m : ℕ) (c : ℝ) :
    Nat.card (specZSectionTower.smallSections m c) =
      2 * Nat.floor (Real.exp ((m : ℝ) * c)) + 1 :=
  natCard_int_abs_le (Real.exp_pos _).le

@[scoped simp]
theorem upperGeomVol_specZ : specZSectionTower.upperGeomVol = 1 := by
  refine specZSectionTower.upperGeomVol_eq_of_tendsto ?_
  rw [show specZSectionTower.geomRankRatio = fun _ : ℕ ↦ (1 : ℝ) by
    ext m
    simp [ArithmeticSectionTower.geomRankRatio, specZSectionTower]]
  exact tendsto_const_nhds

/-- Exact arithmetic volume $\widehat{\mathrm{vol}}(c) = \max(c, 0)$ of `specZSectionTower`. -/
theorem arithVolume_specZ (c : ℝ) : specZSectionTower.arithVolume c = max c 0 :=
  (specZSectionTower.arithVolume_eq_of_tendsto <|
    (tendsto_log_two_mul_floor_exp_add_one_div c).congr' <| Filter.Eventually.of_forall fun m ↦ by
      dsimp only
      rw [ArithmeticSectionTower.arithH0, natCard_smallSections_specZ]
      simp).2

theorem arithVolume_tensorPower_specZ (p : ℕ) (hp : 1 ≤ p) (c : ℝ) :
    (specZSectionTower.tensorPower p hp).arithVolume ((p : ℝ) * c) =
      (p : ℝ) * specZSectionTower.arithVolume c := by
  have hshift : specZSectionTower.ennrealArithVolume c = 0 ∨
      ∃ N₀ : ℕ, ∀ m : ℕ, ∀ r ≥ N₀,
        Nat.card (specZSectionTower.smallSections m c) ≤
          Nat.card (specZSectionTower.smallSections (m + r) c) := by
    rcases lt_or_ge c 0 with hc | hc
    · left
      exact specZSectionTower.ennrealArithVolume_eq_zero_of_lt_floor (γ := 0) hc fun m _ s hs ↦ by
        simp only [specZSectionTower, mul_zero, Real.exp_zero]
        have hs_real : (1 : ℝ) ≤ ((|s| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs hs
        rwa [Int.cast_abs] at hs_real
    · right
      refine ⟨0, fun m r _ ↦ ?_⟩
      rw [natCard_smallSections_specZ, natCard_smallSections_specZ]
      have hle_mr : (m : ℝ) ≤ ((m + r : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right m r)
      have hfl := Nat.floor_le_floor (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle_mr hc))
      omega
  simpa using specZSectionTower.arithVolume_tensorPower_eq p hp c hshift

/-- Non-differentiability of `specZSectionTower.arithVolume` at `c = 0`. -/
theorem not_differentiableAt_arithVolume_specZ_zero :
    ¬ DifferentiableAt ℝ specZSectionTower.arithVolume 0 := by
  intro hdiff
  rw [funext arithVolume_specZ] at hdiff
  have hright : HasDerivWithinAt (fun c : ℝ ↦ max c 0) 1 (Set.Ici 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun _ hx ↦ max_eq_left hx) (max_eq_left le_rfl)
  have hleft : HasDerivWithinAt (fun c : ℝ ↦ max c 0) 0 (Set.Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun _ hx ↦ max_eq_right hx) (max_eq_right le_rfl)
  have hd_pos := uniqueDiffOn_Ici 0 0 (Set.mem_Ici.mpr le_rfl)
  have hd_neg := uniqueDiffOn_Iic 0 0 (Set.mem_Iic.mpr le_rfl)
  linarith [hright.derivWithin hd_pos, hdiff.hasDerivAt.hasDerivWithinAt.derivWithin hd_pos,
    hleft.derivWithin hd_neg, hdiff.hasDerivAt.hasDerivWithinAt.derivWithin hd_neg]

theorem not_lipschitzWith_specZ_of_lt_one {K : ℝ≥0} (hK : (K : ℝ) < 1) :
    ¬ LipschitzWith K specZSectionTower.arithVolume := fun hlip ↦ by
  have hd := hlip.dist_le_mul 1 0
  rw [Real.dist_eq, Real.dist_eq, arithVolume_specZ, arithVolume_specZ] at hd
  norm_num at hd
  linarith [show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast hd]

/-- **Ground Producer 2 (`mahlerBoxTower`)**: $n = 2$ Mahler box tower $M_m = \mathbb{Z}^{m + 1}$
with inhomogeneous coordinate weights $(0, \alpha, 2\alpha, \dots, m\alpha)$. -/
noncomputable def mahlerBoxTower (α : ℝ) (_hα : 0 ≤ α) :
    ArithmeticSectionTower 2 (fun m ↦ Fin (m + 1) → ℤ) :=
  weightedBoxTower 2 (fun m ↦ m + 1)
    (fun _ j ↦ ⟨Real.exp (-(j.1 : ℝ) * α), (Real.exp_pos _).le⟩)
    (fun _ _ ↦ Real.exp_pos _)
    ⟨2, by
      rintro _ ⟨m, rfl⟩
      by_cases hm : m = 0
      · subst hm
        norm_num
      · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
        simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
        rw [div_le_iff₀ hm_pos]
        push_cast
        linarith⟩

theorem natCard_smallSections_mahlerBox (α : ℝ) (hα : 0 ≤ α) (m : ℕ) (c : ℝ) :
    Nat.card ((mahlerBoxTower α hα).smallSections m c) =
      ∏ j : Fin (m + 1), (2 * Nat.floor (Real.exp ((m : ℝ) * c + (j.1 : ℝ) * α)) + 1) := by
  refine (natCard_smallSections_weightedBoxTower_aux m c).trans (Finset.prod_congr rfl fun j _ ↦ ?_)
  change 2 * Nat.floor (Real.exp ((m : ℝ) * c) / Real.exp (-(j.1 : ℝ) * α)) + 1 = _
  rw [← Real.exp_sub, show (m : ℝ) * c - -(j.1 : ℝ) * α = (m : ℝ) * c + (j.1 : ℝ) * α by ring]

theorem arithH0_mahlerBox (α : ℝ) (hα : 0 ≤ α) (m : ℕ) (c : ℝ) :
    (mahlerBoxTower α hα).arithH0 m c =
      ∑ j : Fin (m + 1),
        Real.log ((2 * Nat.floor (Real.exp ((m : ℝ) * c + (j.1 : ℝ) * α)) + 1 : ℕ) : ℝ) := by
  rw [ArithmeticSectionTower.arithH0, natCard_smallSections_mahlerBox, Nat.cast_prod,
    Real.log_prod fun _ _ ↦ by positivity]

theorem tendsto_geomRankRatio_mahlerBox (α : ℝ) (hα : 0 ≤ α) :
    Filter.Tendsto (mahlerBoxTower α hα).geomRankRatio Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun m : ℕ ↦ 1 + 1 / (m : ℝ)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add tendsto_inv_nat_real_atTop
  refine h0.congr' ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  dsimp only [ArithmeticSectionTower.geomRankRatio, mahlerBoxTower, weightedBoxTower]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
  push_cast
  field_simp [hm_ne]

@[scoped simp]
theorem upperGeomVol_mahlerBox (α : ℝ) (hα : 0 ≤ α) :
    (mahlerBoxTower α hα).upperGeomVol = 1 :=
  (mahlerBoxTower α hα).upperGeomVol_eq_of_tendsto (tendsto_geomRankRatio_mahlerBox α hα)

theorem arithVolume_mahlerBox_of_lt_neg (α : ℝ) (hα : 0 ≤ α) {c : ℝ} (hc : c < -α) :
    (mahlerBoxTower α hα).arithVolume c = 0 := by
  refine (mahlerBoxTower α hα).arithVolume_eq_zero_of_lt_floor (γ := -α) hc fun m _ s hs ↦ ?_
  have hex : ∃ j : Fin (m + 1), s j ≠ 0 := by
    by_contra! hall
    exact hs (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hj_le : (j.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.2
  have hexp_le : Real.exp ((m : ℝ) * (-α)) ≤ Real.exp (-(j.1 : ℝ) * α) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have habs_one : (1 : ℝ) ≤ |(s j : ℝ)| := by
    have h2 : (1 : ℝ) ≤ ((|s j| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs hj
    rwa [Int.cast_abs] at h2
  have hcoord := (mahlerBoxTower α hα).abs_coord_le m s j
  change |Real.exp (-(j.1 : ℝ) * α) * (s j : ℝ)| ≤ (mahlerBoxTower α hα).archNorm m s at hcoord
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hcoord
  exact (hexp_le.trans (le_mul_of_one_le_right (Real.exp_pos _).le habs_one)).trans hcoord

/-- Exact arithmetic volume `2 * max c 0` of `mahlerBoxTower 0` at $\alpha = 0$. -/
theorem arithVolume_mahlerBox_zero (c : ℝ) :
    (mahlerBoxTower 0 le_rfl).arithVolume c = 2 * max c 0 := by
  refine ((mahlerBoxTower 0 le_rfl).arithVolume_eq_of_tendsto ?_).2
  have hlim : Filter.Tendsto (fun m : ℕ ↦ 2 * (mahlerBoxTower 0 le_rfl).geomRankRatio m *
      (Real.log ((2 * Nat.floor (Real.exp ((m : ℝ) * c)) + 1 : ℕ) : ℝ) / (m : ℝ)))
      Filter.atTop (nhds (2 * max c 0)) := by
    simpa using ((tendsto_geomRankRatio_mahlerBox 0 le_rfl).const_mul 2).mul
      (tendsto_log_two_mul_floor_exp_add_one_div c)
  refine hlim.congr' ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  dsimp only
  rw [arithH0_mahlerBox]
  have hgr : (mahlerBoxTower 0 le_rfl).geomRankRatio m = ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
    dsimp only [ArithmeticSectionTower.geomRankRatio, mahlerBoxTower, weightedBoxTower]
    simp
  rw [hgr]
  simp only [mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hm_ne]

theorem not_lipschitzWith_mahlerBox_zero_of_lt_two {K : ℝ≥0} (hK : (K : ℝ) < 2) :
    ¬ LipschitzWith K (mahlerBoxTower 0 le_rfl).arithVolume := fun hlip ↦ by
  have hd := hlip.dist_le_mul 1 0
  rw [Real.dist_eq, Real.dist_eq, arithVolume_mahlerBox_zero, arithVolume_mahlerBox_zero] at hd
  norm_num at hd
  linarith [show (2 : ℝ) ≤ (K : ℝ) by exact_mod_cast hd]

/-- **Ground Producer 3 (`powerRankBoxTower`)**: box tower $M_m = \mathbb{Z}^{m^{n - 1}}$. -/
noncomputable def powerRankBoxTower (n : ℕ) :
    ArithmeticSectionTower n (fun m ↦ Fin (m ^ (n - 1)) → ℤ) :=
  weightedBoxTower n (fun m ↦ m ^ (n - 1)) (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    ⟨((n - 1).factorial : ℝ), by
      rintro _ ⟨m, rfl⟩
      dsimp only
      by_cases hm : m = 0
      · subst hm
        by_cases hn1 : n - 1 = 0
        · simp [hn1]
        · rw [zero_pow hn1, Nat.cast_zero, zero_mul, zero_div]
          positivity
      · push_cast
        exact le_of_eq (mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm)))⟩

theorem upperGeomVol_powerRankBoxTower {n : ℕ} (_hn : 1 ≤ n) :
    (powerRankBoxTower n).upperGeomVol = ((n - 1).factorial : ℝ) := by
  refine (powerRankBoxTower n).upperGeomVol_eq_of_tendsto ?_
  refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  dsimp only [ArithmeticSectionTower.geomRankRatio, powerRankBoxTower, weightedBoxTower]
  have hpow_ne : (m : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by positivity)
  rw [Nat.cast_pow, mul_div_cancel_left₀ _ hpow_ne]

theorem arithVolume_powerRankBoxTower {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    (powerRankBoxTower n).arithVolume c = (n.factorial : ℝ) * max c 0 := by
  refine ((powerRankBoxTower n).arithVolume_eq_of_tendsto ?_).2
  have hbase := (tendsto_log_two_mul_floor_exp_add_one_div c).const_mul (n.factorial : ℝ)
  refine hbase.congr' ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  dsimp only
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hcard : Nat.card ((powerRankBoxTower n).smallSections m c) =
      (2 * Nat.floor (Real.exp ((m : ℝ) * c)) + 1) ^ (m ^ (n - 1)) := by
    refine (natCard_smallSections_weightedBoxTower_aux m c).trans ?_
    simp [Finset.prod_const]
  rw [ArithmeticSectionTower.arithH0, hcard, Nat.cast_pow, Real.log_pow]
  have hpow_eq : (m : ℝ) ^ n = (m : ℝ) ^ (n - 1) * (m : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hpow_eq, Nat.cast_pow]
  have hmp_ne : (m : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hm_pos.ne'
  field_simp [hm_pos.ne', hmp_ne]

/-- **All-Dimension Sharpness of Moriwaki's Constant-Twist Lipschitz Constant**. -/
theorem not_lipschitzWith_lt_dim_mul_upperGeomVol {n : ℕ} (hn : 1 ≤ n) {K : ℝ≥0}
    (hK : (K : ℝ) < (n : ℝ) * (powerRankBoxTower n).upperGeomVol) :
    ¬ LipschitzWith K (powerRankBoxTower n).arithVolume := by
  intro hlip
  rw [upperGeomVol_powerRankBoxTower hn] at hK
  have hfac : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (Nat.ne_zero_of_lt hn)
  rw [hfac] at hK
  have hd := hlip.dist_le_mul 1 0
  rw [Real.dist_eq, Real.dist_eq, arithVolume_powerRankBoxTower hn 1,
    arithVolume_powerRankBoxTower hn 0] at hd
  have hfac_pos : (0 : ℝ) ≤ (n.factorial : ℝ) := Nat.cast_nonneg _
  rw [max_eq_left zero_le_one, max_self, mul_one, mul_zero, sub_zero, abs_of_nonneg hfac_pos,
    show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at hd
  linarith

end GroundProducersAndSharpness

end AlgebraicGeometry.Arakelov
