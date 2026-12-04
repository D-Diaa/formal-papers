module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Subadditive

/-!
# Subadditive Functionals, Lipschitz Regularity, Sublinear Fill-In, and Hille–Phillips Nonnegativity

This module develops general analytical and algebraic infrastructure for subadditive real-valued
functionals on additive monoids, abelian groups, and real normed spaces, building directly on
Mathlib's `Subadditive`:

1. **Convex-cone closure and difference-quotient Lipschitz regularity**: closure of `Subadditive`
   under zero, addition, nonnegative scalar multiplication, pointwise maxima, and additive
   homomorphism pullbacks; global Lipschitz bounds propagated from small-ball or punctured-ball
   linear bounds and punctured `EReal` or `ℝ` upper limits; and midpoint sandwich transfers.
2. **Sublinear gauges and subgroup fill-in**: positively homogeneous subadditive gauges
   (`Subadditive.IsSublinear`), norm and absolute-value instances, nontrivial separation witnesses,
   subgroup infimal-convolution fill-in (`Subadditive.sublinearFillIn`), global subadditivity,
   periodicity, subgroup agreement, and the strict gap profile
   (`Subadditive.fillInCounterexampleFun`).
3. **Quasi-periodic detrending and Hille–Phillips nonnegativity**: quasi-periodic real-valued maps
   (`Function.IsQuasiPeriodicWith`, `Function.IsQuasiPeriodic`), linear detrending equivalences on
   `ℝ` and `I → ℝ`, and global nonnegativity of bounded-below or continuous periodic subadditive
   functions on monoids, `ℝ`, `Fin n → ℝ`, and `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `subadditive_iff`, `Subadditive.zero`, `Subadditive.add`, `Subadditive.smul_of_nonneg`,
  `Subadditive.max`, `Subadditive.comp_map_add`, `Subadditive.comp_addHom`,
  `Subadditive.comp_addMonoidHom`: convex-cone closure for `Subadditive`.
* `Subadditive.abs_sub_le_of_ball_bound`, `Subadditive.abs_sub_le_of_punctured_ball_bound`,
  `Subadditive.lipschitzWith_of_local_linear_bound`,
  `Subadditive.lipschitzWith_of_ereal_limsup_le`, `Subadditive.lipschitzWith_of_limsup_le`,
  `Subadditive.lipschitzWith_of_subadditive_midpoint_left`,
  `Subadditive.lipschitzWith_of_subadditive_midpoint_right`: Lipschitz regularity and midpoint
  transfers.
* `Subadditive.IsSublinear`, `Subadditive.sublinearFillIn`,
  `Subadditive.sub_mem_lowerBounds_image_sublinearFillIn`, `Subadditive.sub_le_sublinearFillIn`,
  `Subadditive.subadditive_sublinearFillIn`, `Subadditive.sublinearFillIn_eq_on_subgroup`,
  `Subadditive.fillInCounterexampleFun`,
  `Subadditive.sublinearFillIn_fillInCounterexampleFun_lt`: sublinear gauges and subgroup fill-in.
* `Function.IsQuasiPeriodicWith`, `Function.IsQuasiPeriodic`,
  `Function.periodic_sub_div_mul_iff_isQuasiPeriodicWith`,
  `Function.periodic_sub_dotProduct_iff_isQuasiPeriodicWith`: quasi-periodic detrending.
* `Subadditive.nonneg_of_bddBelow`, `Subadditive.nonneg_of_exists_le`,
  `Subadditive.nonneg_of_continuous_of_periodic`,
  `Subadditive.nonneg_of_continuous_of_intPeriodic`,
  `Subadditive.nonneg_of_continuous_of_intPeriodic_pi`: Hille–Phillips nonnegativity.
-/

@[expose] public section

open Filter Set
open scoped Topology

/-- Unfolding characterization of `Subadditive`: $u(m + n) \le u(m) + u(n)$ for all $m, n$. -/
@[simp, grind =] theorem _root_.subadditive_iff {α β : Type*} [Add α] [Add β] [LE β] {u : α → β} :
    Subadditive u ↔ ∀ m n, u (m + n) ≤ u m + u n := Iff.rfl

namespace Subadditive

/-! ### 1. Algebraic closure and difference inequalities for `Subadditive` -/

section AlgebraicClosure

/-- The identically zero map $0 : \alpha \to \beta$ is subadditive. -/
theorem zero {α β : Type*} [Add α] [AddZeroClass β] [Preorder β] : Subadditive (0 : α → β) :=
  fun _ _ ↦ (add_zero (0 : β)).symm.le

/-- Pointwise sum of two subadditive maps is subadditive. -/
theorem add {α β : Type*} [Add α] [AddCommSemigroup β] [Preorder β] [AddLeftMono β]
    {u v : α → β} (hu : Subadditive u) (hv : Subadditive v) : Subadditive (u + v) :=
  fun m n ↦ by simpa only [Pi.add_apply, add_add_add_comm] using add_le_add (hu m n) (hv m n)

/-- Nonnegative scalar multiple of a subadditive map is subadditive. -/
theorem smul_of_nonneg {R α β : Type*} [Semiring R] [PartialOrder R] [Add α]
    [AddCommMonoid β] [Preorder β] [Module R β] [PosSMulMono R β] {u : α → β}
    (hu : Subadditive u) {c : R} (hc : 0 ≤ c) : Subadditive (c • u) :=
  fun m n ↦ by simpa only [Pi.smul_apply, smul_add] using smul_le_smul_of_nonneg_left (hu m n) hc

/-- Pointwise maximum of two subadditive maps into a linearly ordered semigroup is subadditive. -/
protected theorem max {α β : Type*} [Add α] [AddCommSemigroup β] [LinearOrder β] [AddLeftMono β]
    {u v : α → β} (hu : Subadditive u) (hv : Subadditive v) :
    Subadditive (fun x ↦ max (u x) (v x)) := fun m n ↦
  max_le ((hu m n).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((hv m n).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Precomposing a subadditive map with an addition-preserving function preserves subadditivity. -/
theorem comp_map_add {α β γ : Type*} [Add α] [Add β] [Add γ] [LE γ] {θ : β → γ}
    (hθ : Subadditive θ) {f : α → β} (hf : ∀ m n : α, f (m + n) = f m + f n) :
    Subadditive (θ ∘ f) :=
  fun m n ↦ by dsimp only [Function.comp_apply]; rw [hf]; exact hθ (f m) (f n)

/-- Precomposing a subadditive map with an `AddHomClass` morphism preserves subadditivity. -/
theorem comp_addHom {F α β γ : Type*} [Add α] [Add β] [Add γ] [LE γ] [FunLike F α β]
    [AddHomClass F α β] {θ : β → γ} (hθ : Subadditive θ) (f : F) : Subadditive (θ ∘ f) :=
  hθ.comp_map_add (map_add f)

/-- Precomposing a subadditive map with an additive monoid homomorphism preserves subadditivity. -/
theorem comp_addMonoidHom {α β γ : Type*} [AddZeroClass α] [AddZeroClass β] [Add γ] [LE γ]
    {θ : β → γ} (hθ : Subadditive θ) (f : α →+ β) : Subadditive (θ ∘ f) :=
  hθ.comp_addHom f

/-- Any subadditive function $\theta : E \to \mathbb{R}$ on a type with zero satisfies
$0 \le \theta(0)$. -/
theorem map_zero_nonneg {E : Type*} [AddZeroClass E] {θ : E → ℝ} (hθ : Subadditive θ) :
    0 ≤ θ 0 := by
  have h0 : θ (0 + 0) ≤ θ 0 + θ 0 := hθ 0 0
  rw [add_zero] at h0; linarith

/-- Reverse triangle inequality: $\theta(x) - \theta(y) \le \theta(x - y)$ for subadditive
$\theta : E \to \mathbb{R}$ on an abelian group. -/
theorem sub_le {E : Type*} [AddCommGroup E] {θ : E → ℝ} (hθ : Subadditive θ) (x y : E) :
    θ x - θ y ≤ θ (x - y) := by
  have hxy : θ (x - y + y) ≤ θ (x - y) + θ y := hθ (x - y) y
  rw [sub_add_cancel] at hxy; linarith

/-- Symmetric difference bound $|\theta(x) - \theta(y)| \le \max(|\theta(x - y)|, |\theta(y - x)|)$
on an abelian group. -/
theorem abs_sub_le_max {E : Type*} [AddCommGroup E] {θ : E → ℝ} (hθ : Subadditive θ) (x y : E) :
    |θ x - θ y| ≤ max |θ (x - y)| |θ (y - x)| := by
  rw [abs_sub_le_iff]
  exact ⟨(hθ.sub_le x y).trans ((le_abs_self _).trans (le_max_left _ _)),
    (hθ.sub_le y x).trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- Positive natural-multiple bound $\theta(n \bullet h) \le n \theta(h)$ for $1 \le n$ on an
additive monoid. -/
theorem map_nsmul_le {E : Type*} [AddMonoid E] {θ : E → ℝ} (hθ : Subadditive θ) {n : ℕ}
    (hn : 1 ≤ n) (h : E) : θ (n • h) ≤ (n : ℝ) * θ h := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    calc θ ((k + 1) • h) = θ (k • h + h) := by rw [succ_nsmul]
      _ ≤ θ (k • h) + θ h := hθ (k • h) h
      _ ≤ (k : ℝ) * θ h + θ h := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * θ h := by push_cast; ring

/-- Real natural-cast scalar bound $\theta((n : \mathbb{R}) \bullet h) \le n \theta(h)$ for
$1 \le n$ on an $\mathbb{R}$-module. -/
theorem map_natCast_smul_le {E : Type*} [AddCommMonoid E] [Module ℝ E] {θ : E → ℝ}
    (hθ : Subadditive θ) {n : ℕ} (hn : 1 ≤ n) (h : E) : θ ((n : ℝ) • h) ≤ (n : ℝ) * θ h := by
  rw [Nat.cast_smul_eq_nsmul]; exact hθ.map_nsmul_le hn h

/-- Archimedean rescaling bound $\theta(h) \le n \theta(n^{-1} \bullet h)$ for $1 \le n$ on an
$\mathbb{R}$-module. -/
theorem le_natCast_mul_map_inv_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] {θ : E → ℝ}
    (hθ : Subadditive θ) {n : ℕ} (hn : 1 ≤ n) (h : E) : θ h ≤ (n : ℝ) * θ ((n : ℝ)⁻¹ • h) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsmul : (n : ℝ) • ((n : ℝ)⁻¹ • h) = h := by
    rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  calc θ h = θ ((n : ℝ) • ((n : ℝ)⁻¹ • h)) := by rw [hsmul]
    _ ≤ (n : ℝ) * θ ((n : ℝ)⁻¹ • h) := hθ.map_natCast_smul_le hn ((n : ℝ)⁻¹ • h)

end AlgebraicClosure

/-! ### 2. Difference-quotient Lipschitz regularity and midpoint sandwich transfers -/

section SeminormedLipschitz

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma apply_le_mul_norm_of_step {θ : E → ℝ} (hθ : Subadditive θ) {C δ : ℝ} (hδ : 0 < δ)
    {d : E}
    (hstep : ∀ N : ℕ, 1 ≤ N → ‖(N : ℝ)⁻¹ • d‖ < δ → θ ((N : ℝ)⁻¹ • d) ≤ C * ‖(N : ℝ)⁻¹ • d‖) :
    θ d ≤ C * ‖d‖ := by
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (‖d‖ / δ)
  set N : ℕ := max n 1
  have hN1 : 1 ≤ N := le_max_right n 1
  have hN_gt : ‖d‖ / δ < (N : ℝ) := hn_gt.trans_le (by exact_mod_cast le_max_left n 1)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hnorm_inv : ‖(N : ℝ)⁻¹ • d‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le), inv_mul_lt_iff₀ hN_pos]
    linarith [(div_lt_iff₀ hδ).mp hN_gt]
  calc θ d ≤ (N : ℝ) * θ ((N : ℝ)⁻¹ • d) := hθ.le_natCast_mul_map_inv_smul hN1 d
    _ ≤ (N : ℝ) * (C * ‖(N : ℝ)⁻¹ • d‖) :=
        mul_le_mul_of_nonneg_left (hstep N hN1 hnorm_inv) hN_pos.le
    _ = C * ((N : ℝ) * ‖(N : ℝ)⁻¹ • d‖) := by ring
    _ = C * ‖d‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]; field_simp [hN_pos.ne']

/-- If $\theta : E \to \mathbb{R}$ is subadditive on a real seminormed space $E$ and satisfies
$|\theta(h)| \le C \|h\|$ whenever $\|h\| < \delta$ ($\delta > 0$), then
$|\theta(x) - \theta(y)| \le C \|x - y\|$ for all $x, y \in E$. -/
theorem abs_sub_le_of_ball_bound {θ : E → ℝ} (hθ : Subadditive θ) {C δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ h : E, ‖h‖ < δ → |θ h| ≤ C * ‖h‖) (x y : E) :
    |θ x - θ y| ≤ C * ‖x - y‖ := by
  have h_dir : ∀ d : E, θ d ≤ C * ‖d‖ := fun d ↦
    apply_le_mul_norm_of_step hθ hδ fun _ _ hnorm ↦ (le_abs_self _).trans (hball _ hnorm)
  rw [abs_sub_le_iff]
  exact ⟨(hθ.sub_le x y).trans (h_dir (x - y)),
    (hθ.sub_le y x).trans ((h_dir (y - x)).trans_eq (by rw [norm_sub_rev]))⟩

/-- If $\theta : E \to \mathbb{R}$ is subadditive on a real seminormed space $E$ and for every
$\varepsilon > 0$ there exists $\delta > 0$ with $|\theta(h)| \le (L + \varepsilon) \|h\|$ whenever
$\|h\| < \delta$, then $|\theta(x) - \theta(y)| \le L \|x - y\|$ for all $x, y \in E$. -/
theorem abs_sub_le_of_local_linear_bound {θ : E → ℝ} (hθ : Subadditive θ) {L : ℝ}
    (hloc : ∀ ε > 0, ∃ δ > 0, ∀ h : E, ‖h‖ < δ → |θ h| ≤ (L + ε) * ‖h‖) (x y : E) :
    |θ x - θ y| ≤ L * ‖x - y‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hxy : ‖x - y‖ = 0
  · obtain ⟨δ, hδ, hball⟩ := hloc 1 zero_lt_one
    have h0 := hθ.abs_sub_le_of_ball_bound hδ hball x y
    rw [hxy, mul_zero] at h0 ⊢; linarith
  · have hxy_pos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    obtain ⟨δ, hδ, hball⟩ := hloc (ε / ‖x - y‖) (div_pos hε hxy_pos)
    calc |θ x - θ y| ≤ (L + ε / ‖x - y‖) * ‖x - y‖ :=
          hθ.abs_sub_le_of_ball_bound hδ hball x y
      _ = L * ‖x - y‖ + (ε / ‖x - y‖) * ‖x - y‖ := by ring
      _ = L * ‖x - y‖ + ε := by rw [div_mul_cancel₀ _ hxy]

/-- If $\theta : E \to \mathbb{R}$ is subadditive on a real seminormed space $E$ and satisfies a
local linear bound with constant $L \ge 0$ near $0$, then $\theta$ is $L$-Lipschitz continuous. -/
theorem lipschitzWith_of_local_linear_bound {θ : E → ℝ} (hθ : Subadditive θ) {L : ℝ} (hL : 0 ≤ L)
    (hloc : ∀ ε > 0, ∃ δ > 0, ∀ h : E, ‖h‖ < δ → |θ h| ≤ (L + ε) * ‖h‖) :
    LipschitzWith ⟨L, hL⟩ θ :=
  lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ by
    rw [Real.norm_eq_abs]; exact hθ.abs_sub_le_of_local_linear_bound hloc x y

end SeminormedLipschitz

section NormedLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If $\theta : E \to \mathbb{R}$ is subadditive on a real normed space $E$ and satisfies
$|\theta(h)| \le C \|h\|$ for all $h \in \mathrm{ball}(0, \delta) \cap \{0\}^c$ ($\delta > 0$),
then $|\theta(x) - \theta(y)| \le C \|x - y\|$ for all $x, y \in E$. -/
theorem abs_sub_le_of_punctured_ball_bound {θ : E → ℝ} (hθ : Subadditive θ) {C δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ h ∈ Metric.ball (0 : E) δ ∩ {0}ᶜ, |θ h| ≤ C * ‖h‖) (x y : E) :
    |θ x - θ y| ≤ C * ‖x - y‖ := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have h_dir : ∀ d : E, d ≠ 0 → θ d ≤ C * ‖d‖ := fun d hd ↦
      apply_le_mul_norm_of_step hθ hδ fun N _ hnorm ↦ by
        have hN_pos : (0 : ℝ) < N := by positivity
        exact (le_abs_self _).trans
          (hball _ ⟨by simpa using hnorm, smul_ne_zero (inv_ne_zero hN_pos.ne') hd⟩)
    rw [abs_sub_le_iff]
    exact ⟨(hθ.sub_le x y).trans (h_dir (x - y) (sub_ne_zero.mpr hxy)),
      (hθ.sub_le y x).trans
        ((h_dir (y - x) (sub_ne_zero.mpr (Ne.symm hxy))).trans_eq (by rw [norm_sub_rev]))⟩

private lemma lipschitzWith_of_punctured_local_linear_bound {θ : E → ℝ} (hθ : Subadditive θ)
    {L : ℝ} (hL : 0 ≤ L)
    (hloc : ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Metric.ball (0 : E) δ ∩ {0}ᶜ, |θ h| ≤ (L + ε) * ‖h‖) :
    LipschitzWith ⟨L, hL⟩ θ :=
  lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ by
    rw [Real.norm_eq_abs]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hxy : ‖x - y‖ = 0
    · obtain ⟨δ, hδ, hball⟩ := hloc 1 zero_lt_one
      have h0 := hθ.abs_sub_le_of_punctured_ball_bound hδ hball x y
      rw [hxy, mul_zero] at h0 ⊢; linarith
    · have hxy_pos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
      obtain ⟨δ, hδ, hball⟩ := hloc (ε / ‖x - y‖) (div_pos hε hxy_pos)
      calc |θ x - θ y| ≤ (L + ε / ‖x - y‖) * ‖x - y‖ :=
            hθ.abs_sub_le_of_punctured_ball_bound hδ hball x y
        _ = L * ‖x - y‖ + (ε / ‖x - y‖) * ‖x - y‖ := by ring
        _ = L * ‖x - y‖ + ε := by rw [div_mul_cancel₀ _ hxy]

/-- Unconditional `EReal` punctured upper-limit bound: if the punctured `EReal` upper limit of
$|\theta(h)| / \|h\|$ at $0$ is at most $(L : \text{`EReal`})$, then for every $\varepsilon > 0$
there exists $\delta > 0$ with $|\theta(h)| \le (L + \varepsilon) \|h\|$ on
$\mathrm{ball}(0, \delta) \cap \{0\}^c$. -/
theorem local_linear_bound_of_ereal_limsup_le {F : Type*} [NormedAddCommGroup F] {θ : F → ℝ}
    {L : ℝ}
    (hlim : Filter.limsup (fun h : F ↦ ((|θ h| / ‖h‖ : ℝ) : EReal)) (𝓝[≠] (0 : F)) ≤
      (L : EReal)) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Metric.ball (0 : F) δ ∩ {0}ᶜ, |θ h| ≤ (L + ε) * ‖h‖ := by
  intro ε hε
  have hlt : Filter.limsup (fun h : F ↦ ((|θ h| / ‖h‖ : ℝ) : EReal)) (𝓝[≠] (0 : F)) <
      ((L + ε : ℝ) : EReal) := hlim.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hev := eventually_lt_of_limsup_lt hlt
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  exact ⟨δ, hδ, fun h hh ↦
    ((div_lt_iff₀ (norm_pos_iff.mpr hh.2)).mp (EReal.coe_lt_coe_iff.mp (hball hh))).le⟩

/-- If $\theta : E \to \mathbb{R}$ is subadditive on a real normed space $E$ and its punctured
`EReal` difference-quotient upper limit at $0$ is at most $(L : \text{`EReal`})$ ($L \ge 0$), then
$\theta$ is $L$-Lipschitz continuous without any auxiliary boundedness assumption. -/
theorem lipschitzWith_of_ereal_limsup_le {θ : E → ℝ} (hθ : Subadditive θ) {L : ℝ} (hL : 0 ≤ L)
    (hlim : Filter.limsup (fun h : E ↦ ((|θ h| / ‖h‖ : ℝ) : EReal)) (𝓝[≠] (0 : E)) ≤
      (L : EReal)) : LipschitzWith ⟨L, hL⟩ θ :=
  lipschitzWith_of_punctured_local_linear_bound hθ hL (local_linear_bound_of_ereal_limsup_le hlim)

/-- Real-valued punctured upper-limit bound under `IsBoundedUnder` along `𝓝[≠] 0`. -/
theorem local_linear_bound_of_limsup_le {F : Type*} [NormedAddCommGroup F] {θ : F → ℝ} {L : ℝ}
    (hbdd : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : F)) (fun h : F ↦ |θ h| / ‖h‖))
    (hlim : Filter.limsup (fun h : F ↦ |θ h| / ‖h‖) (𝓝[≠] (0 : F)) ≤ L) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Metric.ball (0 : F) δ ∩ {0}ᶜ, |θ h| ≤ (L + ε) * ‖h‖ := by
  intro ε hε
  have hlt : Filter.limsup (fun h : F ↦ |θ h| / ‖h‖) (𝓝[≠] (0 : F)) < L + ε := by linarith
  have hev := eventually_lt_of_limsup_lt hlt hbdd
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  exact ⟨δ, hδ, fun h hh ↦ ((div_lt_iff₀ (norm_pos_iff.mpr hh.2)).mp (hball hh)).le⟩

/-- If $\theta : E \to \mathbb{R}$ is subadditive on a real normed space $E$ and $|\theta(h)| /
\|h\|$ is bounded above near $0$ ($h \ne 0$) with punctured `limsup` at most $L \ge 0$, then
$\theta$ is $L$-Lipschitz continuous. -/
theorem lipschitzWith_of_limsup_le {θ : E → ℝ} (hθ : Subadditive θ) {L : ℝ} (hL : 0 ≤ L)
    (hbdd : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : E)) (fun h : E ↦ |θ h| / ‖h‖))
    (hlim : Filter.limsup (fun h : E ↦ |θ h| / ‖h‖) (𝓝[≠] (0 : E)) ≤ L) :
    LipschitzWith ⟨L, hL⟩ θ :=
  lipschitzWith_of_punctured_local_linear_bound hθ hL (local_linear_bound_of_limsup_le hbdd hlim)

/-- If $\theta : E \to \mathbb{R}$ is subadditive on a real normed space $E$ and $|\theta(h)| /
\|h\|$ is bounded above near $0$ ($h \ne 0$) with punctured `limsup` equal to $L \ge 0$, then
$\theta$ is $L$-Lipschitz continuous. -/
theorem lipschitzWith_of_limsup_eq {θ : E → ℝ} (hθ : Subadditive θ) {L : ℝ} (hL : 0 ≤ L)
    (hbdd : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : E)) (fun h : E ↦ |θ h| / ‖h‖))
    (hlim : Filter.limsup (fun h : E ↦ |θ h| / ‖h‖) (𝓝[≠] (0 : E)) = L) :
    LipschitzWith ⟨L, hL⟩ θ :=
  hθ.lipschitzWith_of_limsup_le hL hbdd hlim.le

end NormedLipschitz

section MidpointSandwich

/-- Left midpoint sandwich bound: if $\theta_1(h), \theta_2(h) \ge 0$ and
$\theta(h) = \frac{1}{2}\theta_1(h) + \frac{1}{2}\theta_2(h)$, then
$|\theta_1(h)| \le 2 |\theta(h)|$. -/
theorem abs_le_two_mul_abs_of_midpoint_left {E : Type*} {θ θ₁ θ₂ : E → ℝ} {h : E}
    (h1 : 0 ≤ θ₁ h) (h2 : 0 ≤ θ₂ h) (hmid : θ h = (1 / 2 : ℝ) * θ₁ h + (1 / 2 : ℝ) * θ₂ h) :
    |θ₁ h| ≤ 2 * |θ h| := by
  have h0 : 0 ≤ θ h := by linarith
  rw [abs_of_nonneg h1, abs_of_nonneg h0]; linarith

/-- Right midpoint sandwich bound: if $\theta_1(h), \theta_2(h) \ge 0$ and
$\theta(h) = \frac{1}{2}\theta_1(h) + \frac{1}{2}\theta_2(h)$, then
$|\theta_2(h)| \le 2 |\theta(h)|$. -/
theorem abs_le_two_mul_abs_of_midpoint_right {E : Type*} {θ θ₁ θ₂ : E → ℝ} {h : E}
    (h1 : 0 ≤ θ₁ h) (h2 : 0 ≤ θ₂ h) (hmid : θ h = (1 / 2 : ℝ) * θ₁ h + (1 / 2 : ℝ) * θ₂ h) :
    |θ₂ h| ≤ 2 * |θ h| := by
  have h0 : 0 ≤ θ h := by linarith
  rw [abs_of_nonneg h2, abs_of_nonneg h0]; linarith

/-- Left midpoint transfer for local linear bounds with constant $2L$. -/
theorem local_linear_bound_of_midpoint_left {E : Type*} [SeminormedAddCommGroup E]
    {θ θ₁ θ₂ : E → ℝ} {L : ℝ} (h1 : ∀ x : E, 0 ≤ θ₁ x) (h2 : ∀ x : E, 0 ≤ θ₂ x)
    (hmid : ∀ x : E, θ x = (1 / 2 : ℝ) * θ₁ x + (1 / 2 : ℝ) * θ₂ x)
    (hloc : ∀ ε > 0, ∃ δ > 0, ∀ h : E, ‖h‖ < δ → |θ h| ≤ (L + ε) * ‖h‖) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : E, ‖h‖ < δ → |θ₁ h| ≤ (2 * L + ε) * ‖h‖ := by
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hloc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  calc |θ₁ h| ≤ 2 * |θ h| := abs_le_two_mul_abs_of_midpoint_left (h1 h) (h2 h) (hmid h)
    _ ≤ 2 * ((L + ε / 2) * ‖h‖) := mul_le_mul_of_nonneg_left (hball h hh) zero_le_two
    _ = (2 * L + ε) * ‖h‖ := by ring

/-- Right midpoint transfer for local linear bounds with constant $2L$. -/
theorem local_linear_bound_of_midpoint_right {E : Type*} [SeminormedAddCommGroup E]
    {θ θ₁ θ₂ : E → ℝ} {L : ℝ} (h1 : ∀ x : E, 0 ≤ θ₁ x) (h2 : ∀ x : E, 0 ≤ θ₂ x)
    (hmid : ∀ x : E, θ x = (1 / 2 : ℝ) * θ₁ x + (1 / 2 : ℝ) * θ₂ x)
    (hloc : ∀ ε > 0, ∃ δ > 0, ∀ h : E, ‖h‖ < δ → |θ h| ≤ (L + ε) * ‖h‖) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : E, ‖h‖ < δ → |θ₂ h| ≤ (2 * L + ε) * ‖h‖ := by
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hloc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  calc |θ₂ h| ≤ 2 * |θ h| := abs_le_two_mul_abs_of_midpoint_right (h1 h) (h2 h) (hmid h)
    _ ≤ 2 * ((L + ε / 2) * ‖h‖) := mul_le_mul_of_nonneg_left (hball h hh) zero_le_two
    _ = (2 * L + ε) * ‖h‖ := by ring

/-- If $\theta_1, \theta_2 : E \to \mathbb{R}$ are nonnegative, $\theta_1$ is subadditive, and
$\theta = \frac{1}{2}\theta_1 + \frac{1}{2}\theta_2$ satisfies a local linear bound with constant
$L \ge 0$, then $\theta_1$ is $2L$-Lipschitz continuous. -/
theorem lipschitzWith_of_subadditive_midpoint_left {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {θ θ₁ θ₂ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hθ₁ : Subadditive θ₁)
    (h1 : ∀ x : E, 0 ≤ θ₁ x) (h2 : ∀ x : E, 0 ≤ θ₂ x)
    (hmid : ∀ x : E, θ x = (1 / 2 : ℝ) * θ₁ x + (1 / 2 : ℝ) * θ₂ x)
    (hloc : ∀ ε > 0, ∃ δ > 0, ∀ h : E, ‖h‖ < δ → |θ h| ≤ (L + ε) * ‖h‖) :
    LipschitzWith ⟨2 * L, mul_nonneg zero_le_two hL⟩ θ₁ :=
  hθ₁.lipschitzWith_of_local_linear_bound (mul_nonneg zero_le_two hL)
    (local_linear_bound_of_midpoint_left h1 h2 hmid hloc)

/-- If $\theta_1, \theta_2 : E \to \mathbb{R}$ are nonnegative, $\theta_2$ is subadditive, and
$\theta = \frac{1}{2}\theta_1 + \frac{1}{2}\theta_2$ satisfies a local linear bound with constant
$L \ge 0$, then $\theta_2$ is $2L$-Lipschitz continuous. -/
theorem lipschitzWith_of_subadditive_midpoint_right {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {θ θ₁ θ₂ : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hθ₂ : Subadditive θ₂)
    (h1 : ∀ x : E, 0 ≤ θ₁ x) (h2 : ∀ x : E, 0 ≤ θ₂ x)
    (hmid : ∀ x : E, θ x = (1 / 2 : ℝ) * θ₁ x + (1 / 2 : ℝ) * θ₂ x)
    (hloc : ∀ ε > 0, ∃ δ > 0, ∀ h : E, ‖h‖ < δ → |θ h| ≤ (L + ε) * ‖h‖) :
    LipschitzWith ⟨2 * L, mul_nonneg zero_le_two hL⟩ θ₂ :=
  hθ₂.lipschitzWith_of_local_linear_bound (mul_nonneg zero_le_two hL)
    (local_linear_bound_of_midpoint_right h1 h2 hmid hloc)

end MidpointSandwich

/-! ### 3. Sublinear gauges and subgroup infimal-convolution fill-in -/

section SublinearModule

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A functional $g : E \to \mathbb{R}$ on an $\mathbb{R}$-module $E$ is sublinear if it is
subadditive and positively homogeneous ($g(c \bullet x) = c g(x)$ for $0 \le c$). -/
def IsSublinear (g : E → ℝ) : Prop :=
  Subadditive g ∧ ∀ (c : ℝ) (x : E), 0 ≤ c → g (c • x) = c * g x

/-- Definitional equality expanding `Subadditive.IsSublinear g`. -/
theorem isSublinear_def (g : E → ℝ) :
    IsSublinear g = (Subadditive g ∧ ∀ (c : ℝ) (x : E), 0 ≤ c → g (c • x) = c * g x) := rfl

/-- Unfolding equivalence for `Subadditive.IsSublinear g`: subadditivity and nonnegative scalar
homogeneity. -/
@[simp, grind =] theorem isSublinear_iff {g : E → ℝ} :
    IsSublinear g ↔ Subadditive g ∧ ∀ (c : ℝ) (x : E), 0 ≤ c → g (c • x) = c * g x := Iff.rfl

/-- Every sublinear functional is subadditive. -/
theorem IsSublinear.subadditive {g : E → ℝ} (hg : IsSublinear g) : Subadditive g := hg.1

/-- Positive homogeneity projection for `Subadditive.IsSublinear`. -/
theorem IsSublinear.map_smul_of_nonneg {g : E → ℝ} (hg : IsSublinear g) {c : ℝ} (hc : 0 ≤ c)
    (x : E) : g (c • x) = c * g x := hg.2 c x hc

/-- Every sublinear functional vanishes at the origin: $g(0) = 0$. -/
theorem IsSublinear.map_zero {g : E → ℝ} (hg : IsSublinear g) : g 0 = 0 := by
  simpa only [zero_smul, zero_mul] using hg.2 0 0 le_rfl

/-- Pointwise sum of two sublinear functionals is sublinear. -/
theorem IsSublinear.add {g₁ g₂ : E → ℝ} (hg₁ : IsSublinear g₁) (hg₂ : IsSublinear g₂) :
    IsSublinear (g₁ + g₂) :=
  ⟨hg₁.subadditive.add hg₂.subadditive, fun c x hc ↦ by
    simp only [Pi.add_apply, hg₁.map_smul_of_nonneg hc x, hg₂.map_smul_of_nonneg hc x, mul_add]⟩

/-- Nonnegative scalar multiple of a sublinear functional is sublinear. -/
theorem IsSublinear.smul_of_nonneg {g : E → ℝ} (hg : IsSublinear g) {c : ℝ} (hc : 0 ≤ c) :
    IsSublinear (c • g) :=
  ⟨hg.subadditive.smul_of_nonneg hc, fun a x ha ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hg.map_smul_of_nonneg ha x]; ring⟩

/-- Pointwise maximum of two sublinear functionals is sublinear. -/
protected theorem IsSublinear.max {g₁ g₂ : E → ℝ} (hg₁ : IsSublinear g₁) (hg₂ : IsSublinear g₂) :
    IsSublinear (fun x ↦ max (g₁ x) (g₂ x)) :=
  ⟨Subadditive.max hg₁.subadditive hg₂.subadditive, fun c x hc ↦ by
    dsimp only
    rw [hg₁.map_smul_of_nonneg hc x, hg₂.map_smul_of_nonneg hc x, mul_max_of_nonneg _ _ hc]⟩

end SublinearModule

section SublinearExamples

/-- On any real seminormed space $E$, the norm functional $x \mapsto \|x\|$ is sublinear. -/
theorem isSublinear_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsSublinear (fun x : E ↦ ‖x‖) :=
  ⟨norm_add_le, fun c x hc ↦ by dsimp only; rw [norm_smul, Real.norm_of_nonneg hc]⟩

/-- The absolute value map $\mathrm{abs} : \mathbb{R} \to \mathbb{R}$ is sublinear. -/
theorem isSublinear_abs : IsSublinear (abs : ℝ → ℝ) := isSublinear_norm

/-- The quadratic function $x \mapsto x^2$ on $\mathbb{R}$ is not sublinear. -/
theorem not_isSublinear_sq : ¬ IsSublinear (fun x : ℝ ↦ x ^ 2) := by
  rintro ⟨_, hhom⟩; have h2 := hhom 2 1 zero_le_two; norm_num [smul_eq_mul] at h2

/-- The constant function $x \mapsto 1$ on $\mathbb{R}$ is not sublinear. -/
theorem not_isSublinear_const_one : ¬ IsSublinear (fun _ : ℝ ↦ (1 : ℝ)) :=
  fun h ↦ one_ne_zero h.map_zero

/-- On any nontrivial normed additive commutative group $E$, there exists a nonzero subadditive
functional. -/
theorem exists_nontrivial_subadditive (E : Type*) [NormedAddCommGroup E] [Nontrivial E] :
    ∃ θ : E → ℝ, Subadditive θ ∧ θ ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun x ↦ ‖x‖, norm_add_le, fun h0 ↦ hv (norm_eq_zero.mp (congrFun h0 v))⟩

/-- On any nontrivial real normed space $E$, $x \mapsto \|x\|^2$ is not subadditive. -/
theorem exists_nontrivial_not_subadditive (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ θ : E → ℝ, ¬ Subadditive θ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun x ↦ ‖x‖ ^ 2, fun hsub ↦ ?_⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hvv := hsub v v
  have hnorm2 : ‖v + v‖ = 2 * ‖v‖ := by
    rw [← two_smul ℝ v, norm_smul, Real.norm_of_nonneg zero_le_two]
  dsimp only at hvv; rw [hnorm2] at hvv; nlinarith

/-- On any nontrivial real normed space $E$, there exists a nonzero sublinear functional. -/
theorem exists_nontrivial_isSublinear (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ g : E → ℝ, IsSublinear g ∧ g ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun x ↦ ‖x‖, isSublinear_norm, fun h0 ↦ hv (norm_eq_zero.mp (congrFun h0 v))⟩

/-- On any nontrivial real normed space $E$, there exists a non-sublinear functional. -/
theorem exists_nontrivial_not_isSublinear (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ g : E → ℝ, ¬ IsSublinear g := by
  obtain ⟨g, hg⟩ := exists_nontrivial_not_subadditive E
  exact ⟨g, fun h ↦ hg h.subadditive⟩

end SublinearExamples

section FillIn

variable {E : Type*} [AddCommGroup E]

/-- Sublinear subgroup fill-in $\varphi_{\mathrm{fill}}(r) := \inf\{\varphi(u) + g(r - u) \mid
u \in U\}$. -/
noncomputable def sublinearFillIn (U : Set E) (φ g : E → ℝ) (r : E) : ℝ :=
  sInf ((fun u : E ↦ φ u + g (r - u)) '' U)

/-- Evaluation formula for `Subadditive.sublinearFillIn U φ g r` as an infimum over `U`. -/
@[simp, grind =] theorem sublinearFillIn_apply (U : Set E) (φ g : E → ℝ) (r : E) :
    sublinearFillIn U φ g r = sInf ((fun u : E ↦ φ u + g (r - u)) '' U) := rfl

/-- For any additive subgroup $U \le E$, the infimum set defining `sublinearFillIn` is nonempty. -/
theorem nonempty_image_sublinearFillIn (U : AddSubgroup E) (φ g : E → ℝ) (r : E) :
    ((fun u : E ↦ φ u + g (r - u)) '' (U : Set E)).Nonempty :=
  ⟨φ 0 + g (r - 0), 0, U.zero_mem, rfl⟩

/-- If $\varphi$ is subadditive on $U \le E$, $g$ is subadditive on $E$, and $\varphi \le g$ on
$U$, then $\varphi(0) - g(-r)$ is a lower bound for the infimum set defining `sublinearFillIn`
at $r$. -/
theorem sub_mem_lowerBounds_image_sublinearFillIn {U : AddSubgroup E} {φ g : E → ℝ}
    (hφ : ∀ u ∈ U, ∀ v ∈ U, φ (u + v) ≤ φ u + φ v)
    (hg : Subadditive g) (hφg : ∀ u ∈ U, φ u ≤ g u) (r : E) :
    φ 0 - g (-r) ∈ lowerBounds ((fun u : E ↦ φ u + g (r - u)) '' (U : Set E)) := by
  rintro _ ⟨u, hu, rfl⟩
  have h1 : φ 0 ≤ φ u + φ (-u) := by
    simpa only [add_neg_cancel] using hφ u hu (-u) (U.neg_mem hu)
  have h_sub : (r - u) + (-r) = -u := by abel
  have h3 : g (-u) ≤ g (r - u) + g (-r) := by simpa only [h_sub] using hg (r - u) (-r)
  linarith [hφg (-u) (U.neg_mem hu)]

/-- If $\varphi$ is subadditive on $U \le E$, $g$ is subadditive on $E$, and $\varphi \le g$ on
$U$, then the infimum set defining `sublinearFillIn` at $r$ is bounded below in $\mathbb{R}$. -/
theorem bddBelow_image_sublinearFillIn {U : AddSubgroup E} {φ g : E → ℝ}
    (hφ : ∀ u ∈ U, ∀ v ∈ U, φ (u + v) ≤ φ u + φ v)
    (hg : Subadditive g) (hφg : ∀ u ∈ U, φ u ≤ g u) (r : E) :
    BddBelow ((fun u : E ↦ φ u + g (r - u)) '' (U : Set E)) :=
  ⟨φ 0 - g (-r), sub_mem_lowerBounds_image_sublinearFillIn hφ hg hφg r⟩

/-- If $\varphi$ is subadditive on $U \le E$, $g$ is subadditive on $E$, and $\varphi \le g$ on
$U$, then $\varphi(0) - g(-r) \le \varphi_{\mathrm{fill}}(r)$ for all $r \in E$. -/
theorem sub_le_sublinearFillIn {U : AddSubgroup E} {φ g : E → ℝ}
    (hφ : ∀ u ∈ U, ∀ v ∈ U, φ (u + v) ≤ φ u + φ v)
    (hg : Subadditive g) (hφg : ∀ u ∈ U, φ u ≤ g u) (r : E) :
    φ 0 - g (-r) ≤ sublinearFillIn (U : Set E) φ g r :=
  le_csInf (nonempty_image_sublinearFillIn U φ g r)
    (sub_mem_lowerBounds_image_sublinearFillIn hφ hg hφg r)

/-- If $\varphi$ is subadditive on $U \le E$, $g$ is subadditive on $E$, and $\varphi \le g$ on
$U$, then `sublinearFillIn (U : Set E) φ g` is globally subadditive on $E$. -/
theorem subadditive_sublinearFillIn {U : AddSubgroup E} {φ g : E → ℝ}
    (hφ : ∀ u ∈ U, ∀ v ∈ U, φ (u + v) ≤ φ u + φ v)
    (hg : Subadditive g) (hφg : ∀ u ∈ U, φ u ≤ g u) :
    Subadditive (sublinearFillIn (U : Set E) φ g) := fun r₁ r₂ ↦ by
  have hne₁ := nonempty_image_sublinearFillIn U φ g r₁
  have hne₂ := nonempty_image_sublinearFillIn U φ g r₂
  have hbd := bddBelow_image_sublinearFillIn hφ hg hφg (r₁ + r₂)
  simp only [sublinearFillIn_apply]
  rw [← sub_le_iff_le_add']
  refine le_csInf hne₂ (forall_mem_image.mpr fun u₂ hu₂ ↦ ?_)
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf hne₁ (forall_mem_image.mpr fun u₁ hu₁ ↦ ?_)
  have hinf := csInf_le hbd ⟨u₁ + u₂, U.add_mem hu₁ hu₂, rfl⟩
  have h_abel : r₁ + r₂ - (u₁ + u₂) = (r₁ - u₁) + (r₂ - u₂) := by abel
  have hg_add : g (r₁ + r₂ - (u₁ + u₂)) ≤ g (r₁ - u₁) + g (r₂ - u₂) := by
    rw [h_abel]; exact hg _ _
  dsimp only at hinf ⊢; linarith [hφ u₁ hu₁ u₂ hu₂]

/-- If $T \in U$ and $\varphi(u + T) = \varphi(u)$ on $U$, then `sublinearFillIn` is $T$-periodic
on $E$. -/
theorem periodic_sublinearFillIn {U : AddSubgroup E} {φ g : E → ℝ} {T : E} (hTU : T ∈ U)
    (hper : ∀ u ∈ U, φ (u + T) = φ u) :
    Function.Periodic (sublinearFillIn (U : Set E) φ g) T := fun r ↦ by
  simp only [sublinearFillIn_apply]; congr 1; ext y
  refine ⟨fun ⟨u, hu, hy⟩ ↦ ⟨u - T, U.sub_mem hu hTU, ?_⟩,
    fun ⟨v, hv, hy⟩ ↦ ⟨v + T, U.add_mem hv hTU, ?_⟩⟩
  · have huT : φ (u - T) = φ u := by
      simpa only [sub_add_cancel] using (hper (u - T) (U.sub_mem hu hTU)).symm
    have h_ab : r - (u - T) = r + T - u := by abel
    dsimp only at hy ⊢; rw [huT, h_ab, hy]
  · have h_ab : r + T - (v + T) = r - v := by abel
    dsimp only at hy ⊢; rw [hper v hv, h_ab, hy]

/-- If $\varphi$ is subadditive on $U \le E$, $g$ is subadditive on $E$ with $g(0) \le 0$, and
$\varphi \le g$ on $U$, then $\varphi_{\mathrm{fill}}(r) \le g(r)$ for all $r \in E$. -/
theorem sublinearFillIn_le_right {U : AddSubgroup E} {φ g : E → ℝ}
    (hφ : ∀ u ∈ U, ∀ v ∈ U, φ (u + v) ≤ φ u + φ v)
    (hg : Subadditive g) (hg0 : g 0 ≤ 0) (hφg : ∀ u ∈ U, φ u ≤ g u) (r : E) :
    sublinearFillIn (U : Set E) φ g r ≤ g r := by
  have h0_le : φ 0 ≤ φ 0 + φ 0 := by simpa only [add_zero] using hφ 0 U.zero_mem 0 U.zero_mem
  have h0 : φ 0 = 0 := by linarith [hφg 0 U.zero_mem]
  have hle := csInf_le (bddBelow_image_sublinearFillIn hφ hg hφg r) ⟨0, U.zero_mem, rfl⟩
  simp only [sublinearFillIn_apply]; dsimp only at hle
  rwa [h0, zero_add, sub_zero] at hle

/-- Under subgroup subadditivity of $\varphi$, subadditivity of $g$ with $g(0) \le 0$, and
$\varphi \le g$ on $U$, `sublinearFillIn` agrees with $\varphi$ at every element of $U$. -/
theorem sublinearFillIn_eq_on_subgroup {U : AddSubgroup E} {φ g : E → ℝ}
    (hφ : ∀ u ∈ U, ∀ v ∈ U, φ (u + v) ≤ φ u + φ v)
    (hg : Subadditive g) (hg0 : g 0 ≤ 0) (hφg : ∀ u ∈ U, φ u ≤ g u) {u : E} (hu : u ∈ U) :
    sublinearFillIn (U : Set E) φ g u = φ u := by
  refine le_antisymm ?_ ?_
  · have hle := csInf_le (bddBelow_image_sublinearFillIn hφ hg hφg u) ⟨u, hu, rfl⟩
    simp only [sublinearFillIn_apply]; dsimp only at hle
    rw [sub_self] at hle; linarith
  · rw [sublinearFillIn_apply]
    refine le_csInf (nonempty_image_sublinearFillIn U φ g u) ?_
    rintro _ ⟨v, hv, rfl⟩
    have huv := U.sub_mem hu hv
    have h_ab : v + (u - v) = u := by abel
    have hφ_uv : φ u ≤ φ v + φ (u - v) := by simpa only [h_ab] using hφ v hv (u - v) huv
    linarith [hφg (u - v) huv]

/-- Pointwise lower-bound criterion for `Subadditive.sublinearFillIn` at $r \in E$. -/
theorem le_sublinearFillIn_of_forall_le {U : AddSubgroup E} {φ g : E → ℝ} {r : E}
    (h : ∀ u ∈ U, φ r ≤ φ u + g (r - u)) : φ r ≤ sublinearFillIn (U : Set E) φ g r :=
  le_csInf (nonempty_image_sublinearFillIn U φ g r) fun _ ⟨u, hu, heq⟩ ↦ heq ▸ h u hu

/-- If $\varphi$ is globally subadditive on $E$ and $\varphi \le g$ everywhere on $E$, then
$\varphi(r) \le \varphi_{\mathrm{fill}}(r)$ for all $r \in E$. -/
theorem le_sublinearFillIn (U : AddSubgroup E) {φ g : E → ℝ} (hφ : Subadditive φ)
    (hφg : ∀ x : E, φ x ≤ g x) (r : E) : φ r ≤ sublinearFillIn (U : Set E) φ g r :=
  le_sublinearFillIn_of_forall_le fun u _ ↦ by
    have h_ab : u + (r - u) = r := by abel
    have hφ_ur : φ r ≤ φ u + φ (r - u) := by simpa only [h_ab] using hφ u (r - u)
    linarith [hφg (r - u)]

end FillIn

section FillInCounterexample

/-- Counterexample profile $\varphi_* : \mathbb{R} \to \mathbb{R}$ equal to $3/2$ at $x = 3/2$
and $0$ elsewhere. -/
noncomputable def fillInCounterexampleFun (x : ℝ) : ℝ := if x = 3 / 2 then 3 / 2 else 0

/-- Evaluation formula for `Subadditive.fillInCounterexampleFun x`. -/
@[simp, grind =] theorem fillInCounterexampleFun_apply (x : ℝ) :
    fillInCounterexampleFun x = if x = 3 / 2 then 3 / 2 else 0 := rfl

private lemma fillInCounterexampleFun_eq_zero_of_mem_zmultiples {u : ℝ}
    (hu : u ∈ AddSubgroup.zmultiples (1 : ℝ)) : fillInCounterexampleFun u = 0 := by
  have hne : u ≠ 3 / 2 := by
    rintro rfl
    rcases AddSubgroup.mem_zmultiples_iff.mp hu with ⟨k, hk⟩
    rw [zsmul_eq_mul, mul_one] at hk
    have hkR : (2 : ℝ) * (k : ℝ) = 3 := by linarith
    have hk2 : (2 : ℤ) * k = 3 := by exact_mod_cast hkR
    omega
  simp [hne]

/-- `Subadditive.fillInCounterexampleFun` is subadditive on $\mathbb{Z} \le \mathbb{R}$. -/
theorem subadditive_on_zmultiples_fillInCounterexampleFun :
    ∀ u ∈ AddSubgroup.zmultiples (1 : ℝ), ∀ v ∈ AddSubgroup.zmultiples (1 : ℝ),
      fillInCounterexampleFun (u + v) ≤
        fillInCounterexampleFun u + fillInCounterexampleFun v := by
  intro u hu v hv
  rw [fillInCounterexampleFun_eq_zero_of_mem_zmultiples
      ((AddSubgroup.zmultiples (1 : ℝ)).add_mem hu hv),
    fillInCounterexampleFun_eq_zero_of_mem_zmultiples hu,
    fillInCounterexampleFun_eq_zero_of_mem_zmultiples hv, add_zero]

/-- `Subadditive.fillInCounterexampleFun` satisfies $\varphi_*(x) \le |x|$ on $\mathbb{R}$. -/
theorem fillInCounterexampleFun_le_abs (x : ℝ) : fillInCounterexampleFun x ≤ |x| := by
  rw [fillInCounterexampleFun_apply]; split_ifs with hx
  · rw [hx]; norm_num
  · exact abs_nonneg x

/-- For $U = \mathbb{Z}$ and $g = |\cdot|$, `Subadditive.fillInCounterexampleFun` strictly exceeds
its subgroup fill-in at $3/2$. -/
theorem sublinearFillIn_fillInCounterexampleFun_lt :
    sublinearFillIn (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) fillInCounterexampleFun abs (3 / 2) <
      fillInCounterexampleFun (3 / 2) := by
  have hbd := bddBelow_image_sublinearFillIn subadditive_on_zmultiples_fillInCounterexampleFun
    abs_add_le (fun u _ ↦ fillInCounterexampleFun_le_abs u) (3 / 2)
  have h1_mem : (1 : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := AddSubgroup.mem_zmultiples 1
  have hle := csInf_le hbd ⟨1, h1_mem, rfl⟩
  rw [sublinearFillIn_apply]; dsimp only at hle
  rw [fillInCounterexampleFun_eq_zero_of_mem_zmultiples h1_mem] at hle
  have hval : fillInCounterexampleFun (3 / 2) = 3 / 2 := by simp
  have habs : |(3 / 2 : ℝ) - 1| = 1 / 2 := by norm_num
  linarith

end FillInCounterexample

end Subadditive

/-! ### 4. Quasi-periodic functions and linear detrending -/

namespace Function

section QuasiPeriodic

/-- A real-valued function $f : E \to \mathbb{R}$ is quasi-periodic with period $d \in E$ and
increment $c \in \mathbb{R}$ if $f(x + d) = f(x) + c$ for all $x \in E$. -/
def IsQuasiPeriodicWith {E : Type*} [Add E] (f : E → ℝ) (d : E) (c : ℝ) : Prop :=
  ∀ x : E, f (x + d) = f x + c

/-- Definitional equality expanding `Function.IsQuasiPeriodicWith f d c`. -/
theorem isQuasiPeriodicWith_def {E : Type*} [Add E] (f : E → ℝ) (d : E) (c : ℝ) :
    IsQuasiPeriodicWith f d c = ∀ x : E, f (x + d) = f x + c := rfl

/-- Unfolding equivalence for `Function.IsQuasiPeriodicWith f d c`: $f(x + d) = f(x) + c$ for all
$x \in E$. -/
@[simp, grind =] theorem isQuasiPeriodicWith_iff {E : Type*} [Add E] {f : E → ℝ} {d : E} {c : ℝ} :
    f.IsQuasiPeriodicWith d c ↔ ∀ x : E, f (x + d) = f x + c := Iff.rfl

/-- A function $f : E \to \mathbb{R}$ is quasi-periodic with period $d \in E$ if there exists
$c \in \mathbb{R}$ such that `Function.IsQuasiPeriodicWith f d c` holds. -/
def IsQuasiPeriodic {E : Type*} [Add E] (f : E → ℝ) (d : E) : Prop :=
  ∃ c : ℝ, f.IsQuasiPeriodicWith d c

/-- Definitional equality expanding `Function.IsQuasiPeriodic f d`. -/
theorem isQuasiPeriodic_def {E : Type*} [Add E] (f : E → ℝ) (d : E) :
    IsQuasiPeriodic f d = ∃ c : ℝ, f.IsQuasiPeriodicWith d c := rfl

/-- Unfolding equivalence for `Function.IsQuasiPeriodic f d`: existence of an increment
$c \in \mathbb{R}$ with `Function.IsQuasiPeriodicWith f d c`. -/
@[simp, grind =] theorem isQuasiPeriodic_iff {E : Type*} [Add E] {f : E → ℝ} {d : E} :
    f.IsQuasiPeriodic d ↔ ∃ c : ℝ, f.IsQuasiPeriodicWith d c := Iff.rfl

/-- Forgetting the explicit increment $c$ yields `Function.IsQuasiPeriodic`. -/
theorem IsQuasiPeriodicWith.isQuasiPeriodic {E : Type*} [Add E] {f : E → ℝ} {d : E} {c : ℝ}
    (hf : f.IsQuasiPeriodicWith d c) : f.IsQuasiPeriodic d := ⟨c, hf⟩

/-- Linear detrending on $\mathbb{R}$: for $d \ne 0$, $x \mapsto f(x) - (c / d) x$ is $d$-periodic
if and only if $f$ is quasi-periodic with period $d$ and increment $c$. -/
theorem periodic_sub_div_mul_iff_isQuasiPeriodicWith {d c : ℝ} (hd : d ≠ 0) (f : ℝ → ℝ) :
    Periodic (fun x ↦ f x - (c / d) * x) d ↔ f.IsQuasiPeriodicWith d c := by
  have hmul : ∀ x : ℝ, (c / d) * (x + d) = (c / d) * x + c := fun x ↦ by
    rw [mul_add, div_mul_cancel₀ c hd]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h x; dsimp only at hx; linarith [hmul x]
  · dsimp only; rw [h x, hmul x]; ring

/-- Coordinatewise linear detrending on $\mathbb{R}^I$: $x \mapsto f(x) - \sum_{i \in I} \alpha_i
x_i$ is $d$-periodic if and only if $f$ is quasi-periodic with period $d$ and increment
$\sum_{i \in I} \alpha_i d_i$. -/
theorem periodic_sub_dotProduct_iff_isQuasiPeriodicWith {I : Type*} [Fintype I]
    (α d : I → ℝ) (f : (I → ℝ) → ℝ) :
    Periodic (fun x ↦ f x - ∑ i, α i * x i) d ↔
      f.IsQuasiPeriodicWith d (∑ i, α i * d i) := by
  have hlin : ∀ x : I → ℝ, (∑ i, α i * (x + d) i) = (∑ i, α i * x i) + ∑ i, α i * d i :=
    fun x ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ mul_add (α i) (x i) (d i)
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h x; dsimp only at hx; linarith [hlin x]
  · dsimp only; rw [h x, hlin x]; ring

/-- Continuous nonlinear witness: $x \mapsto x + \min(\{x\}, 1 - \{x\})$ on $\mathbb{R}$ is
quasi-periodic with period $2$ and increment $2$. -/
theorem isQuasiPeriodicWith_add_min_fract :
    IsQuasiPeriodicWith (fun x : ℝ ↦ x + min (Int.fract x) (1 - Int.fract x)) 2 2 := fun x ↦ by
  have h2 : x + 2 = (x + 1) + 1 := by ring
  have hf : Int.fract (x + 2) = Int.fract x := by rw [h2, Int.fract_add_one, Int.fract_add_one]
  linarith [congr_arg (fun t ↦ min t (1 - t)) hf]

/-- The nonlinear profile $x \mapsto x + \min(\{x\}, 1 - \{x\})$ on $\mathbb{R}$ is quasi-periodic
with period $2$. -/
theorem isQuasiPeriodic_add_min_fract :
    IsQuasiPeriodic (fun x : ℝ ↦ x + min (Int.fract x) (1 - Int.fract x)) 2 :=
  isQuasiPeriodicWith_add_min_fract.isQuasiPeriodic

/-- The identity map on $\mathbb{R}$ is quasi-periodic with period $d$ and increment $d$. -/
theorem isQuasiPeriodicWith_id (d : ℝ) : IsQuasiPeriodicWith (fun x : ℝ ↦ x) d d := fun _ ↦ rfl

/-- The identity map on $\mathbb{R}$ is quasi-periodic with period $d$. -/
theorem isQuasiPeriodic_id (d : ℝ) : IsQuasiPeriodic (fun x : ℝ ↦ x) d :=
  (isQuasiPeriodicWith_id d).isQuasiPeriodic

/-- The quadratic map $x \mapsto x^2$ on $\mathbb{R}$ is not quasi-periodic with period $1$. -/
theorem not_isQuasiPeriodic_sq : ¬ IsQuasiPeriodic (fun x : ℝ ↦ x ^ 2) 1 := by
  rintro ⟨c, hc⟩; linarith [hc 0, hc 1]

/-- For every $c \in \mathbb{R}$, $x \mapsto x^2$ fails `Function.IsQuasiPeriodicWith _ 1 c`. -/
theorem not_isQuasiPeriodicWith_sq (c : ℝ) : ¬ IsQuasiPeriodicWith (fun x : ℝ ↦ x ^ 2) 1 c :=
  fun h ↦ not_isQuasiPeriodic_sq ⟨c, h⟩

end QuasiPeriodic

end Function

/-! ### 5. Hille–Phillips nonnegativity of bounded-below and periodic subadditive functions -/

namespace Subadditive

section HillePhillips

/-- Hille–Phillips lower-bound principle (existential form): every subadditive function
$f : E \to \mathbb{R}$ on an additive monoid bounded below on $E$ is everywhere nonnegative. -/
theorem nonneg_of_exists_le {E : Type*} [AddMonoid E] {f : E → ℝ} (hf : Subadditive f)
    (hbdd : ∃ M : ℝ, ∀ x : E, M ≤ f x) (x : E) : 0 ≤ f x := by
  obtain ⟨M, hM⟩ := hbdd
  by_contra hneg
  push Not at hneg
  obtain ⟨k, hk⟩ := exists_nat_gt (-M / -f x)
  have hlt : ((k + 1 : ℕ) : ℝ) * f x < M := by
    have hk' : -M / -f x < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith [(div_lt_iff₀ (neg_pos.mpr hneg)).mp hk']
  linarith [hM ((k + 1) • x), hf.map_nsmul_le (Nat.succ_le_succ (Nat.zero_le k)) x]

/-- Hille–Phillips lower-bound principle (`BddBelow` form): every subadditive function
$f : E \to \mathbb{R}$ on an additive monoid whose range is bounded below is nonnegative. -/
theorem nonneg_of_bddBelow {E : Type*} [AddMonoid E] {f : E → ℝ} (hf : Subadditive f)
    (hbdd : BddBelow (range f)) (x : E) : 0 ≤ f x := by
  obtain ⟨M, hM⟩ := hbdd
  exact hf.nonneg_of_exists_le ⟨M, fun y ↦ hM ⟨y, rfl⟩⟩ x

/-- Every continuous, subadditive, $d$-periodic function $f : \mathbb{R} \to \mathbb{R}$ with
$d \ne 0$ is everywhere nonnegative. -/
theorem nonneg_of_continuous_of_periodic {f : ℝ → ℝ} {d : ℝ} (hd : d ≠ 0) (hcont : Continuous f)
    (hf : Subadditive f) (hper : Function.Periodic f d) (x : ℝ) : 0 ≤ f x := by
  have hd_pos : 0 < |d| := abs_pos.mpr hd
  have hper_abs : Function.Periodic f |d| := by
    rcases le_or_gt 0 d with hd0 | hd0
    · rwa [abs_of_nonneg hd0]
    · rw [abs_of_neg hd0]; exact hper.neg
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd_pos.le)
    hcont.continuousOn
  refine hf.nonneg_of_exists_le ⟨f x₀, fun y ↦ ?_⟩ x
  let k : ℤ := ⌊y / |d|⌋
  let r : ℝ := y - (k : ℝ) * |d|
  have hr_nonneg : 0 ≤ r := by linarith [(le_div_iff₀ hd_pos).mp (Int.floor_le (y / |d|))]
  have hr_le : r ≤ |d| := by
    linarith [(div_lt_iff₀ hd_pos).mp (Int.lt_floor_add_one (y / |d|))]
  have hy : y = r + k • |d| := by dsimp only [r]; rw [zsmul_eq_mul]; ring
  rw [hy, hper_abs.zsmul k r]
  exact hx₀ ⟨hr_nonneg, hr_le⟩

/-- Every continuous, subadditive, $\mathbb{Z}^n$-periodic function
$f : (\mathrm{Fin}\, n \to \mathbb{R}) \to \mathbb{R}$ is everywhere nonnegative. -/
theorem nonneg_of_continuous_of_intPeriodic_pi {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hcont : Continuous f) (hf : Subadditive f)
    (hper : ∀ (k : Fin n → ℤ) (x : Fin n → ℝ), f (x + fun i ↦ (k i : ℝ)) = f x)
    (x : Fin n → ℝ) : 0 ≤ f x := by
  have hK : IsCompact (univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hne : (univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1).Nonempty :=
    ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMinOn hne hcont.continuousOn
  refine hf.nonneg_of_exists_le ⟨f x₀, fun y ↦ ?_⟩ x
  let k : Fin n → ℤ := fun i ↦ ⌊y i⌋
  let r : Fin n → ℝ := fun i ↦ y i - (k i : ℝ)
  have hr_mem : r ∈ univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1 := fun i _ ↦
    ⟨sub_nonneg.mpr (Int.floor_le (y i)), by linarith [Int.lt_floor_add_one (y i)]⟩
  have hy_eq : y = r + fun i ↦ (k i : ℝ) := funext fun i ↦ (sub_add_cancel _ _).symm
  rw [hy_eq, hper k r]
  exact hx₀ hr_mem

/-- Every continuous, subadditive, $\mathbb{Z}^n$-periodic function
$f : \mathrm{EuclideanSpace}\, \mathbb{R}\, (\mathrm{Fin}\, n) \to \mathbb{R}$ is everywhere
nonnegative. -/
theorem nonneg_of_continuous_of_intPeriodic {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : Continuous f) (hf : Subadditive f)
    (hper : ∀ (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)),
      f (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = f x)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ f x := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hcont' : Continuous (fun y : Fin n → ℝ ↦ f (e.symm y)) := hcont.comp e.symm.continuous
  have hf' : Subadditive (fun y : Fin n → ℝ ↦ f (e.symm y)) :=
    hf.comp_addMonoidHom e.symm.toLinearEquiv.toAddMonoidHom
  have hper' : ∀ (k : Fin n → ℤ) (y : Fin n → ℝ),
      f (e.symm (y + fun i ↦ (k i : ℝ))) = f (e.symm y) := fun k y ↦ by
    rw [map_add]; exact hper k (e.symm y)
  simpa [e] using nonneg_of_continuous_of_intPeriodic_pi hcont' hf' hper' x.ofLp

end HillePhillips

end Subadditive
