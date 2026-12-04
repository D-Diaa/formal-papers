module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Dirichlet Green's Kernels for Causal Profiles and Abstract Hybrid Lyapunov Inequalities

Develops compact-interval function and kernel supremum norms, abstract causal-profile two-point
Dirichlet Green's kernels $G_\varphi(t, u)$ on $[a, b]^2$, their nonnegativity and
diagonal/midpoint extremum theory for monotone concave profiles, integral representation and
abstract homogeneous/perturbed hybrid Lyapunov inequalities, and the Riemann–Liouville fractional
power profile $\varphi_\alpha(x) = x^{\alpha - 1} / \Gamma(\alpha)$ for $1 < \alpha \le 2$.

## Main declarations

- `ODE.supNormIcc`, `ODE.kernelSupNormIcc`: compact-interval uniform supremum norms for scalar
  functions on $[a, b]$ and bivariate kernels on $[a, b]^2$, with characterization, attainment,
  and positivity APIs.
- `ODE.profileGreenKernel`: causal-profile two-point Dirichlet Green's kernel
  $G_\varphi(t, u) = \varphi(t - a)\varphi(b - u)/\varphi(b - a) -
  \mathbf{1}_{u \le t}\varphi(t - u)$
  with branch formulas, diagonal/midpoint evaluations, boundary vanishing, and joint continuity.
- `ODE.profileGreenKernel_nonneg`, `ODE.profileGreenKernel_le_diag_of_le`,
  `ODE.profileGreenKernel_le_diag`, `ODE.sSup_profileGreenKernel_Icc_eq_diag`,
  `ODE.profileGreenKernel_diag_le_midpoint`, `ODE.profileGreenKernel_diag_lt_midpoint_of_ne`,
  `ODE.sSup_profileGreenKernel_diag_Icc_eq_midpoint`,
  `ODE.kernelSupNormIcc_profileGreenKernel_eq_midpoint`: nonnegativity, diagonal maximum, strict
  midpoint maximality, and global kernel-norm evaluation for monotone concave profiles.
- `ODE.integral_profileGreenKernel_mul_eq_sub`, `ODE.pos_params_of_hybrid_perturbed`,
  `ODE.inv_mul_kernelSupNormIcc_le_integral_abs_of_hybrid_perturbed`,
  `ODE.inv_mul_kernelSupNormIcc_le_integral_abs_of_hybrid_homogeneous`,
  `ODE.div_midpoint_sq_lt_integral_abs_of_profileGreenKernel_perturbed`,
  `ODE.div_midpoint_sq_lt_integral_abs_of_profileGreenKernel_homogeneous`: causal Green's integral
  decomposition, positivity of hybrid parameters and kernel norm, general kernel-supremum hybrid
  Lyapunov inequalities, and strict concave-profile midpoint Lyapunov inequalities.
- `ODE.fractionalPowerProfile`, `ODE.continuousOn_fractionalPowerProfile`,
  `ODE.strictMonoOn_fractionalPowerProfile`, `ODE.concaveOn_fractionalPowerProfile`,
  `ODE.profileGreenKernel_fractionalPowerProfile_midpoint`: fractional power profile
  $\varphi_\alpha(x) = x^{\alpha - 1} / \Gamma(\alpha)$ and its concavity and midpoint kernel
  evaluation.
- `ODE.kernelSupNormIcc_profileGreenKernel_two_zero_one`, `ODE.profileGreenKernel_sq_half`,
  `ODE.profileGreenKernel_sq_three_quarters`, `ODE.profileGreenKernel_sq_gt_diag`:
  classical order-$2$ positive non-vacuity witness ($\|G\|_{[0, 1]^2} = 1/4$) and convex-profile
  sharpness counterexample ($1/16 < 5/64$) showing concavity is essential for diagonal maximality.
-/

@[expose] public section

open MeasureTheory Set

namespace ODE

/-! ### Compact-Interval Function and Kernel Supremum Norms -/

section SupNorms

/-- Compact-interval uniform supremum norm $\|f\|_{[a, b]} = \sup_{t \in [a, b]} |f(t)|$. -/
noncomputable def supNormIcc (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |f t|) '' Icc a b)

/-- Definitional unfolding of `ODE.supNormIcc`. -/
lemma supNormIcc_def (a b : ℝ) (f : ℝ → ℝ) :
    supNormIcc a b f = sSup ((fun t ↦ |f t|) '' Icc a b) := rfl

/-- The compact-interval supremum norm of the zero function is `0`. -/
@[simp, grind =] theorem supNormIcc_zero (a b : ℝ) :
    supNormIcc a b (0 : ℝ → ℝ) = 0 := by
  rw [supNormIcc_def]
  rcases (Icc a b).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · simp [hne.image_const]

/-- Negating a function leaves its compact-interval supremum norm unchanged. -/
@[simp, grind =] theorem supNormIcc_neg (a b : ℝ) (f : ℝ → ℝ) :
    supNormIcc a b (-f) = supNormIcc a b f := by
  simp [supNormIcc_def]

private lemma bddAbove_abs_image_Icc {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    BddAbove ((fun t ↦ |f t|) '' Icc a b) :=
  (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove

/-- For a function continuous on $[a, b]$, every pointwise value $|f(t)|$ ($t \in [a, b]$) is
bounded above by `supNormIcc a b f`. -/
theorem abs_le_supNormIcc {a b t : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    |f t| ≤ supNormIcc a b f :=
  le_csSup (bddAbove_abs_image_Icc hf) ⟨t, ht, rfl⟩

/-- For $a \le b$ and $f$ continuous on $[a, b]$, `supNormIcc a b f` is nonnegative. -/
theorem supNormIcc_nonneg {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    0 ≤ supNormIcc a b f :=
  (abs_nonneg (f a)).trans (abs_le_supNormIcc hf ⟨le_rfl, hab⟩)

/-- Upper-bound characterization of `supNormIcc a b f` for $a \le b$ and $f$ continuous on
$[a, b]$. -/
theorem supNormIcc_le_iff {a b M : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    supNormIcc a b f ≤ M ↔ ∀ t ∈ Icc a b, |f t| ≤ M := by
  rw [supNormIcc_def, csSup_le_iff (bddAbove_abs_image_Icc hf)
    ((nonempty_Icc.mpr hab).image _)]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- If $f$ is continuous on $[a, b]$ and nonzero at some point of $[a, b]$, then
`0 < supNormIcc a b f`. -/
theorem supNormIcc_pos_of_exists_ne_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (h : ∃ t ∈ Icc a b, f t ≠ 0) :
    0 < supNormIcc a b f := by
  obtain ⟨t, ht, hft⟩ := h
  exact (abs_pos.mpr hft).trans_le (abs_le_supNormIcc hf ht)

/-- Extreme-value attainment for `supNormIcc`: for $a \le b$ and $f$ continuous on $[a, b]$,
there exists $t \in [a, b]$ with $|f(t)| = \mathrm{supNormIcc}\ a\ b\ f$. -/
theorem exists_mem_Icc_abs_eq_supNormIcc {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ t ∈ Icc a b, |f t| = supNormIcc a b f := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.abs
  refine ⟨t, ht, le_antisymm (abs_le_supNormIcc hf ht) ?_⟩
  exact (supNormIcc_le_iff hab hf).mpr fun s hs ↦ hmax hs

/-- Compact-square uniform supremum norm
$\|G\|_{[a, b]^2} = \sup_{(t, u) \in [a, b]^2} |G(t, u)|$ for a bivariate kernel $G$. -/
noncomputable def kernelSupNormIcc (a b : ℝ) (G : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |G p.1 p.2|) '' (Icc a b ×ˢ Icc a b))

/-- Definitional unfolding of `ODE.kernelSupNormIcc`. -/
lemma kernelSupNormIcc_def (a b : ℝ) (G : ℝ → ℝ → ℝ) :
    kernelSupNormIcc a b G = sSup ((fun p : ℝ × ℝ ↦ |G p.1 p.2|) '' (Icc a b ×ˢ Icc a b)) := rfl

/-- The compact-square kernel supremum norm of the zero kernel is `0`. -/
@[simp, grind =] theorem kernelSupNormIcc_zero (a b : ℝ) :
    kernelSupNormIcc a b (0 : ℝ → ℝ → ℝ) = 0 := by
  rw [kernelSupNormIcc_def]
  rcases (Icc a b ×ˢ Icc a b).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · simp [hne.image_const]

private lemma bddAbove_abs_image_Icc_prod {a b : ℝ} {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b)) :
    BddAbove ((fun p : ℝ × ℝ ↦ |G p.1 p.2|) '' (Icc a b ×ˢ Icc a b)) :=
  ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hG.abs).bddAbove

/-- For a jointly continuous kernel $G$ on $[a, b]^2$, every pointwise value $|G(t, u)|$
($t, u \in [a, b]$) is bounded above by `kernelSupNormIcc a b G`. -/
theorem abs_le_kernelSupNormIcc {a b t u : ℝ} {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b))
    (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) :
    |G t u| ≤ kernelSupNormIcc a b G :=
  le_csSup (bddAbove_abs_image_Icc_prod hG) ⟨(t, u), ⟨ht, hu⟩, rfl⟩

/-- For $a \le b$ and a jointly continuous kernel $G$ on $[a, b]^2$, `kernelSupNormIcc a b G` is
nonnegative. -/
theorem kernelSupNormIcc_nonneg {a b : ℝ} {G : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hG : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b)) :
    0 ≤ kernelSupNormIcc a b G :=
  (abs_nonneg (G a a)).trans (abs_le_kernelSupNormIcc hG ⟨le_rfl, hab⟩ ⟨le_rfl, hab⟩)

/-- Upper-bound characterization of `kernelSupNormIcc a b G` for $a \le b$ and jointly continuous
$G$ on $[a, b]^2$. -/
theorem kernelSupNormIcc_le_iff {a b M : ℝ} {G : ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hG : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b)) :
    kernelSupNormIcc a b G ≤ M ↔ ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, |G t u| ≤ M := by
  have hne : (Icc a b ×ˢ Icc a b).Nonempty := (nonempty_Icc.mpr hab).prod (nonempty_Icc.mpr hab)
  rw [kernelSupNormIcc_def, csSup_le_iff (bddAbove_abs_image_Icc_prod hG) (hne.image _)]
  constructor
  · intro h t ht u hu
    exact h _ ⟨(t, u), ⟨ht, hu⟩, rfl⟩
  · rintro h _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    exact h t ht u hu

end SupNorms

/-! ### Causal-Profile Two-Point Dirichlet Green's Kernel -/

section ProfileGreenKernel

/-- Causal-profile two-point Dirichlet Green's kernel on $[a, b]^2$ generated by a profile
$\varphi : \mathbb{R} \to \mathbb{R}$:
$G_\varphi(t, u) = \frac{\varphi(t - a)\varphi(b - u)}{\varphi(b - a)} - \varphi(t - u)$ for
$u \le t$, and $G_\varphi(t, u) = \frac{\varphi(t - a)\varphi(b - u)}{\varphi(b - a)}$ for
$t < u$. -/
noncomputable def profileGreenKernel (φ : ℝ → ℝ) (a b t u : ℝ) : ℝ :=
  if u ≤ t then φ (t - a) * φ (b - u) / φ (b - a) - φ (t - u)
  else φ (t - a) * φ (b - u) / φ (b - a)

/-- Definitional unfolding of `ODE.profileGreenKernel`. -/
lemma profileGreenKernel_def (φ : ℝ → ℝ) (a b t u : ℝ) :
    profileGreenKernel φ a b t u =
      if u ≤ t then φ (t - a) * φ (b - u) / φ (b - a) - φ (t - u)
      else φ (t - a) * φ (b - u) / φ (b - a) := rfl

/-- Lower-triangular branch ($u \le t$) of `ODE.profileGreenKernel`. -/
theorem profileGreenKernel_of_le (φ : ℝ → ℝ) (a b : ℝ) {t u : ℝ} (hut : u ≤ t) :
    profileGreenKernel φ a b t u =
      φ (t - a) * φ (b - u) / φ (b - a) - φ (t - u) := by
  simp [profileGreenKernel_def, hut]

/-- Strict upper-triangular branch ($t < u$) of `ODE.profileGreenKernel`. -/
theorem profileGreenKernel_of_lt (φ : ℝ → ℝ) (a b : ℝ) {t u : ℝ} (htu : t < u) :
    profileGreenKernel φ a b t u = φ (t - a) * φ (b - u) / φ (b - a) := by
  simp [profileGreenKernel_def, not_le.mpr htu]

/-- Closed upper-triangular branch ($t \le u$) of `ODE.profileGreenKernel` when $\varphi(0) = 0$. -/
theorem profileGreenKernel_of_ge {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (a b : ℝ) {t u : ℝ} (htu : t ≤ u) :
    profileGreenKernel φ a b t u = φ (t - a) * φ (b - u) / φ (b - a) := by
  rcases htu.eq_or_lt with rfl | hlt
  · rw [profileGreenKernel_of_le φ a b le_rfl, sub_self, hφ0, sub_zero]
  · exact profileGreenKernel_of_lt φ a b hlt

/-- Diagonal evaluation $G_\varphi(u, u) = \varphi(u - a)\varphi(b - u)/\varphi(b - a)$ when
$\varphi(0) = 0$. -/
@[simp, grind =] theorem profileGreenKernel_diag {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (a b u : ℝ) :
    profileGreenKernel φ a b u u = φ (u - a) * φ (b - u) / φ (b - a) :=
  profileGreenKernel_of_ge hφ0 a b le_rfl

/-- Midpoint evaluation
$G_\varphi\bigl(\frac{a + b}{2}, \frac{a + b}{2}\bigr) =
  \frac{(\varphi((b - a)/2))^2}{\varphi(b - a)}$ when $\varphi(0) = 0$. -/
theorem profileGreenKernel_midpoint {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (a b : ℝ) :
    profileGreenKernel φ a b ((a + b) / 2) ((a + b) / 2) =
      (φ ((b - a) / 2)) ^ 2 / φ (b - a) := by
  rw [profileGreenKernel_diag hφ0, show (a + b) / 2 - a = (b - a) / 2 by ring,
    show b - (a + b) / 2 = (b - a) / 2 by ring, sq]

/-- Left Dirichlet boundary vanishing: $G_\varphi(a, u) = 0$ for $a \le u$ when
$\varphi(0) = 0$. -/
@[simp, grind =] theorem profileGreenKernel_left_eq_zero {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    {a b u : ℝ} (hau : a ≤ u) :
    profileGreenKernel φ a b a u = 0 := by
  rw [profileGreenKernel_of_ge hφ0 a b hau, sub_self, hφ0, zero_mul, zero_div]

/-- Right Dirichlet boundary vanishing: $G_\varphi(b, u) = 0$ for $u \le b$ when
$\varphi(b - a) \ne 0$. -/
@[simp, grind =] theorem profileGreenKernel_right_eq_zero {φ : ℝ → ℝ} {a b u : ℝ}
    (hφba : φ (b - a) ≠ 0) (hub : u ≤ b) :
    profileGreenKernel φ a b b u = 0 := by
  rw [profileGreenKernel_of_le φ a b hub, mul_div_cancel_left₀ _ hφba, sub_self]

/-- Joint continuity of `ODE.profileGreenKernel` on $[a, b]^2$ whenever $\varphi(0) = 0$ and
$\varphi$ is continuous on $[0, b - a]$. -/
theorem continuousOn_profileGreenKernel {φ : ℝ → ℝ} {a b : ℝ}
    (hφ0 : φ 0 = 0) (hφ : ContinuousOn φ (Icc 0 (b - a))) :
    ContinuousOn (Function.uncurry (profileGreenKernel φ a b)) (Icc a b ×ˢ Icc a b) := by
  let g : ℝ × ℝ → ℝ := fun p ↦
    φ (p.1 - a) * φ (b - p.2) / φ (b - a) - φ (max (p.1 - p.2) 0)
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ φ (p.1 - a)) (Icc a b ×ˢ Icc a b) :=
    hφ.comp (continuous_fst.sub continuous_const).continuousOn fun p hp ↦
      ⟨sub_nonneg.mpr hp.1.1, sub_le_sub_right hp.1.2 a⟩
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ φ (b - p.2)) (Icc a b ×ˢ Icc a b) :=
    hφ.comp (continuous_const.sub continuous_snd).continuousOn fun p hp ↦
      ⟨sub_nonneg.mpr hp.2.2, sub_le_sub_left hp.2.1 b⟩
  have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ φ (max (p.1 - p.2) 0)) (Icc a b ×ˢ Icc a b) :=
    hφ.comp ((continuous_fst.sub continuous_snd).max continuous_const).continuousOn fun p hp ↦
      ⟨le_max_right _ _, max_le (sub_le_sub hp.1.2 hp.2.1) (sub_nonneg.mpr (hp.1.1.trans hp.1.2))⟩
  have hg : ContinuousOn g (Icc a b ×ˢ Icc a b) := ((h1.mul h2).div_const _).sub h3
  refine hg.congr fun p _ ↦ ?_
  dsimp only [Function.uncurry, g]
  by_cases hle : p.2 ≤ p.1
  · rw [profileGreenKernel_of_le φ a b hle, max_eq_left (sub_nonneg.mpr hle)]
  · have hlt : p.1 < p.2 := lt_of_not_ge hle
    rw [profileGreenKernel_of_lt φ a b hlt, max_eq_right (sub_nonpos.mpr hlt.le), hφ0, sub_zero]

end ProfileGreenKernel

/-! ### Monotone Concave Profile Extremum Theorems -/

section ConcaveProfileExtrema

private lemma sSup_image_eq_of_le {α : Type*} {s : Set α} {f : α → ℝ} {x₀ : α}
    (hx₀ : x₀ ∈ s) (hle : ∀ x ∈ s, f x ≤ f x₀) :
    sSup (f '' s) = f x₀ := by
  have hbdd : BddAbove (f '' s) := ⟨f x₀, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩
  refine le_antisymm (csSup_le ⟨f x₀, x₀, hx₀, rfl⟩ ?_) (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩
  exact hle x hx

private lemma concaveOn_subadd {φ : ℝ → ℝ} {L x y : ℝ}
    (hφ0 : φ 0 = 0) (hconc : ConcaveOn ℝ (Icc 0 L) φ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ L) :
    φ (x + y) ≤ φ x + φ y := by
  rcases (add_nonneg hx hy).eq_or_lt with h0 | hpos
  · simp [show x = 0 by linarith, show y = 0 by linarith, hφ0]
  · have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, (add_nonneg hx hy).trans hxy⟩
    have hxyL : x + y ∈ Icc 0 L := ⟨hpos.le, hxy⟩
    have h1 := hconc.2 h0L hxyL (div_nonneg hy hpos.le) (div_nonneg hx hpos.le)
      (by field_simp [hpos.ne']; ring)
    have h2 := hconc.2 h0L hxyL (div_nonneg hx hpos.le) (div_nonneg hy hpos.le)
      (by field_simp [hpos.ne'])
    simp only [smul_eq_mul, hφ0, mul_zero, zero_add] at h1 h2
    rw [div_mul_cancel₀ x hpos.ne'] at h1
    rw [div_mul_cancel₀ y hpos.ne'] at h2
    have hsum : x / (x + y) * φ (x + y) + y / (x + y) * φ (x + y) = φ (x + y) := by
      field_simp [hpos.ne']
    linarith

private lemma concaveOn_avg_sq_le_midpoint_sq {φ : ℝ → ℝ} {a b u : ℝ}
    (hφ0 : φ 0 = 0) (hmono : MonotoneOn φ (Icc 0 (b - a)))
    (hconc : ConcaveOn ℝ (Icc 0 (b - a)) φ) (hu : u ∈ Icc a b) :
    ((φ (u - a) + φ (b - u)) / 2) ^ 2 ≤ (φ ((b - a) / 2)) ^ 2 := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 (b - a) := ⟨le_rfl, sub_nonneg.mpr (hu.1.trans hu.2)⟩
  have hua_mem : u - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr hu.1, sub_le_sub_right hu.2 a⟩
  have hbu_mem : b - u ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr hu.2, sub_le_sub_left hu.1 b⟩
  have hφua : 0 ≤ φ (u - a) := hφ0 ▸ hmono h0_mem hua_mem hua_mem.1
  have hφbu : 0 ≤ φ (b - u) := hφ0 ▸ hmono h0_mem hbu_mem hbu_mem.1
  have hmid := hconc.2 hua_mem hbu_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * (u - a) + 1 / 2 * (b - u) = (b - a) / 2 by ring] at hmid
  nlinarith [hmid, hφua, hφbu]

/-- Nonnegativity of `ODE.profileGreenKernel` on $[a, b]^2$ for any monotone concave profile
$\varphi$ on $[0, b - a]$ satisfying $\varphi(0) = 0$ and $\varphi(b - a) > 0$. -/
theorem profileGreenKernel_nonneg {φ : ℝ → ℝ} {a b t u : ℝ}
    (hφ0 : φ 0 = 0) (hmono : MonotoneOn φ (Icc 0 (b - a)))
    (hconc : ConcaveOn ℝ (Icc 0 (b - a)) φ) (hφba : 0 < φ (b - a))
    (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) :
    0 ≤ profileGreenKernel φ a b t u := by
  have hab : a ≤ b := ht.1.trans ht.2
  have h0_mem : (0 : ℝ) ∈ Icc 0 (b - a) := ⟨le_rfl, sub_nonneg.mpr hab⟩
  have hta_mem : t - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
  have hbu_mem : b - u ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr hu.2, sub_le_sub_left hu.1 b⟩
  have hφta : 0 ≤ φ (t - a) := hφ0 ▸ hmono h0_mem hta_mem hta_mem.1
  have hφbu : 0 ≤ φ (b - u) := hφ0 ▸ hmono h0_mem hbu_mem hbu_mem.1
  by_cases hut : u ≤ t
  · rw [profileGreenKernel_of_le φ a b hut, sub_nonneg, le_div_iff₀ hφba]
    have htu_mem : t - u ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr hut, sub_le_sub ht.2 hu.1⟩
    have hba_mem : b - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr hab, le_rfl⟩
    have hφtu : 0 ≤ φ (t - u) := hφ0 ▸ hmono h0_mem htu_mem htu_mem.1
    have hy : 0 ≤ u - a := sub_nonneg.mpr hu.1
    have hz : 0 ≤ b - t := sub_nonneg.mpr ht.2
    rcases (add_nonneg hy hz).eq_or_lt with hyz0 | hyz_pos
    · rw [show t - a = t - u by linarith, show b - u = b - a by linarith]
    · set lam : ℝ := (u - a) / ((u - a) + (b - t))
      have hlam_nn : 0 ≤ lam := div_nonneg hy hyz_pos.le
      have h1lam_nn : 0 ≤ 1 - lam := by
        rw [sub_nonneg, div_le_one hyz_pos]; linarith
      have hc1 := hconc.2 htu_mem hba_mem h1lam_nn hlam_nn (sub_add_cancel 1 lam)
      have hc2 := hconc.2 htu_mem hba_mem hlam_nn h1lam_nn (by ring)
      simp only [smul_eq_mul] at hc1 hc2
      have hcomb1 : (1 - lam) * (t - u) + lam * (b - a) = t - a := by
        dsimp only [lam]; field_simp [hyz_pos.ne']; ring
      have hcomb2 : lam * (t - u) + (1 - lam) * (b - a) = b - u := by
        dsimp only [lam]; field_simp [hyz_pos.ne']; ring
      rw [hcomb1] at hc1
      rw [hcomb2] at hc2
      have hprod : ((1 - lam) * φ (t - u) + lam * φ (b - a)) *
          (lam * φ (t - u) + (1 - lam) * φ (b - a)) ≤ φ (t - a) * φ (b - u) :=
        mul_le_mul hc1 hc2 (by positivity) hφta
      have hid : ((1 - lam) * φ (t - u) + lam * φ (b - a)) *
          (lam * φ (t - u) + (1 - lam) * φ (b - a)) =
          φ (t - u) * φ (b - a) + lam * (1 - lam) * (φ (b - a) - φ (t - u)) ^ 2 := by ring
      nlinarith [sq_nonneg (φ (b - a) - φ (t - u)), mul_nonneg hlam_nn h1lam_nn]
  · rw [profileGreenKernel_of_lt φ a b (lt_of_not_ge hut)]
    exact div_nonneg (mul_nonneg hφta hφbu) hφba.le

/-- Unconditional upper-triangular diagonal bound: for any monotone profile $\varphi$ on
$[0, b - a]$ with $\varphi(0) = 0$ and $\varphi(b - a) > 0$, if $a \le t \le u \le b$, then
$G_\varphi(t, u) \le G_\varphi(u, u)$. -/
theorem profileGreenKernel_le_diag_of_le {φ : ℝ → ℝ} {a b t u : ℝ}
    (hφ0 : φ 0 = 0) (hmono : MonotoneOn φ (Icc 0 (b - a))) (hφba : 0 < φ (b - a))
    (hat : a ≤ t) (htu : t ≤ u) (hub : u ≤ b) :
    profileGreenKernel φ a b t u ≤ profileGreenKernel φ a b u u := by
  have hab : a ≤ b := hat.trans (htu.trans hub)
  have h0_mem : (0 : ℝ) ∈ Icc 0 (b - a) := ⟨le_rfl, sub_nonneg.mpr hab⟩
  have hta_mem : t - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr hat, sub_le_sub_right (htu.trans hub) a⟩
  have hua_mem : u - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr (hat.trans htu), sub_le_sub_right hub a⟩
  have hbu_mem : b - u ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr hub, sub_le_sub_left (hat.trans htu) b⟩
  have hφbu : 0 ≤ φ (b - u) := hφ0 ▸ hmono h0_mem hbu_mem hbu_mem.1
  rw [profileGreenKernel_of_ge hφ0 a b htu, profileGreenKernel_diag hφ0]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hmono hta_mem hua_mem (sub_le_sub_right htu a)) hφbu) hφba.le

/-- Pointwise vertical diagonal bound: for any monotone concave profile $\varphi$ on $[0, b - a]$
with $\varphi(0) = 0$ and $\varphi(b - a) > 0$, $G_\varphi(t, u) \le G_\varphi(u, u)$ for all
$t, u \in [a, b]$. -/
theorem profileGreenKernel_le_diag {φ : ℝ → ℝ} {a b t u : ℝ}
    (hφ0 : φ 0 = 0) (hmono : MonotoneOn φ (Icc 0 (b - a)))
    (hconc : ConcaveOn ℝ (Icc 0 (b - a)) φ) (hφba : 0 < φ (b - a))
    (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) :
    profileGreenKernel φ a b t u ≤ profileGreenKernel φ a b u u := by
  rcases le_or_gt t u with htu | hut
  · exact profileGreenKernel_le_diag_of_le hφ0 hmono hφba ht.1 htu hu.2
  · have hab : a ≤ b := ht.1.trans ht.2
    have h0_mem : (0 : ℝ) ∈ Icc 0 (b - a) := ⟨le_rfl, sub_nonneg.mpr hab⟩
    have hta_mem : t - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
    have hua_mem : u - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr hu.1, sub_le_sub_right hu.2 a⟩
    have hbu_mem : b - u ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr hu.2, sub_le_sub_left hu.1 b⟩
    have hba_mem : b - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr hab, le_rfl⟩
    have hφbu_nn : 0 ≤ φ (b - u) := hφ0 ▸ hmono h0_mem hbu_mem hbu_mem.1
    have hφbu_le : φ (b - u) ≤ φ (b - a) := hmono hbu_mem hba_mem hbu_mem.2
    have hsub : φ (t - a) - φ (u - a) ≤ φ (t - u) := by
      have h := concaveOn_subadd hφ0 hconc (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hut.le)
        (by linarith [ht.2])
      rw [show u - a + (t - u) = t - a by ring] at h
      linarith
    have hdiff_nn : 0 ≤ φ (t - a) - φ (u - a) :=
      sub_nonneg.mpr (hmono hua_mem hta_mem (sub_le_sub_right hut.le a))
    rw [profileGreenKernel_of_le φ a b hut.le, profileGreenKernel_diag hφ0,
      sub_le_iff_le_add, ← sub_le_iff_le_add', ← sub_div, ← sub_mul, div_le_iff₀ hφba]
    exact mul_le_mul hsub hφbu_le hφbu_nn (hdiff_nn.trans hsub)

/-- Exact vertical supremum identity: for a monotone concave profile $\varphi$ on $[0, b - a]$
with $\varphi(0) = 0$ and $\varphi(b - a) > 0$,
$\sup_{t \in [a, b]} G_\varphi(t, u) = G_\varphi(u, u)$ for every $u \in [a, b]$. -/
theorem sSup_profileGreenKernel_Icc_eq_diag {φ : ℝ → ℝ} {a b u : ℝ}
    (hφ0 : φ 0 = 0) (hmono : MonotoneOn φ (Icc 0 (b - a)))
    (hconc : ConcaveOn ℝ (Icc 0 (b - a)) φ) (hφba : 0 < φ (b - a))
    (hu : u ∈ Icc a b) :
    sSup ((fun t ↦ profileGreenKernel φ a b t u) '' Icc a b) =
      profileGreenKernel φ a b u u :=
  sSup_image_eq_of_le hu fun _ ht ↦ profileGreenKernel_le_diag hφ0 hmono hconc hφba ht hu

/-- Pointwise diagonal midpoint bound: for a monotone concave profile $\varphi$ on $[0, b - a]$
with $\varphi(0) = 0$ and $\varphi(b - a) > 0$,
$G_\varphi(u, u) \le G_\varphi\bigl(\frac{a + b}{2}, \frac{a + b}{2}\bigr)$ for all
$u \in [a, b]$. -/
theorem profileGreenKernel_diag_le_midpoint {φ : ℝ → ℝ} {a b u : ℝ}
    (hφ0 : φ 0 = 0) (hmono : MonotoneOn φ (Icc 0 (b - a)))
    (hconc : ConcaveOn ℝ (Icc 0 (b - a)) φ) (hφba : 0 < φ (b - a))
    (hu : u ∈ Icc a b) :
    profileGreenKernel φ a b u u ≤
      profileGreenKernel φ a b ((a + b) / 2) ((a + b) / 2) := by
  have hsq := concaveOn_avg_sq_le_midpoint_sq hφ0 hmono hconc hu
  rw [profileGreenKernel_diag hφ0, profileGreenKernel_midpoint hφ0]
  refine div_le_div_of_nonneg_right ?_ hφba.le
  nlinarith [sq_nonneg (φ (u - a) - φ (b - u)), hsq]

/-- Strict diagonal midpoint maximality: for a strictly monotone concave profile $\varphi$ on
$[0, b - a]$ with $\varphi(0) = 0$, every $u \in [a, b]$ with $u \ne \frac{a + b}{2}$ satisfies
$G_\varphi(u, u) < G_\varphi\bigl(\frac{a + b}{2}, \frac{a + b}{2}\bigr)$. -/
theorem profileGreenKernel_diag_lt_midpoint_of_ne {φ : ℝ → ℝ} {a b u : ℝ}
    (hφ0 : φ 0 = 0) (hstrict : StrictMonoOn φ (Icc 0 (b - a)))
    (hconc : ConcaveOn ℝ (Icc 0 (b - a)) φ) (hu : u ∈ Icc a b) (hne : u ≠ (a + b) / 2) :
    profileGreenKernel φ a b u u <
      profileGreenKernel φ a b ((a + b) / 2) ((a + b) / 2) := by
  have hab : a < b := (hu.1.trans hu.2).lt_of_ne fun heq ↦ hne (by linarith [hu.1, hu.2])
  have hba : 0 < b - a := sub_pos.mpr hab
  have hφba : 0 < φ (b - a) := hφ0 ▸ hstrict ⟨le_rfl, hba.le⟩ ⟨hba.le, le_rfl⟩ hba
  have hua_mem : u - a ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr hu.1, sub_le_sub_right hu.2 a⟩
  have hbu_mem : b - u ∈ Icc 0 (b - a) := ⟨sub_nonneg.mpr hu.2, sub_le_sub_left hu.1 b⟩
  have hφ_ne : φ (u - a) ≠ φ (b - u) :=
    fun heq ↦ hne (by linarith [hstrict.injOn hua_mem hbu_mem heq])
  have hdiff_sq : 0 < (φ (u - a) - φ (b - u)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hφ_ne)
  have hsq := concaveOn_avg_sq_le_midpoint_sq hφ0 hstrict.monotoneOn hconc hu
  rw [profileGreenKernel_diag hφ0, profileGreenKernel_midpoint hφ0]
  refine div_lt_div_of_pos_right ?_ hφba
  nlinarith [hdiff_sq, hsq]

/-- Exact diagonal supremum identity: for $a \le b$ and a monotone concave profile $\varphi$ on
$[0, b - a]$ with $\varphi(0) = 0$ and $\varphi(b - a) > 0$,
$\sup_{u \in [a, b]} G_\varphi(u, u) = G_\varphi\bigl(\frac{a + b}{2}, \frac{a + b}{2}\bigr)$. -/
theorem sSup_profileGreenKernel_diag_Icc_eq_midpoint {φ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hφ0 : φ 0 = 0) (hmono : MonotoneOn φ (Icc 0 (b - a)))
    (hconc : ConcaveOn ℝ (Icc 0 (b - a)) φ) (hφba : 0 < φ (b - a)) :
    sSup ((fun u ↦ profileGreenKernel φ a b u u) '' Icc a b) =
      profileGreenKernel φ a b ((a + b) / 2) ((a + b) / 2) :=
  sSup_image_eq_of_le (x₀ := (a + b) / 2) ⟨by linarith, by linarith⟩ fun _ hu ↦
    profileGreenKernel_diag_le_midpoint hφ0 hmono hconc hφba hu

/-- Global kernel supremum norm identity: for $a \le b$ and a monotone concave profile $\varphi$
on $[0, b - a]$ with $\varphi(0) = 0$ and $\varphi(b - a) > 0$,
$\|G_\varphi\|_{[a, b]^2} = G_\varphi\bigl(\frac{a + b}{2}, \frac{a + b}{2}\bigr)$. -/
theorem kernelSupNormIcc_profileGreenKernel_eq_midpoint {φ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hφ0 : φ 0 = 0) (hmono : MonotoneOn φ (Icc 0 (b - a)))
    (hconc : ConcaveOn ℝ (Icc 0 (b - a)) φ) (hφba : 0 < φ (b - a)) :
    kernelSupNormIcc a b (profileGreenKernel φ a b) =
      profileGreenKernel φ a b ((a + b) / 2) ((a + b) / 2) := by
  have hm : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hmid_nn : 0 ≤ profileGreenKernel φ a b ((a + b) / 2) ((a + b) / 2) :=
    profileGreenKernel_nonneg hφ0 hmono hconc hφba hm hm
  rw [kernelSupNormIcc_def, ← abs_of_nonneg hmid_nn]
  refine sSup_image_eq_of_le (x₀ := ((a + b) / 2, (a + b) / 2)) ⟨hm, hm⟩ fun p hp ↦ ?_
  rw [abs_of_nonneg (profileGreenKernel_nonneg hφ0 hmono hconc hφba hp.1 hp.2),
    abs_of_nonneg hmid_nn]
  exact (profileGreenKernel_le_diag hφ0 hmono hconc hφba hp.1 hp.2).trans
    (profileGreenKernel_diag_le_midpoint hφ0 hmono hconc hφba hp.2)

end ConcaveProfileExtrema

/-! ### Integral Representation and Abstract Hybrid Lyapunov Inequalities -/

section AbstractLyapunov

/-- Integral decomposition of a causal-profile Dirichlet Green's operator: for $\varphi$ continuous
on $[0, b - a]$ with $\varphi(0) = 0$, $t \in [a, b]$, and $g$ interval-integrable on $[a, b]$,
$\int_a^b G_\varphi(t, u) g(u)\,\mathrm{d}u =
  \frac{\varphi(t - a)}{\varphi(b - a)} \int_a^b \varphi(b - u) g(u)\,\mathrm{d}u -
  \int_a^t \varphi(t - u) g(u)\,\mathrm{d}u$. -/
theorem integral_profileGreenKernel_mul_eq_sub {φ g : ℝ → ℝ} {a b t : ℝ}
    (hφ0 : φ 0 = 0) (hφ_cont : ContinuousOn φ (Icc 0 (b - a)))
    (ht : t ∈ Icc a b) (hg : IntervalIntegrable g volume a b) :
    ∫ u in a..b, profileGreenKernel φ a b t u * g u =
      (φ (t - a) / φ (b - a)) * (∫ u in a..b, φ (b - u) * g u) -
        ∫ u in a..t, φ (t - u) * g u := by
  have hG_t : ContinuousOn (fun u ↦ profileGreenKernel φ a b t u) (Icc a b) :=
    (continuousOn_profileGreenKernel hφ0 hφ_cont).comp
      (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨ht, hu⟩
  have hbu_cont : ContinuousOn (fun u ↦ φ (b - u)) (Icc a b) :=
    hφ_cont.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦
      ⟨sub_nonneg.mpr hu.2, sub_le_sub_left hu.1 b⟩
  have htu_cont : ContinuousOn (fun u ↦ φ (t - u)) (Icc a t) :=
    hφ_cont.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦
      ⟨sub_nonneg.mpr hu.2, by linarith [hu.1, ht.2]⟩
  have hgt : IntervalIntegrable g volume a t :=
    hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2))
  have hgb : IntervalIntegrable g volume t b :=
    hg.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le ht.1 ht.2) right_mem_uIcc)
  have hG_int_at : IntervalIntegrable (fun u ↦ profileGreenKernel φ a b t u * g u) volume a t :=
    hgt.continuousOn_mul (by
      rw [uIcc_of_le ht.1]
      exact hG_t.mono (Icc_subset_Icc_right ht.2))
  have hG_int_tb : IntervalIntegrable (fun u ↦ profileGreenKernel φ a b t u * g u) volume t b :=
    hgb.continuousOn_mul (by
      rw [uIcc_of_le ht.2]
      exact hG_t.mono (Icc_subset_Icc_left ht.1))
  have hbu_int_at : IntervalIntegrable (fun u ↦ φ (b - u) * g u) volume a t :=
    hgt.continuousOn_mul (by
      rw [uIcc_of_le ht.1]
      exact hbu_cont.mono (Icc_subset_Icc_right ht.2))
  have hbu_int_tb : IntervalIntegrable (fun u ↦ φ (b - u) * g u) volume t b :=
    hgb.continuousOn_mul (by
      rw [uIcc_of_le ht.2]
      exact hbu_cont.mono (Icc_subset_Icc_left ht.1))
  have htu_int_at : IntervalIntegrable (fun u ↦ φ (t - u) * g u) volume a t :=
    hgt.continuousOn_mul (by rw [uIcc_of_le ht.1]; exact htu_cont)
  have hpart1 : ∫ u in a..t, profileGreenKernel φ a b t u * g u =
      (φ (t - a) / φ (b - a)) * (∫ u in a..t, φ (b - u) * g u) -
        ∫ u in a..t, φ (t - u) * g u := by
    have hcongr : ∫ u in a..t, profileGreenKernel φ a b t u * g u =
        ∫ u in a..t, ((φ (t - a) / φ (b - a)) * (φ (b - u) * g u) - φ (t - u) * g u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le ht.1] at hu
      rw [profileGreenKernel_of_le φ a b hu.2]
      ring
    rw [hcongr, intervalIntegral.integral_sub (hbu_int_at.const_mul _) htu_int_at,
      intervalIntegral.integral_const_mul]
  have hpart2 : ∫ u in t..b, profileGreenKernel φ a b t u * g u =
      (φ (t - a) / φ (b - a)) * (∫ u in t..b, φ (b - u) * g u) := by
    have hcongr : ∫ u in t..b, profileGreenKernel φ a b t u * g u =
        ∫ u in t..b, (φ (t - a) / φ (b - a)) * (φ (b - u) * g u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le ht.2] at hu
      rw [profileGreenKernel_of_ge hφ0 a b hu.1]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals hG_int_at hG_int_tb, hpart1, hpart2,
    ← intervalIntegral.integral_add_adjacent_intervals hbu_int_at hbu_int_tb]
  ring

/-- Parameter and kernel-norm positivity for perturbed hybrid integral representations:
if $a \le b$, $G$ is jointly continuous on $[a, b]^2$, $y$ is continuous and not identically zero
on $[a, b]$ with integral representation $y(t) = p(t, y(t)) \int_a^b G(t, u) f(u)\,\mathrm{d}u$,
$|p(t, y(t))| \le P$, and $|f(u)| \le K |q(u)| \|y\|_{[a, b]}$ on $[a, b]$, then $\|y\|_{[a, b]}$ is
attained at some $t_0 \in [a, b]$ with $\|y\|_{[a, b]} > 0$, $P > 0$, $K > 0$, and
$\|G\|_{[a, b]^2} > 0$. -/
theorem pos_params_of_hybrid_perturbed {a b K P : ℝ} {G : ℝ → ℝ → ℝ}
    {p : ℝ × ℝ → ℝ} {q f y : ℝ → ℝ}
    (hab : a ≤ b) (hG_cont : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b))
    (hy_cont : ContinuousOn y (Icc a b))
    (hy_ne : ∃ t ∈ Icc a b, y t ≠ 0)
    (hrep : ∀ t ∈ Icc a b, y t = p (t, y t) * ∫ u in a..b, G t u * f u)
    (hp_bound : ∀ t ∈ Icc a b, |p (t, y t)| ≤ P)
    (hf_bound : ∀ u ∈ Icc a b, |f u| ≤ K * |q u| * supNormIcc a b y) :
    ∃ t₀ ∈ Icc a b, |y t₀| = supNormIcc a b y ∧ 0 < supNormIcc a b y ∧
      0 < P ∧ 0 < K ∧ 0 < kernelSupNormIcc a b G := by
  have hM_pos : 0 < supNormIcc a b y := supNormIcc_pos_of_exists_ne_zero hy_cont hy_ne
  obtain ⟨t₀, ht₀, hyt₀⟩ := exists_mem_Icc_abs_eq_supNormIcc hab hy_cont
  have hrep0 : |y t₀| = |p (t₀, y t₀)| * |∫ u in a..b, G t₀ u * f u| :=
    (congrArg abs (hrep t₀ ht₀)).trans (abs_mul _ _)
  have hp_pos : 0 < |p (t₀, y t₀)| := by
    by_contra h
    have h0 : |p (t₀, y t₀)| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg _)
    rw [h0, zero_mul] at hrep0
    linarith
  have hP_pos : 0 < P := hp_pos.trans_le (hp_bound t₀ ht₀)
  have hint_ne : ∫ u in a..b, G t₀ u * f u ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at hrep0
    linarith
  have hK_pos : 0 < K := by
    by_contra hK
    have hf0 : ∀ u ∈ uIcc a b, G t₀ u * f u = 0 := by
      intro u hu
      rw [uIcc_of_le hab] at hu
      have hle : |f u| ≤ 0 := (hf_bound u hu).trans
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hK)
          (abs_nonneg _)) hM_pos.le)
      rw [abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)), mul_zero]
    exact hint_ne ((intervalIntegral.integral_congr hf0).trans intervalIntegral.integral_zero)
  have hG_pos : 0 < kernelSupNormIcc a b G := by
    rcases (kernelSupNormIcc_nonneg hab hG_cont).eq_or_lt with hG0 | hG_pos
    · exfalso
      have hG_zero : ∀ u ∈ uIcc a b, G t₀ u * f u = 0 := by
        intro u hu
        rw [uIcc_of_le hab] at hu
        have hle : |G t₀ u| ≤ 0 := hG0 ▸ abs_le_kernelSupNormIcc hG_cont ht₀ hu
        rw [abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)), zero_mul]
      exact hint_ne ((intervalIntegral.integral_congr hG_zero).trans intervalIntegral.integral_zero)
    · exact hG_pos
  exact ⟨t₀, ht₀, hyt₀, hM_pos, hP_pos, hK_pos, hG_pos⟩

/-- General kernel-supremum hybrid Lyapunov inequality (perturbed form, requiring no concavity of
the kernel): if $y$ is continuous and not identically zero on $[a, b]$ with integral representation
$y(t) = p(t, y(t)) \int_a^b G(t, u) f(u)\,\mathrm{d}u$, $|p(t, y(t))| \le P$, and
$|f(u)| \le K |q(u)| \|y\|_{[a, b]}$ on $[a, b]$, then
$(K P \|G\|_{[a, b]^2})^{-1} \le \int_a^b |q(u)|\,\mathrm{d}u$. -/
theorem inv_mul_kernelSupNormIcc_le_integral_abs_of_hybrid_perturbed
    {a b K P : ℝ} {G : ℝ → ℝ → ℝ} {p : ℝ × ℝ → ℝ} {q f y : ℝ → ℝ}
    (hab : a ≤ b) (hG_cont : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hf : IntervalIntegrable f volume a b)
    (hy_cont : ContinuousOn y (Icc a b)) (hy_ne : ∃ t ∈ Icc a b, y t ≠ 0)
    (hrep : ∀ t ∈ Icc a b, y t = p (t, y t) * ∫ u in a..b, G t u * f u)
    (hp_bound : ∀ t ∈ Icc a b, |p (t, y t)| ≤ P)
    (hf_bound : ∀ u ∈ Icc a b, |f u| ≤ K * |q u| * supNormIcc a b y) :
    (K * P * kernelSupNormIcc a b G)⁻¹ ≤ ∫ u in a..b, |q u| := by
  obtain ⟨t₀, ht₀, hyt₀, hM_pos, hP_pos, hK_pos, hG_pos⟩ :=
    pos_params_of_hybrid_perturbed hab hG_cont hy_cont hy_ne hrep hp_bound hf_bound
  have hGt_cont : ContinuousOn (fun u ↦ G t₀ u) (Icc a b) :=
    hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨ht₀, hu⟩
  have hGf_int : IntervalIntegrable (fun u ↦ |G t₀ u * f u|) volume a b :=
    (hf.continuousOn_mul (by rwa [uIcc_of_le hab])).abs
  have hdom_int : IntervalIntegrable
      (fun u ↦ (K * kernelSupNormIcc a b G * supNormIcc a b y) * |q u|) volume a b :=
    (hq.abs.intervalIntegrable_of_Icc hab).const_mul _
  have hint_le : |∫ u in a..b, G t₀ u * f u| ≤
      K * kernelSupNormIcc a b G * supNormIcc a b y * ∫ u in a..b, |q u| := by
    calc |∫ u in a..b, G t₀ u * f u|
        ≤ ∫ u in a..b, |G t₀ u * f u| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ u in a..b, (K * kernelSupNormIcc a b G * supNormIcc a b y) * |q u| := by
          refine intervalIntegral.integral_mono_on hab hGf_int hdom_int fun u hu ↦ ?_
          rw [abs_mul]
          calc |G t₀ u| * |f u|
              ≤ kernelSupNormIcc a b G * (K * |q u| * supNormIcc a b y) :=
                mul_le_mul (abs_le_kernelSupNormIcc hG_cont ht₀ hu) (hf_bound u hu)
                  (abs_nonneg _) hG_pos.le
            _ = (K * kernelSupNormIcc a b G * supNormIcc a b y) * |q u| := by ring
      _ = K * kernelSupNormIcc a b G * supNormIcc a b y * ∫ u in a..b, |q u| :=
          intervalIntegral.integral_const_mul _ _
  have hM_le : supNormIcc a b y ≤
      supNormIcc a b y * ((K * P * kernelSupNormIcc a b G) * ∫ u in a..b, |q u|) := by
    calc supNormIcc a b y
        = |y t₀| := hyt₀.symm
      _ = |p (t₀, y t₀)| * |∫ u in a..b, G t₀ u * f u| :=
          (congrArg abs (hrep t₀ ht₀)).trans (abs_mul _ _)
      _ ≤ P * (K * kernelSupNormIcc a b G * supNormIcc a b y * ∫ u in a..b, |q u|) :=
          mul_le_mul (hp_bound t₀ ht₀) hint_le (abs_nonneg _) hP_pos.le
      _ = supNormIcc a b y * ((K * P * kernelSupNormIcc a b G) * ∫ u in a..b, |q u|) := by ring
  have h1_le : 1 ≤ (K * P * kernelSupNormIcc a b G) * ∫ u in a..b, |q u| :=
    le_of_mul_le_mul_left (by simpa [mul_one] using hM_le) hM_pos
  have hden_pos : 0 < K * P * kernelSupNormIcc a b G := by positivity
  rw [inv_le_iff_one_le_mul₀' hden_pos]
  exact h1_le

/-- General kernel-supremum hybrid Lyapunov inequality (homogeneous form, $f(u) = q(u) y(u)$):
if $y$ is continuous and not identically zero on $[a, b]$ with integral representation
$y(t) = p(t, y(t)) \int_a^b G(t, u) q(u) y(u)\,\mathrm{d}u$ and $|p(t, y(t))| \le P$ on $[a, b]$,
then $(P \|G\|_{[a, b]^2})^{-1} \le \int_a^b |q(u)|\,\mathrm{d}u$. -/
theorem inv_mul_kernelSupNormIcc_le_integral_abs_of_hybrid_homogeneous
    {a b P : ℝ} {G : ℝ → ℝ → ℝ} {p : ℝ × ℝ → ℝ} {q y : ℝ → ℝ}
    (hab : a ≤ b) (hG_cont : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hy_cont : ContinuousOn y (Icc a b))
    (hy_ne : ∃ t ∈ Icc a b, y t ≠ 0)
    (hrep : ∀ t ∈ Icc a b, y t = p (t, y t) * ∫ u in a..b, G t u * (q u * y u))
    (hp_bound : ∀ t ∈ Icc a b, |p (t, y t)| ≤ P) :
    (P * kernelSupNormIcc a b G)⁻¹ ≤ ∫ u in a..b, |q u| := by
  have h := inv_mul_kernelSupNormIcc_le_integral_abs_of_hybrid_perturbed (K := 1) hab hG_cont hq
    ((hq.mul hy_cont).intervalIntegrable_of_Icc hab) hy_cont hy_ne hrep hp_bound fun u hu ↦ by
    rw [Pi.mul_apply, one_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_supNormIcc hy_cont hu) (abs_nonneg _)
  simpa only [one_mul] using h

/-- Strict concave-profile midpoint hybrid Lyapunov inequality (perturbed form): for $a < b$ and
a continuous, strictly monotone, concave profile $\varphi$ on $[0, b - a]$ with $\varphi(0) = 0$,
if $y$ is continuous and not identically zero on $[a, b]$ with
$y(t) = p(t, y(t)) \int_a^b G_\varphi(t, u) f(u)\,\mathrm{d}u$, $|p(t, y(t))| \le P$, and
$|f(u)| \le K |q(u)| \|y\|_{[a, b]}$ on $[a, b]$, then
$\frac{\varphi(b - a)}{K P (\varphi((b - a)/2))^2} < \int_a^b |q(u)|\,\mathrm{d}u$. -/
theorem div_midpoint_sq_lt_integral_abs_of_profileGreenKernel_perturbed
    {a b K P : ℝ} {φ : ℝ → ℝ} {p : ℝ × ℝ → ℝ} {q f y : ℝ → ℝ}
    (hab : a < b) (hφ0 : φ 0 = 0) (hφ_cont : ContinuousOn φ (Icc 0 (b - a)))
    (hstrict : StrictMonoOn φ (Icc 0 (b - a))) (hconc : ConcaveOn ℝ (Icc 0 (b - a)) φ)
    (hq : ContinuousOn q (Icc a b)) (hf : IntervalIntegrable f volume a b)
    (hy_cont : ContinuousOn y (Icc a b)) (hy_ne : ∃ t ∈ Icc a b, y t ≠ 0)
    (hrep : ∀ t ∈ Icc a b, y t = p (t, y t) * ∫ u in a..b, profileGreenKernel φ a b t u * f u)
    (hp_bound : ∀ t ∈ Icc a b, |p (t, y t)| ≤ P)
    (hf_bound : ∀ u ∈ Icc a b, |f u| ≤ K * |q u| * supNormIcc a b y) :
    φ (b - a) / (K * P * (φ ((b - a) / 2)) ^ 2) < ∫ u in a..b, |q u| := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hφba : 0 < φ (b - a) := hφ0 ▸ hstrict ⟨le_rfl, hba.le⟩ ⟨hba.le, le_rfl⟩ hba
  have hφ_half : 0 < φ ((b - a) / 2) :=
    hφ0 ▸ hstrict ⟨le_rfl, hba.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hG_cont : ContinuousOn (Function.uncurry (profileGreenKernel φ a b)) (Icc a b ×ˢ Icc a b) :=
    continuousOn_profileGreenKernel hφ0 hφ_cont
  obtain ⟨t₀, ht₀, hyt₀, hM_pos, hP_pos, hK_pos, -⟩ :=
    pos_params_of_hybrid_perturbed hab.le hG_cont hy_cont hy_ne hrep hp_bound hf_bound
  set G : ℝ → ℝ → ℝ := profileGreenKernel φ a b
  set m : ℝ := (a + b) / 2
  set Gmid : ℝ := G m m
  have hGmid_eq : Gmid = (φ ((b - a) / 2)) ^ 2 / φ (b - a) := profileGreenKernel_midpoint hφ0 a b
  have hGt_cont : ContinuousOn (fun u ↦ G t₀ u) (Icc a b) :=
    hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨ht₀, hu⟩
  have hex_u0 : ∃ u₀ ∈ Ioo a b, u₀ ≠ m ∧ q u₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hae : ∀ᵐ u ∂(volume.restrict (Ioc a b)), G t₀ u * f u = 0 := by
      have hnull : volume.restrict (Ioc a b) ({b, m} : Set ℝ) = 0 :=
        le_antisymm
          ((Measure.restrict_apply_le _ _).trans ((Set.to_countable _).measure_zero volume).le)
          bot_le
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        compl_mem_ae_iff.mpr hnull] with u hu hnot
      have hub : u ≠ b := fun h ↦ hnot (by simp [h])
      have hum : u ≠ m := fun h ↦ hnot (by simp [h])
      have hqu : q u = 0 := hnone u ⟨hu.1, lt_of_le_of_ne hu.2 hub⟩ hum
      have hle : |f u| ≤ 0 := by simpa [hqu] using hf_bound u (Ioc_subset_Icc_self hu)
      rw [abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)), mul_zero]
    have hint0 : ∫ u in a..b, G t₀ u * f u = 0 := by
      rw [intervalIntegral.integral_of_le hab.le, integral_eq_zero_of_ae hae]
    have hM0 : supNormIcc a b y = 0 := by
      rw [← hyt₀]
      calc |y t₀| = |p (t₀, y t₀) * ∫ u in a..b, G t₀ u * f u| := congrArg abs (hrep t₀ ht₀)
        _ = 0 := by rw [hint0, mul_zero, abs_zero]
    linarith
  obtain ⟨u₀, hu₀, hu₀_ne, hqu₀⟩ := hex_u0
  have hdiff_cont : ContinuousOn (fun u ↦ (Gmid - G t₀ u) * |q u|) (Icc a b) :=
    (continuousOn_const.sub hGt_cont).mul hq.abs
  have hdiff_nn : ∀ u ∈ Ioc a b, 0 ≤ (Gmid - G t₀ u) * |q u| := fun u hu ↦ by
    have hu' : u ∈ Icc a b := Ioc_subset_Icc_self hu
    have hle : G t₀ u ≤ Gmid :=
      (profileGreenKernel_le_diag hφ0 hstrict.monotoneOn hconc hφba ht₀ hu').trans
        (profileGreenKernel_diag_le_midpoint hφ0 hstrict.monotoneOn hconc hφba hu')
    exact mul_nonneg (sub_nonneg.mpr hle) (abs_nonneg _)
  have hdiff_pos_u0 : 0 < (Gmid - G t₀ u₀) * |q u₀| := by
    have hu₀' : u₀ ∈ Icc a b := Ioo_subset_Icc_self hu₀
    have hlt : G t₀ u₀ < Gmid :=
      (profileGreenKernel_le_diag hφ0 hstrict.monotoneOn hconc hφba ht₀ hu₀').trans_lt
        (profileGreenKernel_diag_lt_midpoint_of_ne hφ0 hstrict hconc hu₀' hu₀_ne)
    exact mul_pos (sub_pos.mpr hlt) (abs_pos.mpr hqu₀)
  have hdiff_int_pos : 0 < ∫ u in a..b, (Gmid - G t₀ u) * |q u| :=
    intervalIntegral.integral_pos hab hdiff_cont hdiff_nn
      ⟨u₀, Ioo_subset_Icc_self hu₀, hdiff_pos_u0⟩
  have hq_int : IntervalIntegrable (fun u ↦ |q u|) volume a b :=
    hq.abs.intervalIntegrable_of_Icc hab.le
  have hGq_int : IntervalIntegrable (fun u ↦ G t₀ u * |q u|) volume a b :=
    (hGt_cont.mul hq.abs).intervalIntegrable_of_Icc hab.le
  have hint_strict : ∫ u in a..b, G t₀ u * |q u| < Gmid * ∫ u in a..b, |q u| := by
    have hsub : ∫ u in a..b, (Gmid - G t₀ u) * |q u| =
        Gmid * (∫ u in a..b, |q u|) - ∫ u in a..b, G t₀ u * |q u| := by
      have hcongr : ∫ u in a..b, (Gmid - G t₀ u) * |q u| =
          ∫ u in a..b, (Gmid * |q u| - G t₀ u * |q u|) :=
        intervalIntegral.integral_congr fun u _ ↦ sub_mul _ _ _
      rw [hcongr, intervalIntegral.integral_sub (hq_int.const_mul Gmid) hGq_int,
        intervalIntegral.integral_const_mul]
    linarith
  have hGf_int : IntervalIntegrable (fun u ↦ |G t₀ u * f u|) volume a b :=
    (hf.continuousOn_mul (by rwa [uIcc_of_le hab.le])).abs
  have hint_le : |∫ u in a..b, G t₀ u * f u| ≤
      (K * supNormIcc a b y) * ∫ u in a..b, G t₀ u * |q u| := by
    calc |∫ u in a..b, G t₀ u * f u|
        ≤ ∫ u in a..b, |G t₀ u * f u| := intervalIntegral.abs_integral_le_integral_abs hab.le
      _ ≤ ∫ u in a..b, (K * supNormIcc a b y) * (G t₀ u * |q u|) := by
          refine intervalIntegral.integral_mono_on hab.le hGf_int (hGq_int.const_mul _)
            fun u hu ↦ ?_
          have hG_nn : 0 ≤ G t₀ u :=
            profileGreenKernel_nonneg hφ0 hstrict.monotoneOn hconc hφba ht₀ hu
          rw [abs_mul, abs_of_nonneg hG_nn]
          calc G t₀ u * |f u|
              ≤ G t₀ u * (K * |q u| * supNormIcc a b y) :=
                mul_le_mul_of_nonneg_left (hf_bound u hu) hG_nn
            _ = (K * supNormIcc a b y) * (G t₀ u * |q u|) := by ring
      _ = (K * supNormIcc a b y) * ∫ u in a..b, G t₀ u * |q u| :=
          intervalIntegral.integral_const_mul _ _
  have hM_lt : supNormIcc a b y <
      supNormIcc a b y * ((K * P * Gmid) * ∫ u in a..b, |q u|) := by
    calc supNormIcc a b y
        = |y t₀| := hyt₀.symm
      _ = |p (t₀, y t₀)| * |∫ u in a..b, G t₀ u * f u| :=
          (congrArg abs (hrep t₀ ht₀)).trans (abs_mul _ _)
      _ ≤ P * ((K * supNormIcc a b y) * ∫ u in a..b, G t₀ u * |q u|) :=
          mul_le_mul (hp_bound t₀ ht₀) hint_le (abs_nonneg _) hP_pos.le
      _ = (K * P * supNormIcc a b y) * ∫ u in a..b, G t₀ u * |q u| := by ring
      _ < (K * P * supNormIcc a b y) * (Gmid * ∫ u in a..b, |q u|) :=
          mul_lt_mul_of_pos_left hint_strict (by positivity)
      _ = supNormIcc a b y * ((K * P * Gmid) * ∫ u in a..b, |q u|) := by ring
  have h1_lt : 1 < (K * P * Gmid) * ∫ u in a..b, |q u| :=
    lt_of_mul_lt_mul_left (by simpa [mul_one] using hM_lt) hM_pos.le
  have hden_pos : 0 < K * P * (φ ((b - a) / 2)) ^ 2 := by positivity
  rw [div_lt_iff₀ hden_pos]
  rw [hGmid_eq] at h1_lt
  have hmul : φ (b - a) * 1 <
      φ (b - a) * (K * P * ((φ ((b - a) / 2)) ^ 2 / φ (b - a)) * ∫ u in a..b, |q u|) :=
    mul_lt_mul_of_pos_left h1_lt hφba
  have halg : φ (b - a) * (K * P * ((φ ((b - a) / 2)) ^ 2 / φ (b - a)) * ∫ u in a..b, |q u|) =
      (∫ u in a..b, |q u|) * (K * P * (φ ((b - a) / 2)) ^ 2) := by
    field_simp [hφba.ne']
  linarith

/-- Strict concave-profile midpoint hybrid Lyapunov inequality (homogeneous form,
$f(u) = q(u) y(u)$): for $a < b$ and a continuous, strictly monotone, concave profile $\varphi$ on
$[0, b - a]$ with $\varphi(0) = 0$, if $y$ is continuous and not identically zero on $[a, b]$ with
$y(t) = p(t, y(t)) \int_a^b G_\varphi(t, u) q(u) y(u)\,\mathrm{d}u$ and $|p(t, y(t))| \le P$ on
$[a, b]$, then
$\frac{\varphi(b - a)}{P (\varphi((b - a)/2))^2} < \int_a^b |q(u)|\,\mathrm{d}u$. -/
theorem div_midpoint_sq_lt_integral_abs_of_profileGreenKernel_homogeneous
    {a b P : ℝ} {φ : ℝ → ℝ} {p : ℝ × ℝ → ℝ} {q y : ℝ → ℝ}
    (hab : a < b) (hφ0 : φ 0 = 0) (hφ_cont : ContinuousOn φ (Icc 0 (b - a)))
    (hstrict : StrictMonoOn φ (Icc 0 (b - a))) (hconc : ConcaveOn ℝ (Icc 0 (b - a)) φ)
    (hq : ContinuousOn q (Icc a b)) (hy_cont : ContinuousOn y (Icc a b))
    (hy_ne : ∃ t ∈ Icc a b, y t ≠ 0)
    (hrep : ∀ t ∈ Icc a b, y t = p (t, y t) * ∫ u in a..b,
      profileGreenKernel φ a b t u * (q u * y u))
    (hp_bound : ∀ t ∈ Icc a b, |p (t, y t)| ≤ P) :
    φ (b - a) / (P * (φ ((b - a) / 2)) ^ 2) < ∫ u in a..b, |q u| := by
  have h := div_midpoint_sq_lt_integral_abs_of_profileGreenKernel_perturbed (K := 1) hab hφ0
    hφ_cont hstrict hconc hq ((hq.mul hy_cont).intervalIntegrable_of_Icc hab.le) hy_cont hy_ne hrep
    hp_bound fun u hu ↦ by
      rw [Pi.mul_apply, one_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le_supNormIcc hy_cont hu) (abs_nonneg _)
  simpa only [one_mul] using h

end AbstractLyapunov

/-! ### Fractional Power Profile and Non-Vacuity / Sharpness Witnesses -/

section FractionalPowerProfile

private lemma gamma_two : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]

/-- Riemann–Liouville fractional power profile $\varphi_\alpha(x) = x^{\alpha - 1} / \Gamma(\alpha)$
for order $\alpha \in \mathbb{R}$. -/
noncomputable def fractionalPowerProfile (α x : ℝ) : ℝ :=
  x ^ (α - 1) / Real.Gamma α

/-- Definitional unfolding of `ODE.fractionalPowerProfile`. -/
lemma fractionalPowerProfile_def (α x : ℝ) :
    fractionalPowerProfile α x = x ^ (α - 1) / Real.Gamma α := rfl

/-- For $\alpha > 1$, `ODE.fractionalPowerProfile α 0 = 0`. -/
@[simp, grind =] theorem fractionalPowerProfile_zero {α : ℝ} (hα : 1 < α) :
    fractionalPowerProfile α 0 = 0 := by
  rw [fractionalPowerProfile_def, Real.zero_rpow (sub_ne_zero.mpr hα.ne'), zero_div]

/-- At classical second order $\alpha = 2$, `ODE.fractionalPowerProfile 2` is the identity
function. -/
@[simp, grind =] theorem fractionalPowerProfile_two (x : ℝ) :
    fractionalPowerProfile 2 x = x := by
  rw [fractionalPowerProfile_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    gamma_two, div_one]

/-- Continuity of `ODE.fractionalPowerProfile α` on $[0, d]$ for $\alpha \ge 1$. -/
theorem continuousOn_fractionalPowerProfile {α : ℝ} (hα : 1 ≤ α) (d : ℝ) :
    ContinuousOn (fractionalPowerProfile α) (Icc 0 d) :=
  ((Real.continuous_rpow_const (sub_nonneg.mpr hα)).div_const (Real.Gamma α)).continuousOn

/-- Strict monotonicity of `ODE.fractionalPowerProfile α` on $[0, d]$ for $\alpha > 1$. -/
theorem strictMonoOn_fractionalPowerProfile {α : ℝ} (hα : 1 < α) (d : ℝ) :
    StrictMonoOn (fractionalPowerProfile α) (Icc 0 d) := by
  intro x hx y hy hxy
  rw [fractionalPowerProfile_def, fractionalPowerProfile_def]
  exact div_lt_div_of_pos_right (Real.rpow_lt_rpow hx.1 hxy (sub_pos.mpr hα))
    (Real.Gamma_pos_of_pos (by linarith))

/-- Concavity of `ODE.fractionalPowerProfile α` on $[0, d]$ for $1 \le \alpha \le 2$. -/
theorem concaveOn_fractionalPowerProfile {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (d : ℝ) :
    ConcaveOn ℝ (Icc 0 d) (fractionalPowerProfile α) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hrpow : ConcaveOn ℝ (Icc 0 d) (fun x : ℝ ↦ x ^ (α - 1)) :=
    (Real.concaveOn_rpow (sub_nonneg.mpr hα1) (by linarith)).subset Icc_subset_Ici_self
      (convex_Icc 0 d)
  refine (hrpow.smul (inv_nonneg.mpr hG.le)).congr fun x _ ↦ ?_
  dsimp only
  rw [smul_eq_mul, fractionalPowerProfile_def, div_eq_inv_mul]

/-- Closed-form midpoint evaluation of the Dirichlet Green's kernel for
`ODE.fractionalPowerProfile α`: for $a \le b$ and $\alpha > 1$,
$G_{\varphi_\alpha}\bigl(\frac{a + b}{2}, \frac{a + b}{2}\bigr) =
  \frac{((b - a)/4)^{\alpha - 1}}{\Gamma(\alpha)}$. -/
theorem profileGreenKernel_fractionalPowerProfile_midpoint {α a b : ℝ}
    (hab : a ≤ b) (hα : 1 < α) :
    profileGreenKernel (fractionalPowerProfile α) a b ((a + b) / 2) ((a + b) / 2) =
      ((b - a) / 4) ^ (α - 1) / Real.Gamma α := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  rw [profileGreenKernel_midpoint (fractionalPowerProfile_zero hα),
    fractionalPowerProfile_def, fractionalPowerProfile_def]
  rcases hab.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow (sub_ne_zero.mpr hα.ne')]
  · have hba : 0 < b - a := sub_pos.mpr hlt
    have hba_ne : (b - a) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hba _).ne'
    have h24 : (2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (α - 1) = (4 : ℝ) ^ (α - 1) := by
      rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
    have hpow : (((b - a) / 2) ^ (α - 1)) ^ 2 = (b - a) ^ (α - 1) * ((b - a) / 4) ^ (α - 1) := by
      rw [Real.div_rpow hba.le zero_le_two, Real.div_rpow hba.le (by positivity), sq,
        div_mul_div_comm, h24, mul_div_assoc]
    rw [div_pow, hpow]
    field_simp [hG.ne', hba_ne]

/-- Positive non-vacuity witness: at classical second order $\alpha = 2$ on $[0, 1]$, the
Dirichlet Green's kernel has global uniform norm $\|G_{\varphi_2}\|_{[0, 1]^2} = \frac{1}{4}$. -/
theorem kernelSupNormIcc_profileGreenKernel_two_zero_one :
    kernelSupNormIcc 0 1 (profileGreenKernel (fractionalPowerProfile 2) 0 1) = 1 / 4 := by
  have hφ0 : fractionalPowerProfile 2 0 = 0 := fractionalPowerProfile_zero one_lt_two
  have hφ1 : 0 < fractionalPowerProfile 2 (1 - 0) := by simp
  rw [kernelSupNormIcc_profileGreenKernel_eq_midpoint zero_le_one hφ0
    (strictMonoOn_fractionalPowerProfile one_lt_two _).monotoneOn
    (concaveOn_fractionalPowerProfile one_le_two le_rfl _) hφ1,
    profileGreenKernel_fractionalPowerProfile_midpoint zero_le_one one_lt_two]
  norm_num [gamma_two]

/-- Exact diagonal evaluation for the convex profile $\varphi(x) = x^2$ on $[0, 1]$:
$G_\varphi(1/2, 1/2) = \frac{1}{16}$. -/
theorem profileGreenKernel_sq_half :
    profileGreenKernel (fun x ↦ x ^ 2) 0 1 (1 / 2) (1 / 2) = 1 / 16 := by
  rw [profileGreenKernel_diag (φ := fun x : ℝ ↦ x ^ 2) (by norm_num)]
  norm_num

/-- Exact off-diagonal evaluation for the convex profile $\varphi(x) = x^2$ on $[0, 1]$:
$G_\varphi(3/4, 1/2) = \frac{5}{64}$. -/
theorem profileGreenKernel_sq_three_quarters :
    profileGreenKernel (fun x ↦ x ^ 2) 0 1 (3 / 4) (1 / 2) = 5 / 64 := by
  rw [profileGreenKernel_of_le (fun x : ℝ ↦ x ^ 2) 0 1 (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
  norm_num

/-- Sharpness witness: for the strictly increasing convex profile $\varphi(x) = x^2$ on $[0, 1]$,
$G_\varphi(1/2, 1/2) = \frac{1}{16} < \frac{5}{64} = G_\varphi(3/4, 1/2)$, showing that concavity
cannot be dropped from `ODE.profileGreenKernel_le_diag`. -/
theorem profileGreenKernel_sq_gt_diag :
    profileGreenKernel (fun x ↦ x ^ 2) 0 1 (1 / 2) (1 / 2) <
      profileGreenKernel (fun x ↦ x ^ 2) 0 1 (3 / 4) (1 / 2) := by
  rw [profileGreenKernel_sq_half, profileGreenKernel_sq_three_quarters]
  norm_num

end FractionalPowerProfile

end ODE
