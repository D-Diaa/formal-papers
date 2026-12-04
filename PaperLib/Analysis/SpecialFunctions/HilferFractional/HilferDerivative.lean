module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.HilferFractional.WeightedSpace

/-!
# Hilfer Fractional Derivatives, Weighted Spaces, and Cauchy–Volterra Equivalence

Develops the Hilfer fractional calculus on general real normed and Banach spaces $E$ on top of
power-weighted continuous spaces `MeasureTheory.MemWeightedContinuousOn`: the Hilfer parameter
$\gamma(\alpha, \beta) = \alpha + \beta(1 - \alpha)$, the unital Riemann–Liouville fractional
integral extending order $0$ to the identity, higher-order Riemann–Liouville and Hilfer fractional
derivatives with their endpoint reductions ($\beta = 0$ Riemann–Liouville, $\beta = 1$ Caputo) and
composite representation $D_{a^+}^{\alpha, \beta} = I_{a^+}^{\beta(1 - \alpha)} D_{a^+}^\gamma$,
the weighted spaces $C_{1 - \gamma}^\gamma([a, b]; E) \subseteq
C_{1 - \gamma}^{\alpha, \beta}([a, b]; E)$, and the Furati–Kassim–Tatar equivalence between the
Hilfer Cauchy-type initial value problem and the associated Volterra integral equation across the
full range $0 < \alpha < 1$, $0 \le \beta \le 1$.

## Main declarations

- `MeasureTheory.hilferParam`, `MeasureTheory.hilferParam_def`,
  `MeasureTheory.hilferParam_zero_right`, `MeasureTheory.hilferParam_one_right`,
  `MeasureTheory.one_sub_hilferParam`, `MeasureTheory.hilferParam_sub_order`: the Hilfer parameter
  $\gamma(\alpha, \beta) = \alpha + \beta(1 - \alpha)$ and its algebraic and order API.
- `MeasureTheory.unitalRiemannLiouvilleIntegral`,
  `MeasureTheory.unitalRiemannLiouvilleIntegral_def`,
  `MeasureTheory.unitalRiemannLiouvilleIntegral_zero_order`,
  `MeasureTheory.unitalRiemannLiouvilleIntegral_sub_rpow`: unital Riemann–Liouville integral
  $\widetilde{I}_{a^+}^\alpha$ extending order $0$ to the identity.
- `MeasureTheory.riemannLiouvilleDerivGeneral`,
  `MeasureTheory.hilferDerivOrder`, `MeasureTheory.hilferDeriv`,
  `MeasureTheory.hilferDeriv_zero_type`, `MeasureTheory.hilferDeriv_one_type`,
  `MeasureTheory.hilferDeriv_eq_integral_deriv_of_memWeightedContinuousOn`: general-order
  Riemann–Liouville (built on canonical `MeasureTheory.riemannLiouvilleDerivOrder` from
  `PaperLib.Analysis.SpecialFunctions.FractionalDerivative`) and Hilfer derivatives, endpoint
  reductions, and composite representation.
- `MeasureTheory.MemWeightedRiemannLiouvilleSpace`, `MeasureTheory.MemWeightedHilferSpace`,
  `MeasureTheory.memWeightedHilferSpace_of_memWeightedRiemannLiouvilleSpace`: weighted spaces
  $C_{1 - \gamma}^\gamma([a, b]; E) \subseteq C_{1 - \gamma}^{\alpha, \beta}([a, b]; E)$ and
  `[Nontrivial]` witnesses.
- `MeasureTheory.IsHilferVolterraSolution`, `MeasureTheory.IsHilferCauchySolution`,
  `MeasureTheory.tendsto_unitalRiemannLiouvilleIntegral_of_isHilferVolterraSolution`,
  `MeasureTheory.isHilferVolterraSolution_of_cauchy_of_deriv_memWeightedContinuousOn`,
  `MeasureTheory.isHilferCauchySolution_iff_volterra_of_deriv_memWeightedContinuousOn`,
  `MeasureTheory.isHilferCauchySolution_iff_volterra_of_memWeightedRiemannLiouvilleSpace`:
  Hilfer Cauchy–Volterra equivalence across $0 < \alpha < 1$, $0 \le \beta \le 1$, and
  `[Nontrivial]` witnesses.
-/

@[expose] public section

open Filter Set
open scoped Topology Interval

namespace MeasureTheory

/-! ### Hilfer Parameter $\gamma(\alpha, \beta) = \alpha + \beta(1 - \alpha)$ -/

section HilferParam

/-- The Hilfer composite order parameter $\gamma(\alpha, \beta) = \alpha + \beta(1 - \alpha)$. -/
def hilferParam (α β : ℝ) : ℝ := α + β * (1 - α)

/-- Definitional unfolding of `MeasureTheory.hilferParam`. -/
lemma hilferParam_def (α β : ℝ) : hilferParam α β = α + β * (1 - α) := rfl

@[simp, grind =] theorem hilferParam_zero_right (α : ℝ) : hilferParam α 0 = α := by
  simp [hilferParam_def]

@[simp, grind =] theorem hilferParam_one_right (α : ℝ) : hilferParam α 1 = 1 := by
  rw [hilferParam_def]; ring

/-- Complementary weight identity $1 - \gamma(\alpha, \beta) = (1 - \beta)(1 - \alpha)$. -/
theorem one_sub_hilferParam (α β : ℝ) : 1 - hilferParam α β = (1 - β) * (1 - α) := by
  rw [hilferParam_def]; ring

/-- Positivity of $\gamma(\alpha, \beta)$ when $0 < \alpha \le 1$ and $0 \le \beta$. -/
theorem hilferParam_pos {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hβ₀ : 0 ≤ β) :
    0 < hilferParam α β := by rw [hilferParam_def]; linarith [mul_nonneg hβ₀ (sub_nonneg.mpr hα₁)]

/-- Strict upper bound $\gamma(\alpha, \beta) < 1$ when $\alpha < 1$ and $\beta < 1$. -/
theorem hilferParam_lt_one {α β : ℝ} (hα₁ : α < 1) (hβ₁ : β < 1) : hilferParam α β < 1 := by
  linarith [one_sub_hilferParam α β ▸ mul_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hα₁)]

/-- Non-strict upper bound $\gamma(\alpha, \beta) \le 1$ when $\alpha \le 1$ and $\beta \le 1$. -/
theorem hilferParam_le_one {α β : ℝ} (hα₁ : α ≤ 1) (hβ₁ : β ≤ 1) : hilferParam α β ≤ 1 := by
  linarith [one_sub_hilferParam α β ▸ mul_nonneg (sub_nonneg.mpr hβ₁) (sub_nonneg.mpr hα₁)]

/-- Sub-unit weight $1 - \gamma(\alpha, \beta) < 1$ for $0 < \alpha \le 1$, $0 \le \beta$. -/
theorem one_sub_hilferParam_lt_one {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hβ₀ : 0 ≤ β) :
    1 - hilferParam α β < 1 := by linarith [hilferParam_pos hα₀ hα₁ hβ₀]

/-- Order-shift identity $\gamma(\alpha - \delta, \beta) = \gamma(\alpha, \beta) +
\delta(\beta - 1)$. -/
theorem hilferParam_sub_order (α β δ : ℝ) :
    hilferParam (α - δ) β = hilferParam α β + δ * (β - 1) := by
  rw [hilferParam_def, hilferParam_def]; ring

/-- Complementary weight shift identity
$1 - \gamma(\alpha - \delta, \beta) = (1 - \gamma(\alpha, \beta)) + \delta(1 - \beta)$. -/
theorem one_sub_hilferParam_sub_order (α β δ : ℝ) :
    1 - hilferParam (α - δ) β = (1 - hilferParam α β) + δ * (1 - β) := by
  rw [hilferParam_sub_order]; ring

/-- Downward order-shift monotonicity of $\gamma(\alpha, \beta)$ when $\beta \le 1$,
$\delta \ge 0$. -/
theorem hilferParam_sub_order_le {α β δ : ℝ} (hβ₁ : β ≤ 1) (hδ : 0 ≤ δ) :
    hilferParam (α - δ) β ≤ hilferParam α β := by
  rw [hilferParam_sub_order]; linarith [mul_nonpos_of_nonneg_of_nonpos hδ (sub_nonpos.mpr hβ₁)]

end HilferParam

/-! ### Unital Riemann–Liouville Fractional Integral -/

section UnitalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unital left-sided Riemann–Liouville fractional integral $\widetilde{I}_{a^+}^\alpha$:
extends `MeasureTheory.riemannLiouvilleIntegral` at order $\alpha = 0$ to the identity operator. -/
noncomputable def unitalRiemannLiouvilleIntegral (α a : ℝ) (f : ℝ → E) (x : ℝ) : E := by
  classical exact if α = 0 then f x else riemannLiouvilleIntegral α a f x

/-- Definitional unfolding of `MeasureTheory.unitalRiemannLiouvilleIntegral`. -/
lemma unitalRiemannLiouvilleIntegral_def (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    unitalRiemannLiouvilleIntegral α a f x =
      by classical exact if α = 0 then f x else riemannLiouvilleIntegral α a f x := rfl

@[grind =] theorem unitalRiemannLiouvilleIntegral_zero_order (a : ℝ) (f : ℝ → E) (x : ℝ) :
    unitalRiemannLiouvilleIntegral 0 a f x = f x := by
  classical simp [unitalRiemannLiouvilleIntegral_def]

@[simp, grind =] theorem unitalRiemannLiouvilleIntegral_zero_order_fun (a : ℝ) (f : ℝ → E) :
    unitalRiemannLiouvilleIntegral 0 a f = f :=
  funext fun x ↦ unitalRiemannLiouvilleIntegral_zero_order a f x

/-- For $\alpha \neq 0$, `unitalRiemannLiouvilleIntegral` agrees with `riemannLiouvilleIntegral`. -/
theorem unitalRiemannLiouvilleIntegral_of_ne_zero {α : ℝ} (hα : α ≠ 0)
    (a : ℝ) (f : ℝ → E) (x : ℝ) :
    unitalRiemannLiouvilleIntegral α a f x = riemannLiouvilleIntegral α a f x := by
  classical simp [unitalRiemannLiouvilleIntegral_def, hα]

/-- For $\alpha > 0$, `unitalRiemannLiouvilleIntegral` agrees with `riemannLiouvilleIntegral`. -/
theorem unitalRiemannLiouvilleIntegral_of_pos {α : ℝ} (hα : 0 < α) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    unitalRiemannLiouvilleIntegral α a f x = riemannLiouvilleIntegral α a f x :=
  unitalRiemannLiouvilleIntegral_of_ne_zero hα.ne' a f x

@[simp] theorem unitalRiemannLiouvilleIntegral_zero (α a x : ℝ) :
    unitalRiemannLiouvilleIntegral α a (0 : ℝ → E) x = 0 := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [unitalRiemannLiouvilleIntegral_of_ne_zero hα, riemannLiouvilleIntegral_zero]

@[simp] theorem unitalRiemannLiouvilleIntegral_neg (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    unitalRiemannLiouvilleIntegral α a (-f) x = -unitalRiemannLiouvilleIntegral α a f x := by
  by_cases hα : α = 0
  · subst hα; simp
  · simp [unitalRiemannLiouvilleIntegral_of_ne_zero hα]

@[simp] theorem unitalRiemannLiouvilleIntegral_const_smul (α a c : ℝ) (f : ℝ → E) (x : ℝ) :
    unitalRiemannLiouvilleIntegral α a (c • f) x = c • unitalRiemannLiouvilleIntegral α a f x := by
  by_cases hα : α = 0
  · subst hα; simp
  · simp [unitalRiemannLiouvilleIntegral_of_ne_zero hα]

/-- Power rule for the unital Riemann–Liouville fractional integral across $\alpha \ge 0$ and
$\beta > 0$: for $a < x$,
$(\widetilde{I}_{a^+}^\alpha (t \mapsto (t - a)^{\beta - 1}))(x) =
\frac{\Gamma(\beta)}{\Gamma(\beta + \alpha)} (x - a)^{\beta + \alpha - 1}$. -/
theorem unitalRiemannLiouvilleIntegral_sub_rpow {α β a x : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hax : a < x) :
    unitalRiemannLiouvilleIntegral α a (fun t ↦ (t - a) ^ (β - 1)) x =
      Real.Gamma β / Real.Gamma (β + α) * (x - a) ^ (β + α - 1) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · rw [unitalRiemannLiouvilleIntegral_zero_order, add_zero,
      div_self (Real.Gamma_pos_of_pos hβ).ne', one_mul]
  · rw [unitalRiemannLiouvilleIntegral_of_pos hα_pos,
      riemannLiouvilleIntegral_sub_rpow hα_pos (by linarith) hax,
      show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = β + α by ring,
      show α + (β - 1) = β + α - 1 by ring]

/-- The homogeneous Volterra power term $x \mapsto \frac{(x - a)^{\gamma - 1}}{\Gamma(\gamma)}
\bullet y_a$ belongs to $C_{1 - \gamma}([a, b]; E)$. -/
theorem memWeightedContinuousOn_sub_rpow_div_gamma_smul (γ a b : ℝ) (y_a : E) :
    MemWeightedContinuousOn (1 - γ) a b (fun x ↦ ((x - a) ^ (γ - 1) / Real.Gamma γ) • y_a) :=
  (memWeightedContinuousOn_sub_rpow_smul (δ := γ) (by linarith)
    ((Real.Gamma γ)⁻¹ • y_a)).congr fun _ _ ↦ by dsimp only; rw [smul_smul, div_eq_mul_inv]

/-- Two functions belonging to power-weighted continuous spaces that agree on $(a, b)$ agree on
$(a, b]$ by left continuity at $b$. -/
theorem eqOn_Ioc_of_eqOn_Ioo_of_memWeightedContinuousOn {μ ν a b : ℝ} {f g : ℝ → E}
    (hf : MemWeightedContinuousOn μ a b f) (hg : MemWeightedContinuousOn ν a b g)
    (hfg : EqOn f g (Ioo a b)) : EqOn f g (Ioc a b) := by
  rcases le_or_gt b a with hba | hab
  · exact fun _ hx ↦ False.elim ((hx.1.trans_le hx.2).not_ge hba)
  · intro x hx
    rcases hx.2.eq_or_lt with rfl | hlt
    · have hnhds_Ioc : Ioc a x ∈ 𝓝[<] x := mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Ioc_self
      exact tendsto_nhds_unique
        ((hf.continuousOn_Ioc x ⟨hab, le_rfl⟩).mono_left (nhdsWithin_le_iff.mpr hnhds_Ioc))
        (((hg.continuousOn_Ioc x ⟨hab, le_rfl⟩).mono_left (nhdsWithin_le_iff.mpr hnhds_Ioc)).congr'
          (eventuallyEq_of_mem (Ioo_mem_nhdsLT hab) hfg.symm))
    · exact hfg ⟨hx.1, hlt⟩

/-- Fractional integral identity on the singular initial-value profile: for $0 < \gamma < 1$,
$a < s$, and $c \in E$,
$(I_{a^+}^{1 - \gamma} (x \mapsto \frac{(x - a)^{\gamma - 1}}{\Gamma(\gamma)} \bullet c))(s)
= c$. -/
theorem riemannLiouvilleIntegral_sub_rpow_div_gamma_smul [CompleteSpace E]
    {γ a s : ℝ} (hγ₀ : 0 < γ) (h1γ : 0 < 1 - γ) (has : a < s) (c : E) :
    riemannLiouvilleIntegral (1 - γ) a
      (fun x ↦ ((x - a) ^ (γ - 1) / Real.Gamma γ) • c) s = c := by
  rw [riemannLiouvilleIntegral_def]; simp_rw [smul_smul]; rw [integral_smul_const]
  have hpull : (∫ t in Ioo a s, ((s - t) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) *
      ((t - a) ^ (γ - 1) / Real.Gamma γ)) =
      (Real.Gamma γ)⁻¹ * riemannLiouvilleIntegral (1 - γ) a (fun t ↦ (t - a) ^ (γ - 1)) s := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul]; ring
  rw [hpull, riemannLiouvilleIntegral_sub_rpow h1γ (by linarith) has,
    show γ - 1 + 1 = γ by ring, show 1 - γ + (γ - 1) + 1 = 1 by ring,
    show 1 - γ + (γ - 1) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
    inv_mul_cancel₀ (Real.Gamma_pos_of_pos hγ₀).ne', one_smul]

private lemma sub_rpow_div_gamma_smul_ne_zero {γ a : ℝ} {v : E} (hγ₀ : 0 < γ) (hv : v ≠ 0) :
    (fun x : ℝ ↦ ((x - a) ^ (γ - 1) / Real.Gamma γ) • v) ≠ 0 := fun h ↦ by
  have h1 := congrFun h (a + 1)
  simp only [add_sub_cancel_left, Real.one_rpow, Pi.zero_apply] at h1
  exact hv ((smul_eq_zero.mp h1).resolve_left (one_div_ne_zero (Real.Gamma_pos_of_pos hγ₀).ne'))

end UnitalIntegral

/-! ### Higher-Order Riemann–Liouville and Hilfer Fractional Derivatives -/

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- General-order left-sided Riemann–Liouville fractional derivative with
$n = \lfloor \alpha \rfloor_+ + 1$:
$(D_{a^+}^\alpha f)(x) = \frac{\mathrm{d}^n}{\mathrm{d}x^n}(I_{a^+}^{n - \alpha} f)(x)$. -/
noncomputable def riemannLiouvilleDerivGeneral (α a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  riemannLiouvilleDerivOrder (Nat.floor α + 1) α a f x

/-- Definitional unfolding of `MeasureTheory.riemannLiouvilleDerivGeneral`. -/
lemma riemannLiouvilleDerivGeneral_def (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivGeneral α a f x =
      riemannLiouvilleDerivOrder (Nat.floor α + 1) α a f x := rfl

/-- For $0 \le \alpha < 1$, `riemannLiouvilleDerivGeneral` reduces to `riemannLiouvilleDeriv`. -/
theorem riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivGeneral α a f x = riemannLiouvilleDeriv α a f x := by
  have hfl : Nat.floor α = 0 := (Nat.floor_eq_iff hα₀).mpr ⟨by simp [hα₀], by simpa using hα₁⟩
  rw [riemannLiouvilleDerivGeneral_def, hfl, zero_add, riemannLiouvilleDerivOrder_one]

/-- Quotient-kernel iterated-derivative formula for real-valued trajectories: for $a < x$ and
$n = \lfloor \alpha \rfloor_+ + 1$,
$(D_{a^+}^\alpha f)(x) = \Gamma(n - \alpha)^{-1} \frac{\mathrm{d}^n}{\mathrm{d}x^n}
\int_a^x \frac{f(t)}{(x - t)^{\alpha - n + 1}}\,\mathrm{d}t$. -/
theorem riemannLiouvilleDerivGeneral_eq_inv_gamma_iteratedDeriv_integral
    {α a x : ℝ} (f : ℝ → ℝ) (hax : a < x) :
    riemannLiouvilleDerivGeneral α a f x =
      (Real.Gamma (((Nat.floor α + 1 : ℕ) : ℝ) - α))⁻¹ *
        iteratedDeriv (Nat.floor α + 1)
          (fun s ↦ ∫ t in a..s, f t / (s - t) ^ (α - ((Nat.floor α + 1 : ℕ) : ℝ) + 1)) x := by
  let n : ℕ := Nat.floor α + 1
  have hev : riemannLiouvilleIntegral ((n : ℝ) - α) a f =ᶠ[𝓝 x]
      fun s ↦ (Real.Gamma ((n : ℝ) - α))⁻¹ *
        ∫ t in a..s, f t / (s - t) ^ (α - (n : ℝ) + 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hax] with s hs
    rw [riemannLiouvilleIntegral_eq_div_integral f hs.le,
      show 1 - ((n : ℝ) - α) = α - (n : ℝ) + 1 by ring]
  rw [riemannLiouvilleDerivGeneral_def, riemannLiouvilleDerivOrder_def,
    hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field]

/-- At integer order $\alpha = 1$, `riemannLiouvilleDerivGeneral` agrees with the ordinary
derivative on $(a, b)$ for every $f \in C_0([a, b]; E)$ over a real Banach space $E$. -/
theorem riemannLiouvilleDerivGeneral_one_eq_deriv_on_Ioo [CompleteSpace E]
    {a b t : ℝ} {f : ℝ → E} (hf : MemWeightedContinuousOn 0 a b f) (ht : t ∈ Ioo a b) :
    riemannLiouvilleDerivGeneral 1 a f t = deriv f t := by
  have hfl : Nat.floor (1 : ℝ) + 1 = 2 := by norm_num
  rw [riemannLiouvilleDerivGeneral_def, hfl, riemannLiouvilleDerivOrder_def,
    show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have hev_s : riemannLiouvilleIntegral 1 a f =ᶠ[𝓝 s] fun y ↦ ∫ u in a..y, f u := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hy.1.le]
  have hcont : ContinuousOn f (Ioo a b) := hf.continuousOn_Ioc.mono Ioo_subset_Ioc_self
  rw [hev_s.deriv_eq]
  exact (intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable zero_lt_one (Ioo_subset_Icc_self hs))
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hs))).deriv

/-- Higher-order left-sided Hilfer fractional derivative of order $\alpha$ and type $\beta$:
$(D_{a^+, n}^{\alpha, \beta} f)(x) =
(\widetilde{I}_{a^+}^{\beta(n - \alpha)} \frac{\mathrm{d}^n}{\mathrm{d}x^n}
(\widetilde{I}_{a^+}^{(1 - \beta)(n - \alpha)} f))(x)$. -/
noncomputable def hilferDerivOrder (n : ℕ) (α β a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  unitalRiemannLiouvilleIntegral (β * ((n : ℝ) - α)) a
    (iteratedDeriv n (unitalRiemannLiouvilleIntegral ((1 - β) * ((n : ℝ) - α)) a f)) x

/-- Definitional unfolding of `MeasureTheory.hilferDerivOrder`. -/
lemma hilferDerivOrder_def (n : ℕ) (α β a : ℝ) (f : ℝ → E) (x : ℝ) :
    hilferDerivOrder n α β a f x =
      unitalRiemannLiouvilleIntegral (β * ((n : ℝ) - α)) a
        (iteratedDeriv n (unitalRiemannLiouvilleIntegral ((1 - β) * ((n : ℝ) - α)) a f)) x := rfl

/-- Left-sided Hilfer fractional derivative of order $\alpha$ and type $\beta$ anchored at $a$. -/
noncomputable def hilferDeriv (α β a : ℝ) (f : ℝ → E) (x : ℝ) : E := hilferDerivOrder 1 α β a f x

/-- Definitional unfolding of `MeasureTheory.hilferDeriv`. -/
lemma hilferDeriv_def (α β a : ℝ) (f : ℝ → E) (x : ℝ) :
    hilferDeriv α β a f x = hilferDerivOrder 1 α β a f x := rfl

/-- Expanded evaluation formula for the order-one Hilfer fractional derivative. -/
theorem hilferDeriv_apply (α β a : ℝ) (f : ℝ → E) (x : ℝ) :
    hilferDeriv α β a f x =
      unitalRiemannLiouvilleIntegral (β * (1 - α)) a
        (deriv (unitalRiemannLiouvilleIntegral ((1 - β) * (1 - α)) a f)) x := by
  rw [hilferDeriv_def, hilferDerivOrder_def, Nat.cast_one, iteratedDeriv_one]

/-- For $\alpha < n$ and $0 < \beta < 1$, both unital integrals in `hilferDerivOrder` reduce to
genuine Riemann–Liouville fractional integrals. -/
theorem hilferDerivOrder_eq_riemannLiouvilleIntegral {n : ℕ} {α β : ℝ}
    (hαn : α < (n : ℝ)) (hβ₀ : 0 < β) (hβ₁ : β < 1) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    hilferDerivOrder n α β a f x =
      riemannLiouvilleIntegral (β * ((n : ℝ) - α)) a
        (iteratedDeriv n (riemannLiouvilleIntegral ((1 - β) * ((n : ℝ) - α)) a f)) x := by
  have hna : 0 < (n : ℝ) - α := sub_pos.mpr hαn
  rw [hilferDerivOrder_def,
    show unitalRiemannLiouvilleIntegral ((1 - β) * ((n : ℝ) - α)) a f =
        riemannLiouvilleIntegral ((1 - β) * ((n : ℝ) - α)) a f from
      funext fun t ↦ unitalRiemannLiouvilleIntegral_of_pos (mul_pos (sub_pos.mpr hβ₁) hna) a f t,
    unitalRiemannLiouvilleIntegral_of_pos (mul_pos hβ₀ hna)]

/-- Type-$\beta = 0$ reduction: for $\alpha < 1$, `hilferDeriv` coincides with
`riemannLiouvilleDeriv`. -/
theorem hilferDeriv_zero_type {α : ℝ} (hα₁ : α < 1) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    hilferDeriv α 0 a f x = riemannLiouvilleDeriv α a f x := by
  rw [hilferDeriv_apply, zero_mul, sub_zero, one_mul, unitalRiemannLiouvilleIntegral_zero_order,
    show unitalRiemannLiouvilleIntegral (1 - α) a f = riemannLiouvilleIntegral (1 - α) a f from
      funext fun t ↦ unitalRiemannLiouvilleIntegral_of_pos (sub_pos.mpr hα₁) a f t,
    riemannLiouvilleDeriv_def]

/-- Type-$\beta = 1$ reduction: for $\alpha \neq 1$, `hilferDeriv` coincides with `caputoDeriv`. -/
theorem hilferDeriv_one_type {α : ℝ} (hα₁ : α ≠ 1) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    hilferDeriv α 1 a f x = caputoDeriv α a f x := by
  rw [hilferDeriv_apply, one_mul, sub_self, zero_mul, unitalRiemannLiouvilleIntegral_zero_order_fun,
    unitalRiemannLiouvilleIntegral_of_ne_zero (sub_ne_zero.mpr hα₁.symm), caputoDeriv_def]

/-- Composite Riemann–Liouville factorization across $\alpha < 1$, $0 < \beta \le 1$: on a real
Banach space $E$, for $f \in C_{1 - \gamma}([a, b]; E)$ and $x \in (a, b]$,
$(D_{a^+}^{\alpha, \beta} f)(x) =
(I_{a^+}^{\beta(1 - \alpha)} (D_{a^+}^{\gamma(\alpha, \beta)} f))(x)$. -/
theorem hilferDeriv_eq_integral_deriv_of_memWeightedContinuousOn [CompleteSpace E]
    {α β a b x : ℝ} {f : ℝ → E} (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hf : MemWeightedContinuousOn (1 - hilferParam α β) a b f) (hx : x ∈ Ioc a b) :
    hilferDeriv α β a f x =
      riemannLiouvilleIntegral (β * (1 - α)) a
        (riemannLiouvilleDerivGeneral (hilferParam α β) a f) x := by
  rcases hβ₁.eq_or_lt with rfl | hβ_lt
  · rw [hilferDeriv_one_type hα₁.ne, one_mul, hilferParam_one_right, caputoDeriv_def]
    exact riemannLiouvilleIntegral_congr fun t ht ↦
      (riemannLiouvilleDerivGeneral_one_eq_deriv_on_Ioo
        (by simpa [hilferParam_one_right] using hf) ⟨ht.1, ht.2.trans_le hx.2⟩).symm
  · have hγ_lt : hilferParam α β < 1 := hilferParam_lt_one hα₁ hβ_lt
    have h1γ_pos : 0 < (1 - β) * (1 - α) := mul_pos (sub_pos.mpr hβ_lt) (sub_pos.mpr hα₁)
    rw [hilferDeriv_apply, unitalRiemannLiouvilleIntegral_of_pos (mul_pos hβ₀ (sub_pos.mpr hα₁)),
      show unitalRiemannLiouvilleIntegral ((1 - β) * (1 - α)) a f =
          riemannLiouvilleIntegral (1 - hilferParam α β) a f from
        funext fun t ↦ by rw [unitalRiemannLiouvilleIntegral_of_pos h1γ_pos, one_sub_hilferParam],
      show riemannLiouvilleDerivGeneral (hilferParam α β) a f =
          deriv (riemannLiouvilleIntegral (1 - hilferParam α β) a f) from
        funext fun t ↦ (by
          rw [riemannLiouvilleDerivGeneral_def, Nat.floor_eq_zero.mpr hγ_lt, zero_add,
            riemannLiouvilleDerivOrder_one, riemannLiouvilleDeriv_def])]

end Derivatives

/-! ### Weighted Hilfer and Riemann–Liouville Spaces -/

section WeightedSpaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership in $C_{1 - \gamma}^\gamma([a, b]; E)$: $y \in C_{1 - \gamma}([a, b]; E)$ and
$D_{a^+}^\gamma y \in C_{1 - \gamma}([a, b]; E)$. -/
def MemWeightedRiemannLiouvilleSpace (α β a b : ℝ) (y : ℝ → E) : Prop :=
  MemWeightedContinuousOn (1 - hilferParam α β) a b y ∧
    MemWeightedContinuousOn (1 - hilferParam α β) a b
      (riemannLiouvilleDerivGeneral (hilferParam α β) a y)

/-- Membership in $C_{1 - \gamma}^{\alpha, \beta}([a, b]; E)$: $y \in C_{1 - \gamma}([a, b]; E)$
and $D_{a^+}^{\alpha, \beta} y \in C_{1 - \gamma}([a, b]; E)$. -/
def MemWeightedHilferSpace (α β a b : ℝ) (y : ℝ → E) : Prop :=
  MemWeightedContinuousOn (1 - hilferParam α β) a b y ∧
    MemWeightedContinuousOn (1 - hilferParam α β) a b (hilferDeriv α β a y)

@[simp, grind =] theorem memWeightedRiemannLiouvilleSpace_iff {α β a b : ℝ} {y : ℝ → E} :
    MemWeightedRiemannLiouvilleSpace α β a b y ↔
      MemWeightedContinuousOn (1 - hilferParam α β) a b y ∧
        MemWeightedContinuousOn (1 - hilferParam α β) a b
          (riemannLiouvilleDerivGeneral (hilferParam α β) a y) := Iff.rfl

@[simp, grind =] theorem memWeightedHilferSpace_iff {α β a b : ℝ} {y : ℝ → E} :
    MemWeightedHilferSpace α β a b y ↔
      MemWeightedContinuousOn (1 - hilferParam α β) a b y ∧
        MemWeightedContinuousOn (1 - hilferParam α β) a b (hilferDeriv α β a y) := Iff.rfl

/-- Full-range space inclusion $C_{1 - \gamma}^\gamma([a, b]; E) \subseteq
C_{1 - \gamma}^{\alpha, \beta}([a, b]; E)$ on a real Banach space $E$ across $0 < \alpha < 1$,
$0 \le \beta \le 1$. -/
theorem memWeightedHilferSpace_of_memWeightedRiemannLiouvilleSpace [CompleteSpace E]
    {α β a b : ℝ} {y : ℝ → E} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy : MemWeightedRiemannLiouvilleSpace α β a b y) : MemWeightedHilferSpace α β a b y := by
  rw [memWeightedRiemannLiouvilleSpace_iff] at hy; rw [memWeightedHilferSpace_iff]
  refine ⟨hy.1, ?_⟩
  rcases hβ₀.eq_or_lt with rfl | hβ_pos
  · exact hy.2.congr fun x _ ↦ by
      rw [hilferDeriv_zero_type hα₁, hilferParam_zero_right,
        riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one hα₀.le hα₁]
  · exact (memWeightedContinuousOn_riemannLiouvilleIntegral (mul_pos hβ_pos (sub_pos.mpr hα₁))
      (one_sub_hilferParam_lt_one hα₀ hα₁.le hβ_pos.le) hy.2).congr fun x hx ↦
      (hilferDeriv_eq_integral_deriv_of_memWeightedContinuousOn hα₁ hβ_pos hβ₁ hy.1 hx).symm

private lemma riemannLiouvilleDerivGeneral_sub_rpow_div_gamma_smul
    [CompleteSpace E] {γ a x : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hax : a < x) (c : E) :
    riemannLiouvilleDerivGeneral γ a (fun t ↦ ((t - a) ^ (γ - 1) / Real.Gamma γ) • c) x = 0 := by
  rcases hγ₁.eq_or_lt with rfl | hγ_lt
  · rw [riemannLiouvilleDerivGeneral_def, show Nat.floor (1 : ℝ) + 1 = 2 by norm_num,
      riemannLiouvilleDerivOrder_def, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, iteratedDeriv_succ,
      iteratedDeriv_one]
    have hev1 : deriv (riemannLiouvilleIntegral 1 a
        (fun t ↦ ((t - a) ^ ((1 : ℝ) - 1) / Real.Gamma 1) • c)) =ᶠ[𝓝 x] fun _ ↦ c := by
      filter_upwards [isOpen_Ioi.mem_nhds hax] with s hs
      have hev2 : riemannLiouvilleIntegral 1 a
          (fun t ↦ ((t - a) ^ ((1 : ℝ) - 1) / Real.Gamma 1) • c) =ᶠ[𝓝 s] fun y ↦ (y - a) • c := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with y hy
        simp only [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_smul]
        rw [riemannLiouvilleIntegral_const zero_lt_one hy.le c, Real.rpow_one,
          Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, div_one]
      rw [hev2.deriv_eq]; simpa using (((hasDerivAt_id s).sub_const a).smul_const c).deriv
    rw [hev1.deriv_eq, deriv_const]
  · rw [riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one hγ₀.le hγ_lt, riemannLiouvilleDeriv_def]
    have hev : riemannLiouvilleIntegral (1 - γ) a
        (fun t ↦ ((t - a) ^ (γ - 1) / Real.Gamma γ) • c) =ᶠ[𝓝 x] fun _ ↦ c := by
      filter_upwards [isOpen_Ioi.mem_nhds hax] with s hs
      exact riemannLiouvilleIntegral_sub_rpow_div_gamma_smul hγ₀ (sub_pos.mpr hγ_lt) hs c
    rw [hev.deriv_eq, deriv_const]

/-- Positive non-vacuity witness for `MemWeightedRiemannLiouvilleSpace` on a Banach space. -/
theorem exists_memWeightedRiemannLiouvilleSpace [Nontrivial E] [CompleteSpace E]
    {α β a b : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ y : ℝ → E, y ≠ 0 ∧ MemWeightedRiemannLiouvilleSpace α β a b y := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let γ := hilferParam α β
  have hγ₀ : 0 < γ := hilferParam_pos hα₀ hα₁.le hβ₀
  have hγ₁ : γ ≤ 1 := hilferParam_le_one hα₁.le hβ₁
  exact ⟨fun x ↦ ((x - a) ^ (γ - 1) / Real.Gamma γ) • v, sub_rpow_div_gamma_smul_ne_zero hγ₀ hv,
    memWeightedContinuousOn_sub_rpow_div_gamma_smul γ a b v,
    (MemWeightedContinuousOn.zero_fun (1 - γ) a b).congr fun x hx ↦
      (riemannLiouvilleDerivGeneral_sub_rpow_div_gamma_smul hγ₀ hγ₁ hx.1 v).symm⟩

/-- Negative non-tautology witness for `MemWeightedRiemannLiouvilleSpace` for $a < b$. -/
theorem exists_not_memWeightedRiemannLiouvilleSpace [Nontrivial E] {α β a b : ℝ} (hab : a < b) :
    ∃ y : ℝ → E, ¬ MemWeightedRiemannLiouvilleSpace α β a b y :=
  let ⟨y, hy⟩ := exists_not_memWeightedContinuousOn (E := E) (μ := 1 - hilferParam α β) hab
  ⟨y, fun h ↦ hy h.1⟩

/-- Positive non-vacuity witness for `MemWeightedHilferSpace` on a Banach space. -/
theorem exists_memWeightedHilferSpace [Nontrivial E] [CompleteSpace E]
    {α β a b : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ y : ℝ → E, y ≠ 0 ∧ MemWeightedHilferSpace α β a b y :=
  let ⟨y, hne, hy⟩ := exists_memWeightedRiemannLiouvilleSpace (E := E) hα₀ hα₁ hβ₀ hβ₁
  ⟨y, hne, memWeightedHilferSpace_of_memWeightedRiemannLiouvilleSpace hα₀ hα₁ hβ₀ hβ₁ hy⟩

/-- Negative non-tautology witness for `MemWeightedHilferSpace` for $a < b$. -/
theorem exists_not_memWeightedHilferSpace [Nontrivial E] {α β a b : ℝ} (hab : a < b) :
    ∃ y : ℝ → E, ¬ MemWeightedHilferSpace α β a b y :=
  let ⟨y, hy⟩ := exists_not_memWeightedContinuousOn (E := E) (μ := 1 - hilferParam α β) hab
  ⟨y, fun h ↦ hy h.1⟩

end WeightedSpaces

/-! ### Cauchy-Type and Volterra Problems and Furati–Kassim–Tatar Equivalence -/

section CauchyVolterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solution predicate for the Volterra integral equation associated with the Hilfer fractional
Cauchy problem of order $\alpha$ and type $\beta$ on $(a, b]$. -/
def IsHilferVolterraSolution (α β a b : ℝ) (f : ℝ × E → E) (y_a : E) (y : ℝ → E) : Prop :=
  ∀ x ∈ Ioc a b,
    y x = ((x - a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) • y_a +
      riemannLiouvilleIntegral α a (fun t ↦ f (t, y t)) x

/-- Solution predicate for the Hilfer fractional Cauchy-type initial value problem on $(a, b)$. -/
def IsHilferCauchySolution (α β a b : ℝ) (f : ℝ × E → E) (y_a : E) (y : ℝ → E) : Prop :=
  (∀ x ∈ Ioo a b, hilferDeriv α β a y x = f (x, y x)) ∧
    Tendsto (unitalRiemannLiouvilleIntegral (1 - hilferParam α β) a y) (𝓝[>] a) (𝓝 y_a)

@[simp, grind =] theorem isHilferVolterraSolution_iff
    {α β a b : ℝ} {f : ℝ × E → E} {y_a : E} {y : ℝ → E} :
    IsHilferVolterraSolution α β a b f y_a y ↔
      ∀ x ∈ Ioc a b,
        y x = ((x - a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) • y_a +
          riemannLiouvilleIntegral α a (fun t ↦ f (t, y t)) x := Iff.rfl

@[simp, grind =] theorem isHilferCauchySolution_iff
    {α β a b : ℝ} {f : ℝ × E → E} {y_a : E} {y : ℝ → E} :
    IsHilferCauchySolution α β a b f y_a y ↔
      (∀ x ∈ Ioo a b, hilferDeriv α β a y x = f (x, y x)) ∧
        Tendsto (unitalRiemannLiouvilleIntegral (1 - hilferParam α β) a y)
          (𝓝[>] a) (𝓝 y_a) := Iff.rfl

private lemma memWeightedContinuousOn_zero_unital
    {α β a b : ℝ} {y : ℝ → E} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hy : MemWeightedContinuousOn (1 - hilferParam α β) a b y) :
    MemWeightedContinuousOn 0 a b (unitalRiemannLiouvilleIntegral (1 - hilferParam α β) a y) := by
  rcases hβ₁.eq_or_lt with rfl | hβ_lt
  · simpa [hilferParam_one_right] using hy
  · have hpos : 0 < 1 - hilferParam α β := sub_pos.mpr (hilferParam_lt_one hα₁ hβ_lt)
    rw [show unitalRiemannLiouvilleIntegral (1 - hilferParam α β) a y =
        riemannLiouvilleIntegral (1 - hilferParam α β) a y from
      funext fun t ↦ unitalRiemannLiouvilleIntegral_of_pos hpos a y t]
    exact memWeightedContinuousOn_zero_riemannLiouvilleIntegral hpos
      (one_sub_hilferParam_lt_one hα₀ hα₁.le hβ₀) le_rfl hy

private lemma tendsto_add_riemannLiouvilleIntegral_of_lt
    {ρ μ a b : ℝ} {φ : ℝ → E} {y_a : E} (hρ : 0 < ρ) (hμ : μ < 1) (hμρ : μ < ρ) (hab : a < b)
    (hφ : MemWeightedContinuousOn μ a b φ) :
    Tendsto (fun s ↦ y_a + riemannLiouvilleIntegral ρ a φ s) (𝓝[>] a) (𝓝 y_a) := by
  have hle : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
    nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self)
  have hlim0 : Tendsto (riemannLiouvilleIntegral ρ a φ) (𝓝[>] a) (𝓝 0) := by
    simpa [riemannLiouvilleIntegral_same] using
      ((continuousOn_Icc_riemannLiouvilleIntegral_of_lt hρ hμ hμρ hφ) a ⟨le_rfl, hab.le⟩).mono_left
        hle
  simpa using tendsto_const_nhds.add hlim0

section Complete

variable [CompleteSpace E]

/-- Applying $I_{a^+}^{1 - \gamma}$ to the Volterra right-hand side for $0 < \alpha < 1$,
$0 \le \beta < 1$, and $\varphi \in C_{1 - \gamma}([a, b]; E)$ yields
$y_a + (I_{a^+}^{1 - \beta(1 - \alpha)} \varphi)(s)$ for every $s \in (a, b]$. -/
theorem riemannLiouvilleIntegral_volterra_rhs
    {α β a b s : ℝ} {φ : ℝ → E}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (y_a : E)
    (hφ : MemWeightedContinuousOn (1 - hilferParam α β) a b φ) (hs : s ∈ Ioc a b) :
    riemannLiouvilleIntegral (1 - hilferParam α β) a
      (fun t ↦ ((t - a) ^ (hilferParam α β - 1) / Real.Gamma (hilferParam α β)) • y_a +
        riemannLiouvilleIntegral α a φ t) s =
      y_a + riemannLiouvilleIntegral (1 - β * (1 - α)) a φ s := by
  set γ := hilferParam α β
  have hγ₀ : 0 < γ := hilferParam_pos hα₀ hα₁.le hβ₀
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr (hilferParam_lt_one hα₁ hβ₁)
  have h1γ_lt : 1 - γ < 1 := one_sub_hilferParam_lt_one hα₀ hα₁.le hβ₀
  have hs_cc : s ∈ Icc a b := Ioc_subset_Icc_self hs
  change riemannLiouvilleIntegral (1 - γ) a
      ((fun t ↦ ((t - a) ^ (γ - 1) / Real.Gamma γ) • y_a) + riemannLiouvilleIntegral α a φ) s = _
  rw [riemannLiouvilleIntegral_add
      (riemannLiouvilleIntegrable_of_memWeightedContinuousOn h1γ_pos h1γ_lt
        (memWeightedContinuousOn_sub_rpow_div_gamma_smul γ a b y_a) hs_cc)
      (riemannLiouvilleIntegrable_of_memWeightedContinuousOn h1γ_pos h1γ_lt
        (memWeightedContinuousOn_riemannLiouvilleIntegral hα₀ h1γ_lt hφ) hs_cc),
    riemannLiouvilleIntegral_sub_rpow_div_gamma_smul hγ₀ h1γ_pos hs.1 y_a,
    riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn h1γ_pos hα₀ h1γ_lt hφ hs_cc,
    show 1 - γ + α = 1 - β * (1 - α) by have h := hilferParam_def α β; linarith]

/-- Every Volterra solution with $f(\cdot, y(\cdot)) \in C_{1 - \gamma}([a, b]; E)$ satisfies the
Hilfer right-hand initial condition
$\lim_{x \to a^+} (\widetilde{I}_{a^+}^{1 - \gamma} y)(x) = y_a$ across $0 < \alpha < 1$,
$0 \le \beta \le 1$. -/
theorem tendsto_unitalRiemannLiouvilleIntegral_of_isHilferVolterraSolution
    {α β a b : ℝ} {f : ℝ × E → E} {y_a : E} {y : ℝ → E}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hab : a < b)
    (hfy : MemWeightedContinuousOn (1 - hilferParam α β) a b (fun t ↦ f (t, y t)))
    (hvolt : IsHilferVolterraSolution α β a b f y_a y) :
    Tendsto (unitalRiemannLiouvilleIntegral (1 - hilferParam α β) a y) (𝓝[>] a) (𝓝 y_a) := by
  rcases hβ₁.eq_or_lt with rfl | hβ_lt
  · refine (tendsto_add_riemannLiouvilleIntegral_of_lt hα₀ zero_lt_one hα₀ hab
      (by simpa [hilferParam_one_right] using hfy)).congr'
      (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) fun x hx ↦ ?_)
    have hv := isHilferVolterraSolution_iff.mp hvolt x hx
    simp only [hilferParam_one_right, sub_self, Real.rpow_zero, Real.Gamma_one, div_one,
      one_smul] at hv ⊢
    rw [unitalRiemannLiouvilleIntegral_zero_order, hv]
  · set γ := hilferParam α β
    have h1γ_pos : 0 < 1 - γ := sub_pos.mpr (hilferParam_lt_one hα₁ hβ_lt)
    have h1γ_lt : 1 - γ < 1 := one_sub_hilferParam_lt_one hα₀ hα₁.le hβ₀
    refine (tendsto_add_riemannLiouvilleIntegral_of_lt (ρ := 1 - β * (1 - α))
      (by nlinarith) h1γ_lt (by have h := hilferParam_def α β; linarith) hab hfy).congr'
      (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) fun s hs ↦ ?_)
    rw [unitalRiemannLiouvilleIntegral_of_pos h1γ_pos]
    exact ((riemannLiouvilleIntegral_congr fun t ht ↦
      isHilferVolterraSolution_iff.mp hvolt t ⟨ht.1, ht.2.le.trans hs.2⟩).trans
      (riemannLiouvilleIntegral_volterra_rhs hα₀ hα₁ hβ₀ hβ_lt y_a hfy hs)).symm

private lemma eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_Ioo
    {α μ a b : ℝ} {g : ℝ → E} (hα₀ : 0 < α) (hα₁ : α < 1) (hμ₁ : μ < 1)
    (hg : MemWeightedContinuousOn μ a b g)
    (hzero : ∀ s ∈ Ioo a b, riemannLiouvilleIntegral α a g s = 0) : EqOn g 0 (Ioc a b) :=
  eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_of_memWeightedContinuousOn hα₀ hα₁ hμ₁ hg
    (eqOn_Ioc_of_eqOn_Ioo_of_memWeightedContinuousOn
      (memWeightedContinuousOn_riemannLiouvilleIntegral hα₀ hμ₁ hg)
      (MemWeightedContinuousOn.zero_fun 0 a b) hzero)

private lemma integral_eq_sub_of_eqOn_deriv_of_tendsto_nhdsGT
    {μ a b s : ℝ} {u d : ℝ → E} {y_a : E} (hμ₁ : μ < 1) (hu_mem : MemWeightedContinuousOn 0 a b u)
    (hlim : Tendsto u (𝓝[>] a) (𝓝 y_a)) (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ u t)
    (hd_mem : MemWeightedContinuousOn μ a b d) (hd_eq : EqOn (deriv u) d (Ioo a b))
    (hs : s ∈ Ioo a b) : ∫ t in a..s, d t = u s - y_a := by
  let u_ext : ℝ → E := Function.update u a y_a
  have hu_ext_cont : ContinuousOn u_ext (Icc a s) := by
    rw [continuousOn_Icc_iff_memWeightedContinuousOn_zero hs.1]
    refine ⟨(hu_mem.mono_interval hs.2.le).congr fun t ht ↦ by
        dsimp only [u_ext]; rw [Function.update_of_ne ht.1.ne'], ?_⟩
    dsimp only [u_ext]; rw [Function.update_self]
    exact hlim.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT hs.1) fun t ht ↦
      (Function.update_of_ne ht.1.ne' _ _).symm)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hu_ext_cont
    (fun t ht ↦ by
      have ht_ab : t ∈ Ioo a b := ⟨ht.1, ht.2.trans hs.2⟩
      rw [← hd_eq ht_ab]
      exact (hdiff t ht_ab).hasDerivAt.congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun z hz ↦
          Function.update_of_ne hz.1.ne' _ _))
    (hd_mem.intervalIntegrable hμ₁ (Ioo_subset_Icc_self hs))
  dsimp only [u_ext] at hftc
  rwa [Function.update_of_ne hs.1.ne', Function.update_self] at hftc

private lemma riemannLiouvilleIntegral_hilferDeriv_eq_sub
    {α β μ a b s : ℝ} {y d : ℝ → E} {y_a : E}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hμ₁ : μ < 1)
    (hd_mem : MemWeightedContinuousOn μ a b d)
    (hd_eq : EqOn (deriv (unitalRiemannLiouvilleIntegral (1 - hilferParam α β) a y)) d (Ioo a b))
    (hftc : ∫ t in a..s, d t = unitalRiemannLiouvilleIntegral (1 - hilferParam α β) a y s - y_a)
    (hs : s ∈ Ioo a b) :
    riemannLiouvilleIntegral (1 - β * (1 - α)) a (hilferDeriv α β a y) s =
      unitalRiemannLiouvilleIntegral (1 - hilferParam α β) a y s - y_a := by
  have hpos_β : 0 < β * (1 - α) := mul_pos hβ₀ (sub_pos.mpr hα₁)
  have hcongr : riemannLiouvilleIntegral (1 - β * (1 - α)) a (hilferDeriv α β a y) s =
      riemannLiouvilleIntegral (1 - β * (1 - α)) a
        (riemannLiouvilleIntegral (β * (1 - α)) a d) s :=
    riemannLiouvilleIntegral_congr fun t ht ↦ by
      rw [hilferDeriv_apply, unitalRiemannLiouvilleIntegral_of_pos hpos_β, ← one_sub_hilferParam]
      exact riemannLiouvilleIntegral_congr fun w hw ↦ hd_eq ⟨hw.1, hw.2.trans (ht.2.trans hs.2)⟩
  rw [hcongr,
    riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn (by nlinarith) hpos_β hμ₁ hd_mem
      (Ioo_subset_Icc_self hs),
    sub_add_cancel, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hs.1.le, hftc]

/-- **Forward Cauchy-to-Volterra implication** across $0 < \alpha < 1$, $0 \le \beta \le 1$:
if $y, f(\cdot, y(\cdot)) \in C_{1 - \gamma}([a, b]; E)$ and
$\widetilde{I}_{a^+}^{1 - \gamma} y$ is differentiable on $(a, b)$ with derivative agreeing on
$(a, b)$ with an element of $C_\mu([a, b]; E)$ for some $\mu < 1$, then every Hilfer Cauchy
solution satisfies the Volterra integral equation. -/
theorem isHilferVolterraSolution_of_cauchy_of_deriv_memWeightedContinuousOn
    {α β μ a b : ℝ} {f : ℝ × E → E} {y_a : E} {y : ℝ → E}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hμ₁ : μ < 1)
    (hy : MemWeightedContinuousOn (1 - hilferParam α β) a b y)
    (hfy : MemWeightedContinuousOn (1 - hilferParam α β) a b (fun t ↦ f (t, y t)))
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (unitalRiemannLiouvilleIntegral (1 - hilferParam α β) a y) t)
    (hd_mem : ∃ d, MemWeightedContinuousOn μ a b d ∧
      EqOn (deriv (unitalRiemannLiouvilleIntegral (1 - hilferParam α β) a y)) d (Ioo a b))
    (hcauchy : IsHilferCauchySolution α β a b f y_a y) :
    IsHilferVolterraSolution α β a b f y_a y := by
  obtain ⟨d, hd_mem, hd_eq⟩ := hd_mem
  rw [isHilferCauchySolution_iff] at hcauchy; rw [isHilferVolterraSolution_iff]
  set γ := hilferParam α β
  have h1γ_lt : 1 - γ < 1 := one_sub_hilferParam_lt_one hα₀ hα₁.le hβ₀
  let φ : ℝ → E := fun t ↦ f (t, y t)
  let u : ℝ → E := unitalRiemannLiouvilleIntegral (1 - γ) a y
  have hu_ftc : ∀ s ∈ Ioo a b, ∫ t in a..s, d t = u s - y_a := fun s hs ↦
    integral_eq_sub_of_eqOn_deriv_of_tendsto_nhdsGT hμ₁
      (memWeightedContinuousOn_zero_unital hα₀ hα₁ hβ₀ hβ₁ hy) hcauchy.2 hdiff hd_mem hd_eq hs
  let rhs : ℝ → E := fun x ↦
    ((x - a) ^ (γ - 1) / Real.Gamma γ) • y_a + riemannLiouvilleIntegral α a φ x
  have hrhs_mem : MemWeightedContinuousOn (1 - γ) a b rhs :=
    (memWeightedContinuousOn_sub_rpow_div_gamma_smul γ a b y_a).add
      (memWeightedContinuousOn_riemannLiouvilleIntegral hα₀ h1γ_lt hfy)
  rcases hβ₁.eq_or_lt with rfl | hβ_lt
  · refine eqOn_Ioc_of_eqOn_Ioo_of_memWeightedContinuousOn hy hrhs_mem fun s hs ↦ ?_
    have hIφ : riemannLiouvilleIntegral α a φ s = y s - y_a := by
      have hcongr : riemannLiouvilleIntegral α a φ s =
          riemannLiouvilleIntegral (1 - 1 * (1 - α)) a (hilferDeriv α 1 a y) s := by
        rw [one_mul, sub_sub_cancel]
        exact riemannLiouvilleIntegral_congr fun t ht ↦ (hcauchy.1 t ⟨ht.1, ht.2.trans hs.2⟩).symm
      rw [hcongr, riemannLiouvilleIntegral_hilferDeriv_eq_sub hα₀ hα₁ zero_lt_one le_rfl hμ₁
        hd_mem hd_eq (hu_ftc s hs) hs]
      simp
    change y s = ((s - a) ^ (γ - 1) / Real.Gamma γ) • y_a + riemannLiouvilleIntegral α a φ s
    rw [hIφ, show γ = 1 from hilferParam_one_right α, sub_self, Real.rpow_zero, Real.Gamma_one,
      div_one, one_smul, add_sub_cancel]
  · have h1γ_pos : 0 < 1 - γ := sub_pos.mpr (hilferParam_lt_one hα₁ hβ_lt)
    have hdiff_zero : ∀ s ∈ Ioo a b, riemannLiouvilleIntegral (1 - γ) a (y - rhs) s = 0 := by
      intro s hs
      have hs_cc : s ∈ Icc a b := Ioo_subset_Icc_self hs
      rw [riemannLiouvilleIntegral_sub
        (riemannLiouvilleIntegrable_of_memWeightedContinuousOn h1γ_pos h1γ_lt hy hs_cc)
        (riemannLiouvilleIntegrable_of_memWeightedContinuousOn h1γ_pos h1γ_lt hrhs_mem hs_cc),
        riemannLiouvilleIntegral_volterra_rhs hα₀ hα₁ hβ₀ hβ_lt y_a hfy ⟨hs.1, hs.2.le⟩]
      have hIφ : riemannLiouvilleIntegral (1 - β * (1 - α)) a φ s = u s - y_a := by
        rcases hβ₀.eq_or_lt with rfl | hβ_pos
        · rw [zero_mul, sub_zero, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hs.1.le, ← hu_ftc s hs]
          refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
          rw [uIoo_of_le hs.1.le] at ht
          have ht_ab : t ∈ Ioo a b := ⟨ht.1, ht.2.trans hs.2⟩
          dsimp only [φ]
          rw [← hcauchy.1 t ht_ab, hilferDeriv_apply, zero_mul,
            unitalRiemannLiouvilleIntegral_zero_order, ← one_sub_hilferParam]
          exact hd_eq ht_ab
        · rw [riemannLiouvilleIntegral_congr (g := hilferDeriv α β a y) fun t ht ↦
              (hcauchy.1 t ⟨ht.1, ht.2.trans hs.2⟩).symm,
            riemannLiouvilleIntegral_hilferDeriv_eq_sub hα₀ hα₁ hβ_pos hβ_lt.le hμ₁ hd_mem hd_eq
              (hu_ftc s hs) hs]
      rw [hIφ, show u s = riemannLiouvilleIntegral (1 - γ) a y s from
        unitalRiemannLiouvilleIntegral_of_pos h1γ_pos a y s, add_sub_cancel, sub_self]
    exact fun x hx ↦ sub_eq_zero.mp (eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_Ioo
      h1γ_pos h1γ_lt h1γ_lt (hy.sub hrhs_mem) hdiff_zero hx)

/-- **Furati–Kassim–Tatar Cauchy–Volterra equivalence** in
$C_{1 - \gamma}^{\alpha, \beta}([a, b]; E)$ under integrable derivative weight $\mu < 1$ across
$0 < \alpha < 1$, $0 \le \beta \le 1$: $y$ solves `IsHilferCauchySolution` if and only if $y$
solves `IsHilferVolterraSolution`. -/
theorem isHilferCauchySolution_iff_volterra_of_deriv_memWeightedContinuousOn
    {α β μ a b : ℝ} {f : ℝ × E → E} {y_a : E} {y : ℝ → E}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hμ₁ : μ < 1) (hab : a < b)
    (hy : MemWeightedHilferSpace α β a b y)
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (unitalRiemannLiouvilleIntegral (1 - hilferParam α β) a y) t)
    (hd_mem : ∃ d, MemWeightedContinuousOn μ a b d ∧
      EqOn (deriv (unitalRiemannLiouvilleIntegral (1 - hilferParam α β) a y)) d (Ioo a b))
    (hfy : MemWeightedContinuousOn (1 - hilferParam α β) a b (fun t ↦ f (t, y t))) :
    IsHilferCauchySolution α β a b f y_a y ↔ IsHilferVolterraSolution α β a b f y_a y := by
  rw [memWeightedHilferSpace_iff] at hy
  refine ⟨isHilferVolterraSolution_of_cauchy_of_deriv_memWeightedContinuousOn
    hα₀ hα₁ hβ₀ hβ₁ hμ₁ hy.1 hfy hdiff hd_mem, fun hvolt ↦ ?_⟩
  obtain ⟨d, hd_mem, hd_eq⟩ := hd_mem
  have hinit := tendsto_unitalRiemannLiouvilleIntegral_of_isHilferVolterraSolution
    hα₀ hα₁ hβ₀ hβ₁ hab hfy hvolt
  rw [isHilferCauchySolution_iff]; refine ⟨?_, hinit⟩
  set γ := hilferParam α β
  have h1γ_lt : 1 - γ < 1 := one_sub_hilferParam_lt_one hα₀ hα₁.le hβ₀
  let φ : ℝ → E := fun t ↦ f (t, y t)
  have hu_ftc : ∀ s ∈ Ioo a b,
      ∫ t in a..s, d t = unitalRiemannLiouvilleIntegral (1 - γ) a y s - y_a := fun s hs ↦
    integral_eq_sub_of_eqOn_deriv_of_tendsto_nhdsGT hμ₁
      (memWeightedContinuousOn_zero_unital hα₀ hα₁ hβ₀ hβ₁ hy.1) hinit hdiff hd_mem hd_eq hs
  rcases hβ₀.eq_or_lt with rfl | hβ_pos
  · intro x hx
    rw [hilferDeriv_zero_type hα₁, riemannLiouvilleDeriv_def]
    have hev : riemannLiouvilleIntegral (1 - α) a y =ᶠ[𝓝 x] fun s ↦ y_a + ∫ t in a..s, φ t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
      have h := (riemannLiouvilleIntegral_congr (α := 1 - α) fun t ht ↦
        isHilferVolterraSolution_iff.mp hvolt t ⟨ht.1, ht.2.le.trans hs.2.le⟩).trans
        (by
          simpa [hilferParam_zero_right] using riemannLiouvilleIntegral_volterra_rhs
            hα₀ hα₁ le_rfl zero_lt_one y_a hfy (Ioo_subset_Ioc_self hs))
      rwa [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le] at h
    have hcont : ContinuousOn φ (Ioo a b) := hfy.continuousOn_Ioc.mono Ioo_subset_Ioc_self
    rw [hev.deriv_eq, deriv_const_add]
    exact (intervalIntegral.integral_hasDerivAt_right
      (hfy.intervalIntegrable h1γ_lt (Ioo_subset_Icc_self hx))
      (hcont.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hcont.continuousAt (isOpen_Ioo.mem_nhds hx))).deriv
  · have h1β_pos : 0 < 1 - β * (1 - α) := by nlinarith
    have h1β_lt : 1 - β * (1 - α) < 1 := by nlinarith
    have hψ_zero : ∀ s ∈ Ioo a b,
        riemannLiouvilleIntegral (1 - β * (1 - α)) a (hilferDeriv α β a y - φ) s = 0 := by
      intro s hs
      have hs_cc : s ∈ Icc a b := Ioo_subset_Icc_self hs
      rw [riemannLiouvilleIntegral_sub
        (riemannLiouvilleIntegrable_of_memWeightedContinuousOn h1β_pos h1γ_lt hy.2 hs_cc)
        (riemannLiouvilleIntegrable_of_memWeightedContinuousOn h1β_pos h1γ_lt hfy hs_cc),
        riemannLiouvilleIntegral_hilferDeriv_eq_sub hα₀ hα₁ hβ_pos hβ₁ hμ₁ hd_mem hd_eq
          (hu_ftc s hs) hs]
      rcases hβ₁.eq_or_lt with rfl | hβ_lt
      · have hv := isHilferVolterraSolution_iff.mp hvolt s (Ioo_subset_Ioc_self hs)
        simp only [hilferParam_one_right, sub_self, Real.rpow_zero, Real.Gamma_one, div_one,
          one_smul] at hv
        rw [show 1 - hilferParam α 1 = 0 by simp, unitalRiemannLiouvilleIntegral_zero_order,
          one_mul, sub_sub_cancel, hv, add_sub_cancel_left, sub_self]
      · have hIy := (riemannLiouvilleIntegral_congr (α := 1 - γ) fun t ht ↦
          isHilferVolterraSolution_iff.mp hvolt t ⟨ht.1, ht.2.le.trans hs.2.le⟩).trans
          (riemannLiouvilleIntegral_volterra_rhs hα₀ hα₁ hβ_pos.le hβ_lt y_a hfy
            (Ioo_subset_Ioc_self hs))
        rw [unitalRiemannLiouvilleIntegral_of_pos (sub_pos.mpr (hilferParam_lt_one hα₁ hβ_lt)),
          hIy, add_sub_cancel_left, sub_self]
    exact fun x hx ↦ sub_eq_zero.mp (eqOn_zero_of_riemannLiouvilleIntegral_eq_zero_Ioo
      h1β_pos h1β_lt h1γ_lt (hy.2.sub hfy) hψ_zero (Ioo_subset_Ioc_self hx))

/-- **Furati–Kassim–Tatar Cauchy–Volterra equivalence** in $C_{1 - \gamma}^\gamma([a, b]; E)$
across $0 < \alpha < 1$, $0 \le \beta \le 1$: if $y \in C_{1 - \gamma}^\gamma([a, b]; E)$ with
$\widetilde{I}_{a^+}^{1 - \gamma} y$ differentiable on $(a, b)$ and
$f(\cdot, y(\cdot)) \in C_{1 - \gamma}([a, b]; E)$, then $y$ solves `IsHilferCauchySolution`
if and only if $y$ solves `IsHilferVolterraSolution`. -/
theorem isHilferCauchySolution_iff_volterra_of_memWeightedRiemannLiouvilleSpace
    {α β a b : ℝ} {f : ℝ × E → E} {y_a : E} {y : ℝ → E}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hab : a < b)
    (hy : MemWeightedRiemannLiouvilleSpace α β a b y)
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ
      (unitalRiemannLiouvilleIntegral (1 - hilferParam α β) a y) t)
    (hfy : MemWeightedContinuousOn (1 - hilferParam α β) a b (fun t ↦ f (t, y t))) :
    IsHilferCauchySolution α β a b f y_a y ↔ IsHilferVolterraSolution α β a b f y_a y := by
  have hhilf := memWeightedHilferSpace_of_memWeightedRiemannLiouvilleSpace hα₀ hα₁ hβ₀ hβ₁ hy
  have hd_eq : EqOn (deriv (unitalRiemannLiouvilleIntegral (1 - hilferParam α β) a y))
      (riemannLiouvilleDerivGeneral (hilferParam α β) a y) (Ioo a b) := fun t ht ↦ by
    rcases hβ₁.eq_or_lt with rfl | hβ_lt
    · rw [hilferParam_one_right, sub_self, unitalRiemannLiouvilleIntegral_zero_order_fun]
      exact (riemannLiouvilleDerivGeneral_one_eq_deriv_on_Ioo
        (by simpa [hilferParam_one_right] using hy.1) ht).symm
    · have hγ_lt : hilferParam α β < 1 := hilferParam_lt_one hα₁ hβ_lt
      rw [show unitalRiemannLiouvilleIntegral (1 - hilferParam α β) a y =
            riemannLiouvilleIntegral (1 - hilferParam α β) a y from
          funext fun s ↦ unitalRiemannLiouvilleIntegral_of_pos (sub_pos.mpr hγ_lt) a y s,
        riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one
          (hilferParam_pos hα₀ hα₁.le hβ₀).le hγ_lt, riemannLiouvilleDeriv_def]
  exact isHilferCauchySolution_iff_volterra_of_deriv_memWeightedContinuousOn
    hα₀ hα₁ hβ₀ hβ₁ (one_sub_hilferParam_lt_one hα₀ hα₁.le hβ₀) hab hhilf hdiff
    ⟨_, hy.2, hd_eq⟩ hfy

end Complete

/-! ### `[Nontrivial]` Witnesses for `IsHilferVolterraSolution` and `IsHilferCauchySolution` -/

section Witnesses

/-- Positive non-vacuity witness for `IsHilferVolterraSolution` on any `[Nontrivial E]` space. -/
theorem exists_isHilferVolterraSolution [Nontrivial E]
    {α β a b : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) :
    ∃ (f : ℝ × E → E) (y_a : E) (y : ℝ → E),
      y_a ≠ 0 ∧ y ≠ 0 ∧ IsHilferVolterraSolution α β a b f y_a y := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let γ := hilferParam α β
  exact ⟨fun _ ↦ 0, v, fun x ↦ ((x - a) ^ (γ - 1) / Real.Gamma γ) • v, hv,
    sub_rpow_div_gamma_smul_ne_zero (hilferParam_pos hα₀ hα₁.le hβ₀) hv,
    fun x _ ↦ by simp [γ, show (fun _ : ℝ ↦ (0 : E)) = 0 from rfl]⟩

/-- Negative non-tautology witness for `IsHilferVolterraSolution` for $a < b$. -/
theorem exists_not_isHilferVolterraSolution [Nontrivial E] {α β a b : ℝ} (hab : a < b) :
    ∃ (f : ℝ × E → E) (y_a : E) (y : ℝ → E), ¬ IsHilferVolterraSolution α β a b f y_a y := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun _ ↦ 0, 0, fun _ ↦ v, fun h ↦
    hv (by simpa [show (fun _ : ℝ ↦ (0 : E)) = 0 from rfl] using h b ⟨hab, le_rfl⟩)⟩

/-- Positive non-vacuity witness for `IsHilferCauchySolution` on any `[Nontrivial E]` Banach
space. -/
theorem exists_isHilferCauchySolution [Nontrivial E] [CompleteSpace E]
    {α β a b : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hab : a < b) :
    ∃ (f : ℝ × E → E) (y_a : E) (y : ℝ → E),
      y_a ≠ 0 ∧ y ≠ 0 ∧ IsHilferCauchySolution α β a b f y_a y := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let γ := hilferParam α β
  have hγ₀ : 0 < γ := hilferParam_pos hα₀ hα₁.le hβ₀
  have hγ₁ : γ ≤ 1 := hilferParam_le_one hα₁.le hβ₁
  let y : ℝ → E := fun x ↦ ((x - a) ^ (γ - 1) / Real.Gamma γ) • v
  have hvolt : IsHilferVolterraSolution α β a b (fun _ ↦ 0) v y := fun x _ ↦ by
    simp [y, γ, show (fun _ : ℝ ↦ (0 : E)) = 0 from rfl]
  refine ⟨fun _ ↦ 0, v, y, hv, sub_rpow_div_gamma_smul_ne_zero hγ₀ hv, fun x hx ↦ ?_,
    tendsto_unitalRiemannLiouvilleIntegral_of_isHilferVolterraSolution hα₀ hα₁ hβ₀ hβ₁ hab
      (MemWeightedContinuousOn.zero_fun (1 - γ) a b) hvolt⟩
  rcases hβ₀.eq_or_lt with rfl | hβ_pos
  · rw [hilferDeriv_zero_type hα₁, ← riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one hα₀.le hα₁]
    simpa [y, γ] using riemannLiouvilleDerivGeneral_sub_rpow_div_gamma_smul hγ₀ hγ₁ hx.1 v
  · rw [hilferDeriv_eq_integral_deriv_of_memWeightedContinuousOn hα₁ hβ_pos hβ₁
        (memWeightedContinuousOn_sub_rpow_div_gamma_smul γ a b v) (Ioo_subset_Ioc_self hx),
      riemannLiouvilleIntegral_congr (g := (0 : ℝ → E)) fun t ht ↦
        riemannLiouvilleDerivGeneral_sub_rpow_div_gamma_smul hγ₀ hγ₁ ht.1 v,
      riemannLiouvilleIntegral_zero]

/-- Negative non-tautology witness for `IsHilferCauchySolution` for $a < b$. -/
theorem exists_not_isHilferCauchySolution [Nontrivial E] {α β a b : ℝ} (hab : a < b) :
    ∃ (f : ℝ × E → E) (y_a : E) (y : ℝ → E), ¬ IsHilferCauchySolution α β a b f y_a y := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun _ ↦ v, 0, 0, fun h ↦ hv ?_⟩
  have hm := h.1 ((a + b) / 2) ⟨by linarith, by linarith⟩
  have h0 : hilferDeriv α β a (0 : ℝ → E) ((a + b) / 2) = 0 := by
    rw [hilferDeriv_apply, show unitalRiemannLiouvilleIntegral ((1 - β) * (1 - α)) a (0 : ℝ → E) = 0
        from funext fun t ↦ unitalRiemannLiouvilleIntegral_zero _ _ t,
      show deriv (0 : ℝ → E) = 0 from funext fun t ↦ deriv_const t (0 : E),
      unitalRiemannLiouvilleIntegral_zero]
  exact (h0 ▸ hm).symm

end Witnesses

end CauchyVolterra

end MeasureTheory
