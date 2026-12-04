/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.DoublePhase.MusielakSobolev
public import PaperLib.Analysis.DoublePhase.ShrinkingMollifier
public import PaperLib.Analysis.DoublePhase.ZClass

/-!
# Shrinking-Mollifier Smooth Approximation on Bounded Star-Shaped Domains

Algebraic closure, zero-extension stability, the Hölder energy subspace
$W(\Omega) \cap C^{0,\gamma}(\Omega)$, and shrinking-mollifier smooth approximation in the
homogeneous double-phase Musielak–Orlicz–Sobolev space $W(U)$ on bounded star-shaped domains
$U \subset F$ for weights $a \in Z^\kappa(U)$.

## Main declarations

* `DoublePhase.TendstoInDoublePhaseW.add`, `DoublePhase.TendstoInDoublePhaseW.finset_sum`,
  `DoublePhase.MemDoublePhaseW.extendByZeroL`, `DoublePhase.TendstoInDoublePhaseW.extendByZeroL`,
  `DoublePhase.integrableOn_rpow_norm_gradient_of_memDoublePhaseW`,
  `DoublePhase.integral_doublePhaseIntegrand_add_le`,
  `DoublePhase.extendByZeroL_ofTestFunction`
* `DoublePhase.MemDoublePhaseWHolder`, `DoublePhase.DoublePhaseWHolder`,
  `DoublePhase.memDoublePhaseWHolder_def`, `DoublePhase.memDoublePhaseWHolder_iff`,
  `DoublePhase.memDoublePhaseWHolder_iff_exists_abs_sub_le`,
  `DoublePhase.exists_holderOnWith_testFunction`,
  `DoublePhase.memDoublePhaseWHolder_ofTestFunction_of_locallyIntegrableOn`,
  `DoublePhase.exists_ne_zero_memDoublePhaseWHolder`,
  `DoublePhase.exists_not_memDoublePhaseWHolder_unitBall`
* `DoublePhase.shrinkingMollify_congr_ae`, `DoublePhase.shrinkingMollify_nonneg`,
  `DoublePhase.tendstoInDoublePhaseW_shrinkingMollifyTestFunc_core`,
  `DoublePhase.tendstoInDoublePhaseW_shrinkingMollifyTestFunc_of_bdd`,
  `DoublePhase.tendstoInDoublePhaseW_shrinkingMollifyTestFunc_of_holder`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal Pointwise Topology

namespace DoublePhase

private lemma exists_lipschitzWith_and_bound_of_contDiff_hasCompactSupport
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {φ : X → ℝ}
    (hcd : ContDiff ℝ ∞ φ) (hcpt : HasCompactSupport φ) :
    ∃ (L M : ℝ≥0), LipschitzWith L φ ∧ ∀ x, ‖φ x‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := hcpt.exists_bound_of_continuous hcd.continuous
  obtain ⟨L₀, hL₀⟩ := (hcpt.fderiv ℝ).exists_bound_of_continuous (hcd.continuous_fderiv (by simp))
  have hLip : LipschitzOnWith L₀.toNNReal φ Set.univ :=
    convex_univ.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ (hcd.differentiable (by simp)) x) fun x _ ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hL₀ x).trans (Real.le_coe_toNNReal _)
  exact ⟨L₀.toNNReal, M₀.toNNReal, lipschitzOnWith_univ.mp hLip,
    fun x ↦ (hM₀ x).trans (Real.le_coe_toNNReal _)⟩

private lemma tendsto_eLpNorm_one_zero_of_tendsto_integral_norm
    {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G] {μ : Measure α} {f : ℕ → α → G}
    (hf : ∀ k, Integrable (f k) μ) (h : Tendsto (fun k ↦ ∫ x, ‖f k x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (f k) 1 μ) atTop (𝓝 0) := by
  have hof := (ENNReal.continuous_ofReal.tendsto 0).comp h
  rw [ENNReal.ofReal_zero] at hof
  refine hof.congr fun k ↦ ?_
  symm; rw [eLpNorm_one_eq_lintegral_eNorm (hf k).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hf k)]; rfl

/-! ### Convergence algebra, zero extension, and the Hölder energy space -/

section AlgebraAndHolderSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private lemma w1p0_value_add {Ω : Opens F} (u v : TauCeti.W1p0 volume Ω 1) :
    TauCeti.W1p.value (u + v : TauCeti.W1p0 volume Ω 1).1 =
      TauCeti.W1p.value u.1 + TauCeti.W1p.value v.1 := by
  rw [Submodule.coe_add, ← TauCeti.W1p.valueL_apply, map_add,
    TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]

/-- Any $u \in W(\Omega)$ has $|\nabla u|^p \in L^1(\Omega)$ when $a \ge 0$ on $\Omega$. -/
theorem integrableOn_rpow_norm_gradient_of_memDoublePhaseW {Ω : Opens F} {p q : ℝ} {a : F → ℝ}
    {u : TauCeti.W1p0 volume Ω 1} (hu : MemDoublePhaseW Ω p q a u)
    (ha_nn : ∀ x ∈ (Ω : Set F), 0 ≤ a x) :
    IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient u.1 x‖ ^ p) (Ω : Set F) volume := by
  refine ((memDoublePhaseW_iff Ω p q a u).mp hu).mono'
    (((Lp.aestronglyMeasurable (TauCeti.W1p.gradient u.1)).norm.aemeasurable.pow_const
      p).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_of_forall_mem Ω.isOpen.measurableSet ha_nn] with x hax
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), doublePhaseIntegrand_apply]
  exact le_add_of_nonneg_right (mul_nonneg hax (Real.rpow_nonneg (norm_nonneg _) q))

/-- Modular triangle inequality for sums in $W(\Omega)$ when $0 < p \le q$ and $a \ge 0$. -/
theorem integral_doublePhaseIntegrand_add_le {Ω : Opens F} {p q : ℝ} {a : F → ℝ}
    {w₁ w₂ : TauCeti.W1p0 volume Ω 1} (hp : 0 < p) (hpq : p ≤ q)
    (ha_nn : ∀ x ∈ (Ω : Set F), 0 ≤ a x)
    (hw₁ : MemDoublePhaseW Ω p q a w₁) (hw₂ : MemDoublePhaseW Ω p q a w₂) :
    ∫ x in (Ω : Set F), doublePhaseIntegrand p q a x ‖TauCeti.W1p.gradient (w₁ + w₂).1 x‖ ≤
      2 ^ q * ((∫ x in (Ω : Set F), doublePhaseIntegrand p q a x ‖TauCeti.W1p.gradient w₁.1 x‖) +
        ∫ x in (Ω : Set F), doublePhaseIntegrand p q a x ‖TauCeti.W1p.gradient w₂.1 x‖) := by
  have hi₁ := (memDoublePhaseW_iff Ω p q a w₁).mp hw₁
  have hi₂ := (memDoublePhaseW_iff Ω p q a w₂).mp hw₂
  have hi₁₂ := (memDoublePhaseW_iff Ω p q a (w₁ + w₂)).mp (hw₁.add hp hpq ha_nn hw₂)
  rw [← integral_add hi₁ hi₂, ← integral_const_mul]
  refine integral_mono_ae hi₁₂ ((hi₁.add hi₂).const_mul (2 ^ q)) ?_
  rw [Submodule.coe_add, TauCeti.W1p.gradient_add]
  filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient w₁.1) (TauCeti.W1p.gradient w₂.1),
    ae_restrict_of_forall_mem Ω.isOpen.measurableSet ha_nn] with x hgx hax
  exact (doublePhaseIntegrand_le_of_le hp.le (hp.trans_le hpq).le hax (norm_nonneg _)
    (by rw [hgx, Pi.add_apply]; exact norm_add_le _ _)).trans
    (doublePhaseIntegrand_add_le hp.le hpq hax (norm_nonneg _) (norm_nonneg _))

private lemma memDoublePhaseW_finset_sum {ι : Type*} {Ω : Opens F} {p q : ℝ} {a : F → ℝ}
    (s : Finset ι) {u : ι → TauCeti.W1p0 volume Ω 1}
    (hp : 0 < p) (hpq : p ≤ q) (ha_nn : ∀ x ∈ (Ω : Set F), 0 ≤ a x)
    (hu : ∀ i ∈ s, MemDoublePhaseW Ω p q a (u i)) : MemDoublePhaseW Ω p q a (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MemDoublePhaseW.zero Ω hp (hp.trans_le hpq) a
  | @insert j t hjt ih =>
    rw [Finset.sum_insert hjt]
    exact (hu j (Finset.mem_insert_self j t)).add hp hpq ha_nn
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-- Addition preserves convergence in $W(\Omega)$ for $0 < p \le q$ and $a \ge 0$ on $\Omega$. -/
theorem TendstoInDoublePhaseW.add {Ω : Opens F} {p q : ℝ} {a : F → ℝ}
    {uSeq vSeq : ℕ → TauCeti.W1p0 volume Ω 1} {u v : TauCeti.W1p0 volume Ω 1}
    (hp : 0 < p) (hpq : p ≤ q) (ha_nonneg : ∀ x ∈ (Ω : Set F), 0 ≤ a x)
    (huSeq : ∀ k, MemDoublePhaseW Ω p q a (uSeq k)) (hu : MemDoublePhaseW Ω p q a u)
    (hvSeq : ∀ k, MemDoublePhaseW Ω p q a (vSeq k)) (hv : MemDoublePhaseW Ω p q a v)
    (hu_lim : TendstoInDoublePhaseW Ω p q a uSeq u)
    (hv_lim : TendstoInDoublePhaseW Ω p q a vSeq v) :
    TendstoInDoublePhaseW Ω p q a (fun k ↦ uSeq k + vSeq k) (u + v) := by
  obtain ⟨hu_L1, hu_mod⟩ :=
    (tendstoInDoublePhaseW_iff_L1_and_modular hp hpq ha_nonneg huSeq hu).mp hu_lim
  obtain ⟨hv_L1, hv_mod⟩ :=
    (tendstoInDoublePhaseW_iff_L1_and_modular hp hpq ha_nonneg hvSeq hv).mp hv_lim
  rw [tendstoInDoublePhaseW_iff_L1_and_modular hp hpq ha_nonneg
    (fun k ↦ (huSeq k).add hp hpq ha_nonneg (hvSeq k)) (hu.add hp hpq ha_nonneg hv)]
  refine ⟨by simp_rw [w1p0_value_add]; exact hu_L1.add hv_L1, squeeze_zero
    (fun _ ↦ setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦
      doublePhaseIntegrand_nonneg (ha_nonneg x hx) (norm_nonneg _)) (fun k ↦ ?_)
    (by simpa only [add_zero, mul_zero] using (hu_mod.add hv_mod).const_mul (2 ^ q))⟩
  rw [show uSeq k + vSeq k - (u + v) = (uSeq k - u) + (vSeq k - v) by abel]
  exact integral_doublePhaseIntegrand_add_le hp hpq ha_nonneg
    ((huSeq k).sub hp hpq ha_nonneg hu) ((hvSeq k).sub hp hpq ha_nonneg hv)

/-- Finite sums preserve convergence in $W(\Omega)$ for $0 < p \le q$ and $a \ge 0$ on $\Omega$. -/
theorem TendstoInDoublePhaseW.finset_sum {ι : Type*} {Ω : Opens F} {p q : ℝ} {a : F → ℝ}
    (s : Finset ι) {uSeq : ι → ℕ → TauCeti.W1p0 volume Ω 1} {u : ι → TauCeti.W1p0 volume Ω 1}
    (hp : 0 < p) (hpq : p ≤ q) (ha_nonneg : ∀ x ∈ (Ω : Set F), 0 ≤ a x)
    (huSeq : ∀ i ∈ s, ∀ k, MemDoublePhaseW Ω p q a (uSeq i k))
    (hu : ∀ i ∈ s, MemDoublePhaseW Ω p q a (u i))
    (hlim : ∀ i ∈ s, TendstoInDoublePhaseW Ω p q a (uSeq i) (u i)) :
    TendstoInDoublePhaseW Ω p q a (fun k ↦ ∑ i ∈ s, uSeq i k) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendstoInDoublePhaseW_iff, doublePhaseWNorm_zero Ω hp (hp.trans_le hpq) a]
  | @insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    exact (hlim j (Finset.mem_insert_self j t)).add hp hpq ha_nonneg
      (huSeq j (Finset.mem_insert_self j t)) (hu j (Finset.mem_insert_self j t))
      (fun k ↦ memDoublePhaseW_finset_sum t hp hpq ha_nonneg
        fun i hi ↦ huSeq i (Finset.mem_insert_of_mem hi) k)
      (memDoublePhaseW_finset_sum t hp hpq ha_nonneg fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
      (ih (fun i hi ↦ huSeq i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hlim i (Finset.mem_insert_of_mem hi)))

private lemma integral_doublePhaseIntegrand_extendByZeroL {U Ω : Opens F} (hsub : U ≤ Ω)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a : F → ℝ) (u : TauCeti.W1p0 volume U 1) :
    (fun x ↦ doublePhaseIntegrand p q a x
      ‖TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL hsub u : TauCeti.W1p volume Ω 1) x‖)
      =ᵐ[volume.restrict (Ω : Set F)]
      (U : Set F).indicator (fun x ↦ doublePhaseIntegrand p q a x
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume U 1) x‖) := by
  rw [TauCeti.W1p0.gradient_extendByZeroL]
  filter_upwards [TauCeti.coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) (TauCeti.W1p.gradient (u : TauCeti.W1p volume U 1))]
    with x hx
  rw [hx]; by_cases hxU : x ∈ (U : Set F)
  · simp [hxU]
  · simp [hxU, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']

/-- Extending $u \in W(U)$ by zero to $\Omega \supseteq U$ lands in $W(\Omega)$ for $p, q > 0$. -/
theorem MemDoublePhaseW.extendByZeroL {U Ω : Opens F} (hsub : U ≤ Ω) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {a : F → ℝ} {u : TauCeti.W1p0 volume U 1}
    (hu : MemDoublePhaseW U p q a u) :
    MemDoublePhaseW Ω p q a (TauCeti.W1p0.extendByZeroL hsub u) := by
  rw [memDoublePhaseW_iff] at hu ⊢
  exact (((integrable_indicator_iff U.isOpen.measurableSet).mpr hu).integrableOn).congr
    (integral_doublePhaseIntegrand_extendByZeroL hsub hp hq a u).symm

/-- Extension by zero from $U$ to $\Omega \supseteq U$ preserves convergence in $W$ for
$0 < p \le q$ and $a \ge 0$ on $\Omega$. -/
theorem TendstoInDoublePhaseW.extendByZeroL {U Ω : Opens F} (hsub : U ≤ Ω) {p q : ℝ} {a : F → ℝ}
    {uSeq : ℕ → TauCeti.W1p0 volume U 1} {u : TauCeti.W1p0 volume U 1}
    (hp : 0 < p) (hpq : p ≤ q) (ha_nonneg : ∀ x ∈ (Ω : Set F), 0 ≤ a x)
    (huSeq : ∀ k, MemDoublePhaseW U p q a (uSeq k)) (hu : MemDoublePhaseW U p q a u)
    (hlim : TendstoInDoublePhaseW U p q a uSeq u) :
    TendstoInDoublePhaseW Ω p q a (fun k ↦ TauCeti.W1p0.extendByZeroL hsub (uSeq k))
      (TauCeti.W1p0.extendByZeroL hsub u) := by
  have hq : 0 < q := hp.trans_le hpq
  obtain ⟨hval, hmod⟩ := (tendstoInDoublePhaseW_iff_L1_and_modular hp hpq
    (fun x hx ↦ ha_nonneg x (hsub hx)) huSeq hu).mp hlim
  rw [tendstoInDoublePhaseW_iff_L1_and_modular hp hpq ha_nonneg
    (fun k ↦ (huSeq k).extendByZeroL hsub hp hq) (hu.extendByZeroL hsub hp hq)]
  refine ⟨?_, hmod.congr fun k ↦ ?_⟩
  · simp_rw [TauCeti.W1p0.value_extendByZeroL]
    exact ((TauCeti.extendByZeroLpₗᵢ ℝ volume U.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hsub)).continuous.tendsto _).comp hval
  · symm
    rw [← map_sub (TauCeti.W1p0.extendByZeroL hsub) (uSeq k) u,
      integral_congr_ae (integral_doublePhaseIntegrand_extendByZeroL hsub hp hq a (uSeq k - u)),
      setIntegral_indicator U.isOpen.measurableSet,
      Set.inter_eq_right.mpr (SetLike.coe_subset_coe.mpr hsub)]

/-- Extending a test function by zero agrees with `TestFunction.monoCLM` in $W^{1,1}_0$. -/
theorem extendByZeroL_ofTestFunction {U Ω : Opens F} (hsub : U ≤ Ω) (φ : 𝓓(U, ℝ)) :
    TauCeti.W1p0.extendByZeroL hsub
      ⟨TauCeti.W1p.ofTestFunctionₗ volume U 1 φ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ =
      ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (TestFunction.monoCLM ℝ φ),
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (TestFunction.monoCLM ℝ φ)⟩ :=
  Subtype.ext (Subtype.ext ((TauCeti.W1p0.coe_extendByZeroL hsub _).trans
    (TauCeti.Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ hsub φ)))

/-- Canonical membership predicate for $W(\Omega) \cap C^{0,\gamma}(\Omega)$: $u \in W(\Omega)$ and
$u$ agrees a.e. on $\Omega$ with a $\gamma$-Hölder continuous function on $\Omega$. -/
def MemDoublePhaseWHolder (Ω : Opens F) (p q : ℝ) (a : F → ℝ) (γ : ℝ)
    (u : TauCeti.W1p0 volume Ω 1) : Prop :=
  MemDoublePhaseW Ω p q a u ∧
    ∃ g : F → ℝ, ∃ C : ℝ≥0, HolderOnWith C γ.toNNReal g (Ω : Set F) ∧
      TauCeti.W1p.value (u : TauCeti.W1p volume Ω 1) =ᵐ[volume.restrict (Ω : Set F)] g

theorem memDoublePhaseWHolder_def (Ω : Opens F) (p q : ℝ) (a : F → ℝ) (γ : ℝ)
    (u : TauCeti.W1p0 volume Ω 1) :
    MemDoublePhaseWHolder Ω p q a γ u ↔
      MemDoublePhaseW Ω p q a u ∧
        ∃ g : F → ℝ, ∃ C : ℝ≥0, HolderOnWith C γ.toNNReal g (Ω : Set F) ∧
          TauCeti.W1p.value (u : TauCeti.W1p volume Ω 1) =ᵐ[volume.restrict (Ω : Set F)] g :=
  Iff.rfl

@[simp, grind =]
theorem memDoublePhaseWHolder_iff (Ω : Opens F) (p q : ℝ) (a : F → ℝ) (γ : ℝ)
    (u : TauCeti.W1p0 volume Ω 1) :
    MemDoublePhaseWHolder Ω p q a γ u ↔
      MemDoublePhaseW Ω p q a u ∧
        ∃ g : F → ℝ, ∃ C : ℝ≥0, HolderOnWith C γ.toNNReal g (Ω : Set F) ∧
          TauCeti.W1p.value (u : TauCeti.W1p volume Ω 1) =ᵐ[volume.restrict (Ω : Set F)] g :=
  Iff.rfl

/-- Subtype of elements in $W^{1,1}_0(\Omega)$ lying in $W(\Omega) \cap C^{0,\gamma}(\Omega)$. -/
abbrev DoublePhaseWHolder (Ω : Opens F) (p q : ℝ) (a : F → ℝ) (γ : ℝ) : Type _ :=
  {u : TauCeti.W1p0 volume Ω 1 // MemDoublePhaseWHolder Ω p q a γ u}

/-- For $\gamma \ge 0$, `MemDoublePhaseWHolder` is equivalent to membership in $W(\Omega)$ together
with existence of an a.e. representative satisfying a Euclidean $\gamma$-Hölder difference bound. -/
theorem memDoublePhaseWHolder_iff_exists_abs_sub_le {Ω : Opens F} {p q : ℝ} {a : F → ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (u : TauCeti.W1p0 volume Ω 1) :
    MemDoublePhaseWHolder Ω p q a γ u ↔
      MemDoublePhaseW Ω p q a u ∧
        ∃ g : F → ℝ, (∃ C ≥ 0, ∀ x ∈ (Ω : Set F), ∀ y ∈ (Ω : Set F),
          |g x - g y| ≤ C * ‖x - y‖ ^ γ) ∧
          TauCeti.W1p.value (u : TauCeti.W1p volume Ω 1) =ᵐ[volume.restrict (Ω : Set F)] g := by
  rw [memDoublePhaseWHolder_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨g, C, hH, hae⟩; refine ⟨g, ⟨(C : ℝ), C.coe_nonneg, fun x hx y hy ↦ ?_⟩, hae⟩
    have hd := hH.dist_le hx hy; rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal γ hγ] at hd
  · rintro ⟨g, ⟨C, hC, hH⟩, hae⟩
    refine ⟨g, C.toNNReal, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_, hae⟩
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC, Real.coe_toNNReal γ hγ]
    exact hH x hx y hy

/-- Every test function $\varphi \in C_c^\infty(\Omega)$ agrees a.e. on $\Omega$ with a
$\gamma$-Hölder representative on $\Omega$ for $\gamma \le 1$. -/
theorem exists_holderOnWith_testFunction {Ω : Opens F} {γ : ℝ} (hγ1 : γ ≤ 1) (φ : 𝓓(Ω, ℝ)) :
    ∃ g : F → ℝ, ∃ C : ℝ≥0, HolderOnWith C γ.toNNReal g (Ω : Set F) ∧
      TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ)
        =ᵐ[volume.restrict (Ω : Set F)] g := by
  obtain ⟨L, M, hLip, hM⟩ :=
    exists_lipschitzWith_and_bound_of_contDiff_hasCompactSupport φ.contDiff φ.hasCompactSupport
  exact ⟨φ, L + 2 * M, (hLip.lipschitzOnWith (s := (Ω : Set F))).holderOnWith_of_norm_le
    (fun x _ ↦ hM x) (by simp [Real.toNNReal_le_one, hγ1]),
    TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 1) φ⟩

/-- Every test function $\varphi \in C_c^\infty(\Omega)$ belongs to
$W(\Omega) \cap C^{0,\gamma}(\Omega)$ when $p, q > 0$, $\gamma \le 1$, and $a$ is locally
integrable on $\Omega$. -/
theorem memDoublePhaseWHolder_ofTestFunction_of_locallyIntegrableOn {Ω : Opens F} {p q : ℝ}
    {a : F → ℝ} {γ : ℝ} (hp : 0 < p) (hq : 0 < q) (hγ1 : γ ≤ 1)
    (ha_loc : LocallyIntegrableOn a (Ω : Set F) volume) (φ : 𝓓(Ω, ℝ)) :
    MemDoublePhaseWHolder Ω p q a γ ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :=
  ⟨memDoublePhaseW_ofTestFunction_of_locallyIntegrableOn hp hq ha_loc φ,
    exists_holderOnWith_testFunction hγ1 φ⟩

/-- Positive non-vacuity witness for `MemDoublePhaseWHolder` on any nonempty open set $\Omega$. -/
theorem exists_ne_zero_memDoublePhaseWHolder {Ω : Opens F} (hΩ : (Ω : Set F).Nonempty)
    {p q γ : ℝ} (hp : 0 < p) (hq : 0 < q) (hγ1 : γ ≤ 1) (a : F → ℝ)
    (ha_loc : LocallyIntegrableOn a (Ω : Set F) volume) :
    ∃ u : TauCeti.W1p0 volume Ω 1, u ≠ 0 ∧ MemDoublePhaseWHolder Ω p q a γ u := by
  obtain ⟨x, hx⟩ := hΩ
  obtain ⟨g, hgs, hgc, hg, -, hgx⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω.isOpen.mem_nhds hx)
  let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
  refine ⟨⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩, fun hu0 ↦ ?_,
    memDoublePhaseWHolder_ofTestFunction_of_locallyIntegrableOn hp hq hγ1 ha_loc φ⟩
  have hphi0 : φ = 0 := TauCeti.W1p.ofTestFunctionₗ_injective
    ((congrArg Subtype.val hu0).trans (map_zero (TauCeti.W1p.ofTestFunctionₗ volume Ω 1)).symm)
  linarith [show g x = 0 by simpa [φ] using DFunLike.congr_fun hphi0 x]

/-- Negative non-tautology witness for `MemDoublePhaseWHolder` on $(-1, 1) \subset \mathbb{R}$. -/
theorem exists_not_memDoublePhaseWHolder_unitBall (p γ : ℝ) {q : ℝ} (hq : 1 < q) :
    let Ω : Opens ℝ := ⟨Metric.ball (0 : ℝ) 1, Metric.isOpen_ball⟩
    ∃ u : TauCeti.W1p0 volume Ω 1, ¬ MemDoublePhaseWHolder Ω p q (fun _ ↦ 1) γ u := by
  intro Ω; obtain ⟨u, hu⟩ := exists_not_memDoublePhaseW_unitBall p hq; exact ⟨u, fun h ↦ hu h.1⟩

end AlgebraAndHolderSpace

/-! ### Star-shaped domain smooth approximation -/

section StarShapedApproximation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Almost-everywhere congruence of `shrinkingMollify` on a measurable set $U$ for $\delta < R$. -/
theorem shrinkingMollify_congr_ae {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set F} {x₀ : F} {R δ : ℝ} {v₁ v₂ : F → G}
    (hU : MeasurableSet U) (hR : 0 < R) (hδR : δ < R) (hv : v₁ =ᵐ[volume.restrict U] v₂) :
    shrinkingMollify U x₀ R δ v₁ = shrinkingMollify U x₀ R δ v₂ := by
  ext x; rw [shrinkingMollify_def, shrinkingMollify_def]
  have hκ : 0 < shrinkParam R δ := shrinkParam_pos hR hδR
  have hw : U.indicator v₁ =ᵐ[volume] U.indicator v₂ := by
    filter_upwards [(ae_restrict_iff' hU).mp hv] with z hz
    by_cases hzU : z ∈ U <;> simp [hzU, hz]
  let s : Set F := {z | U.indicator v₁ z ≠ U.indicator v₂ z}
  have hs0 : volume s = 0 := ae_iff.mp hw
  have hae : ∀ᵐ y ∂volume, U.indicator v₁ (shrinkMap x₀ (shrinkParam R δ) y) =
      U.indicator v₂ (shrinkMap x₀ (shrinkParam R δ) y) := by
    rw [ae_iff]
    have hpre : {y | U.indicator v₁ (shrinkMap x₀ (shrinkParam R δ) y) ≠
        U.indicator v₂ (shrinkMap x₀ (shrinkParam R δ) y)} =
        (fun y : F ↦ y + (-x₀)) ⁻¹' (shrinkParam R δ • ((x₀ + ·) ⁻¹' s)) := by
      ext y; simp [s, shrinkMap_def, Set.mem_smul_set_iff_inv_smul_mem₀ hκ.ne', sub_eq_add_neg]
    rw [hpre, measure_preimage_add_right, Measure.addHaar_smul, measure_preimage_add, hs0, mul_zero]
  exact integral_congr_ae (hae.mono fun _ hy ↦ by dsimp only; rw [hy])

private lemma integrable_shrinkingMollify_integrand {U : Set F} {x₀ : F} {R δ : ℝ} {v : F → ℝ}
    (hU : MeasurableSet U) (hR : 0 < R) (hδ : 0 < δ) (hδR : δ < R)
    (hv : IntegrableOn v U volume) (x : F) :
    Integrable (fun y ↦ mollifierScale (stdMollifier F) δ y •
      U.indicator v (shrinkMap x₀ (shrinkParam R δ) (x - y))) volume := by
  have hκ : 0 < shrinkParam R δ := shrinkParam_pos hR hδR
  have hind : Integrable (U.indicator v) volume := (integrable_indicator_iff hU).mpr hv
  have hcomp : Integrable
      (fun y ↦ U.indicator v (shrinkMap x₀ (shrinkParam R δ) (x - y))) volume := by
    simp_rw [shrinkMap_def]
    exact (((hind.comp_add_left x₀).comp_smul (inv_ne_zero hκ.ne')).comp_sub_right
      x₀).comp_sub_left x
  have hρ_cd := (contDiff_mollifierScale (contDiff_stdMollifier (F := F)) δ).continuous
  obtain ⟨B, hB⟩ := (hasCompactSupport_mollifierScale (hasCompactSupport_stdMollifier (F := F))
    hδ.ne').exists_bound_of_continuous hρ_cd
  exact (hcomp.norm.const_mul B).mono' (hρ_cd.aestronglyMeasurable.smul hcomp.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _))

/-- The shrinking mollifier of a function nonnegative on $U$ is pointwise nonnegative. -/
theorem shrinkingMollify_nonneg {U : Set F} {x₀ : F} {R δ : ℝ} {v : F → ℝ}
    (hδ : 0 < δ) (hnn : ∀ z ∈ U, 0 ≤ v z) (x : F) : 0 ≤ shrinkingMollify U x₀ R δ v x := by
  rw [shrinkingMollify_eq_integral_sub]; refine integral_nonneg fun y ↦ ?_
  have hρ := mollifierScale_nonneg (ρ := stdMollifier F) hδ stdMollifier_nonneg y
  by_cases hy : shrinkMap x₀ (shrinkParam R δ) (x - y) ∈ U
  · simp only [indicator_of_mem hy, smul_eq_mul]; exact mul_nonneg hρ (hnn _ hy)
  · simp [hy]

private lemma shrinkingMollify_add_const_mul_le {U : Set F} {x₀ : F} {R δ b : ℝ}
    {v₁ v₂ v₃ : F → ℝ} (hU : MeasurableSet U) (hR : 0 < R) (hδ : 0 < δ) (hδR : δ < R)
    (hv₁ : IntegrableOn v₁ U volume) (hv₂ : IntegrableOn v₂ U volume)
    (hv₃ : IntegrableOn v₃ U volume) (hle : ∀ z ∈ U, v₁ z + b * v₂ z ≤ v₃ z) (x : F) :
    shrinkingMollify U x₀ R δ v₁ x + b * shrinkingMollify U x₀ R δ v₂ x ≤
      shrinkingMollify U x₀ R δ v₃ x := by
  have hi₁ := integrable_shrinkingMollify_integrand (x₀ := x₀) hU hR hδ hδR hv₁ x
  have hi₂ := integrable_shrinkingMollify_integrand (x₀ := x₀) hU hR hδ hδR hv₂ x
  have hi₃ := integrable_shrinkingMollify_integrand (x₀ := x₀) hU hR hδ hδR hv₃ x
  rw [shrinkingMollify_eq_integral_sub, shrinkingMollify_eq_integral_sub,
    shrinkingMollify_eq_integral_sub, ← integral_const_mul, ← integral_add hi₁ (hi₂.const_mul b)]
  refine integral_mono (hi₁.add (hi₂.const_mul b)) hi₃ fun y ↦ ?_
  have hρ := mollifierScale_nonneg (ρ := stdMollifier F) hδ stdMollifier_nonneg y
  by_cases hy : shrinkMap x₀ (shrinkParam R δ) (x - y) ∈ U
  · simp only [indicator_of_mem hy, smul_eq_mul]
    rw [mul_left_comm b, ← mul_add]; exact mul_le_mul_of_nonneg_left (hle _ hy) hρ
  · simp [hy]

private lemma weighted_rpow_shrinkingMollify_le {U : Opens F} {x₀ : F} {R q D δ : ℝ}
    (hR : 0 < R) (hq1 : 1 ≤ q) (hD : ∀ x ∈ (U : Set F), ‖x - x₀‖ ≤ D)
    {a : F → ℝ} (ha_nn : ∀ x ∈ (U : Set F), 0 ≤ a x) {g_u : F → F}
    (hg_int : IntegrableOn g_u (U : Set F) volume)
    (hq_int : IntegrableOn (fun z ↦ a z * ‖g_u z‖ ^ q) (U : Set F) volume)
    (hδ : 0 < δ) (hδR2 : δ ≤ R / 2) {x : F} (hxU : x ∈ (U : Set F)) {t : ℝ} (ht_nn : 0 ≤ t)
    (ht_le_two : t ≤ 2 * ‖shrinkingMollify (U : Set F) x₀ R δ g_u x‖) :
    let τ : ℝ := 2 * (1 + max D 0 / R)
    let b_x : ℝ := sInf (a '' ((U : Set F) ∩ Metric.closedBall x (τ * δ)))
    b_x * t ^ q ≤ 2 ^ q * shrinkingMollify (U : Set F) x₀ R δ (fun z ↦ a z * ‖g_u z‖ ^ q) x := by
  intro τ b_x
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hδR : δ < R := by linarith
  let B_x : Set F := Metric.closedBall x (τ * δ)
  have hxS : x ∈ (U : Set F) ∩ B_x := ⟨hxU, Metric.mem_closedBall_self (by dsimp [τ]; positivity)⟩
  have hb_bdd : BddBelow (a '' ((U : Set F) ∩ B_x)) :=
    ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact ha_nn z hz.1⟩
  rcases eq_or_lt_of_le (le_csInf ⟨a x, x, hxS, rfl⟩
    (by rintro _ ⟨z, hz, rfl⟩; exact ha_nn z hz.1) : 0 ≤ b_x) with hb0 | hb_pos
  · rw [show b_x = 0 from hb0.symm, zero_mul]
    exact mul_nonneg (by positivity) (shrinkingMollify_nonneg hδ
      (fun z hz ↦ mul_nonneg (ha_nn z hz) (Real.rpow_nonneg (norm_nonneg _) q)) x)
  · let g_loc : F → F := B_x.indicator g_u
    have hgloc_int : IntegrableOn g_loc (U : Set F) volume :=
      hg_int.indicator measurableSet_closedBall
    have hgloc_q_int : IntegrableOn (fun z ↦ ‖g_loc z‖ ^ q) (U : Set F) volume := by
      refine (hq_int.const_mul b_x⁻¹).mono'
        (((hgloc_int.aestronglyMeasurable.norm).aemeasurable.pow_const q).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hzU
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
      by_cases hzB : z ∈ B_x
      · simp only [g_loc, indicator_of_mem hzB]
        exact (le_inv_mul_iff₀ hb_pos).mpr (mul_le_mul_of_nonneg_right
          (csInf_le hb_bdd ⟨z, ⟨hzU, hzB⟩, rfl⟩) (Real.rpow_nonneg (norm_nonneg _) q))
      · simp only [g_loc, indicator_of_notMem hzB, norm_zero, Real.zero_rpow hq0.ne']
        exact mul_nonneg (inv_nonneg.mpr hb_pos.le)
          (mul_nonneg (ha_nn z hzU) (Real.rpow_nonneg (norm_nonneg _) q))
    have hS_eq : shrinkingMollify (U : Set F) x₀ R δ g_u x =
        shrinkingMollify (U : Set F) x₀ R δ g_loc x := by
      rw [shrinkingMollify_eq_integral_sub, shrinkingMollify_eq_integral_sub]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ tsupport (mollifierScale (stdMollifier F) δ)
      · have hy_le : ‖y‖ ≤ δ := by
          have h1 := tsupport_mollifierScale_stdMollifier_subset hδ hy
          rw [Metric.mem_closedBall, dist_zero_right] at h1; linarith
        have hmemB : shrinkMap x₀ (shrinkParam R δ) (x - y) ∈ B_x := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact norm_shrinkMap_sub_le hR hδ hδR2 ((hD x hxU).trans (le_max_left D 0)) hy_le
        dsimp only [g_loc]
        by_cases hzU : shrinkMap x₀ (shrinkParam R δ) (x - y) ∈ (U : Set F) <;> simp [hzU, hmemB]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    have hj := convex_comp_norm_shrinkingMollify_le (x₀ := x₀) U.isOpen.measurableSet hR hδ hδR
      (convexOn_rpow hq1) (fun _ hs₁ _ _ hs ↦ Real.rpow_le_rpow hs₁ hs hq0.le)
      (Real.zero_rpow hq0.ne') hgloc_int hgloc_q_int x
    have hdom_q : b_x * shrinkingMollify (U : Set F) x₀ R δ (fun z ↦ ‖g_loc z‖ ^ q) x ≤
        shrinkingMollify (U : Set F) x₀ R δ (fun z ↦ a z * ‖g_u z‖ ^ q) x := by
      simpa [shrinkingMollify_def] using shrinkingMollify_add_const_mul_le (x₀ := x₀)
        U.isOpen.measurableSet hR hδ hδR integrableOn_zero hgloc_q_int hq_int
        (fun z hzU ↦ by
          rw [zero_add]
          by_cases hzB : z ∈ B_x
          · simp only [g_loc, indicator_of_mem hzB]
            exact mul_le_mul_of_nonneg_right (csInf_le hb_bdd ⟨z, ⟨hzU, hzB⟩, rfl⟩)
              (Real.rpow_nonneg (norm_nonneg _) q)
          · simp only [g_loc, indicator_of_notMem hzB, norm_zero, Real.zero_rpow hq0.ne', mul_zero]
            exact mul_nonneg (ha_nn z hzU) (Real.rpow_nonneg (norm_nonneg _) q)) x
    calc b_x * t ^ q
        ≤ b_x * (2 * ‖shrinkingMollify (U : Set F) x₀ R δ g_u x‖) ^ q :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_nn ht_le_two hq0.le) hb_pos.le
      _ = 2 ^ q * (b_x * ‖shrinkingMollify (U : Set F) x₀ R δ g_loc x‖ ^ q) := by
          rw [hS_eq, Real.mul_rpow zero_le_two (norm_nonneg _)]; ring
      _ ≤ 2 ^ q * (b_x * shrinkingMollify (U : Set F) x₀ R δ (fun z ↦ ‖g_loc z‖ ^ q) x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hb_pos.le) (by positivity)
      _ ≤ 2 ^ q * shrinkingMollify (U : Set F) x₀ R δ (fun z ↦ a z * ‖g_u z‖ ^ q) x :=
          mul_le_mul_of_nonneg_left hdom_q (by positivity)

private lemma doublePhaseIntegrand_gradient_shrinkingMollify_le
    {U : Opens F} {x₀ : F} {R p q κ γ C_a C_S D δ : ℝ}
    (hR : 0 < R) (hp1 : 1 ≤ p) (hpq : p ≤ q) (hγ1 : γ ≤ 1)
    (hκ : (q - p) * (1 - γ) ≤ κ) (hCS : 0 ≤ C_S)
    (hD : ∀ x ∈ (U : Set F), ‖x - x₀‖ ≤ D)
    {a : F → ℝ} (ha_nn : ∀ x ∈ (U : Set F), 0 ≤ a x)
    (ha_z : ∀ x ∈ (U : Set F), ∀ y ∈ (U : Set F), a x ≤ C_a * (a y + dist x y ^ κ))
    {u : TauCeti.W1p0 volume U 1} (hu : MemDoublePhaseW U p q a u)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hδR2 : δ ≤ R / 2)
    (hgrad_sup : ∀ x ∈ (U : Set F),
      ‖gradient (shrinkingMollify (U : Set F) x₀ R δ (TauCeti.W1p.value u.1)) x‖ ≤
        C_S * δ ^ (γ - 1))
    {x : F} (hxU : x ∈ (U : Set F)) :
    let τ : ℝ := 2 * (1 + max D 0 / R)
    let C_τ : ℝ := max 1 C_a * (1 + τ ^ κ * (C_S + 1) ^ (q - p))
    doublePhaseIntegrand p q a x
      ‖gradient (shrinkingMollify (U : Set F) x₀ R δ (TauCeti.W1p.value u.1)) x‖ ≤
      (C_τ * 2 ^ q) * shrinkingMollify (U : Set F) x₀ R δ
        (fun z ↦ doublePhaseIntegrand p q a z ‖TauCeti.W1p.gradient u.1 z‖) x := by
  intro τ C_τ
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq1 : 1 ≤ q := hp1.trans hpq
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hδR : δ < R := by linarith
  have hκ_nn : 0 ≤ κ := (mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hγ1)).trans hκ
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hCτ_pos : 0 < C_τ := by dsimp [C_τ]; positivity
  let t : ℝ := ‖gradient (shrinkingMollify (U : Set F) x₀ R δ (TauCeti.W1p.value u.1)) x‖
  let B_x : Set F := Metric.closedBall x (τ * δ)
  let b_x : ℝ := sInf (a '' ((U : Set F) ∩ B_x))
  have hxS : x ∈ (U : Set F) ∩ B_x := ⟨hxU, Metric.mem_closedBall_self (by positivity)⟩
  have hb_nn : 0 ≤ b_x := le_csInf ⟨a x, x, hxS, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact ha_nn z hz.1)
  have hax_le : a x ≤ max 1 C_a * (b_x + τ ^ κ * δ ^ κ) := by
    have hMC : 0 < max 1 C_a := lt_of_lt_of_le zero_lt_one (le_max_left 1 C_a)
    have hlow : a x / max 1 C_a - τ ^ κ * δ ^ κ ≤ b_x := by
      refine le_csInf ⟨a x, x, hxS, rfl⟩ ?_; rintro _ ⟨z, hz, rfl⟩
      have hdist : dist x z ≤ τ * δ := by
        simpa only [B_x, Metric.mem_closedBall, dist_comm] using hz.2
      have h1 : a x ≤ max 1 C_a * (a z + τ ^ κ * δ ^ κ) :=
        (ha_z x hxU z hz.1).trans <| (mul_le_mul (le_max_right 1 C_a)
          (add_le_add le_rfl (Real.rpow_le_rpow dist_nonneg hdist hκ_nn))
          (add_nonneg (ha_nn z hz.1) (Real.rpow_nonneg dist_nonneg κ)) hMC.le).trans_eq
          (by rw [Real.mul_rpow hτ_pos.le hδ.le])
      rw [sub_le_iff_le_add, div_le_iff₀ hMC]; linarith
    exact ((div_le_iff₀ hMC).mp (sub_le_iff_le_add.mp hlow)).trans_eq (mul_comm _ _)
  have hjan2 : doublePhaseIntegrand p q a x t ≤ C_τ * (t ^ p + b_x * t ^ q) := by
    rcases eq_or_lt_of_le (norm_nonneg _ : 0 ≤ t) with ht0 | ht_pos
    · dsimp only [t]; rw [← ht0, doublePhaseIntegrand_zero hp0 hq0, Real.zero_rpow hp0.ne',
        Real.zero_rpow hq0.ne']; simp
    · have ht_sup : t ≤ (C_S + 1) * δ ^ (γ - 1) :=
        (hgrad_sup x hxU).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hδ.le _))
      have hjan8 : δ ^ κ * t ^ (q - p) ≤ (C_S + 1) ^ (q - p) :=
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_pos.le ht_sup (sub_nonneg.mpr hpq))
          (Real.rpow_nonneg hδ.le κ)).trans_eq (by
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ.le _),
              ← Real.rpow_mul hδ.le, mul_left_comm, ← Real.rpow_add hδ])).trans
          ((mul_le_mul_of_nonneg_left (Real.rpow_le_one hδ.le hδ1 (by linarith))
            (by positivity)).trans_eq (mul_one _))
      rw [doublePhaseIntegrand_apply]
      calc t ^ p + a x * t ^ q
          ≤ t ^ p + max 1 C_a * (b_x + τ ^ κ * δ ^ κ) * t ^ q := by gcongr
        _ = t ^ p + max 1 C_a * b_x * t ^ q +
              max 1 C_a * τ ^ κ * (δ ^ κ * t ^ (q - p)) * t ^ p := by
            rw [show t ^ q = t ^ p * t ^ (q - p) by rw [← Real.rpow_add ht_pos, add_sub_cancel]]
            ring
        _ ≤ t ^ p + max 1 C_a * b_x * t ^ q +
              max 1 C_a * τ ^ κ * (C_S + 1) ^ (q - p) * t ^ p := by gcongr
        _ ≤ C_τ * (t ^ p + b_x * t ^ q) := by
            dsimp [C_τ]
            have hbtq : 0 ≤ max 1 C_a * τ ^ κ * (C_S + 1) ^ (q - p) * (b_x * t ^ q) := by positivity
            nlinarith [le_max_left 1 C_a, Real.rpow_nonneg ht_pos.le p]
  let g_u : F → F := TauCeti.W1p.gradient u.1
  have hg_int : IntegrableOn g_u (U : Set F) volume :=
    memLp_one_iff_integrable.mp (Lp.memLp (TauCeti.W1p.gradient u.1))
  have hM_int := (memDoublePhaseW_iff U p q a u).mp hu
  have hp_int := integrableOn_rpow_norm_gradient_of_memDoublePhaseW hu ha_nn
  have hq_int : IntegrableOn (fun z ↦ a z * ‖g_u z‖ ^ q) (U : Set F) volume :=
    (hM_int.sub hp_int).congr_fun (fun z _ ↦ by simp [g_u, doublePhaseIntegrand_apply])
      U.isOpen.measurableSet
  have ht_le_two : t ≤ 2 * ‖shrinkingMollify (U : Set F) x₀ R δ g_u x‖ := by
    have hκ_pos : 0 < shrinkParam R δ := by linarith [one_half_le_shrinkParam hR hδR2]
    have hκ_inv : (shrinkParam R δ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hκ_pos (by norm_num)]
      simpa only [one_div] using one_half_le_shrinkParam hR hδR2
    dsimp [t]; rw [gradient_shrinkingMollify_w1p0 hR hδ hδR u x, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hκ_pos)]
    exact mul_le_mul_of_nonneg_right hκ_inv (norm_nonneg _)
  have hj_p := convex_comp_norm_shrinkingMollify_le (x₀ := x₀) U.isOpen.measurableSet hR hδ hδR
    (convexOn_rpow hp1) (fun _ hs₁ _ _ hs ↦ Real.rpow_le_rpow hs₁ hs hp0.le)
    (Real.zero_rpow hp0.ne') hg_int hp_int x
  have hjan3 : t ^ p ≤ 2 ^ q * shrinkingMollify (U : Set F) x₀ R δ (fun z ↦ ‖g_u z‖ ^ p) x :=
    ((Real.rpow_le_rpow (norm_nonneg _) ht_le_two hp0.le).trans_eq
      (Real.mul_rpow zero_le_two (norm_nonneg _))).trans
      ((mul_le_mul_of_nonneg_left hj_p (by positivity)).trans
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two hpq)
          (shrinkingMollify_nonneg hδ (fun z _ ↦ Real.rpow_nonneg (norm_nonneg (g_u z)) p) x)))
  have hjan4 := weighted_rpow_shrinkingMollify_le hR hq1 hD ha_nn hg_int hq_int hδ hδR2 hxU
    (norm_nonneg _) ht_le_two
  have hlin := shrinkingMollify_add_const_mul_le (x₀ := x₀) (b := 1) U.isOpen.measurableSet
    hR hδ hδR hp_int hq_int hM_int (fun z _ ↦ by simp [g_u, doublePhaseIntegrand_apply]) x
  rw [one_mul] at hlin
  exact hjan2.trans <| ((mul_le_mul_of_nonneg_left (add_le_add hjan3 hjan4) hCτ_pos.le).trans_eq
    (by ring)).trans (mul_le_mul_of_nonneg_left hlin (mul_nonneg hCτ_pos.le (by positivity)))

private lemma tendstoInMeasure_gradient_shrinkingMollifyTestFunc
    {U : Opens F} {x₀ : F} {R : ℝ} (hb : Bornology.IsBounded (U : Set F))
    (hstar : IsStarShapedBall (U : Set F) x₀ R) (u : TauCeti.W1p0 volume U 1)
    {d : ℕ → ℝ} (hd_pos : ∀ k, 0 < d k) (hd_lt : ∀ k, d k < R) (hd_R2 : ∀ k, d k ≤ R / 2)
    (hd_zero : Tendsto d atTop (𝓝 0)) (hd_gt : Tendsto d atTop (𝓝[>] 0)) :
    let hv : IntegrableOn (TauCeti.W1p.value u.1) (U : Set F) volume :=
      memLp_one_iff_integrable.mp (Lp.memLp _)
    TendstoInMeasure (volume.restrict (U : Set F))
      (fun k ↦ TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume U 1
        (shrinkingMollifyTestFunc hb hstar (hd_pos k) (hd_lt k) hv)))
      atTop (TauCeti.W1p.gradient u.1) := by
  intro hv
  have hR : 0 < R := (isStarShapedBall_iff.mp hstar).1
  let μ := volume.restrict (U : Set F)
  let φ : ℕ → 𝓓(U, ℝ) := fun k ↦ shrinkingMollifyTestFunc hb hstar (hd_pos k) (hd_lt k) hv
  let g_u : Lp F 1 μ := TauCeti.W1p.gradient u.1
  have hg_int : IntegrableOn g_u (U : Set F) volume := memLp_one_iff_integrable.mp (Lp.memLp g_u)
  have hg_L1 := (tendsto_shrinkingMollify_L1 (x₀ := x₀) U.isOpen.measurableSet hR hg_int).comp hd_gt
  have hκ_tend : Tendsto (fun k ↦ (shrinkParam R (d k))⁻¹) atTop (𝓝 1) := by
    simp_rw [shrinkParam_def]
    have h1 : Tendsto (fun k ↦ 1 - d k / R) atTop (𝓝 (1 - 0 / R)) :=
      tendsto_const_nhds.sub (hd_zero.div_const R)
    rw [zero_div, sub_zero] at h1; simpa using h1.inv₀ one_ne_zero
  have hrhs_zero : Tendsto (fun k ↦ 2 * (∫ x in (U : Set F),
      ‖shrinkingMollify (U : Set F) x₀ R (d k) g_u x - g_u x‖) +
      ‖(shrinkParam R (d k))⁻¹ - 1‖ * ∫ x in (U : Set F), ‖g_u x‖) atTop (𝓝 0) := by
    simpa using (hg_L1.const_mul (2 : ℝ)).add
      (((hκ_tend.sub (tendsto_const_nhds (x := (1 : ℝ)))).norm).mul_const
        (∫ x in (U : Set F), ‖g_u x‖))
  have hdiff_int : ∀ k, Integrable (fun x ↦
      TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume U 1 (φ k)) x - g_u x) μ := fun k ↦
    (memLp_one_iff_integrable.mp (Lp.memLp _)).sub hg_int
  have hgrad_L1 : Tendsto (fun k ↦ ∫ x in (U : Set F),
      ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume U 1 (φ k)) x - g_u x‖)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ setIntegral_nonneg U.isOpen.measurableSet fun _ _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hrhs_zero
    have hgrad_φ : (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume U 1 (φ k)) : F → F)
        =ᵐ[μ] fun x ↦ (shrinkParam R (d k))⁻¹ • shrinkingMollify (U : Set F) x₀ R (d k) g_u x := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 1 (φ k)] with x hx
      rw [hx, funext (shrinkingMollifyTestFunc_apply hb hstar (hd_pos k) (hd_lt k) hv)]
      exact gradient_shrinkingMollify_w1p0 hR (hd_pos k) (hd_lt k) u x
    have hκ_pos : 0 < shrinkParam R (d k) := by linarith [one_half_le_shrinkParam hR (hd_R2 k)]
    have hκ_inv : (shrinkParam R (d k))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hκ_pos (by norm_num)]
      simpa only [one_div] using one_half_le_shrinkParam hR (hd_R2 k)
    have hSg_int : Integrable
        (fun x ↦ ‖shrinkingMollify (U : Set F) x₀ R (d k) g_u x - g_u x‖) μ :=
      ((((contDiff_shrinkingMollify U.isOpen.measurableSet hR (hd_pos k) (hd_lt k)
        hg_int).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_shrinkingMollify hb hR (hd_pos k)
          (hd_lt k))).integrableOn).sub hg_int).norm
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hSg_int.const_mul 2) (hg_int.norm.const_mul _)]
    refine integral_mono_ae (hdiff_int k).norm ((hSg_int.const_mul 2).add (hg_int.norm.const_mul _))
      ?_
    filter_upwards [hgrad_φ] with x hgx
    rw [hgx, show (shrinkParam R (d k))⁻¹ • shrinkingMollify (U : Set F) x₀ R (d k) g_u x - g_u x =
      (shrinkParam R (d k))⁻¹ • (shrinkingMollify (U : Set F) x₀ R (d k) g_u x - g_u x) +
        ((shrinkParam R (d k))⁻¹ - 1) • g_u x by module]
    exact ((norm_add_le _ _).trans_eq (by
      simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hκ_pos.le)])).trans
      (add_le_add (mul_le_mul_of_nonneg_right hκ_inv (norm_nonneg _)) le_rfl)
  exact tendstoInMeasure_of_tendsto_eLpNorm (p := (1 : ℝ≥0∞)) one_ne_zero
    (tendsto_eLpNorm_one_zero_of_tendsto_integral_norm hdiff_int hgrad_L1)

/-- **Core shrinking-mollifier approximation on bounded star-shaped domains**: if $U$ is bounded
and star-shaped with respect to $B(x_0, R)$, $1 \le p \le q$, $\gamma \le 1$,
$(q - p)(1 - \gamma) \le \kappa$, $a \in Z^\kappa(U)$ is a.e. strongly measurable on $U$, and
$u \in W(U)$ satisfies $\|\nabla(S_d u)\|_{L^\infty(U)} \le C_S d^{\gamma - 1}$ for all
$0 < d \le R / 2$, then for every sequence $0 < \delta_k < R$ with $\delta_k \to 0$, the
shrinking-mollifier test functions converge to $u$ in $W(U)$. -/
theorem tendstoInDoublePhaseW_shrinkingMollifyTestFunc_core
    {U : Opens F} {x₀ : F} {R p q κ γ C_S : ℝ}
    (hb : Bornology.IsBounded (U : Set F)) (hstar : IsStarShapedBall (U : Set F) x₀ R)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hγ1 : γ ≤ 1) (hκ : (q - p) * (1 - γ) ≤ κ)
    {a : F → ℝ} (ha_meas : AEStronglyMeasurable a (volume.restrict (U : Set F)))
    (ha : IsZClassOn (U : Set F) κ a) {u : TauCeti.W1p0 volume U 1} (hu : MemDoublePhaseW U p q a u)
    {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_lt : ∀ k, δ k < R)
    (hδ_zero : Tendsto δ atTop (𝓝 0)) (hCS : 0 ≤ C_S)
    (hgrad_sup : ∀ d : ℝ, 0 < d → d ≤ R / 2 → ∀ x ∈ (U : Set F),
      ‖gradient (shrinkingMollify (U : Set F) x₀ R d (TauCeti.W1p.value u.1)) x‖ ≤
        C_S * d ^ (γ - 1)) :
    TendstoInDoublePhaseW U p q a
      (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume U 1
        (shrinkingMollifyTestFunc hb hstar (hδ_pos k) (hδ_lt k)
          (memLp_one_iff_integrable.mp (Lp.memLp (TauCeti.W1p.value u.1)))),
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩) u := by
  have hR : 0 < R := (isStarShapedBall_iff.mp hstar).1
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases isZClassOn_iff.mp ha with ⟨ha_nn, C_a, _, ha_z⟩
  obtain ⟨M_a, _, hMa⟩ := ha.exists_bound_of_isBounded
    ((mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hγ1)).trans hκ) hb
  obtain ⟨D, hD_ball⟩ := hb.subset_closedBall x₀
  have hD : ∀ x ∈ (U : Set F), ‖x - x₀‖ ≤ D := fun x hx ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hD_ball hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hδ_zero.eventually (Iic_mem_nhds (lt_min zero_lt_one (half_pos hR))))
  rw [tendstoInDoublePhaseW_iff, ← tendsto_add_atTop_iff_nat N]
  let hv : IntegrableOn (TauCeti.W1p.value u.1) (U : Set F) volume :=
    memLp_one_iff_integrable.mp (Lp.memLp _)
  let d : ℕ → ℝ := fun k ↦ δ (k + N)
  have hd_pos : ∀ k, 0 < d k := fun k ↦ hδ_pos (k + N)
  have hd_lt : ∀ k, d k < R := fun k ↦ hδ_lt (k + N)
  have hd_1 : ∀ k, d k ≤ 1 := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).trans (min_le_left _ _)
  have hd_R2 : ∀ k, d k ≤ R / 2 :=
    fun k ↦ (hN (k + N) (Nat.le_add_left N k)).trans (min_le_right _ _)
  have hd_zero : Tendsto d atTop (𝓝 0) := hδ_zero.comp (tendsto_add_atTop_nat N)
  have hd_gt : Tendsto d atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hd_zero (Eventually.of_forall hd_pos)
  let φ : ℕ → 𝓓(U, ℝ) := fun k ↦ shrinkingMollifyTestFunc hb hstar (hd_pos k) (hd_lt k) hv
  let uSeq : ℕ → TauCeti.W1p0 volume U 1 := fun k ↦
    ⟨TauCeti.W1p.ofTestFunctionₗ volume U 1 (φ k),
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩
  change Tendsto (fun k ↦ doublePhaseWNorm U p q a (uSeq k - u)) atTop (𝓝 0)
  rw [← tendstoInDoublePhaseW_iff]
  have huSeq_mem : ∀ k, MemDoublePhaseW U p q a (uSeq k) := fun k ↦
    memDoublePhaseW_ofTestFunction hp0 (hp0.trans_le hpq) ha_meas
      ⟨M_a, fun x hx ↦ by rw [abs_of_nonneg (ha_nn x hx)]; exact hMa x hx⟩ (φ k)
  rw [tendstoInDoublePhaseW_iff_L1_and_modular hp0 hpq ha_nn huSeq_mem hu]
  let μ := volume.restrict (U : Set F)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  refine ⟨?_, ?_⟩
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hval_ae : ∀ k, ((TauCeti.W1p.value (uSeq k).1 : F → ℝ) - (TauCeti.W1p.value u.1 : F → ℝ))
        =ᵐ[μ] fun x ↦ shrinkingMollify (U : Set F) x₀ R (d k) (TauCeti.W1p.value u.1) x -
          TauCeti.W1p.value u.1 x := fun k ↦ by
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 1) (φ k)] with x hφ
      rw [Pi.sub_apply, hφ, shrinkingMollifyTestFunc_apply]
    have hS_int : ∀ k, Integrable (fun x ↦
        shrinkingMollify (U : Set F) x₀ R (d k) (TauCeti.W1p.value u.1) x -
          TauCeti.W1p.value u.1 x) μ := fun k ↦
      ((memLp_one_iff_integrable.mp (Lp.memLp (TauCeti.W1p.value (uSeq k).1))).sub hv).congr
        (hval_ae k)
    exact (tendsto_eLpNorm_one_zero_of_tendsto_integral_norm hS_int
      ((tendsto_shrinkingMollify_L1 (x₀ := x₀) U.isOpen.measurableSet hR hv).comp hd_gt)).congr
      fun k ↦ eLpNorm_congr_ae (hval_ae k).symm
  · have hmod_congr : ∀ k, ∫ x in (U : Set F), doublePhaseIntegrand p q a x
        ‖TauCeti.W1p.gradient (uSeq k - u).1 x‖ =
        ∫ x, doublePhaseIntegrand p q a x
          ‖TauCeti.W1p.gradient (uSeq k).1 x - TauCeti.W1p.gradient u.1 x‖ ∂μ := fun k ↦ by
      refine integral_congr_ae ?_; rw [AddSubgroupClass.coe_sub, TauCeti.W1p.gradient_sub]
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (uSeq k).1)
        (TauCeti.W1p.gradient u.1)] with x hx; rw [hx, Pi.sub_apply]
    simp_rw [hmod_congr]
    rw [tendsto_doublePhaseModular_iff_unifIntegrable_and_tendstoInMeasure hp hpq ha_meas
      (ae_restrict_of_forall_mem U.isOpen.measurableSet ha_nn)
      (fun _ ↦ Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
      (fun k ↦ (memDoublePhaseW_iff U p q a (uSeq k)).mp (huSeq_mem k))
      ((memDoublePhaseW_iff U p q a u).mp hu)]
    refine ⟨?_, tendstoInMeasure_gradient_shrinkingMollifyTestFunc hb hstar u hd_pos hd_lt hd_R2
      hd_zero hd_gt⟩
    let w : F → ℝ := fun z ↦ doublePhaseIntegrand p q a z ‖TauCeti.W1p.gradient u.1 z‖
    have hw_int : IntegrableOn w (U : Set F) volume := (memDoublePhaseW_iff U p q a u).mp hu
    have hSw_int : ∀ k, Integrable (shrinkingMollify (U : Set F) x₀ R (d k) w) μ := fun k ↦
      ((contDiff_shrinkingMollify U.isOpen.measurableSet hR (hd_pos k) (hd_lt k)
        hw_int).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_shrinkingMollify hb hR (hd_pos k) (hd_lt k))).integrableOn
    have hui_Sw : UnifIntegrable (fun k ↦ shrinkingMollify (U : Set F) x₀ R (d k) w) 1 μ :=
      ((unifIntegrable_of_tendsto_Lp_zero le_rfl ENNReal.one_ne_top
        (fun k ↦ memLp_one_iff_integrable.mpr ((hSw_int k).sub hw_int))
        (tendsto_eLpNorm_one_zero_of_tendsto_integral_norm (fun k ↦ (hSw_int k).sub hw_int)
          ((tendsto_shrinkingMollify_L1 (x₀ := x₀) U.isOpen.measurableSet hR hw_int).comp
            hd_gt))).add
        (unifIntegrable_const le_rfl ENNReal.one_ne_top
          (memLp_one_iff_integrable.mpr hw_int))).ae_eq
        fun _ ↦ Eventually.of_forall fun _ ↦ sub_add_cancel _ _
    let K_dom : ℝ := max 1 C_a * (1 + (2 * (1 + max D 0 / R)) ^ κ * (C_S + 1) ^ (q - p)) * 2 ^ q
    have hK_pos : 0 < K_dom := by dsimp [K_dom]; positivity
    have hui_KSw : UnifIntegrable
        (fun k x ↦ K_dom * shrinkingMollify (U : Set F) x₀ R (d k) w x) 1 μ :=
      unifIntegrable_iff.mpr fun ε hε ↦ by
        obtain ⟨η, hη, hb_ui⟩ := unifIntegrable_iff.mp hui_Sw (ε / ‖K_dom‖ₑ)
          (ENNReal.div_pos hε.ne' eNorm_ne_top)
        exact ⟨η, hη, fun k s hs ↦ ((eLpNorm_const_smul K_dom _ 1 (μ.restrict s)).trans_le
          (mul_le_mul_right (hb_ui k s hs) ‖K_dom‖ₑ)).trans_eq
          (ENNReal.mul_div_cancel (eNorm_pos.mpr hK_pos.ne').ne' eNorm_ne_top)⟩
    refine hui_KSw.ae_mono
      (fun k ↦ ((memDoublePhaseW_iff U p q a (uSeq k)).mp (huSeq_mem k)).aestronglyMeasurable)
      fun k ↦ ?_
    have hgrad_φ : (TauCeti.W1p.gradient (uSeq k).1 : F → F) =ᵐ[μ]
        gradient (shrinkingMollify (U : Set F) x₀ R (d k) (TauCeti.W1p.value u.1)) := by
      rw [show (uSeq k).1 = TauCeti.W1p.ofTestFunctionₗ volume U 1 (φ k) from rfl,
        TauCeti.W1p.gradient_ofTestFunctionₗ,
        ← funext (shrinkingMollifyTestFunc_apply hb hstar (hd_pos k) (hd_lt k) hv)]
      exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 1 (φ k)
    filter_upwards [hgrad_φ, ae_restrict_mem U.isOpen.measurableSet] with x hgx hxU
    have hnn := doublePhaseIntegrand_nonneg (p := p) (q := q) (ha_nn x hxU)
      (norm_nonneg (TauCeti.W1p.gradient (uSeq k).1 x))
    have hdom := doublePhaseIntegrand_gradient_shrinkingMollify_le hR hp hpq hγ1 hκ hCS
      hD ha_nn ha_z hu (hd_pos k) (hd_1 k) (hd_R2 k) (hgrad_sup (d k) (hd_pos k) (hd_R2 k)) hxU
    rw [← hgx] at hdom
    exact eNorm_le_iff_norm_le.mpr ((Real.norm_of_nonneg hnn).trans_le
      (hdom.trans_eq (Real.norm_of_nonneg (hnn.trans hdom)).symm))

/-- **Smooth approximation on bounded star-shaped domains (bounded case)**: if $U$ is bounded and
star-shaped with respect to $B(x_0, R)$, $1 \le p \le q$, $q - p \le \kappa$, $a \in Z^\kappa(U)$
is a.e. strongly measurable on $U$, and $u \in W(U)$ satisfies $|u| \le M$ a.e. on $U$, then for
every sequence $0 < \delta_k < R$ with $\delta_k \to 0$, the shrinking-mollifier test functions
converge to $u$ in $W(U)$ and remain uniformly bounded by $M$. -/
theorem tendstoInDoublePhaseW_shrinkingMollifyTestFunc_of_bdd
    {U : Opens F} {x₀ : F} {R p q κ M : ℝ}
    (hb : Bornology.IsBounded (U : Set F)) (hstar : IsStarShapedBall (U : Set F) x₀ R)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hκ : q - p ≤ κ)
    {a : F → ℝ} (ha_meas : AEStronglyMeasurable a (volume.restrict (U : Set F)))
    (ha : IsZClassOn (U : Set F) κ a) {u : TauCeti.W1p0 volume U 1} (hu : MemDoublePhaseW U p q a u)
    (hM : 0 ≤ M) (hu_bdd : ∀ᵐ x ∂volume.restrict (U : Set F),
      |TauCeti.W1p.value (u : TauCeti.W1p volume U 1) x| ≤ M)
    {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_lt : ∀ k, δ k < R) (hδ_zero : Tendsto δ atTop (𝓝 0)) :
    let hv : IntegrableOn (TauCeti.W1p.value (u : TauCeti.W1p volume U 1)) (U : Set F) volume :=
      memLp_one_iff_integrable.mp (Lp.memLp _)
    let φ : ℕ → 𝓓(U, ℝ) := fun k ↦ shrinkingMollifyTestFunc hb hstar (hδ_pos k) (hδ_lt k) hv
    TendstoInDoublePhaseW U p q a
      (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume U 1 (φ k),
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩) u ∧
      ∀ k x, |(φ k : F → ℝ) x| ≤ M := by
  intro hv φ
  have hR : 0 < R := (isStarShapedBall_iff.mp hstar).1
  let C_S : ℝ := M * ∫ y, ‖gradient (stdMollifier F) y‖
  refine ⟨tendstoInDoublePhaseW_shrinkingMollifyTestFunc_core (γ := 0) (C_S := C_S)
    hb hstar hp hpq zero_le_one (by simpa using hκ) ha_meas ha hu hδ_pos hδ_lt hδ_zero
    (mul_nonneg hM (integral_nonneg fun _ ↦ norm_nonneg _)) (fun d hd hdR2 x _ ↦ ?_), fun k x ↦ ?_⟩
  · simpa [C_S, zero_sub, Real.rpow_neg_one, mul_assoc, mul_left_comm, mul_comm] using
      norm_gradient_shrinkingMollify_le_of_bdd (x₀ := x₀) U.isOpen.measurableSet
        hR hd (by linarith) hM (Lp.aestronglyMeasurable _) hu_bdd x
  · rw [shrinkingMollifyTestFunc_apply, ← Real.norm_eq_abs]
    exact norm_shrinkingMollify_le_of_ae_le U.isOpen.measurableSet hR (hδ_pos k) (hδ_lt k) hM
      (hu_bdd.mono fun _ hx ↦ by rwa [Real.norm_eq_abs]) x

/-- **Smooth approximation on bounded star-shaped domains (Hölder case)**: if $U$ is bounded and
star-shaped with respect to $B(x_0, R)$, $1 \le p \le q$, $0 < \gamma \le 1$,
$(q - p)(1 - \gamma) \le \kappa$, $a \in Z^\kappa(U)$ is a.e. strongly measurable on $U$, and
$u \in W(U)$ agrees a.e. on $U$ with $g$ whose zero extension $\mathbf{1}_U g$ is globally
$\gamma$-Hölder, then for every sequence $0 < \delta_k < R$ with $\delta_k \to 0$, the
shrinking-mollifier test functions converge to $u$ in $W(U)$ and preserve any $L^\infty$ bound. -/
theorem tendstoInDoublePhaseW_shrinkingMollifyTestFunc_of_holder
    {U : Opens F} {x₀ : F} {R p q κ γ C : ℝ}
    (hb : Bornology.IsBounded (U : Set F)) (hstar : IsStarShapedBall (U : Set F) x₀ R)
    (hp : 1 ≤ p) (hpq : p ≤ q) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hκ : (q - p) * (1 - γ) ≤ κ)
    {a : F → ℝ} (ha_meas : AEStronglyMeasurable a (volume.restrict (U : Set F)))
    (ha : IsZClassOn (U : Set F) κ a) {u : TauCeti.W1p0 volume U 1} (hu : MemDoublePhaseW U p q a u)
    {g : F → ℝ} (hu_ae : TauCeti.W1p.value (u : TauCeti.W1p volume U 1)
      =ᵐ[volume.restrict (U : Set F)] g) (hC : 0 ≤ C)
    (hg_holder : ∀ x y : F, |(U : Set F).indicator g x - (U : Set F).indicator g y| ≤
      C * ‖x - y‖ ^ γ)
    {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_lt : ∀ k, δ k < R) (hδ_zero : Tendsto δ atTop (𝓝 0)) :
    let hv : IntegrableOn (TauCeti.W1p.value (u : TauCeti.W1p volume U 1)) (U : Set F) volume :=
      memLp_one_iff_integrable.mp (Lp.memLp _)
    let φ : ℕ → 𝓓(U, ℝ) := fun k ↦ shrinkingMollifyTestFunc hb hstar (hδ_pos k) (hδ_lt k) hv
    TendstoInDoublePhaseW U p q a
      (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume U 1 (φ k),
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩) u ∧
      ∀ ⦃M : ℝ⦄, 0 ≤ M → (∀ x ∈ (U : Set F), |g x| ≤ M) → ∀ k x, |(φ k : F → ℝ) x| ≤ M := by
  intro hv φ
  have hR : 0 < R := (isStarShapedBall_iff.mp hstar).1
  let C_S : ℝ := 2 ^ γ * C * ∫ y, ‖gradient (stdMollifier F) y‖
  refine ⟨tendstoInDoublePhaseW_shrinkingMollifyTestFunc_core (γ := γ) (C_S := C_S)
    hb hstar hp hpq hγ1 hκ ha_meas ha hu hδ_pos hδ_lt hδ_zero
    (mul_nonneg (mul_nonneg (by positivity) hC) (integral_nonneg fun _ ↦ norm_nonneg _))
    (fun d hd hdR2 x _ ↦ ?_), fun M hM hgM k x ↦ ?_⟩
  · have hdR : d < R := by linarith
    rw [shrinkingMollify_congr_ae (x₀ := x₀) U.isOpen.measurableSet hR hdR hu_ae]
    have hinv_le : ((shrinkParam R d) ^ γ)⁻¹ ≤ 2 ^ γ :=
      (inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) γ)
        (Real.rpow_le_rpow (by norm_num) (one_half_le_shrinkParam hR hdR2) hγ0.le)).trans_eq
        (by rw [one_div, Real.inv_rpow zero_le_two, inv_inv])
    exact ((norm_gradient_shrinkingMollify_le_of_holder hR hd hdR hγ0 hC hg_holder x).trans_eq
      (by rw [div_eq_mul_inv]; ring)).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hinv_le
          (mul_nonneg hC (integral_nonneg fun _ ↦ norm_nonneg _)))
        (Real.rpow_nonneg hd.le _)).trans_eq (by dsimp [C_S]; ring))
  · rw [shrinkingMollifyTestFunc_apply, ← Real.norm_eq_abs]
    refine norm_shrinkingMollify_le_of_ae_le U.isOpen.measurableSet hR (hδ_pos k) (hδ_lt k) hM ?_ x
    filter_upwards [hu_ae, ae_restrict_mem U.isOpen.measurableSet] with z hzg hzU
    rw [hzg, Real.norm_eq_abs]; exact hgM z hzU

end StarShapedApproximation

end DoublePhase
