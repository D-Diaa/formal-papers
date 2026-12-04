module

public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Domain
public import PaperLib.Analysis.SemilinearEllipticSplitting.ProfileSplitting

import PaperLib.Analysis.SemilinearEllipticSplitting.LionsVanishing
import PaperLib.Analysis.SemilinearEllipticSplitting.BrezisLieb
import PaperLib.Analysis.SemilinearEllipticSplitting.PotentialCompactness
import PaperLib.Analysis.SemilinearEllipticSplitting.DomainShift
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Iterative Bubble Extraction and Finite Termination for Benci--Cerami Splitting

Complete proof of the Benci--Cerami / Struwe Palais--Smale profile-splitting theorem
`TauCeti.benciCerami_profileSplitting_proof` on open domains $\Omega \subseteq \mathbb{R}^N$
with compact topological frontier $\partial \Omega$.

## Proof structure

1. **Zero-extension integral bridges and action splitting**: transfer potential and Nemytskii
   pairings between $\Omega$ and $\mathbb{R}^N$, and prove `autonomousAction` splitting along
   weakly + a.e. convergent sequences in $H^1(\mathbb{R}^N)$.
2. **Base extraction (`h = 0`)**: extract a weak limit $u_0 \in H_0^1(\Omega)$ of a weak
   Palais--Smale sequence $(u_n)$, verify `IsWeakSchrodingerSol Omega p lam V u₀`, and establish
   initial remainder invariants for $v_n = \mathrm{ext}(u_{k_n}) - \mathrm{ext}(u_0)$.
3. **Iterative dichotomy (`h → h + 1` or completion)**: if the current remainder vanishes on all
   unit balls, Lions's vanishing lemma forces $\|v_n\| \to 0$ and yields `HasBenciCeramiDecomp`;
   otherwise recenter around a non-vanishing ball $B_1(z_n)$, verify $B_R(z_n) \subseteq \Omega$
   eventually, extract a nontrivial autonomous whole-space bubble $w_{\mathrm{new}}$, and propagate
   all stage invariants.
4. **Finite termination**: the positive energy-norm gap $\gamma_0 \le \|w_j\|^2$ and uniform bound
   $\|u_n\| \le M_0$ cap the bubble count at $h \le \lfloor M_0^2 / \gamma_0 \rfloor$.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric PaperLib Set TopologicalSpace
open SemilinearEllipticSplitting.DomainShift SemilinearEllipticSplitting.PotentialCompactness
open scoped ENNReal InnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Weak-topology, zero-extension, and action-splitting helpers -/

section StageHelpers

private lemma tendsto_toWeakSpace_sub {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℕ → E} {a₀ b₀ : E}
    (ha : Tendsto (fun n ↦ toWeakSpace ℝ E (a n)) atTop (𝓝 (toWeakSpace ℝ E a₀)))
    (hb : Tendsto (fun n ↦ toWeakSpace ℝ E (b n)) atTop (𝓝 (toWeakSpace ℝ E b₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (a n - b n)) atTop (𝓝 (toWeakSpace ℝ E (a₀ - b₀))) := by
  rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at ha hb ⊢
  intro f
  simpa only [map_sub] using (ha f).sub (hb f)

private lemma tendsto_toWeakSpace_sub_const_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℕ → E} {a₀ : E}
    (ha : Tendsto (fun n ↦ toWeakSpace ℝ E (a n)) atTop (𝓝 (toWeakSpace ℝ E a₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (a n - a₀)) atTop (𝓝 (toWeakSpace ℝ E 0)) := by
  simpa only [sub_self] using
    tendsto_toWeakSpace_sub ha (tendsto_const_nhds (x := toWeakSpace ℝ E a₀))

private lemma tendsto_toWeakSpace_sub_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℕ → E}
    (ha : Tendsto (fun n ↦ toWeakSpace ℝ E (a n)) atTop (𝓝 (toWeakSpace ℝ E 0)))
    (hb : Tendsto (fun n ↦ toWeakSpace ℝ E (b n)) atTop (𝓝 (toWeakSpace ℝ E 0))) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (a n - b n)) atTop (𝓝 (toWeakSpace ℝ E 0)) := by
  simpa only [sub_self] using tendsto_toWeakSpace_sub ha hb

private lemma inner_gradient_extendByZeroL {N : ℕ} {Omega : Opens ℝ^[N]} (u v : H₀¹(Omega)) :
    ⟪W1p.gradient (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u : H¹(⊤Ω[N])),
      W1p.gradient (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v : H¹(⊤Ω[N]))⟫_ℝ =
      ⟪W1p.gradient (u : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ := by
  rw [W1p0.gradient_extendByZeroL, W1p0.gradient_extendByZeroL, LinearIsometry.inner_map_map]

private lemma inner_value_extendByZeroL {N : ℕ} {Omega : Opens ℝ^[N]} (u v : H₀¹(Omega)) :
    ⟪W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u : H¹(⊤Ω[N])),
      W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v : H¹(⊤Ω[N]))⟫_ℝ =
      ⟪W1p.value (u : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ := by
  rw [W1p0.value_extendByZeroL, W1p0.value_extendByZeroL, LinearIsometry.inner_map_map]

private lemma integrable_and_integral_indicator_pot {N : ℕ} {Omega : Opens ℝ^[N]}
    (V : ℝ^[N] → ℝ) {f₁ f₂ g₁ g₂ : ℝ^[N] → ℝ}
    (h1 : f₁ =ᵐ[volume] (Omega : Set ℝ^[N]).indicator g₁)
    (h2 : f₂ =ᵐ[volume] (Omega : Set ℝ^[N]).indicator g₂)
    (hint : Integrable (fun x ↦ V x * f₁ x * f₂ x) volume) :
    Integrable (fun x ↦ V x * g₁ x * g₂ x) (volume.restrict Omega) ∧
      (∫ x, V x * f₁ x * f₂ x) = ∫ x in Omega, V x * g₁ x * g₂ x := by
  have hae : (fun x ↦ V x * f₁ x * f₂ x) =ᵐ[volume]
      (Omega : Set ℝ^[N]).indicator (fun x ↦ V x * g₁ x * g₂ x) := by
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
    by_cases hxΩ : x ∈ (Omega : Set ℝ^[N]) <;> simp [hxΩ]
  have hind : Integrable ((Omega : Set ℝ^[N]).indicator (fun x ↦ V x * g₁ x * g₂ x)) volume :=
    hint.congr hae
  exact ⟨(integrable_indicator_iff Omega.isOpen.measurableSet).mp hind,
    (integral_congr_ae hae).trans (integral_indicator Omega.isOpen.measurableSet)⟩

private lemma integrable_and_integral_indicator_nem {N : ℕ} {Omega : Opens ℝ^[N]}
    (p : ℝ) {f₁ f₂ g₁ g₂ : ℝ^[N] → ℝ}
    (h1 : f₁ =ᵐ[volume] (Omega : Set ℝ^[N]).indicator g₁)
    (h2 : f₂ =ᵐ[volume] (Omega : Set ℝ^[N]).indicator g₂)
    (hint : Integrable (fun x ↦ |f₁ x| ^ (p - 2) * f₁ x * f₂ x) volume) :
    Integrable (fun x ↦ |g₁ x| ^ (p - 2) * g₁ x * g₂ x) (volume.restrict Omega) ∧
      (∫ x, |f₁ x| ^ (p - 2) * f₁ x * f₂ x) = ∫ x in Omega, |g₁ x| ^ (p - 2) * g₁ x * g₂ x := by
  have hae : (fun x ↦ |f₁ x| ^ (p - 2) * f₁ x * f₂ x) =ᵐ[volume]
      (Omega : Set ℝ^[N]).indicator (fun x ↦ |g₁ x| ^ (p - 2) * g₁ x * g₂ x) := by
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
    by_cases hxΩ : x ∈ (Omega : Set ℝ^[N]) <;> simp [hxΩ]
  have hind : Integrable ((Omega : Set ℝ^[N]).indicator
      (fun x ↦ |g₁ x| ^ (p - 2) * g₁ x * g₂ x)) volume := hint.congr hae
  exact ⟨(integrable_indicator_iff Omega.isOpen.measurableSet).mp hind,
    (integral_congr_ae hae).trans (integral_indicator Omega.isOpen.measurableSet)⟩

private lemma integral_pot_sq_extendByZeroL {N : ℕ} {Omega : Opens ℝ^[N]}
    (V : ℝ^[N] → ℝ) (u : H₀¹(Omega)) :
    (∫ x, V x * (W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u : H¹(⊤Ω[N])) x) ^ 2) =
      ∫ x in Omega, V x * (W1p.value (u : H¹(Omega)) x) ^ 2 := by
  have hae : (fun x ↦ V x *
        (W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u : H¹(⊤Ω[N])) x) ^ 2) =ᵐ[volume]
      (Omega : Set ℝ^[N]).indicator (fun x ↦ V x * (W1p.value (u : H¹(Omega)) x) ^ 2) := by
    filter_upwards [W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) u] with x hx
    rw [hx]
    by_cases hxΩ : x ∈ (Omega : Set ℝ^[N]) <;> simp [hxΩ]
  exact (integral_congr_ae hae).trans (integral_indicator Omega.isOpen.measurableSet)

private lemma integral_pot_sub_left_fun {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V f g d h : α → ℝ}
    (hf : Integrable (fun x ↦ V x * f x * h x) μ)
    (hg : Integrable (fun x ↦ V x * g x * h x) μ)
    (hd : ∀ᵐ x ∂μ, d x = f x - g x) :
    (∫ x, V x * f x * h x ∂μ) - (∫ x, V x * g x * h x ∂μ) = ∫ x, V x * d x * h x ∂μ := by
  rw [← integral_sub hf hg]
  refine integral_congr_ae ?_
  filter_upwards [hd] with x hx
  rw [hx]; ring

private lemma integral_pot_sq_sub_fun {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V f g d s : α → ℝ}
    (hf : Integrable (fun x ↦ V x * f x * f x) μ)
    (hg : Integrable (fun x ↦ V x * g x * g x) μ)
    (hd : ∀ᵐ x ∂μ, d x = f x - g x) (hs : ∀ᵐ x ∂μ, s x = f x + g x) :
    (∫ x, V x * (f x) ^ 2 ∂μ) - (∫ x, V x * (g x) ^ 2 ∂μ) = ∫ x, V x * d x * s x ∂μ := by
  have hf' : Integrable (fun x ↦ V x * (f x) ^ 2) μ :=
    hf.congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hg' : Integrable (fun x ↦ V x * (g x) ^ 2) μ :=
    hg.congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [← integral_sub hf' hg']
  refine integral_congr_ae ?_
  filter_upwards [hd, hs] with x hxd hxs
  rw [hxd, hxs]; ring

private lemma value_sub_ae_univ {N : ℕ} (u v : H₀¹(⊤Ω[N])) :
    ∀ᵐ x ∂volume, W1p.value ((u - v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x =
      W1p.value (u : H¹(⊤Ω[N])) x - W1p.value (v : H¹(⊤Ω[N])) x := by
  have h := W1p.value_sub_ae (u : H¹(⊤Ω[N])) (v : H¹(⊤Ω[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  exact h

private lemma value_add_ae_univ {N : ℕ} (u v : H₀¹(⊤Ω[N])) :
    ∀ᵐ x ∂volume, W1p.value ((u + v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x =
      W1p.value (u : H¹(⊤Ω[N])) x + W1p.value (v : H¹(⊤Ω[N])) x := by
  have h := W1p.value_add_ae (u : H¹(⊤Ω[N])) (v : H¹(⊤Ω[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  exact h

private lemma autonomousAction_top_eq {N : ℕ} (p lam : ℝ) (u : H₀¹(⊤Ω[N])) :
    autonomousAction ⊤Ω[N] p lam u =
      (1 / 2 : ℝ) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 +
        (lam / 2) * ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 -
        (1 / p) * ∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
  rw [autonomousAction_def, autonomousEnergy_def]
  simp only [Opens.coe_top, setIntegral_univ]
  ring

private lemma exists_norm_le_of_weak {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ℕ → H} {f₀ : H}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H (f n)) atTop (𝓝 (toWeakSpace ℝ H f₀))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖f n‖ ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  exact ⟨max M 0, le_max_right M 0, fun n ↦ (hM (f n) (mem_range_self n)).trans (le_max_left M 0)⟩

private lemma tendsto_of_eq_limit {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hfg : ∀ n, f n = g n) (hab : a = b) :
    Tendsto g atTop (𝓝 b) := hab ▸ hf.congr hfg

private lemma action_sub_alg {lam p g1 v1 n1 g2 v2 n2 : ℝ} :
    (1 / 2 : ℝ) * (g1 - g2) + (lam / 2) * (v1 - v2) - (1 / p) * (n1 - n2) =
      ((1 / 2 : ℝ) * g1 + (lam / 2) * v1 - (1 / p) * n1) -
        ((1 / 2 : ℝ) * g2 + (lam / 2) * v2 - (1 / p) * n2) := by ring

private lemma tendsto_autonomousAction_sub_of_weak_ae {N : ℕ} {p lam : ℝ}
    (hp : IsEnergySubcritical N p) {f : ℕ → H₀¹(⊤Ω[N])} {f₀ : H₀¹(⊤Ω[N])}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (f n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) f₀)))
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n ↦ W1p.value (f n : H¹(⊤Ω[N])) x) atTop
      (𝓝 (W1p.value (f₀ : H¹(⊤Ω[N])) x))) :
    Tendsto (fun n ↦ autonomousAction ⊤Ω[N] p lam (f n) -
        autonomousAction ⊤Ω[N] p lam (f n - f₀)) atTop
      (𝓝 (autonomousAction ⊤Ω[N] p lam f₀)) := by
  have hM := exists_norm_le_of_weak (H := H₀¹(⊤Ω[N])) hw
  have hg := tendsto_gradient_norm_sq_sub_of_weak hw
  have hv := tendsto_value_norm_sq_sub_of_weak hw
  have hbl := brezisLieb_tendsto hp ⟨hM.choose, hM.choose_spec.2⟩ hae
  have hcomb :=
    ((hg.const_mul (1 / 2 : ℝ)).add (hv.const_mul (lam / 2))).sub (hbl.const_mul (1 / p))
  exact tendsto_of_eq_limit hcomb
    (fun n ↦ action_sub_alg.trans
      (congrArg₂ (· - ·) (autonomousAction_top_eq p lam (f n)).symm
        (autonomousAction_top_eq p lam (f n - f₀)).symm))
    (autonomousAction_top_eq p lam f₀).symm

private lemma exists_strictMono_of_forall_exists_ge {P : ℕ → Prop}
    (h : ∀ N₀ : ℕ, ∃ n ≥ N₀, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  choose next hge hP using h
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hge _),
    fun k ↦ ?_⟩
  cases k with
  | zero => exact hP 0
  | succ k => exact hP (φ k + 1)

private lemma setIntegral_sq_ball_translateUniv {N : ℕ} (y z : ℝ^[N]) (r : ℝ) (u : H₀¹(⊤Ω[N])) :
    (∫ x in ball z r, (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2) =
      ∫ x in ball (z - y) r, (W1p.value (W1p0.translateUniv (-y) u : H¹(⊤Ω[N])) x) ^ 2 := by
  have hae : (fun x ↦ (W1p.value (W1p0.translateUniv (-y) u : H¹(⊤Ω[N])) x) ^ 2)
      =ᵐ[volume.restrict (ball (z - y) r)]
      fun x ↦ (W1p.value (u : H¹(⊤Ω[N])) (x + y)) ^ 2 := by
    refine ae_restrict_of_ae ?_
    filter_upwards [W1p0.value_translateUniv_ae (-y) u] with x hx
    rw [hx, sub_neg_eq_add]
  rw [integral_congr_ae hae]
  have hpre : (Homeomorph.addRight y) ⁻¹' (ball z r) = ball (z - y) r := by
    ext x
    simp only [mem_preimage, mem_ball, dist_eq_norm]
    have h : (Homeomorph.addRight y) x - z = x - (z - y) := by
      change x + y - z = x - (z - y); abel
    rw [h]
  rw [← hpre]
  exact ((measurePreserving_add_right volume y).setIntegral_preimage_emb
    (Homeomorph.addRight y).measurableEmbedding
    (fun x ↦ (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2) (ball z r)).symm

private lemma setIntegral_sq_ball_zero_tendsto_of_weak_zero {N : ℕ} {f : ℕ → H₀¹(⊤Ω[N])}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (f n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) 0))) (R : ℝ) :
    Tendsto (fun n ↦ ∫ x in ball (0 : ℝ^[N]) R, (W1p.value (f n : H¹(⊤Ω[N])) x) ^ 2) atTop
      (𝓝 0) := by
  have h := tendsto_setIntegral_sq_sub_zero_of_weak hw R
  have hz : (W1p.value ((0 : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] 0 := by
    rw [Submodule.coe_zero, W1p.value_zero]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
  refine h.congr fun n ↦ integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hz] with x hx
  rw [hx, Pi.zero_apply, sub_zero]

private lemma tendsto_norm_atTop_of_weak_zero_ball_pos {N : ℕ} {f : ℕ → H₀¹(⊤Ω[N])}
    {c : ℕ → ℝ^[N]} {δ : ℝ} (hδ : 0 < δ)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (f n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) 0)))
    (hball : ∀ n, δ < ∫ x in ball (c n) 1, (W1p.value (f n : H¹(⊤Ω[N])) x) ^ 2) :
    Tendsto (fun n ↦ ‖c n‖) atTop atTop := by
  by_contra hnot
  rw [Filter.tendsto_atTop] at hnot
  push Not at hnot
  have hR_ex := hnot
  let R : ℝ := hR_ex.choose
  have hR : ∀ N₀ : ℕ, ∃ n ≥ N₀, ‖c n‖ < R := Filter.frequently_atTop.mp hR_ex.choose_spec
  have hσ_ex := exists_strictMono_of_forall_exists_ge hR
  let σ : ℕ → ℕ := hσ_ex.choose
  have hσ : StrictMono σ := hσ_ex.choose_spec.1
  have hσR : ∀ m, ‖c (σ m)‖ < R := hσ_ex.choose_spec.2
  let R' : ℝ := max R 0 + 1
  have hwσ : Tendsto (fun m ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (f (σ m))) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) 0)) := hw.comp hσ.tendsto_atTop
  have hlim := setIntegral_sq_ball_zero_tendsto_of_weak_zero hwσ R'
  have hge : ∀ m, δ ≤ ∫ x in ball (0 : ℝ^[N]) R', (W1p.value (f (σ m) : H¹(⊤Ω[N])) x) ^ 2 := by
    intro m
    have hsub : ball (c (σ m)) 1 ⊆ ball (0 : ℝ^[N]) R' := by
      intro x hx
      rw [mem_ball_zero_iff]
      have hx1 : ‖x - c (σ m)‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hx
      have htri : ‖x‖ ≤ ‖x - c (σ m)‖ + ‖c (σ m)‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - c (σ m)) (c (σ m))
      have hcm : ‖c (σ m)‖ < R := hσR m
      dsimp [R']
      linarith [le_max_left R 0]
    have hint : IntegrableOn (fun x ↦ (W1p.value (f (σ m) : H¹(⊤Ω[N])) x) ^ 2)
        (ball (0 : ℝ^[N]) R') volume := by
      have hsq := (Lp.memLp (W1p.value (f (σ m) : H¹(⊤Ω[N])))).integrable_sq
      simp only [Opens.coe_top, Measure.restrict_univ] at hsq
      exact hsq.integrableOn
    exact (hball (σ m)).le.trans (setIntegral_mono_set hint
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hx ↦ hsub hx))
  have hle0 : δ ≤ 0 := ge_of_tendsto' hlim hge
  linarith

private lemma setIntegral_sq_ball_le_norm_sub_sq_of_disjoint {N : ℕ} {Omega : Opens ℝ^[N]}
    (z : ℝ^[N]) (r : ℝ) (u : H₀¹(⊤Ω[N])) (w : H₀¹(Omega))
    (hdisj : Disjoint (ball z r) (Omega : Set ℝ^[N])) :
    (∫ x in ball z r, (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2) ≤
      ‖u - W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) w‖ ^ 2 := by
  let d : H₀¹(⊤Ω[N]) := u - W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) w
  have hae : (fun x ↦ (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2) =ᵐ[volume.restrict (ball z r)]
      fun x ↦ (W1p.value (d : H¹(⊤Ω[N])) x) ^ 2 := by
    have hmem : ∀ᵐ x ∂volume.restrict (ball z r), x ∈ ball z r :=
      ae_restrict_mem isOpen_ball.measurableSet
    have hcompl := ae_restrict_of_ae (s := ball z r)
      (W1p0.value_extendByZeroL_ae_eq_zero_compl (mu := volume) (p := 2) w)
    have hsub := ae_restrict_of_ae (s := ball z r)
      (value_sub_ae_univ u (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) w))
    filter_upwards [hmem, hcompl, hsub] with x hxb hxc hxs
    have hxnot : x ∉ (Omega : Set ℝ^[N]) := Set.disjoint_left.mp hdisj hxb
    dsimp only [d] at hxs ⊢
    rw [hxs, hxc hxnot, sub_zero]
  rw [integral_congr_ae hae]
  have hsq_int : Integrable (fun x ↦ (W1p.value (d : H¹(⊤Ω[N])) x) ^ 2) volume := by
    have h := (Lp.memLp (W1p.value (d : H¹(⊤Ω[N])))).integrable_sq
    simpa only [Opens.coe_top, Measure.restrict_univ] using h
  have hle_tot : (∫ x in ball z r, (W1p.value (d : H¹(⊤Ω[N])) x) ^ 2) ≤
      ∫ x, (W1p.value (d : H¹(⊤Ω[N])) x) ^ 2 :=
    setIntegral_le_integral hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hnorm_eq : (∫ x, (W1p.value (d : H¹(⊤Ω[N])) x) ^ 2) = ‖W1p.value (d : H¹(⊤Ω[N]))‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Opens.coe_top, Measure.restrict_univ, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, sq_abs]
  have hnorm_le : ‖W1p.value (d : H¹(⊤Ω[N]))‖ ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [W1p0.norm_sq_eq]
    linarith [sq_nonneg ‖W1p.gradient (d : H¹(⊤Ω[N]))‖]
  exact hle_tot.trans (hnorm_eq.trans_le hnorm_le)

end StageHelpers

/-! ### Bubble stage predicate and base extraction (`h = 0`) -/

section StageAndBase

private def stageRem {N : ℕ} (Omega : Opens ℝ^[N]) (u : ℕ → H₀¹(Omega)) (u₀ : H₀¹(Omega))
    {h : ℕ} (k : ℕ → ℕ) (w : Fin h → H₀¹(⊤Ω[N])) (y : ℕ → Fin h → ℝ^[N]) (n : ℕ) :
    H₀¹(⊤Ω[N]) :=
  W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) -
    (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀ +
      ∑ j : Fin h, W1p0.translateUniv (y n j) (w j))

private def IsBubbleStage {N : ℕ} (Omega : Opens ℝ^[N]) (p lam c : ℝ) (V : ℝ^[N] → ℝ)
    (u : ℕ → H₀¹(Omega)) (u₀ : H₀¹(Omega)) (h : ℕ) (k : ℕ → ℕ) (w : Fin h → H₀¹(⊤Ω[N]))
    (y : ℕ → Fin h → ℝ^[N]) : Prop :=
  StrictMono k ∧
    IsWeakSchrodingerSol Omega p lam V u₀ ∧
    (∀ j : Fin h, w j ≠ 0 ∧ IsAutonomousLimitSol p lam (w j)) ∧
    (∀ j : Fin h, Tendsto (fun n ↦ ‖y n j‖) atTop atTop) ∧
    (∀ j ℓ : Fin h, j ≠ ℓ → Tendsto (fun n ↦ ‖y n j - y n ℓ‖) atTop atTop) ∧
    Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (stageRem Omega u u₀ k w y n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) 0)) ∧
    (∀ j : Fin h, Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N])
        (W1p0.translateUniv (-y n j) (stageRem Omega u u₀ k w y n))) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) 0))) ∧
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ (n : ℕ) (ψ : H₀¹(Omega)),
      |autonomousResidual p lam (stageRem Omega u u₀ k w y n)
          (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ)| ≤ ε n * ‖ψ‖) ∧
    (∃ vhat : ℕ → H₀¹(Omega), Tendsto (fun n ↦
      ‖stageRem Omega u u₀ k w y n -
        W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (vhat n)‖) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ autonomousAction ⊤Ω[N] p lam (stageRem Omega u u₀ k w y n)) atTop
      (𝓝 (c - schrodingerAction Omega p lam V u₀ -
        ∑ j : Fin h, autonomousAction ⊤Ω[N] p lam (w j))) ∧
    Tendsto (fun n ↦ ‖W1p.value (u (k n) : H¹(Omega))‖ ^ 2 -
        ‖W1p.value (stageRem Omega u u₀ k w y n : H¹(⊤Ω[N]))‖ ^ 2) atTop
      (𝓝 (‖W1p.value (u₀ : H¹(Omega))‖ ^ 2 +
        ∑ j : Fin h, ‖W1p.value (w j : H¹(⊤Ω[N]))‖ ^ 2)) ∧
    Tendsto (fun n ↦ ‖u (k n)‖ ^ 2 - ‖stageRem Omega u u₀ k w y n‖ ^ 2) atTop
      (𝓝 (‖u₀‖ ^ 2 + ∑ j : Fin h, ‖w j‖ ^ 2))

private lemma rem_bdd_of_isBubbleStage {N : ℕ} {Omega : Opens ℝ^[N]} {p lam c : ℝ}
    {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)} {u₀ : H₀¹(Omega)} {h : ℕ} {k : ℕ → ℕ}
    {w : Fin h → H₀¹(⊤Ω[N])} {y : ℕ → Fin h → ℝ^[N]}
    (hstage : IsBubbleStage Omega p lam c V u u₀ h k w y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖stageRem Omega u u₀ k w y n‖ ≤ M :=
  exists_norm_le_of_weak (H := H₀¹(⊤Ω[N])) hstage.2.2.2.2.2.1

private lemma norm_sub_le_of_eq_integral {a b i B : ℝ} (h : a - b = i) (hi : |i| ≤ B) :
    ‖a - b‖ ≤ B := by
  rw [h, Real.norm_eq_abs]
  exact hi

private lemma eq_of_tendsto_four_zero {g v pot nem : ℕ → ℝ} {g₀ v₀ pot₀ nem₀ lam : ℝ}
    (hg : Tendsto g atTop (𝓝 g₀)) (hv : Tendsto v atTop (𝓝 v₀))
    (hpot : Tendsto pot atTop (𝓝 pot₀)) (hnem : Tendsto nem atTop (𝓝 nem₀))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {b : ℝ}
    (hPS : ∀ n, |g n + lam * v n + pot n - nem n| ≤ ε n * b) :
    g₀ + lam * v₀ + pot₀ = nem₀ := by
  have hlim := ((hg.add (hv.const_mul lam)).add hpot).sub hnem
  have h0 : Tendsto (fun n ↦ g n + lam * v n + pot n - nem n) atTop (𝓝 0) :=
    squeeze_zero_norm (a := fun n ↦ ε n * b) (fun n ↦ (Real.norm_eq_abs _).trans_le (hPS n))
      (by simpa only [zero_mul] using hε.mul_const b)
  linarith [tendsto_nhds_unique hlim h0]

private lemma residual_zero_bound_alg
    {res g_v v_v nem_v g_uk v_uk pot_uk nem_uk g_u0 v_u0 pot_u0 nem_u0 pot_v
      nem_uk_t nem_u0_t lam e1 e2 e3 b : ℝ}
    (hres : res = g_v + lam * v_v - nem_v)
    (hg : g_v = g_uk - g_u0) (hv : v_v = v_uk - v_u0)
    (hpot : pot_uk - pot_u0 = pot_v)
    (huk : nem_uk_t = nem_uk) (hu0 : nem_u0_t = nem_u0)
    (hsol : g_u0 + lam * v_u0 + pot_u0 = nem_u0)
    (hb1 : |g_uk + lam * v_uk + pot_uk - nem_uk| ≤ e1 * b)
    (hb2 : |pot_v| ≤ e2 * b)
    (hb3 : |nem_uk_t - nem_u0_t - nem_v| ≤ e3 * b) :
    |res| ≤ (e1 + e2 + e3) * b := by
  have hid : res = (g_uk + lam * v_uk + pot_uk - nem_uk) - pot_v +
      (nem_uk_t - nem_u0_t - nem_v) := by
    rw [hres, hg, hv, ← hpot, huk, hu0, mul_sub]
    linarith
  rw [hid]
  have h1 := abs_add_le ((g_uk + lam * v_uk + pot_uk - nem_uk) - pot_v)
    (nem_uk_t - nem_u0_t - nem_v)
  have h2 := abs_sub (g_uk + lam * v_uk + pot_uk - nem_uk) pot_v
  linarith

private lemma tendsto_action_zero_alg {act_u act_v pot_u auto_u : ℕ → ℝ}
    {c act_u0 auto_0 pot_0 : ℝ}
    (hc : Tendsto act_u atTop (𝓝 c))
    (hauto : Tendsto (fun n ↦ auto_u n - act_v n) atTop (𝓝 auto_0))
    (hpot : Tendsto (fun n ↦ pot_u n - pot_0) atTop (𝓝 0))
    (hu_eq : ∀ n, act_u n = auto_u n + (1 / 2 : ℝ) * pot_u n)
    (hu0_eq : act_u0 = auto_0 + (1 / 2 : ℝ) * pot_0) :
    Tendsto act_v atTop (𝓝 (c - act_u0)) := by
  have hdiff : Tendsto (fun n ↦ act_u n - act_v n) atTop (𝓝 act_u0) := by
    have h1 := hauto.add (hpot.const_mul (1 / 2 : ℝ))
    have h2 := h1.add (tendsto_const_nhds (x := (1 / 2 : ℝ) * pot_0))
    have hlim : auto_0 + (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * pot_0 = act_u0 := by linarith
    rw [hlim] at h2
    refine h2.congr fun n ↦ ?_
    rw [hu_eq n]; ring
  simpa only [sub_sub_cancel] using hc.sub hdiff

private lemma bubbleStage_zero_sol {N : ℕ} {Omega : Opens ℝ^[N]} {p lam : ℝ}
    (hp : IsEnergySubcritical N p) {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)} {u₀ : H₀¹(Omega)}
    {k : ℕ → ℕ} (hk : StrictMono k)
    (hwk : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(Omega) (u (k n))) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(Omega) u₀)))
    (hw_ext : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N])
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)))) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀))))
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n ↦
        W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) : H¹(⊤Ω[N])) x) atTop
      (𝓝 (W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀ : H¹(⊤Ω[N])) x)))
    {C_V : ℝ}
    (hV_mul : ∀ a b : H₀¹(⊤Ω[N]),
      Integrable (fun x ↦ V x * W1p.value (a : H¹(⊤Ω[N])) x * W1p.value (b : H¹(⊤Ω[N])) x) volume ∧
      (∫ x, |V x * W1p.value (a : H¹(⊤Ω[N])) x * W1p.value (b : H¹(⊤Ω[N])) x|) ≤
        C_V * ‖a‖ * ‖b‖)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hδ_bd : ∀ (n : ℕ) (w : H₀¹(⊤Ω[N])),
      (∫ x, |V x * W1p.value ((W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) -
          W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x *
          W1p.value (w : H¹(⊤Ω[N])) x|) ≤ δ n * ‖w‖)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hPS : ∀ (n : ℕ) (ψ : H₀¹(Omega)),
      Integrable (fun x ↦ V x * W1p.value (u n : H¹(Omega)) x * W1p.value (ψ : H¹(Omega)) x)
        (volume.restrict Omega) ∧
      Integrable (fun x ↦ |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
        W1p.value (u n : H¹(Omega)) x * W1p.value (ψ : H¹(Omega)) x) (volume.restrict Omega) ∧
      |⟪W1p.gradient (u n : H¹(Omega)), W1p.gradient (ψ : H¹(Omega))⟫_ℝ +
          lam * ⟪W1p.value (u n : H¹(Omega)), W1p.value (ψ : H¹(Omega))⟫_ℝ +
          (∫ x in Omega, V x * W1p.value (u n : H¹(Omega)) x * W1p.value (ψ : H¹(Omega)) x) -
          ∫ x in Omega, |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
            W1p.value (u n : H¹(Omega)) x * W1p.value (ψ : H¹(Omega)) x| ≤ ε n * ‖ψ‖) :
    IsWeakSchrodingerSol Omega p lam V u₀ := by
  have hnem_all := (nemytskii_integrable_and_bound hp).choose_spec.2
  refine isWeakSchrodingerSol_iff.mpr fun ψ ↦ ?_
  have hVψ := integrable_and_integral_indicator_pot V
    (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) u₀)
    (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) ψ)
    (hV_mul (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀)
      (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ)).1
  have hNψ := integrable_and_integral_indicator_nem p
    (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) u₀)
    (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) ψ)
    (hnem_all (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀)
      (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ)).1
  refine ⟨hVψ.1, hNψ.1, ?_⟩
  have hlin := tendsto_value_and_gradient_inner_of_weak hwk ψ
  have hpot_lim : Tendsto (fun n ↦ ∫ x in Omega,
      V x * W1p.value (u (k n) : H¹(Omega)) x * W1p.value (ψ : H¹(Omega)) x) atTop
      (𝓝 (∫ x in Omega, V x * W1p.value (u₀ : H¹(Omega)) x * W1p.value (ψ : H¹(Omega)) x)) := by
    refine tendsto_sub_nhds_zero_iff.mp <| squeeze_zero_norm (fun n ↦ ?_)
      (by simpa only [zero_mul] using hδ.mul_const ‖ψ‖)
    have h1 := (integrable_and_integral_indicator_pot V
      (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) (u (k n)))
      (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) ψ)
      (hV_mul (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)))
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ)).1).2
    have hdiff_eq := (congrArg₂ (· - ·) h1.symm hVψ.2.symm).trans <|
      integral_pot_sub_left_fun
        (hV_mul (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)))
          (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ)).1
        (hV_mul (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀)
          (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ)).1
        (value_sub_ae_univ _ _)
    have hbd := (abs_integral_le_integral_abs.trans
      (hδ_bd n (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ))).trans_eq
      (congrArg (δ n * ·) (W1p0.norm_extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ))
    exact norm_sub_le_of_eq_integral hdiff_eq hbd
  have hnem_lim : Tendsto (fun n ↦ ∫ x in Omega,
      |W1p.value (u (k n) : H¹(Omega)) x| ^ (p - 2) * W1p.value (u (k n) : H¹(Omega)) x *
        W1p.value (ψ : H¹(Omega)) x) atTop
      (𝓝 (∫ x in Omega, |W1p.value (u₀ : H¹(Omega)) x| ^ (p - 2) *
        W1p.value (u₀ : H¹(Omega)) x * W1p.value (ψ : H¹(Omega)) x)) :=
    tendsto_of_eq_limit
      (nemytskii_weak_tendsto hp hw_ext hae (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ))
      (fun n ↦ (integrable_and_integral_indicator_nem p
        (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) (u (k n)))
        (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) ψ)
        (hnem_all (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)))
          (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ)).1).2)
      hNψ.2
  exact eq_of_tendsto_four_zero hlin.2 hlin.1 hpot_lim hnem_lim
    (hε.comp hk.tendsto_atTop) (fun n ↦ (hPS (k n) ψ).2.2)

private lemma bubbleStage_zero_res {N : ℕ} {Omega : Opens ℝ^[N]} {p lam : ℝ}
    (hp : IsEnergySubcritical N p) {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)} {u₀ : H₀¹(Omega)}
    {k : ℕ → ℕ} (hk : StrictMono k) (hu₀_sol : IsWeakSchrodingerSol Omega p lam V u₀)
    {C_V : ℝ}
    (hV_mul : ∀ a b : H₀¹(⊤Ω[N]),
      Integrable (fun x ↦ V x * W1p.value (a : H¹(⊤Ω[N])) x * W1p.value (b : H¹(⊤Ω[N])) x) volume ∧
      (∫ x, |V x * W1p.value (a : H¹(⊤Ω[N])) x * W1p.value (b : H¹(⊤Ω[N])) x|) ≤
        C_V * ‖a‖ * ‖b‖)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hδ_bd : ∀ (n : ℕ) (w : H₀¹(⊤Ω[N])),
      (∫ x, |V x * W1p.value ((W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) -
          W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x *
          W1p.value (w : H¹(⊤Ω[N])) x|) ≤ δ n * ‖w‖)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hη_split : ∀ (n : ℕ) (w : H₀¹(⊤Ω[N])),
      |(∫ x, |W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) : H¹(⊤Ω[N])) x| ^
            (p - 2) *
          W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) : H¹(⊤Ω[N])) x *
          W1p.value (w : H¹(⊤Ω[N])) x) -
        (∫ x, |W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀ : H¹(⊤Ω[N])) x| ^
            (p - 2) *
          W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀ : H¹(⊤Ω[N])) x *
          W1p.value (w : H¹(⊤Ω[N])) x) -
        (∫ x, |W1p.value ((W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) -
            W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^
            (p - 2) *
          W1p.value ((W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) -
            W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x *
          W1p.value (w : H¹(⊤Ω[N])) x)| ≤ η n * ‖w‖)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hPS : ∀ (n : ℕ) (ψ : H₀¹(Omega)),
      Integrable (fun x ↦ V x * W1p.value (u n : H¹(Omega)) x * W1p.value (ψ : H¹(Omega)) x)
        (volume.restrict Omega) ∧
      Integrable (fun x ↦ |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
        W1p.value (u n : H¹(Omega)) x * W1p.value (ψ : H¹(Omega)) x) (volume.restrict Omega) ∧
      |⟪W1p.gradient (u n : H¹(Omega)), W1p.gradient (ψ : H¹(Omega))⟫_ℝ +
          lam * ⟪W1p.value (u n : H¹(Omega)), W1p.value (ψ : H¹(Omega))⟫_ℝ +
          (∫ x in Omega, V x * W1p.value (u n : H¹(Omega)) x * W1p.value (ψ : H¹(Omega)) x) -
          ∫ x in Omega, |W1p.value (u n : H¹(Omega)) x| ^ (p - 2) *
            W1p.value (u n : H¹(Omega)) x * W1p.value (ψ : H¹(Omega)) x| ≤ ε n * ‖ψ‖) :
    ∃ ε' : ℕ → ℝ, Tendsto ε' atTop (𝓝 0) ∧ ∀ (n : ℕ) (ψ : H₀¹(Omega)),
      |autonomousResidual p lam
          (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) -
            W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀)
          (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ)| ≤ ε' n * ‖ψ‖ := by
  have hnem_all := (nemytskii_integrable_and_bound hp).choose_spec.2
  refine ⟨fun n ↦ ε (k n) + δ n + η n,
    by simpa only [Function.comp_apply, add_zero] using ((hε.comp hk.tendsto_atTop).add hδ).add hη,
    fun n ψ ↦ ?_⟩
  let vn : H₀¹(⊤Ω[N]) := W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) -
    W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀
  let ψe : H₀¹(⊤Ω[N]) := W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ
  have hgrad : ⟪W1p.gradient (vn : H¹(⊤Ω[N])), W1p.gradient (ψe : H¹(⊤Ω[N]))⟫_ℝ =
      ⟪W1p.gradient (u (k n) : H¹(Omega)), W1p.gradient (ψ : H¹(Omega))⟫_ℝ -
        ⟪W1p.gradient (u₀ : H¹(Omega)), W1p.gradient (ψ : H¹(Omega))⟫_ℝ :=
    (congrArg (fun x ↦ ⟪x, W1p.gradient (ψe : H¹(⊤Ω[N]))⟫_ℝ)
      ((congrArg W1p.gradient (Submodule.coe_sub _ _ _)).trans (W1p.gradient_sub _ _))).trans <|
      (inner_sub_left _ _ _).trans
        (congrArg₂ (· - ·) (inner_gradient_extendByZeroL (u (k n)) ψ)
          (inner_gradient_extendByZeroL u₀ ψ))
  have hval : ⟪W1p.value (vn : H¹(⊤Ω[N])), W1p.value (ψe : H¹(⊤Ω[N]))⟫_ℝ =
      ⟪W1p.value (u (k n) : H¹(Omega)), W1p.value (ψ : H¹(Omega))⟫_ℝ -
        ⟪W1p.value (u₀ : H¹(Omega)), W1p.value (ψ : H¹(Omega))⟫_ℝ :=
    (congrArg (fun x ↦ ⟪x, W1p.value (ψe : H¹(⊤Ω[N]))⟫_ℝ)
      ((congrArg W1p.value (Submodule.coe_sub _ _ _)).trans (W1p.value_sub _ _))).trans <|
      (inner_sub_left _ _ _).trans
        (congrArg₂ (· - ·) (inner_value_extendByZeroL (u (k n)) ψ)
          (inner_value_extendByZeroL u₀ ψ))
  have h1 := (integrable_and_integral_indicator_pot V
    (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) (u (k n)))
    (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) ψ)
    (hV_mul (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n))) ψe).1).2
  have h2 := (integrable_and_integral_indicator_pot V
    (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) u₀)
    (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) ψ)
    (hV_mul (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀) ψe).1).2
  have hpot_eq := (congrArg₂ (· - ·) h1.symm h2.symm).trans <|
    integral_pot_sub_left_fun
      (hV_mul (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n))) ψe).1
      (hV_mul (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀) ψe).1
      (value_sub_ae_univ _ _)
  have hnem_uk := (integrable_and_integral_indicator_nem p
    (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) (u (k n)))
    (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) ψ)
    (hnem_all (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n))) ψe).1).2
  have hnem_u0 := (integrable_and_integral_indicator_nem p
    (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) u₀)
    (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) ψ)
    (hnem_all (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀) ψe).1).2
  have hb2 := (abs_integral_le_integral_abs.trans (hδ_bd n ψe)).trans_eq
    (congrArg (δ n * ·) (W1p0.norm_extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ))
  have hb3 := (hη_split n ψe).trans_eq
    (congrArg (η n * ·) (W1p0.norm_extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ))
  exact residual_zero_bound_alg (autonomousResidual_def p lam vn ψe) hgrad hval hpot_eq
    hnem_uk hnem_u0 (isWeakSchrodingerSol_iff.mp hu₀_sol ψ).2.2 (hPS (k n) ψ).2.2 hb2 hb3

private lemma bubbleStage_zero_action {N : ℕ} {Omega : Opens ℝ^[N]} {p lam c M₀ : ℝ}
    (hp : IsEnergySubcritical N p) {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)} {u₀ : H₀¹(Omega)}
    {k : ℕ → ℕ} (hk : StrictMono k) (hbdd : ∀ n, ‖u n‖ ≤ M₀)
    (hc : Tendsto (fun n ↦ schrodingerAction Omega p lam V (u n)) atTop (𝓝 c))
    (hw_ext : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N])
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)))) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀))))
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n ↦
        W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) : H¹(⊤Ω[N])) x) atTop
      (𝓝 (W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀ : H¹(⊤Ω[N])) x)))
    {C_V : ℝ}
    (hV_mul : ∀ a b : H₀¹(⊤Ω[N]),
      Integrable (fun x ↦ V x * W1p.value (a : H¹(⊤Ω[N])) x * W1p.value (b : H¹(⊤Ω[N])) x) volume ∧
      (∫ x, |V x * W1p.value (a : H¹(⊤Ω[N])) x * W1p.value (b : H¹(⊤Ω[N])) x|) ≤
        C_V * ‖a‖ * ‖b‖)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hδ_bd : ∀ (n : ℕ) (w : H₀¹(⊤Ω[N])),
      (∫ x, |V x * W1p.value ((W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) -
          W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x *
          W1p.value (w : H¹(⊤Ω[N])) x|) ≤ δ n * ‖w‖) :
    Tendsto (fun n ↦ autonomousAction ⊤Ω[N] p lam
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) -
          W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀)) atTop
      (𝓝 (c - schrodingerAction Omega p lam V u₀)) := by
  have hp0 : 0 < p := zero_lt_two.trans (isEnergySubcritical_iff.mp hp).2.1
  have hpot_sq : Tendsto (fun n ↦
      (∫ x in Omega, V x * (W1p.value (u (k n) : H¹(Omega)) x) ^ 2) -
        (∫ x in Omega, V x * (W1p.value (u₀ : H¹(Omega)) x) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa only [abs_zero, zero_mul] using hδ.abs.mul_const (M₀ + ‖u₀‖))
    have hdiff_eq := (congrArg₂ (· - ·) (integral_pot_sq_extendByZeroL V (u (k n))).symm
        (integral_pot_sq_extendByZeroL V u₀).symm).trans <|
      integral_pot_sq_sub_fun
        (hV_mul (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)))
          (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)))).1
        (hV_mul (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀)
          (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀)).1
        (value_sub_ae_univ _ _) (value_add_ae_univ _ _)
    have hsum_norm : ‖W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) +
        W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀‖ ≤ M₀ + ‖u₀‖ :=
      (norm_add_le _ _).trans <|
        (congrArg₂ (· + ·) (W1p0.norm_extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)))
          (W1p0.norm_extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀)).trans_le
          (add_le_add (hbdd (k n)) le_rfl)
    have hbd := (abs_integral_le_integral_abs.trans (hδ_bd n _)).trans
      (mul_le_mul (le_abs_self (δ n)) hsum_norm (norm_nonneg _) (abs_nonneg _))
    exact norm_sub_le_of_eq_integral hdiff_eq hbd
  exact tendsto_action_zero_alg (hc.comp hk.tendsto_atTop)
    (tendsto_autonomousAction_sub_of_weak_ae (lam := lam) hp hw_ext hae) hpot_sq
    (fun n ↦ (schrodingerAction_eq_autonomousAction_add Omega p lam V (u (k n))).trans
      (congrArg (· + _) (autonomousAction_extendByZeroL_top hp0 lam (u (k n))).symm))
    ((schrodingerAction_eq_autonomousAction_add Omega p lam V u₀).trans
      (congrArg (· + _) (autonomousAction_extendByZeroL_top hp0 lam u₀).symm))

private lemma exists_bubbleStage_zero {N : ℕ} {Omega : Opens ℝ^[N]} {p lam c : ℝ}
    (hp : IsEnergySubcritical N p) (hlam : 0 < lam) {q : ℝ≥0∞} {V : ℝ^[N] → ℝ}
    (hV : IsAdmissiblePotential q V) {u : ℕ → H₀¹(Omega)}
    (hu : IsWeakPalaisSmaleSeq Omega p lam c V u) :
    ∃ (u₀ : H₀¹(Omega)) (k : ℕ → ℕ),
      IsBubbleStage Omega p lam c V u u₀ 0 k Fin.elim0 (fun _ ↦ Fin.elim0) := by
  have hN : 1 ≤ N := (isEnergySubcritical_iff.mp hp).1
  have hu' := isWeakPalaisSmaleSeq_iff.mp hu
  have hM_ex := exists_norm_le_of_isWeakPalaisSmaleSeq hp hlam hV hu
  let M₀ : ℝ := hM_ex.choose
  have hbdd : ∀ n, ‖u n‖ ≤ M₀ := hM_ex.choose_spec.2
  have hw_ex := exists_weak_tendsto_subseq ⟨M₀, hbdd⟩
  let u₀ : H₀¹(Omega) := hw_ex.choose
  let k₁ : ℕ → ℕ := hw_ex.choose_spec.choose
  have hk₁ : StrictMono k₁ := hw_ex.choose_spec.choose_spec.1
  have hwk₁ : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(Omega) (u (k₁ n))) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(Omega) u₀)) := hw_ex.choose_spec.choose_spec.2
  have hw_ext₁ : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N])
      (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k₁ n)))) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀))) :=
    tendsto_toWeakSpace_clm (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N])) hwk₁
  have hae_ex := exists_subseq_ae_tendsto_of_weak hw_ext₁
  let k₂ : ℕ → ℕ := hae_ex.choose
  have hk₂ : StrictMono k₂ := hae_ex.choose_spec.1
  have hae := hae_ex.choose_spec.2
  let k : ℕ → ℕ := k₁ ∘ k₂
  have hk : StrictMono k := hk₁.comp hk₂
  have hwk : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(Omega) (u (k n))) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(Omega) u₀)) := hwk₁.comp hk₂.tendsto_atTop
  have hw_ext : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N])
      (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)))) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀))) :=
    hw_ext₁.comp hk₂.tendsto_atTop
  let v : ℕ → H₀¹(⊤Ω[N]) := fun n ↦
    W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n)) -
      W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀
  have hrem_eq : ∀ n, stageRem Omega u u₀ k Fin.elim0 (fun _ ↦ Fin.elim0) n = v n := fun n ↦ by
    simp only [stageRem, Finset.univ_eq_empty, Finset.sum_empty, add_zero, v]
  have hwv : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (v n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) 0)) := tendsto_toWeakSpace_sub_const_zero hw_ext
  have hV_mul := (exists_potential_mul_bound hN hV).choose_spec.2
  have hδ_ex := exists_potential_weak_null_dual_bound hN hV hwv
  let δ : ℕ → ℝ := hδ_ex.choose
  have hδ : Tendsto δ atTop (𝓝 0) := hδ_ex.choose_spec.1
  have hδ_bd := hδ_ex.choose_spec.2
  let ε : ℕ → ℝ := hu'.2.choose
  have hε : Tendsto ε atTop (𝓝 0) := hu'.2.choose_spec.1
  have hPS := hu'.2.choose_spec.2
  have hbdd_ext : ∃ M : ℝ, ∀ n,
      ‖W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n))‖ ≤ M :=
    ⟨M₀, fun n ↦ (W1p0.norm_extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n))).trans_le
      (hbdd (k n))⟩
  have hη_ex := nemytskii_splitting_dual hp hbdd_ext hae
  have hu₀_sol : IsWeakSchrodingerSol Omega p lam V u₀ :=
    bubbleStage_zero_sol hp hk hwk hw_ext hae hV_mul hδ hδ_bd hε hPS
  have hres_v := bubbleStage_zero_res hp hk hu₀_sol hV_mul hδ hδ_bd
    hη_ex.choose_spec.1 hη_ex.choose_spec.2 hε hPS
  have hact_v := bubbleStage_zero_action hp hk hbdd hu'.1 hw_ext hae hV_mul hδ hδ_bd
  refine ⟨u₀, k, hk, hu₀_sol, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
    ?_, fun j ↦ Fin.elim0 j, ?_, ?_, ?_, ?_, ?_⟩
  · exact hwv.congr fun n ↦ congrArg (toWeakSpace ℝ H₀¹(⊤Ω[N])) (hrem_eq n).symm
  · refine ⟨hres_v.choose, hres_v.choose_spec.1, fun n ψ ↦ ?_⟩
    exact (congrArg (fun x ↦ |autonomousResidual p lam x
      (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ)|) (hrem_eq n)).trans_le
      (hres_v.choose_spec.2 n ψ)
  · refine ⟨fun n ↦ u (k n) - u₀, tendsto_const_nhds.congr fun n ↦ ?_⟩
    have hzero : ‖stageRem Omega u u₀ k Fin.elim0 (fun _ ↦ Fin.elim0) n -
        W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n) - u₀)‖ = 0 :=
      (congrArg norm ((congrArg₂ (· - ·) (hrem_eq n) (map_sub _ _ _)).trans (sub_self _))).trans
        norm_zero
    exact hzero.symm
  · exact tendsto_of_eq_limit hact_v
      (fun n ↦ congrArg (autonomousAction ⊤Ω[N] p lam) (hrem_eq n).symm)
      (by simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero])
  · exact tendsto_of_eq_limit (tendsto_value_norm_sq_sub_of_weak hwk)
      (fun n ↦ congrArg (fun t ↦ ‖W1p.value (u (k n) : H¹(Omega))‖ ^ 2 - t ^ 2)
        ((W1p0.norm_value_extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n) - u₀)).symm.trans <|
          congrArg (fun x : H₀¹(⊤Ω[N]) ↦ ‖W1p.value (x : H¹(⊤Ω[N]))‖)
            ((map_sub (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N])) (u (k n)) u₀).trans
              (hrem_eq n).symm)))
      (by simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero])
  · exact tendsto_of_eq_limit (tendsto_norm_sq_sub_of_weak hwk)
      (fun n ↦ congrArg (fun t ↦ ‖u (k n)‖ ^ 2 - t ^ 2)
        ((W1p0.norm_extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k n) - u₀)).symm.trans <|
          congrArg norm
            ((map_sub (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N])) (u (k n)) u₀).trans
              (hrem_eq n).symm)))
      (by simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero])

end StageAndBase

/-! ### Vanishing completion, non-vanishing bubble extraction, and finite termination -/

section ExtractionAndTermination

private lemma vhat_norm_le_of_dist {vn vh diff Mv : ℝ}
    (htri : vh - vn ≤ diff) (hdist : dist diff 0 < 1) (hd_nn : 0 ≤ diff) (hvn : vn ≤ Mv) :
    vh ≤ Mv + 1 := by
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hd_nn] at hdist
  linarith

private lemma norm_sub_res_le {r1 r2 rd vn Mv lam C_res p d : ℝ}
    (heq : rd = r1 - r2) (hbd : |rd| ≤ (vn + |lam| * vn + C_res * vn ^ (p - 1)) * d)
    (hp : 1 ≤ p) (hvn_nn : 0 ≤ vn) (hvn_le : vn ≤ Mv) (hC : 0 ≤ C_res) (hd : 0 ≤ d) :
    ‖r1 - r2‖ ≤ (Mv + |lam| * Mv + C_res * Mv ^ (p - 1)) * d := by
  rw [Real.norm_eq_abs, ← heq]
  have hpow : vn ^ (p - 1) ≤ Mv ^ (p - 1) :=
    Real.rpow_le_rpow hvn_nn hvn_le (by linarith)
  have hK : vn + |lam| * vn + C_res * vn ^ (p - 1) ≤
      Mv + |lam| * Mv + C_res * Mv ^ (p - 1) := by
    nlinarith [abs_nonneg lam]
  exact hbd.trans (mul_le_mul_of_nonneg_right hK hd)

private lemma quad_eq_res_add_lp {r g v lp lam : ℝ} (h : r = g + lam * v - lp) :
    r + lp = g + lam * v := by linarith

private lemma norm_sq_le_quad_div {nsq gsq vsq lam : ℝ} (hlam : 0 < lam)
    (hnsq : nsq = vsq + gsq) (hgsq : 0 ≤ gsq) (hvsq : 0 ≤ vsq) :
    nsq ≤ (gsq + lam * vsq) / min 1 lam := by
  have hc : 0 < min 1 lam := lt_min one_pos hlam
  rw [le_div_iff₀ hc, mul_comm, hnsq, mul_add]
  have h1 : min 1 lam * vsq ≤ lam * vsq := mul_le_mul_of_nonneg_right (min_le_right 1 lam) hvsq
  have h2 : min 1 lam * gsq ≤ 1 * gsq := mul_le_mul_of_nonneg_right (min_le_left 1 lam) hgsq
  linarith

private lemma le_of_eq_add_nonneg_left {a b c : ℝ} (h : c = a + b) (hb : 0 ≤ b) : a ≤ c := by
  linarith

private lemma le_of_eq_add_nonneg_right {a b c : ℝ} (h : c = a + b) (ha : 0 ≤ a) : b ≤ c := by
  linarith

private lemma eq_add_of_sub_sub_eq_zero {c a b : ℝ} (h : c - a - b = 0) : c = a + b := by
  linarith

private lemma tendsto_of_tendsto_sub_and_zero {f g : ℕ → ℝ} {a : ℝ}
    (hsub : Tendsto (fun n ↦ f n - g n) atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 a) := by
  simpa only [sub_add_cancel, add_zero] using hsub.add hg

private lemma bubbleStage_vanishing {N : ℕ} {Omega : Opens ℝ^[N]} {p lam c : ℝ}
    (hp : IsEnergySubcritical N p) (hlam : 0 < lam) {V : ℝ^[N] → ℝ}
    {u : ℕ → H₀¹(Omega)} {u₀ : H₀¹(Omega)} {h : ℕ} {k : ℕ → ℕ}
    {w : Fin h → H₀¹(⊤Ω[N])} {y : ℕ → Fin h → ℝ^[N]}
    (hstage : IsBubbleStage Omega p lam c V u u₀ h k w y)
    (hvan : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℝ^[N],
      ∫ x in ball z 1, (W1p.value (stageRem Omega u u₀ k w y n : H¹(⊤Ω[N])) x) ^ 2 ≤ ε) :
    HasBenciCeramiDecomp Omega p lam c V u := by
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  let v : ℕ → H₀¹(⊤Ω[N]) := stageRem Omega u u₀ k w y
  have hMv_ex := rem_bdd_of_isBubbleStage hstage
  let Mv : ℝ := hMv_ex.choose
  have hMv_bd : ∀ n, ‖v n‖ ≤ Mv := hMv_ex.choose_spec.2
  have hε_ex := hstage.2.2.2.2.2.2.2.1
  let ε : ℕ → ℝ := hε_ex.choose
  have hε : Tendsto ε atTop (𝓝 0) := hε_ex.choose_spec.1
  have hres := hε_ex.choose_spec.2
  have hvhat_ex := hstage.2.2.2.2.2.2.2.2.1
  let vhat : ℕ → H₀¹(Omega) := hvhat_ex.choose
  have hvhat := hvhat_ex.choose_spec
  have hCres_ex := exists_autonomousResidual_bound hp lam
  let C_res : ℝ := hCres_ex.choose
  have hC_res : 0 ≤ C_res := hCres_ex.choose_spec.1
  have hres_bd := hCres_ex.choose_spec.2
  have hlp : Tendsto (fun n ↦ ∫ x, |W1p.value (v n : H¹(⊤Ω[N])) x| ^ p) atTop (𝓝 0) :=
    tendsto_integral_abs_rpow_zero_of_vanishing hp ⟨Mv, hMv_bd⟩ hvan
  have hvhat_bdd : ∀ᶠ n in atTop, ‖vhat n‖ ≤ Mv + 1 := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hvhat 1 one_pos)] with n hn
    have htri : ‖vhat n‖ - ‖v n‖ ≤
        ‖v n - W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (vhat n)‖ :=
      (congrArg (· - ‖v n‖)
        (W1p0.norm_extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (vhat n)).symm).trans_le
        ((norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _))
    exact vhat_norm_le_of_dist htri hn (norm_nonneg _) (hMv_bd n)
  have hres_hat : Tendsto (fun n ↦ autonomousResidual p lam (v n)
      (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (vhat n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa only [abs_zero, zero_mul] using hε.abs.mul_const (Mv + 1))
    filter_upwards [hvhat_bdd] with n hn
    exact (Real.norm_eq_abs _).trans_le <| (hres n (vhat n)).trans
      (mul_le_mul (le_abs_self (ε n)) hn (norm_nonneg _) (abs_nonneg _))
  have hres_diff : Tendsto (fun n ↦ autonomousResidual p lam (v n) (v n) -
      autonomousResidual p lam (v n) (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (vhat n)))
      atTop (𝓝 0) := by
    let K : ℝ := Mv + |lam| * Mv + C_res * Mv ^ (p - 1)
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [mul_zero] using hvhat.const_mul K)
    exact norm_sub_res_le
      (autonomousResidual_sub_right hp (lam := lam) (v n) (v n)
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (vhat n)))
      (hres_bd (v n) (v n - W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (vhat n)))
      (by linarith) (norm_nonneg (v n)) (hMv_bd n) hC_res (norm_nonneg _)
  have hres_self : Tendsto (fun n ↦ autonomousResidual p lam (v n) (v n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_sub_and_zero hres_diff hres_hat
  have hquad0 : Tendsto (fun n ↦ ‖W1p.gradient (v n : H¹(⊤Ω[N]))‖ ^ 2 +
      lam * ‖W1p.value (v n : H¹(⊤Ω[N]))‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_eq_limit (hres_self.add hlp)
      (fun n ↦ quad_eq_res_add_lp (autonomousResidual_self hp2 lam (v n))) (add_zero 0)
  have hnorm_sq0 : Tendsto (fun n ↦ ‖v n‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ sq_nonneg ‖v n‖)
      (fun n ↦ norm_sq_le_quad_div hlam (W1p0.norm_sq_eq (v n)) (sq_nonneg _) (sq_nonneg _))
      (by simpa only [zero_div] using hquad0.div_const (min 1 lam))
  have hnorm0 : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 0) :=
    tendsto_of_eq_limit ((Real.continuous_sqrt.tendsto 0).comp hnorm_sq0)
      (fun n ↦ Real.sqrt_sq (norm_nonneg (v n))) Real.sqrt_zero
  have hval_sq0 : Tendsto (fun n ↦ ‖W1p.value (v n : H¹(⊤Ω[N]))‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ sq_nonneg _)
      (fun n ↦ le_of_eq_add_nonneg_left (W1p0.norm_sq_eq (v n)) (sq_nonneg _)) hnorm_sq0
  have hgrad_sq0 : Tendsto (fun n ↦ ‖W1p.gradient (v n : H¹(⊤Ω[N]))‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ sq_nonneg _)
      (fun n ↦ le_of_eq_add_nonneg_right (W1p0.norm_sq_eq (v n)) (sq_nonneg _)) hnorm_sq0
  have hact0 : Tendsto (fun n ↦ autonomousAction ⊤Ω[N] p lam (v n)) atTop (𝓝 0) :=
    tendsto_of_eq_limit
      (((hgrad_sq0.const_mul (1 / 2 : ℝ)).add (hval_sq0.const_mul (lam / 2))).sub
        (hlp.const_mul (1 / p)))
      (fun n ↦ (autonomousAction_top_eq p lam (v n)).symm) (by ring)
  have hc_eq : c = schrodingerAction Omega p lam V u₀ +
      ∑ j : Fin h, autonomousAction ⊤Ω[N] p lam (w j) :=
    eq_add_of_sub_sub_eq_zero (tendsto_nhds_unique hstage.2.2.2.2.2.2.2.2.2.1 hact0)
  have hmass_lim : Tendsto (fun n ↦ ‖W1p.value (u (k n) : H¹(Omega))‖ ^ 2) atTop
      (𝓝 (‖W1p.value (u₀ : H¹(Omega))‖ ^ 2 +
        ∑ j : Fin h, ‖W1p.value (w j : H¹(⊤Ω[N]))‖ ^ 2)) :=
    tendsto_of_tendsto_sub_and_zero hstage.2.2.2.2.2.2.2.2.2.2.1 hval_sq0
  exact hasBenciCeramiDecomp_iff.mpr ⟨k, u₀, h, w, y, isBenciCeramiDecompAt_iff.mpr
    ⟨hstage.1, hstage.2.1, hstage.2.2.1, hstage.2.2.2.1, hstage.2.2.2.2.1,
      hnorm0, hc_eq, hmass_lim⟩⟩

private lemma tendsto_sq_zero_comp {f : ℕ → ℝ} {φ : ℕ → ℕ}
    (hf : Tendsto f atTop (𝓝 0)) (hφ : StrictMono φ) :
    Tendsto (fun n ↦ (f (φ n)) ^ 2) atTop (𝓝 0) := by
  simpa only [Function.comp_apply, zero_pow two_ne_zero] using (hf.comp hφ.tendsto_atTop).pow 2

private lemma lt_sq_of_dist_zero {x δ : ℝ} (hx : 0 ≤ x) (h : dist x 0 < δ) : x < δ := by
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg hx] at h

private lemma ball_inter_nonempty_of_approx {N : ℕ} {Omega : Opens ℝ^[N]}
    {v : ℕ → H₀¹(⊤Ω[N])} {vhat : ℕ → H₀¹(Omega)} {φ : ℕ → ℕ} {z : ℕ → ℝ^[N]} {δ : ℝ}
    (hδ : 0 < δ) (hφ : StrictMono φ)
    (hvhat : Tendsto (fun n ↦ ‖v n - W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (vhat n)‖)
      atTop (𝓝 0))
    (hz : ∀ n, δ < ∫ x in ball (z n) 1, (W1p.value (v (φ n) : H¹(⊤Ω[N])) x) ^ 2) :
    ∀ᶠ n in atTop, (ball (z n) 1 ∩ (Omega : Set ℝ^[N])).Nonempty := by
  have hsq := tendsto_sq_zero_comp hvhat hφ
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hsq δ hδ)] with n hn
  have hlt : ‖v (φ n) - W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (vhat (φ n))‖ ^ 2 < δ :=
    lt_sq_of_dist_zero (sq_nonneg _) hn
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hle := setIntegral_sq_ball_le_norm_sub_sq_of_disjoint (z n) 1 (v (φ n)) (vhat (φ n))
    (Set.disjoint_iff_inter_eq_empty.mpr hempty)
  exact not_lt_of_ge hle ((hz n).trans' hlt)

private lemma weak_limit_ne_zero_of_ball_pos {N : ℕ} {g : ℕ → H₀¹(⊤Ω[N])} {w₀ : H₀¹(⊤Ω[N])}
    {δ : ℝ} (hδ : 0 < δ)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (g n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) w₀)))
    (hball : ∀ n, δ < ∫ x in ball (0 : ℝ^[N]) 1, (W1p.value (g n : H¹(⊤Ω[N])) x) ^ 2) :
    w₀ ≠ 0 := by
  intro h0
  subst h0
  have hcontra := tendsto_norm_atTop_of_weak_zero_ball_pos (c := fun _ ↦ (0 : ℝ^[N])) hδ hw hball
  have hn_ex := eventually_atTop.mp (hcontra.eventually_gt_atTop 1)
  have h1 : 1 < ‖(0 : ℝ^[N])‖ := hn_ex.choose_spec hn_ex.choose le_rfl
  rw [norm_zero] at h1
  linarith

private lemma sum_snoc_fin {α : Type*} {h : ℕ} (f : Fin h → α) (a : α) (F : α → ℝ) :
    ∑ j : Fin (h + 1), F (Fin.snoc (α := fun _ ↦ α) f a j) = (∑ j : Fin h, F (f j)) + F a := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private lemma sum_snoc_fin_pair {α β G : Type*} [AddCommMonoid G] {h : ℕ}
    (f : Fin h → α) (a : α) (g : Fin h → β) (b : β) (F : α → β → G) :
    ∑ j : Fin (h + 1), F (Fin.snoc (α := fun _ ↦ α) f a j) (Fin.snoc (α := fun _ ↦ β) g b j) =
      (∑ j : Fin h, F (f j) (g j)) + F a b := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private lemma forall_snoc_fin {α : Type*} {P : α → Prop} {h : ℕ} {f : Fin h → α} {a : α}
    (hf : ∀ j : Fin h, P (f j)) (ha : P a) :
    ∀ j : Fin (h + 1), P (Fin.snoc (α := fun _ ↦ α) f a j) :=
  Fin.lastCases (by simpa only [Fin.snoc_last] using ha)
    (fun j ↦ by simpa only [Fin.snoc_castSucc] using hf j)

private lemma sub_add_add_eq_sub_sub {G : Type*} [AddCommGroup G] (a b s x : G) :
    a - (b + (s + x)) = (a - (b + s)) - x := by abel

private lemma sub_sub_rearrange {G : Type*} [AddCommGroup G] (a b c d : G) :
    (a - b) - (c - d) = (a - c) - (b - d) := by abel

private lemma step_residual_alg
    {res_new res_old g_g v_g g_w v_w g_gw v_gw nem_g nem_w nem_gw lam e1 e2 b : ℝ}
    (hres_new : res_new = g_gw + lam * v_gw - nem_gw)
    (hres_old : res_old = g_g + lam * v_g - nem_g)
    (hsol : g_w + lam * v_w - nem_w = 0)
    (hg : g_gw = g_g - g_w) (hv : v_gw = v_g - v_w)
    (hb1 : |res_old| ≤ e1 * b) (hb2 : |nem_g - nem_w - nem_gw| ≤ e2 * b) :
    |res_new| ≤ (e1 + e2) * b := by
  have hid : res_new = res_old + (nem_g - nem_w - nem_gw) := by
    rw [hres_new, hres_old, hg, hv, mul_sub]
    linarith
  rw [hid]
  exact (abs_add_le res_old (nem_g - nem_w - nem_gw)).trans (by linarith)

private lemma tendsto_step_action {v_act r_act g_act : ℕ → ℝ} {c a s w_act : ℝ}
    (h1 : Tendsto v_act atTop (𝓝 (c - a - s)))
    (h2 : Tendsto (fun n ↦ g_act n - r_act n) atTop (𝓝 w_act))
    (heq : ∀ n, v_act n = g_act n) :
    Tendsto r_act atTop (𝓝 (c - a - (s + w_act))) := by
  have hlim : (c - a - s) - w_act = c - a - (s + w_act) := by ring
  rw [← hlim]
  refine (h1.sub h2).congr fun n ↦ ?_
  rw [heq n]; ring

private lemma tendsto_step_norm_sq {u_sq v_sq r_sq g_sq : ℕ → ℝ} {a s w_sq : ℝ}
    (h1 : Tendsto (fun n ↦ u_sq n - v_sq n) atTop (𝓝 (a + s)))
    (h2 : Tendsto (fun n ↦ g_sq n - r_sq n) atTop (𝓝 w_sq))
    (heq : ∀ n, v_sq n = g_sq n) :
    Tendsto (fun n ↦ u_sq n - r_sq n) atTop (𝓝 (a + (s + w_sq))) := by
  rw [← add_assoc]
  refine (h1.add h2).congr fun n ↦ ?_
  rw [heq n]; ring

private lemma bubbleStage_step {N : ℕ} {Omega : Opens ℝ^[N]}
    (hΩ : IsCompactFrontierOpenDomain (Omega : Set ℝ^[N])) {p lam c : ℝ}
    (hp : IsEnergySubcritical N p) (hlam : 0 < lam) {V : ℝ^[N] → ℝ}
    {u : ℕ → H₀¹(Omega)} {u₀ : H₀¹(Omega)} {h : ℕ} {k : ℕ → ℕ}
    {w : Fin h → H₀¹(⊤Ω[N])} {y : ℕ → Fin h → ℝ^[N]}
    (hstage : IsBubbleStage Omega p lam c V u u₀ h k w y) :
    HasBenciCeramiDecomp Omega p lam c V u ∨
      ∃ (k' : ℕ → ℕ) (w' : Fin (h + 1) → H₀¹(⊤Ω[N])) (y' : ℕ → Fin (h + 1) → ℝ^[N]),
        IsBubbleStage Omega p lam c V u u₀ (h + 1) k' w' y' := by
  let v : ℕ → H₀¹(⊤Ω[N]) := stageRem Omega u u₀ k w y
  by_cases hvan : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : ℝ^[N],
      ∫ x in ball z 1, (W1p.value (v n : H¹(⊤Ω[N])) x) ^ 2 ≤ ε
  · exact Or.inl (bubbleStage_vanishing hp hlam hstage hvan)
  · right
    simp only [eventually_atTop] at hvan
    push Not at hvan
    let δ : ℝ := hvan.choose
    have hδ : 0 < δ := hvan.choose_spec.1
    have hfreq : ∀ N₀ : ℕ, ∃ n ≥ N₀, ∃ z : ℝ^[N],
        δ < ∫ x in ball z 1, (W1p.value (v n : H¹(⊤Ω[N])) x) ^ 2 := hvan.choose_spec.2
    have hφ_ex := exists_strictMono_of_forall_exists_ge hfreq
    let φ : ℕ → ℕ := hφ_ex.choose
    have hφ : StrictMono φ := hφ_ex.choose_spec.1
    have hφz := hφ_ex.choose_spec.2
    choose z hz using hφz
    have hz_inf : Tendsto (fun n ↦ ‖z n‖) atTop atTop :=
      tendsto_norm_atTop_of_weak_zero_ball_pos hδ
        (hstage.2.2.2.2.2.1.comp hφ.tendsto_atTop) hz
    have hz_sep : ∀ j : Fin h, Tendsto (fun n ↦ ‖z n - y (φ n) j‖) atTop atTop := fun j ↦
      tendsto_norm_atTop_of_weak_zero_ball_pos hδ
        ((hstage.2.2.2.2.2.2.1 j).comp hφ.tendsto_atTop)
        (fun n ↦ (hz n).trans_eq (setIntegral_sq_ball_translateUniv (y (φ n) j) (z n) 1 (v (φ n))))
    have hvhat_ex := hstage.2.2.2.2.2.2.2.2.1
    let vhat : ℕ → H₀¹(Omega) := hvhat_ex.choose
    have hvhat := hvhat_ex.choose_spec
    have hne_ball : ∀ᶠ n in atTop, (ball (z n) 1 ∩ (Omega : Set ℝ^[N])).Nonempty :=
      ball_inter_nonempty_of_approx hδ hφ hvhat hz
    have hball := eventually_ball_subset_of_compactFrontier hΩ hz_inf hne_ball
    let g : ℕ → H₀¹(⊤Ω[N]) := fun n ↦ W1p0.translateUniv (-z n) (v (φ n))
    have hMv_ex := rem_bdd_of_isBubbleStage hstage
    let Mv : ℝ := hMv_ex.choose
    have hMv_bd : ∀ n, ‖v n‖ ≤ Mv := hMv_ex.choose_spec.2
    have hg_bdd : ∃ M : ℝ, ∀ n, ‖g n‖ ≤ M :=
      ⟨Mv, fun n ↦ (LinearIsometryEquiv.norm_map (W1p0.translateUniv (-z n)) (v (φ n))).trans_le
        (hMv_bd (φ n))⟩
    have hw_ex := exists_weak_tendsto_subseq hg_bdd
    let w_new : H₀¹(⊤Ω[N]) := hw_ex.choose
    let ψ₁ : ℕ → ℕ := hw_ex.choose_spec.choose
    have hψ₁ : StrictMono ψ₁ := hw_ex.choose_spec.choose_spec.1
    have hw₁ := hw_ex.choose_spec.choose_spec.2
    have hae_ex := exists_subseq_ae_tendsto_of_weak hw₁
    let ψ₂ : ℕ → ℕ := hae_ex.choose
    have hψ₂ : StrictMono ψ₂ := hae_ex.choose_spec.1
    have hae := hae_ex.choose_spec.2
    let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
    have hψ : StrictMono ψ := hψ₁.comp hψ₂
    have hw_new : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (g (ψ n))) atTop
        (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) w_new)) := hw₁.comp hψ₂.tendsto_atTop
    have hw_ne : w_new ≠ 0 :=
      weak_limit_ne_zero_of_ball_pos hδ hw_new fun n ↦
        (hz (ψ n)).trans_eq <|
          (setIntegral_sq_ball_translateUniv (z (ψ n)) (z (ψ n)) 1 (v (φ (ψ n)))).trans
            (congrArg (fun ctr ↦ ∫ x in ball ctr 1, (W1p.value (g (ψ n) : H¹(⊤Ω[N])) x) ^ 2)
              (sub_self (z (ψ n))))
    have hε_ex := hstage.2.2.2.2.2.2.2.1
    let ε : ℕ → ℝ := hε_ex.choose
    have hε : Tendsto ε atTop (𝓝 0) := hε_ex.choose_spec.1
    have hres := hε_ex.choose_spec.2
    have hsol_new : IsAutonomousLimitSol p lam w_new :=
      isAutonomousLimitSol_of_translate_weak_ae hp
        (fun R ↦ hψ.tendsto_atTop.eventually (hball R)) hw_new hae
        (hε.comp (hφ.comp hψ).tendsto_atTop) (fun n η ↦ hres (φ (ψ n)) η)
    let k' : ℕ → ℕ := fun n ↦ k (φ (ψ n))
    let w' : Fin (h + 1) → H₀¹(⊤Ω[N]) := Fin.snoc w w_new
    let y' : ℕ → Fin (h + 1) → ℝ^[N] := fun n ↦ Fin.snoc (y (φ (ψ n))) (z (ψ n))
    have hrem' : ∀ n, stageRem Omega u u₀ k' w' y' n =
        v (φ (ψ n)) - W1p0.translateUniv (z (ψ n)) w_new := fun n ↦
      (congrArg (fun t : H₀¹(⊤Ω[N]) ↦ W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (u (k' n)) -
          (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u₀ + t))
        (sum_snoc_fin_pair (G := H₀¹(⊤Ω[N])) (y (φ (ψ n))) (z (ψ n)) w w_new
          (fun c x ↦ W1p0.translateUniv c x))).trans
        (sub_add_add_eq_sub_sub (G := H₀¹(⊤Ω[N])) _ _ _ _)
    have hrem'_tr : ∀ n, W1p0.translateUniv (-z (ψ n)) (stageRem Omega u u₀ k' w' y' n) =
        g (ψ n) - w_new := fun n ↦ by
      have htr_w : W1p0.translateUniv (-z (ψ n)) (W1p0.translateUniv (z (ψ n)) w_new) = w_new :=
        (congrArg (fun f ↦ f (W1p0.translateUniv (z (ψ n)) w_new))
          (W1p0.translateUniv_symm (z (ψ n))).symm).trans
          ((W1p0.translateUniv (z (ψ n))).symm_apply_apply w_new)
      exact (congrArg (W1p0.translateUniv (-z (ψ n))) (hrem' n)).trans <|
        (map_sub (W1p0.translateUniv (-z (ψ n))) _ _).trans (congrArg (g (ψ n) - ·) htr_w)
    have hbdd_gψ : ∃ M : ℝ, ∀ n, ‖g (ψ n)‖ ≤ M :=
      ⟨Mv, fun n ↦ (LinearIsometryEquiv.norm_map (W1p0.translateUniv (-z (ψ n)))
        (v (φ (ψ n)))).trans_le (hMv_bd (φ (ψ n)))⟩
    have hη_ex := nemytskii_splitting_dual hp hbdd_gψ hae
    let η : ℕ → ℝ := hη_ex.choose
    have hη : Tendsto η atTop (𝓝 0) := hη_ex.choose_spec.1
    have hη_split := hη_ex.choose_spec.2
    have ha_ex := exists_approx_translateUniv_extendByZeroL
      (fun R ↦ hψ.tendsto_atTop.eventually (hball R)) w_new
    let a : ℕ → H₀¹(Omega) := ha_ex.choose
    have ha := ha_ex.choose_spec
    refine ⟨k', w', y', hstage.1.comp (hφ.comp hψ), hstage.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · exact forall_snoc_fin
        (P := fun x : H₀¹(⊤Ω[N]) ↦ x ≠ 0 ∧ IsAutonomousLimitSol p lam x)
        hstage.2.2.1 ⟨hw_ne, hsol_new⟩
    · exact Fin.lastCases
        ((hz_inf.comp hψ.tendsto_atTop).congr fun n ↦
          congrArg norm (Fin.snoc_last (α := fun _ ↦ ℝ^[N]) (z (ψ n)) (y (φ (ψ n)))).symm)
        (fun j ↦ ((hstage.2.2.2.1 j).comp (hφ.comp hψ).tendsto_atTop).congr fun n ↦
          congrArg norm (Fin.snoc_castSucc (α := fun _ ↦ ℝ^[N]) (z (ψ n)) (y (φ (ψ n))) j).symm)
    · refine Fin.lastCases ?_ fun j ↦ ?_
      · refine Fin.lastCases (fun hne ↦ absurd rfl hne) fun ℓ _ ↦ ?_
        exact ((hz_sep ℓ).comp hψ.tendsto_atTop).congr fun n ↦
          congrArg norm <| congrArg₂ (· - ·)
            (Fin.snoc_last (α := fun _ ↦ ℝ^[N]) (z (ψ n)) (y (φ (ψ n)))).symm
            (Fin.snoc_castSucc (α := fun _ ↦ ℝ^[N]) (z (ψ n)) (y (φ (ψ n))) ℓ).symm
      · refine Fin.lastCases (fun _ ↦ ?_) fun ℓ hne ↦ ?_
        · have h := (hz_sep j).comp hψ.tendsto_atTop
          refine h.congr fun n ↦ ?_
          simp only [y', Fin.snoc_castSucc, Fin.snoc_last]
          exact norm_sub_rev _ _
        · have hne' : j ≠ ℓ := fun hEq ↦ hne (congrArg Fin.castSucc hEq)
          exact ((hstage.2.2.2.2.1 j ℓ hne').comp (hφ.comp hψ).tendsto_atTop).congr fun n ↦
            congrArg norm <| congrArg₂ (· - ·)
              (Fin.snoc_castSucc (α := fun _ ↦ ℝ^[N]) (z (ψ n)) (y (φ (ψ n))) j).symm
              (Fin.snoc_castSucc (α := fun _ ↦ ℝ^[N]) (z (ψ n)) (y (φ (ψ n))) ℓ).symm
    · have h1 := hstage.2.2.2.2.2.1.comp (hφ.comp hψ).tendsto_atTop
      have h2 := tendsto_toWeakSpace_translateUniv_zero w_new (hz_inf.comp hψ.tendsto_atTop)
      exact (tendsto_toWeakSpace_sub_zero h1 h2).congr fun n ↦
        congrArg (toWeakSpace ℝ H₀¹(⊤Ω[N])) (hrem' n).symm
    · refine Fin.lastCases ?_ fun j ↦ ?_
      · exact (tendsto_toWeakSpace_sub_const_zero hw_new).congr fun n ↦
          congrArg (toWeakSpace ℝ H₀¹(⊤Ω[N])) <|
            (hrem'_tr n).symm.trans
              (congrArg (fun c ↦ W1p0.translateUniv (-c) (stageRem Omega u u₀ k' w' y' n))
                (Fin.snoc_last (α := fun _ ↦ ℝ^[N]) (z (ψ n)) (y (φ (ψ n)))).symm)
      · have h1 := (hstage.2.2.2.2.2.2.1 j).comp (hφ.comp hψ).tendsto_atTop
        have h2 := tendsto_toWeakSpace_translateUniv_zero w_new ((hz_sep j).comp hψ.tendsto_atTop)
        refine (tendsto_toWeakSpace_sub_zero h1 h2).congr fun n ↦
          congrArg (toWeakSpace ℝ H₀¹(⊤Ω[N])) ?_
        have hstep1 : W1p0.translateUniv (-y' n (Fin.castSucc j))
              (stageRem Omega u u₀ k' w' y' n) =
            W1p0.translateUniv (-y (φ (ψ n)) j)
              (v (φ (ψ n)) - W1p0.translateUniv (z (ψ n)) w_new) :=
          congrArg₂ (fun c x ↦ W1p0.translateUniv (-c) x)
            (Fin.snoc_castSucc (α := fun _ ↦ ℝ^[N]) (z (ψ n)) (y (φ (ψ n))) j) (hrem' n)
        have hstep2 : W1p0.translateUniv (-y (φ (ψ n)) j) (W1p0.translateUniv (z (ψ n)) w_new) =
            W1p0.translateUniv (z (ψ n) - y (φ (ψ n)) j) w_new :=
          (W1p0.translateUniv_translateUniv _ _ _).trans
            (congrArg (fun c ↦ W1p0.translateUniv c w_new) (neg_add_eq_sub _ _))
        exact (hstep1.trans <| (map_sub _ _ _).trans (congrArg (_ - ·) hstep2)).symm
    · refine ⟨fun n ↦ ε (φ (ψ n)) + η n,
        by
          simpa only [Function.comp_apply, add_zero] using
            (hε.comp (hφ.comp hψ).tendsto_atTop).add hη,
        fun n ψ₀ ↦ ?_⟩
      let ψt : H₀¹(⊤Ω[N]) := W1p0.translateUniv (-z (ψ n))
        (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ₀)
      have hψt_norm : ‖ψt‖ = ‖ψ₀‖ :=
        (LinearIsometryEquiv.norm_map _ _).trans
          (W1p0.norm_extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ₀)
      have htr1 : autonomousResidual p lam (stageRem Omega u u₀ k' w' y' n)
            (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ₀) =
          autonomousResidual p lam (g (ψ n) - w_new) ψt :=
        (autonomousResidual_translateUniv p lam (-z (ψ n)) _ _).symm.trans
          (congrArg (fun x ↦ autonomousResidual p lam x ψt) (hrem'_tr n))
      have htr2 : autonomousResidual p lam (v (φ (ψ n)))
            (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) ψ₀) =
          autonomousResidual p lam (g (ψ n)) ψt :=
        (autonomousResidual_translateUniv p lam (-z (ψ n)) _ _).symm
      have hsol0 : ⟪W1p.gradient (w_new : H¹(⊤Ω[N])), W1p.gradient (ψt : H¹(⊤Ω[N]))⟫_ℝ +
          lam * ⟪W1p.value (w_new : H¹(⊤Ω[N])), W1p.value (ψt : H¹(⊤Ω[N]))⟫_ℝ -
          (∫ x, |W1p.value (w_new : H¹(⊤Ω[N])) x| ^ (p - 2) *
            W1p.value (w_new : H¹(⊤Ω[N])) x * W1p.value (ψt : H¹(⊤Ω[N])) x) = 0 :=
        (autonomousResidual_def p lam w_new ψt).symm.trans
          (autonomousResidual_eq_zero_of_isAutonomousLimitSol hsol_new ψt)
      have hgrad : ⟪W1p.gradient ((g (ψ n) - w_new : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])),
            W1p.gradient (ψt : H¹(⊤Ω[N]))⟫_ℝ =
          ⟪W1p.gradient (g (ψ n) : H¹(⊤Ω[N])), W1p.gradient (ψt : H¹(⊤Ω[N]))⟫_ℝ -
            ⟪W1p.gradient (w_new : H¹(⊤Ω[N])), W1p.gradient (ψt : H¹(⊤Ω[N]))⟫_ℝ :=
        (congrArg (fun x ↦ ⟪x, W1p.gradient (ψt : H¹(⊤Ω[N]))⟫_ℝ)
          ((congrArg W1p.gradient (Submodule.coe_sub _ (g (ψ n)) w_new)).trans
            (W1p.gradient_sub _ _))).trans (inner_sub_left _ _ _)
      have hval : ⟪W1p.value ((g (ψ n) - w_new : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])),
            W1p.value (ψt : H¹(⊤Ω[N]))⟫_ℝ =
          ⟪W1p.value (g (ψ n) : H¹(⊤Ω[N])), W1p.value (ψt : H¹(⊤Ω[N]))⟫_ℝ -
            ⟪W1p.value (w_new : H¹(⊤Ω[N])), W1p.value (ψt : H¹(⊤Ω[N]))⟫_ℝ :=
        (congrArg (fun x ↦ ⟪x, W1p.value (ψt : H¹(⊤Ω[N]))⟫_ℝ)
          ((congrArg W1p.value (Submodule.coe_sub _ (g (ψ n)) w_new)).trans
            (W1p.value_sub _ _))).trans (inner_sub_left _ _ _)
      have hb1 : |autonomousResidual p lam (g (ψ n)) ψt| ≤ ε (φ (ψ n)) * ‖ψ₀‖ :=
        (congrArg abs htr2.symm).trans_le (hres (φ (ψ n)) ψ₀)
      have hb2 := (hη_split n ψt).trans_eq (congrArg (η n * ·) hψt_norm)
      exact (congrArg abs htr1).trans_le <|
        step_residual_alg (autonomousResidual_def p lam (g (ψ n) - w_new) ψt)
          (autonomousResidual_def p lam (g (ψ n)) ψt) hsol0 hgrad hval hb1 hb2
    · refine ⟨fun n ↦ vhat (φ (ψ n)) - a n, ?_⟩
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by
          simpa only [Function.comp_apply, add_zero] using
            (hvhat.comp (hφ.comp hψ).tendsto_atTop).add ha)
      have heq : stageRem Omega u u₀ k' w' y' n -
            W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (vhat (φ (ψ n)) - a n) =
          (v (φ (ψ n)) - W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (vhat (φ (ψ n)))) -
            (W1p0.translateUniv (z (ψ n)) w_new -
              W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) (a n)) :=
        (congrArg₂ (· - ·) (hrem' n)
          (map_sub (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N])) _ _)).trans
          (sub_sub_rearrange _ _ _ _)
      exact (congrArg norm heq).trans_le (norm_sub_le _ _)
    · have h1 := hstage.2.2.2.2.2.2.2.2.2.1.comp (hφ.comp hψ).tendsto_atTop
      have h2 := tendsto_autonomousAction_sub_of_weak_ae (lam := lam) hp hw_new hae
      have h2' : Tendsto (fun n ↦ autonomousAction ⊤Ω[N] p lam (g (ψ n)) -
          autonomousAction ⊤Ω[N] p lam (stageRem Omega u u₀ k' w' y' n)) atTop
          (𝓝 (autonomousAction ⊤Ω[N] p lam w_new)) :=
        h2.congr fun n ↦ congrArg (autonomousAction ⊤Ω[N] p lam (g (ψ n)) - ·)
          ((congrArg (autonomousAction ⊤Ω[N] p lam) (hrem'_tr n).symm).trans
            (autonomousAction_translateUniv (-z (ψ n)) p lam _))
      exact tendsto_of_eq_limit
        (tendsto_step_action h1 h2' fun n ↦
          (autonomousAction_translateUniv (-z (ψ n)) p lam (v (φ (ψ n)))).symm)
        (fun _ ↦ rfl)
        (congrArg (c - schrodingerAction Omega p lam V u₀ - ·)
          (sum_snoc_fin w w_new (autonomousAction ⊤Ω[N] p lam)).symm)
    · have h1 := hstage.2.2.2.2.2.2.2.2.2.2.1.comp (hφ.comp hψ).tendsto_atTop
      have h2 := tendsto_value_norm_sq_sub_of_weak hw_new
      have h2' : Tendsto (fun n ↦ ‖W1p.value (g (ψ n) : H¹(⊤Ω[N]))‖ ^ 2 -
          ‖W1p.value (stageRem Omega u u₀ k' w' y' n : H¹(⊤Ω[N]))‖ ^ 2) atTop
          (𝓝 (‖W1p.value (w_new : H¹(⊤Ω[N]))‖ ^ 2)) :=
        h2.congr fun n ↦ congrArg (‖W1p.value (g (ψ n) : H¹(⊤Ω[N]))‖ ^ 2 - · ^ 2)
          ((congrArg (fun x : H₀¹(⊤Ω[N]) ↦ ‖W1p.value (x : H¹(⊤Ω[N]))‖) (hrem'_tr n).symm).trans
            (W1p0.norm_value_translateUniv (-z (ψ n)) _))
      exact tendsto_of_eq_limit
        (tendsto_step_norm_sq h1 h2' fun n ↦
          congrArg (· ^ 2) (W1p0.norm_value_translateUniv (-z (ψ n)) (v (φ (ψ n)))).symm)
        (fun _ ↦ rfl)
        (congrArg (‖W1p.value (u₀ : H¹(Omega))‖ ^ 2 + ·)
          (sum_snoc_fin w w_new (fun x : H₀¹(⊤Ω[N]) ↦ ‖W1p.value (x : H¹(⊤Ω[N]))‖ ^ 2)).symm)
    · have h1 := hstage.2.2.2.2.2.2.2.2.2.2.2.comp (hφ.comp hψ).tendsto_atTop
      have h2 := tendsto_norm_sq_sub_of_weak hw_new
      have h2' : Tendsto (fun n ↦ ‖g (ψ n)‖ ^ 2 - ‖stageRem Omega u u₀ k' w' y' n‖ ^ 2) atTop
          (𝓝 (‖w_new‖ ^ 2)) :=
        h2.congr fun n ↦ congrArg (‖g (ψ n)‖ ^ 2 - · ^ 2)
          ((congrArg norm (hrem'_tr n).symm).trans
            (LinearIsometryEquiv.norm_map (W1p0.translateUniv (-z (ψ n))) _))
      exact tendsto_of_eq_limit
        (tendsto_step_norm_sq h1 h2' fun n ↦
          congrArg (· ^ 2)
            (LinearIsometryEquiv.norm_map (W1p0.translateUniv (-z (ψ n))) (v (φ (ψ n)))).symm)
        (fun _ ↦ rfl)
        (congrArg (‖u₀‖ ^ 2 + ·) (sum_snoc_fin w w_new (fun x ↦ ‖x‖ ^ 2)).symm)

private lemma bubbleStage_count_bound {N : ℕ} {Omega : Opens ℝ^[N]} {p lam c M₀ γ₀ : ℝ}
    {V : ℝ^[N] → ℝ} {u : ℕ → H₀¹(Omega)} {u₀ : H₀¹(Omega)} {h : ℕ} {k : ℕ → ℕ}
    {w : Fin h → H₀¹(⊤Ω[N])} {y : ℕ → Fin h → ℝ^[N]}
    (hM₀ : ∀ n, ‖u n‖ ≤ M₀)
    (hγ₀ : ∀ w₀ : H₀¹(⊤Ω[N]), w₀ ≠ 0 → IsAutonomousLimitSol p lam w₀ → γ₀ ≤ ‖w₀‖ ^ 2)
    (hstage : IsBubbleStage Omega p lam c V u u₀ h k w y) :
    (h : ℝ) * γ₀ ≤ M₀ ^ 2 := by
  have hle_lim : ‖u₀‖ ^ 2 + ∑ j : Fin h, ‖w j‖ ^ 2 ≤ M₀ ^ 2 := by
    refine le_of_tendsto' hstage.2.2.2.2.2.2.2.2.2.2.2 fun n ↦ ?_
    have hsq : ‖u (k n)‖ ^ 2 ≤ M₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hM₀ (k n)) 2
    linarith [sq_nonneg ‖stageRem Omega u u₀ k w y n‖]
  have hsum_ge : (h : ℝ) * γ₀ ≤ ∑ j : Fin h, ‖w j‖ ^ 2 := by
    calc (h : ℝ) * γ₀ = ∑ _ : Fin h, γ₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin h, ‖w j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hγ₀ (w j) (hstage.2.2.1 j).1 (hstage.2.2.1 j).2
  linarith [sq_nonneg ‖u₀‖]

/-- Pure-proof under standard Lean axioms of the Benci--Cerami Palais--Smale profile-splitting
theorem on compact-frontier
open domains $\Omega \subseteq \mathbb{R}^N$. -/
theorem benciCerami_profileSplitting_proof {N : ℕ} {Omega : Opens ℝ^[N]}
    (hΩ : IsCompactFrontierOpenDomain (Omega : Set ℝ^[N])) {p : ℝ}
    (hp : IsEnergySubcritical N p) {lam : ℝ} (hlam : 0 < lam) {c : ℝ} {q : ℝ≥0∞}
    {V : ℝ^[N] → ℝ} (hV : IsAdmissiblePotential q V) {u : ℕ → H₀¹(Omega)}
    (hu : IsWeakPalaisSmaleSeq Omega p lam c V u) :
    HasBenciCeramiDecomp Omega p lam c V u := by
  have hM₀_ex := exists_norm_le_of_isWeakPalaisSmaleSeq hp hlam hV hu
  let M₀ : ℝ := hM₀_ex.choose
  have hM₀ : ∀ n, ‖u n‖ ≤ M₀ := hM₀_ex.choose_spec.2
  have hγ₀_ex := exists_norm_sq_pos_of_isAutonomousLimitSol hp hlam
  let γ₀ : ℝ := hγ₀_ex.choose
  have hγ₀_pos : 0 < γ₀ := hγ₀_ex.choose_spec.1
  have hγ₀ := hγ₀_ex.choose_spec.2
  have hst₀_ex := exists_bubbleStage_zero hp hlam hV hu
  let u₀ : H₀¹(Omega) := hst₀_ex.choose
  let k₀ : ℕ → ℕ := hst₀_ex.choose_spec.choose
  have hstage₀ := hst₀_ex.choose_spec.choose_spec
  let H : ℕ := Nat.floor (M₀ ^ 2 / γ₀) + 1
  have hH_gt : M₀ ^ 2 < (H : ℝ) * γ₀ := by
    have hlt : M₀ ^ 2 / γ₀ < (H : ℝ) := by
      dsimp [H]
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (M₀ ^ 2 / γ₀)
    exact (div_lt_iff₀ hγ₀_pos).mp hlt
  have hind : ∀ d h : ℕ, h + d = H →
      (∃ (k : ℕ → ℕ) (w : Fin h → H₀¹(⊤Ω[N])) (y : ℕ → Fin h → ℝ^[N]),
        IsBubbleStage Omega p lam c V u u₀ h k w y) →
      HasBenciCeramiDecomp Omega p lam c V u := by
    intro d
    induction d with
    | zero =>
      intro h hh hst
      let k : ℕ → ℕ := hst.choose
      let w : Fin h → H₀¹(⊤Ω[N]) := hst.choose_spec.choose
      let y : ℕ → Fin h → ℝ^[N] := hst.choose_spec.choose_spec.choose
      have hstage := hst.choose_spec.choose_spec.choose_spec
      have hH : h = H := by omega
      subst hH
      linarith [bubbleStage_count_bound hM₀ hγ₀ hstage]
    | succ d ih =>
      intro h hh hst
      let k : ℕ → ℕ := hst.choose
      let w : Fin h → H₀¹(⊤Ω[N]) := hst.choose_spec.choose
      let y : ℕ → Fin h → ℝ^[N] := hst.choose_spec.choose_spec.choose
      have hstage := hst.choose_spec.choose_spec.choose_spec
      rcases bubbleStage_step hΩ hp hlam hstage with hdec | hnext
      · exact hdec
      · exact ih (h + 1) (by omega) hnext
  exact hind H 0 (Nat.zero_add H) ⟨k₀, Fin.elim0, fun _ ↦ Fin.elim0, hstage₀⟩

end ExtractionAndTermination

end TauCeti
