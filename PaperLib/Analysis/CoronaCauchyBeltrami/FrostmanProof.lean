module

public import PaperLib.Analysis.CoronaCauchyBeltrami.HoffmanSplitting

import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Dyadic
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Order.Zorn
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Proof of the Hoffman–Guillory–Izuchi–Sarason Trivial-Part CNBP Theorem

This module completes the pure-proof under standard Lean axioms of
`Complex.hoffmanGuilloryIzuchiSarason_trivialPart_cnbp`:

1. **Unimodular classification of inner units** (`isUnit_inner_eq_algebraMap_circle`):
   any inner element $S \in H^\infty_b(B(0, 1))$ that is a unit is outer
   (`Complex.isOuterElement_of_isUnit`), whence $\log \|S(0)\| = \int_{\mathbb{T}} 0 = 0$ and the
   maximum modulus principle forces $S$ to be a unimodular constant.
2. **Integral-free Cayley–Schwarz Harnack inequality** (`cayley_schwarz_harnack`):
   for holomorphic $g$ on $B(0, 1)$ with $\mathrm{Re}\, g > 0$,
   $\mathrm{Re}\, g(w_0) \ge \mathrm{Re}\, g(0) \cdot (1 - \|w_0\|)/(1 + \|w_0\|)$.
3. **Uniform Möbius lower bound via Zorn minimal disc-invariant compactum**
   (`exists_uniform_mobius_lower_bound`): if $B$ never vanishes on $X_{\mathrm{triv}}$, then
   there exist $R_0 \in (0, 1)$ and $c_0 > 0$ such that every $z \in B(0, 1)$ admits
   $w \in B(0, 1)$ with $\|w\| \le R_0$ and $\|B(\sigma_z(w))\| \ge c_0$.
4. **Converse CNBP characterization**
   (`isCarlesonNewmanBlaschke_of_forall_trivialGleasonLocus_ne_zero`,
   `Complex.hoffmanGuilloryIzuchiSarason_trivialPart_cnbp_proof`):
   factoring $B = B_0 \cdot S$, the Cayley–Schwarz Harnack inequality shows $S$ is a unit (hence
   a unimodular constant), and Harnack comparison yields a uniform Carleson bound on the zeros of
   $B_0$, whence `Complex.isCarlesonNewmanBlaschke_of_carleson_bound` concludes
   `IsCarlesonNewmanBlaschke B`.
-/

@[expose] public section

open Set Metric Filter WeakDual MeasureTheory
open scoped ComplexConjugate Topology

namespace Complex

/-! ### 1. Inner units and Cayley–Schwarz Harnack inequality -/

section InnerUnitsAndHarnack

private lemma isUnit_inner_eq_algebraMap_circle {S : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hS : IsInnerElement S) (hunit : IsUnit S) :
    ∃ u : Circle, S = algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) := by
  have hout : IsOuterElement S := isOuterElement_of_isUnit hunit
  have hlog_ae : ∀ᵐ t : UnitAddCircle ∂volume, Real.log ‖radialBoundaryValue S t‖ = 0 := by
    filter_upwards [hS.2] with t ⟨L, hL, hnorm⟩
    rw [hL.radialBoundaryValue_eq, hnorm, Real.log_one]
  have hlog0 : Real.log ‖S.1 ⟨0, mem_ball_self zero_lt_one⟩‖ = 0 := by
    rw [hout.2.2.2.2, MeasureTheory.integral_eq_zero_of_ae hlog_ae]
  have hnorm0 : ‖S.1 ⟨0, mem_ball_self zero_lt_one⟩‖ = 1 := by
    rw [← Real.exp_log (norm_pos_iff.mpr (hout.1 ⟨0, mem_ball_self zero_lt_one⟩)), hlog0,
      Real.exp_zero]
  have hmax : IsMaxOn (norm ∘ bcfZeroExtend S.1) (ball (0 : ℂ) 1) 0 := by
    intro z hz
    change ‖bcfZeroExtend S.1 z‖ ≤ ‖bcfZeroExtend S.1 0‖
    rw [bcfZeroExtend_of_mem S.1 hz, bcfZeroExtend_of_mem S.1 (mem_ball_self zero_lt_one), hnorm0]
    exact (BoundedContinuousFunction.norm_coe_le_norm S.1 ⟨z, hz⟩).trans hS.1
  have heqOn := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball (isBoundedHolomorphicOn_bcfZeroExtend S).1
    (mem_ball_self zero_lt_one) hmax
  let u : Circle := ⟨S.1 ⟨0, mem_ball_self zero_lt_one⟩, mem_sphere_zero_iff_norm.mpr hnorm0⟩
  refine ⟨u, ?_⟩
  apply Subtype.ext; ext z
  have hz_eq := heqOn z.2
  rw [bcfZeroExtend_of_mem S.1 z.2, Function.const_apply,
    bcfZeroExtend_of_mem S.1 (mem_ball_self zero_lt_one)] at hz_eq
  simpa [u, Algebra.algebraMap_eq_smul_one] using hz_eq

private lemma cayley_schwarz_harnack {g : ℂ → ℂ}
    (hg_hol : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_pos : ∀ w ∈ ball (0 : ℂ) 1, 0 < (g w).re)
    {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1) :
    (g 0).re * (1 - ‖w₀‖) / (1 + ‖w₀‖) ≤ (g w₀).re := by
  set a : ℝ := (g 0).re
  have ha_pos : 0 < a := hg_pos 0 (mem_ball_self zero_lt_one)
  let g₁ : ℂ → ℂ := fun w ↦ g w - ((g 0).im : ℂ) * Complex.I
  have hg₁_hol : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) := hg_hol.sub (differentiableOn_const _)
  have hg₁_re : ∀ w, (g₁ w).re = (g w).re := fun w ↦ by simp [g₁]
  have hg₁_0 : g₁ 0 = (a : ℂ) := by apply Complex.ext <;> simp [g₁, a]
  have hden_ne : ∀ w ∈ ball (0 : ℂ) 1, g₁ w + (a : ℂ) ≠ 0 := by
    intro w hw h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re, hg₁_re] at hre
    linarith [hg_pos w hw]
  let h : ℂ → ℂ := fun w ↦ (g₁ w - (a : ℂ)) / (g₁ w + (a : ℂ))
  have hh_hol : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    (hg₁_hol.sub (differentiableOn_const _)).div (hg₁_hol.add (differentiableOn_const _)) hden_ne
  have hh_0 : h 0 = 0 := by simp [h, hg₁_0]
  have hsq_diff : ∀ w : ℂ, ‖g₁ w + (a : ℂ)‖ ^ 2 - ‖g₁ w - (a : ℂ)‖ ^ 2 = 4 * a * (g w).re := by
    intro w
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, add_zero, sub_zero, hg₁_re]
    ring
  have hh_lt : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ < 1 := by
    intro w hw
    have hpos_d : 0 < ‖g₁ w + (a : ℂ)‖ := norm_pos_iff.mpr (hden_ne w hw)
    dsimp only [h]
    rw [norm_div, div_lt_one hpos_d]
    have h4 : 0 < 4 * a * (g w).re := mul_pos (mul_pos (by norm_num) ha_pos) (hg_pos w hw)
    nlinarith [hsq_diff w, norm_nonneg (g₁ w - (a : ℂ))]
  have hschwarz : ‖h w₀‖ ≤ ‖w₀‖ :=
    Complex.norm_le_norm_of_mapsTo_ball hh_hol
      (fun w hw ↦ mem_closedBall_zero_iff.mpr (hh_lt w hw).le) hh_0 (mem_ball_zero_iff.mp hw₀)
  have hden0_pos : 0 < ‖g₁ w₀ + (a : ℂ)‖ := norm_pos_iff.mpr (hden_ne w₀ hw₀)
  have h1sub_h : 1 - h w₀ = (2 * (a : ℂ)) / (g₁ w₀ + (a : ℂ)) := by
    dsimp only [h]
    rw [one_sub_div (hden_ne w₀ hw₀)]
    congr 1; ring
  have hnorm_1sub : ‖1 - h w₀‖ = 2 * a / ‖g₁ w₀ + (a : ℂ)‖ := by
    rw [h1sub_h, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg ha_pos.le]
  have h1sub_sq : 1 - ‖h w₀‖ ^ 2 = 4 * a * (g w₀).re / ‖g₁ w₀ + (a : ℂ)‖ ^ 2 := by
    dsimp only [h]
    rw [norm_div, div_pow, one_sub_div (pow_ne_zero 2 hden0_pos.ne'), hsq_diff w₀]
  have h1sub_le : ‖1 - h w₀‖ ≤ 1 + ‖h w₀‖ := by
    have h1 := norm_sub_le (1 : ℂ) (h w₀)
    rwa [norm_one] at h1
  have h1sub_pos : 0 < ‖1 - h w₀‖ := by rw [hnorm_1sub]; positivity
  have hre_eq : (g w₀).re = a * (1 - ‖h w₀‖ ^ 2) / ‖1 - h w₀‖ ^ 2 := by
    rw [h1sub_sq, hnorm_1sub]
    field_simp [hden0_pos.ne', ha_pos.ne']
    ring
  have hhw₀_lt : ‖h w₀‖ < 1 := hh_lt w₀ hw₀
  have hstep1 : a * (1 - ‖h w₀‖) / (1 + ‖h w₀‖) ≤ (g w₀).re := by
    rw [hre_eq]
    have h1 : a * (1 - ‖h w₀‖ ^ 2) / (1 + ‖h w₀‖) ^ 2 ≤
        a * (1 - ‖h w₀‖ ^ 2) / ‖1 - h w₀‖ ^ 2 :=
      div_le_div_of_nonneg_left
        (mul_nonneg ha_pos.le (by nlinarith [norm_nonneg (h w₀)]))
        (pow_pos h1sub_pos 2)
        (pow_le_pow_left₀ h1sub_pos.le h1sub_le 2)
    have h2 : a * (1 - ‖h w₀‖) / (1 + ‖h w₀‖) = a * (1 - ‖h w₀‖ ^ 2) / (1 + ‖h w₀‖) ^ 2 := by
      have hpos1 : (0 : ℝ) < 1 + ‖h w₀‖ := by linarith [norm_nonneg (h w₀)]
      field_simp [hpos1.ne']
      ring
    linarith
  have hstep2 : a * (1 - ‖w₀‖) / (1 + ‖w₀‖) ≤ a * (1 - ‖h w₀‖) / (1 + ‖h w₀‖) := by
    have hpos_w : (0 : ℝ) < 1 + ‖w₀‖ := by linarith [norm_nonneg w₀]
    have hpos_h : (0 : ℝ) < 1 + ‖h w₀‖ := by linarith [norm_nonneg (h w₀)]
    rw [div_le_div_iff₀ hpos_w hpos_h]
    nlinarith
  exact hstep2.trans hstep1

end InnerUnitsAndHarnack

/-! ### 2. Uniform Möbius lower bound via Zorn minimal disc-invariant compactum -/

section ZornMinimalDiscCompactum

private lemma exists_ultrafilter_tendsto_of_mem_closure {ι : Type*}
    {f : ι → characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    {φ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))}
    (hφ : φ ∈ closure (Set.range f)) :
    ∃ V : Ultrafilter ι, Tendsto f (V : Filter ι) (𝓝 φ) := by
  have hne : Filter.NeBot (Filter.comap f (𝓝 φ)) := by
    rw [Filter.comap_neBot_iff]
    intro s hs
    obtain ⟨_, hxs, ⟨i, rfl⟩⟩ := mem_closure_iff_nhds.mp hφ s hs
    exact ⟨i, hxs⟩
  exact ⟨Ultrafilter.of (Filter.comap f (𝓝 φ)),
    (Filter.map_mono (Ultrafilter.of_le _)).trans Filter.tendsto_comap⟩

private lemma exists_uniform_mobius_lower_bound
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB_triv : ∀ φ ∈ trivialGleasonLocus, φ B ≠ 0) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ z : ball (0 : ℂ) 1, ∃ w : ball (0 : ℂ) 1,
        ‖w.1‖ ≤ R₀ ∧ c₀ ≤ ‖B.1 ⟨hMobius z.1 w.1, hMobius_mem_ball z.2 w.2⟩‖ := by
  classical
  by_contra hno
  have hbad : ∀ n : ℕ, ∃ z : ball (0 : ℂ) 1, ∀ w : ball (0 : ℂ) 1,
      ‖w.1‖ ≤ 1 - 1 / ((n : ℝ) + 2) →
        ‖B.1 ⟨hMobius z.1 w.1, hMobius_mem_ball z.2 w.2⟩‖ < 1 / ((n : ℝ) + 2) := by
    intro n
    have hden_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hR0 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      rw [sub_pos, div_lt_one hden_pos]; linarith
    have hR1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      linarith [div_pos one_pos hden_pos]
    have hc0 : 0 < 1 / ((n : ℝ) + 2) := div_pos one_pos hden_pos
    by_contra hall
    apply hno
    refine ⟨1 - 1 / ((n : ℝ) + 2), hR0, hR1, 1 / ((n : ℝ) + 2), hc0, fun z ↦ ?_⟩
    by_contra hnone
    exact hall ⟨z, fun w hw ↦ not_le.mp fun hge ↦ hnone ⟨w, hw, hge⟩⟩
  choose z hz_small using hbad
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU_le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let L : ball (0 : ℂ) 1 → characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) := hoffmanDisc U z
  -- Step 1: `L w B = 0` for every `w ∈ ball 0 1`.
  have hL_van : ∀ w : ball (0 : ℂ) 1, L w B = 0 := by
    intro w
    have hw1 : ‖w.1‖ < 1 := mem_ball_zero_iff.mp w.2
    have h1w : 0 < 1 - ‖w.1‖ := sub_pos.mpr hw1
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have ht : Tendsto (fun n : ℕ ↦ ‖B.1 ⟨hMobius (z n).1 w.1, hMobius_mem_ball (z n).2 w.2⟩‖)
        (U : Filter ℕ) (𝓝 ‖L w B‖) :=
      continuous_norm.continuousAt.tendsto.comp (tendsto_ultrafilterCharacter_apply U _ B)
    refine le_of_tendsto ht ?_
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / (1 - ‖w.1‖))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ε)
    refine hU_le (Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩)
    have hn1 : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left N₁ N₂).trans hn)
    have hn2 : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hn)
    have hden_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1_lt : 1 / ((n : ℝ) + 2) < 1 - ‖w.1‖ := by
      rw [div_lt_iff₀ hden_pos]
      have h1 : 1 < (N₁ : ℝ) * (1 - ‖w.1‖) := (div_lt_iff₀ h1w).mp hN₁
      nlinarith
    have h2_lt : 1 / ((n : ℝ) + 2) < ε := by
      rw [div_lt_iff₀ hden_pos]
      have h1 : 1 < (N₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₂
      nlinarith
    exact (hz_small n w (by linarith)).le.trans h2_lt.le
  -- Step 2: Compact set `K = closure (Set.range L)` on which `B` vanishes identically.
  let K : Set (characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) := closure (Set.range L)
  have hK_closed : IsClosed K := isClosed_closure
  have hK_ne : K.Nonempty := ⟨L ⟨0, mem_ball_self zero_lt_one⟩, subset_closure ⟨_, rfl⟩⟩
  have hK_van : ∀ χ ∈ K, χ B = 0 := by
    have hcl : IsClosed {χ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) | χ B = 0} :=
      isClosed_eq ((WeakDual.eval_continuous B).comp continuous_subtype_val) continuous_const
    have hsub : Set.range L ⊆ {χ | χ B = 0} := by rintro _ ⟨w, rfl⟩; exact hL_van w
    exact closure_minimal hsub hcl
  -- Step 3: For each `χ ∈ K`, choose an approximating ultrafilter `V χ` of `L` and define `γ χ`.
  let V : ∀ χ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)),
      χ ∈ K → Ultrafilter (ball (0 : ℂ) 1) := fun χ hχ ↦
    Classical.choose (exists_ultrafilter_tendsto_of_mem_closure hχ)
  have hV_tend : ∀ χ (hχ : χ ∈ K), Tendsto L (V χ hχ : Filter (ball (0 : ℂ) 1)) (𝓝 χ) := fun χ hχ ↦
    Classical.choose_spec (exists_ultrafilter_tendsto_of_mem_closure hχ)
  let γ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) → ball (0 : ℂ) 1 →
      characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) := fun χ u ↦
    if hχ : χ ∈ K then
      ultrafilterCharacter (V χ hχ) fun v ↦ L ⟨hMobius v.1 u.1, hMobius_mem_ball v.2 u.2⟩
    else χ
  have hγ_zero : ∀ χ (hχ : χ ∈ K), γ χ ⟨0, mem_ball_self zero_lt_one⟩ = χ := by
    intro χ hχ
    simp only [γ, hχ, ↓reduceDIte]
    refine ultrafilterCharacter_eq_of_tendsto (V χ hχ) ?_
    have heq : (fun v : ball (0 : ℂ) 1 ↦
        L ⟨hMobius v.1 0, hMobius_mem_ball v.2 (mem_ball_self zero_lt_one)⟩) = L := by
      ext v; congr 1; apply Subtype.ext; simp
    rw [heq]; exact hV_tend χ hχ
  have hγ_mem_K : ∀ χ (hχ : χ ∈ K), ∀ u : ball (0 : ℂ) 1, γ χ u ∈ K := by
    intro χ hχ u
    simp only [γ, hχ, ↓reduceDIte]
    exact ultrafilterCharacter_mem_of_isClosed (V χ hχ) hK_closed
      (Eventually.of_forall fun v ↦ subset_closure ⟨_, rfl⟩)
  let γMap : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) →
      HInftyBanachAlg (ball (0 : ℂ) 1) → ℂ → ℂ := fun χ f u ↦
    if hu : u ∈ ball (0 : ℂ) 1 then γ χ ⟨u, hu⟩ f else 0
  have hγMap_hol : ∀ χ (hχ : χ ∈ K) (f : HInftyBanachAlg (ball (0 : ℂ) 1)),
      DifferentiableOn ℂ (γMap χ f) (ball (0 : ℂ) 1) := by
    intro χ hχ f
    let g : ball (0 : ℂ) 1 → ℂ → ℂ := fun v u ↦ hoffmanDiscMap U z f (hMobius v.1 u)
    have hg_hol : ∀ v : ball (0 : ℂ) 1, DifferentiableOn ℂ (g v) (ball (0 : ℂ) 1) := fun v ↦
      (hoffmanDiscMap_holomorphic_and_deriv U z f).1.comp
        (differentiableOn_discMobius (mem_ball_zero_iff.mp v.2))
        (fun u hu ↦ hMobius_mem_ball v.2 hu)
    have hg_le : ∀ v : ball (0 : ℂ) 1, ∀ u ∈ ball (0 : ℂ) 1, ‖g v u‖ ≤ ‖f‖ := fun v u hu ↦
      (hoffmanDiscMap_holomorphic_and_deriv U z f).2.1 _ (hMobius_mem_ball v.2 hu)
    obtain ⟨_, hhol, _, _⟩ := montel_ultrafilter_holomorphic_and_deriv (V χ hχ) g hg_hol hg_le
    refine hhol.congr fun u hu ↦ ?_
    simp only [γMap, hu, ↓reduceDIte, γ, hχ, ultrafilterCharacter_apply]
    congr 1; ext v
    dsimp only [g, L]
    exact (hoffmanDiscMap_of_mem U z f (hMobius_mem_ball v.2 hu)).symm
  -- Step 4: Every disc `γ χ` (`χ ∈ K`) is non-constant on `ball 0 1`.
  have hγ_nonconst : ∀ χ (hχ : χ ∈ K), ∃ u : ball (0 : ℂ) 1, γ χ u ≠ χ := by
    intro χ hχ
    have hχ_notTriv : χ ∉ trivialGleasonLocus := fun htriv ↦ hB_triv χ htriv (hK_van χ hχ)
    obtain ⟨b, hb_int, hb_zero, hχb⟩ := exists_interpolatingBlaschkeElement_apply_eq_zero hχ_notTriv
    obtain ⟨η, c, hη_pos, hc_pos, hderiv_lb⟩ :=
      exists_deriv_lower_bound_of_isInterpolatingBlaschkeElement hb_int hb_zero
    let g : ball (0 : ℂ) 1 → ℂ → ℂ := fun v u ↦ hoffmanDiscMap U z b (hMobius v.1 u)
    have hg_hol : ∀ v : ball (0 : ℂ) 1, DifferentiableOn ℂ (g v) (ball (0 : ℂ) 1) := fun v ↦
      (hoffmanDiscMap_holomorphic_and_deriv U z b).1.comp
        (differentiableOn_discMobius (mem_ball_zero_iff.mp v.2))
        (fun u hu ↦ hMobius_mem_ball v.2 hu)
    have hg_le : ∀ v : ball (0 : ℂ) 1, ∀ u ∈ ball (0 : ℂ) 1, ‖g v u‖ ≤ ‖b‖ := fun v u hu ↦
      (hoffmanDiscMap_holomorphic_and_deriv U z b).2.1 _ (hMobius_mem_ball v.2 hu)
    -- Sub-step 4a: For each `v` with `‖L v b‖ < η`, `‖deriv (g v) 0‖ ≥ c`.
    have hgv_deriv_ge : ∀ v : ball (0 : ℂ) 1, ‖L v b‖ < η → c ≤ ‖deriv (g v) 0‖ := by
      intro v hv_lt
      let fn : ℕ → ℂ → ℂ := fun n u ↦ bcfZeroExtend b.1 (hMobius (z n).1 (hMobius v.1 u))
      have hfn_hol : ∀ n, DifferentiableOn ℂ (fn n) (ball (0 : ℂ) 1) := fun n ↦
        (isBoundedHolomorphicOn_bcfZeroExtend b).1.comp
          ((differentiableOn_discMobius (mem_ball_zero_iff.mp (z n).2)).comp
            (differentiableOn_discMobius (mem_ball_zero_iff.mp v.2))
            (fun u hu ↦ hMobius_mem_ball v.2 hu))
          (fun u hu ↦ hMobius_mem_ball (z n).2 (hMobius_mem_ball v.2 hu))
      have hfn_le : ∀ n, ∀ u ∈ ball (0 : ℂ) 1, ‖fn n u‖ ≤ ‖b‖ := fun n u _ ↦
        norm_bcfZeroExtend_le_norm b _
      obtain ⟨_, _, _, hfn_deriv⟩ := montel_ultrafilter_holomorphic_and_deriv U fn hfn_hol hfn_le
      have hgv_eqOn : EqOn (g v) (fun u ↦ limUnder (U : Filter ℕ) (fun n ↦ fn n u))
          (ball (0 : ℂ) 1) := by
        intro u hu
        dsimp only [g]
        rw [hoffmanDiscMap_of_mem U z b (hMobius_mem_ball v.2 hu), hoffmanDisc_def,
          ultrafilterCharacter_apply]
        congr 1; ext n
        dsimp only [fn]
        rw [evalCharacter_apply,
          bcfZeroExtend_of_mem b.1 (hMobius_mem_ball (z n).2 (hMobius_mem_ball v.2 hu))]
      have hderiv_eq : deriv (g v) 0 =
          deriv (fun u ↦ limUnder (U : Filter ℕ) (fun n ↦ fn n u)) 0 :=
        Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hgv_eqOn)
      have hderiv_fn : ∀ n, ‖deriv (fn n) 0‖ =
          (1 - ‖hMobius (z n).1 v.1‖ ^ 2) *
            ‖deriv (bcfZeroExtend b.1) (hMobius (z n).1 v.1)‖ := by
        intro n
        set ζ : ℂ := hMobius (z n).1 v.1
        have hζ_mem : ζ ∈ ball (0 : ℂ) 1 := hMobius_mem_ball (z n).2 v.2
        have hdb : DifferentiableAt ℂ (bcfZeroExtend b.1) ζ :=
          (isBoundedHolomorphicOn_bcfZeroExtend b).1.differentiableAt (isOpen_ball.mem_nhds hζ_mem)
        have hd_comp_mob : DifferentiableAt ℂ (fun u ↦ hMobius (z n).1 (hMobius v.1 u)) 0 :=
          ((differentiableOn_discMobius (mem_ball_zero_iff.mp (z n).2)).comp
            (differentiableOn_discMobius (mem_ball_zero_iff.mp v.2))
            (fun u hu ↦ hMobius_mem_ball v.2 hu)).differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
        have hmob0 : hMobius (z n).1 (hMobius v.1 0) = ζ := by simp [ζ]
        have hdb' : HasDerivAt (bcfZeroExtend b.1) (deriv (bcfZeroExtend b.1) ζ)
            (hMobius (z n).1 (hMobius v.1 0)) := by
          rw [hmob0]; exact hdb.hasDerivAt
        have hcomp := HasDerivAt.comp (0 : ℂ) hdb' hd_comp_mob.hasDerivAt
        have hfn_eq : deriv (fn n) 0 =
            deriv (bcfZeroExtend b.1) ζ *
              deriv (fun u ↦ hMobius (z n).1 (hMobius v.1 u)) 0 := by
          change deriv (bcfZeroExtend b.1 ∘ fun u ↦ hMobius (z n).1 (hMobius v.1 u)) 0 = _
          exact hcomp.deriv
        rw [hfn_eq, norm_mul,
          norm_deriv_comp_discMobius_zero (mem_ball_zero_iff.mp (z n).2)
            (mem_ball_zero_iff.mp v.2), mul_comm]
      have hev_lt : ∀ᶠ n in (U : Filter ℕ),
          ‖b.1 ⟨hMobius (z n).1 v.1, hMobius_mem_ball (z n).2 v.2⟩‖ < η := by
        have ht : Tendsto (fun n ↦ ‖b.1 ⟨hMobius (z n).1 v.1, hMobius_mem_ball (z n).2 v.2⟩‖)
            (U : Filter ℕ) (𝓝 ‖L v b‖) :=
          continuous_norm.continuousAt.tendsto.comp (tendsto_ultrafilterCharacter_apply U _ b)
        exact ht.eventually (gt_mem_nhds hv_lt)
      have ht_norm : Tendsto (fun n ↦ ‖deriv (fn n) 0‖) (U : Filter ℕ) (𝓝 ‖deriv (g v) 0‖) := by
        rw [hderiv_eq]
        exact continuous_norm.continuousAt.tendsto.comp (hfn_deriv 0 (mem_ball_self zero_lt_one))
      refine ge_of_tendsto ht_norm ?_
      filter_upwards [hev_lt] with n hn
      rw [hderiv_fn n]
      exact hderiv_lb ⟨hMobius (z n).1 v.1, hMobius_mem_ball (z n).2 v.2⟩ hn
    -- Sub-step 4b: Pass to the limit along `V χ hχ` to get `‖deriv (γMap χ b) 0‖ ≥ c > 0`.
    obtain ⟨_, _, _, hg_deriv⟩ := montel_ultrafilter_holomorphic_and_deriv (V χ hχ) g hg_hol hg_le
    have hγ_eqOn : EqOn (γMap χ b)
        (fun u ↦ limUnder (V χ hχ : Filter (ball (0 : ℂ) 1)) (fun v ↦ g v u)) (ball (0 : ℂ) 1) := by
      intro u hu
      simp only [γMap, hu, ↓reduceDIte, γ, hχ, ultrafilterCharacter_apply]
      congr 1; ext v
      dsimp only [g, L]
      exact (hoffmanDiscMap_of_mem U z b (hMobius_mem_ball v.2 hu)).symm
    have hderiv0_eq : deriv (γMap χ b) 0 =
        deriv (fun u ↦ limUnder (V χ hχ : Filter (ball (0 : ℂ) 1)) (fun v ↦ g v u)) 0 :=
      Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hγ_eqOn)
    have hev_v : ∀ᶠ v in (V χ hχ : Filter (ball (0 : ℂ) 1)), ‖L v b‖ < η := by
      have ht : Tendsto (fun v : ball (0 : ℂ) 1 ↦ ‖L v b‖)
          (V χ hχ : Filter (ball (0 : ℂ) 1)) (𝓝 ‖χ b‖) :=
        continuous_norm.continuousAt.tendsto.comp
          (((WeakDual.eval_continuous b).comp continuous_subtype_val).continuousAt.tendsto.comp
            (hV_tend χ hχ))
      rw [hχb, norm_zero] at ht
      exact ht.eventually (gt_mem_nhds hη_pos)
    have hd_ge : c ≤ ‖deriv (γMap χ b) 0‖ := by
      rw [hderiv0_eq]
      refine ge_of_tendsto
        (continuous_norm.continuousAt.tendsto.comp (hg_deriv 0 (mem_ball_self zero_lt_one))) ?_
      filter_upwards [hev_v] with v hv
      exact hgv_deriv_ge v hv
    by_contra hall_eq
    have hconst : γMap χ b =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ χ b := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with u hu
      simp only [γMap, hu, ↓reduceDIte]
      have hgu : γ χ ⟨u, hu⟩ = χ := by
        by_contra hne; exact hall_eq ⟨⟨u, hu⟩, hne⟩
      rw [hgu]
    have hd0 : deriv (γMap χ b) 0 = 0 := by rw [hconst.deriv_eq, deriv_const]
    rw [hd0, norm_zero] at hd_ge
    linarith
  -- Step 5: Zorn's lemma on nonempty closed `γ`-invariant subsets of `K`.
  let ℱ : Set (Set (characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)))) :=
    {P | P ⊆ K ∧ P.Nonempty ∧ IsClosed P ∧ ∀ χ ∈ P, ∀ u : ball (0 : ℂ) 1, γ χ u ∈ P}
  have hK_mem_ℱ : K ∈ ℱ := ⟨Subset.rfl, hK_ne, hK_closed, fun χ hχ u ↦ hγ_mem_K χ hχ u⟩
  have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ ℱ, ∀ P ∈ c, lb ⊆ P := by
    intro c hc hch hc_ne
    obtain ⟨P₁, hP₁c⟩ := hc_ne
    have hsub_K : ⋂₀ c ⊆ K := (Set.sInter_subset_of_mem hP₁c).trans (hc hP₁c).1
    have hcl : IsClosed (⋂₀ c) := isClosed_sInter fun P hP ↦ (hc hP).2.2.1
    have hdir : DirectedOn (· ⊇ ·) c := by
      intro A hA B hB
      rcases hch.total hA hB with hAB | hBA
      · exact ⟨A, hA, Subset.rfl, hAB⟩
      · exact ⟨B, hB, hBA, Subset.rfl⟩
    have hne_sInter : (⋂₀ c).Nonempty :=
      @IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed _ _ c ⟨⟨P₁, hP₁c⟩⟩
        hdir (fun P hP ↦ (hc hP).2.1) (fun P hP ↦ (hc hP).2.2.1.isCompact)
        (fun P hP ↦ (hc hP).2.2.1)
    have hinv : ∀ χ ∈ ⋂₀ c, ∀ u : ball (0 : ℂ) 1, γ χ u ∈ ⋂₀ c := fun χ hχ u P hPc ↦
      (hc hPc).2.2.2 χ (hχ P hPc) u
    exact ⟨⋂₀ c, ⟨hsub_K, hne_sInter, hcl, hinv⟩, fun P hP ↦ Set.sInter_subset_of_mem hP⟩
  obtain ⟨P₀, _, hP₀_min⟩ := zorn_superset_nonempty ℱ hchain K hK_mem_ℱ
  have hP₀_mem : P₀ ∈ ℱ := hP₀_min.prop
  obtain ⟨hP₀_K, hP₀_ne, hP₀_closed, hP₀_inv⟩ := hP₀_mem
  obtain ⟨ψ₀, hψ₀P₀⟩ := hP₀_ne
  -- Step 6: Minimality + MMP forces `P₀ = {ψ₀}`, contradicting `hγ_nonconst`.
  have hP₀_single : ∀ χ ∈ P₀, χ = ψ₀ := by
    intro χ hχP₀
    ext f
    have hcont_norm : ContinuousOn
        (fun ξ : characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) ↦ ‖ξ f‖) P₀ :=
      (continuous_norm.comp ((WeakDual.eval_continuous f).comp continuous_subtype_val)).continuousOn
    obtain ⟨ψ₁, hψ₁P₀, hmax⟩ := hP₀_closed.isCompact.exists_isMaxOn ⟨ψ₀, hψ₀P₀⟩ hcont_norm
    let Q : Set (characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) :=
      {ξ ∈ P₀ | ξ f = ψ₁ f}
    have hQ_sub : Q ⊆ P₀ := fun _ h ↦ h.1
    have hQ_mem : Q ∈ ℱ := by
      refine ⟨hQ_sub.trans hP₀_K, ⟨ψ₁, hψ₁P₀, rfl⟩,
        hP₀_closed.inter (isClosed_eq ((WeakDual.eval_continuous f).comp continuous_subtype_val)
          continuous_const), fun ξ hξQ u ↦ ⟨hP₀_inv ξ hξQ.1 u, ?_⟩⟩
      have hξK : ξ ∈ K := hP₀_K hξQ.1
      have hmax_u : IsMaxOn (norm ∘ γMap ξ f) (ball (0 : ℂ) 1) 0 := by
        intro w hw
        change ‖γMap ξ f w‖ ≤ ‖γMap ξ f 0‖
        simp only [γMap, hw, mem_ball_self zero_lt_one, ↓reduceDIte, hγ_zero ξ hξK, hξQ.2]
        exact hmax (hP₀_inv ξ hξQ.1 ⟨w, hw⟩)
      have heqOn := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball (hγMap_hol ξ hξK f)
        (mem_ball_self zero_lt_one) hmax_u
      have hu_eq := heqOn u.2
      simp only [γMap, u.2, mem_ball_self zero_lt_one, ↓reduceDIte, Function.const_apply,
        hγ_zero ξ hξK, hξQ.2] at hu_eq
      exact hu_eq
    have hQ_eq : Q = P₀ := hP₀_min.eq_of_le hQ_mem hQ_sub
    have hχQ : χ ∈ Q := hQ_eq ▸ hχP₀
    have hψ₀Q : ψ₀ ∈ Q := hQ_eq ▸ hψ₀P₀
    exact hχQ.2.trans hψ₀Q.2.symm
  obtain ⟨u, hu_ne⟩ := hγ_nonconst ψ₀ (hP₀_K hψ₀P₀)
  exact hu_ne (hP₀_single (γ ψ₀ u) (hP₀_inv ψ₀ hψ₀P₀ u))

end ZornMinimalDiscCompactum

/-! ### 3. Converse CNBP characterization and main theorem -/

section ConverseCNBP

private lemma isCarlesonNewmanBlaschke_of_forall_trivialGleasonLocus_ne_zero
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsInnerElement B)
    (hB_triv : ∀ φ ∈ trivialGleasonLocus, φ B ≠ 0) :
    IsCarlesonNewmanBlaschke B := by
  have hB_ne : B ≠ 0 := fun h0 ↦ not_isInnerElement_zero (h0 ▸ hB)
  obtain ⟨B₀, S, hB₀, hBS, hSnz, hS_le, hS_inner_imp⟩ := exists_blaschke_mul_nonvanishing hB_ne
  have hS_inner : IsInnerElement S := hS_inner_imp hB
  obtain ⟨R₀, hR₀_pos, hR₀_lt1, c₀, hc₀_pos, hmob⟩ := exists_uniform_mobius_lower_bound hB_triv
  have hB_le_S : ∀ ζ : ball (0 : ℂ) 1, ‖B.1 ζ‖ ≤ ‖S.1 ζ‖ := fun ζ ↦ by
    have h1 : B.1 ζ = B₀.1 ζ * S.1 ζ :=
      congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.1 ζ) hBS
    rw [h1, norm_mul]
    have hB₀_le1 : ‖B₀.1 ζ‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_coe_le_norm B₀.1 ζ).trans hB₀.norm_le_one
    nlinarith [norm_nonneg (S.1 ζ)]
  -- Step 1: Show `S` is uniformly bounded below on `ball 0 1` via Cayley–Schwarz Harnack.
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace (nonempty_ball.mpr zero_lt_one)
    exact SimplyConnectedSpace.ofContractible _
  have h0_notMem : (0 : ℂ) ∉ bcfZeroExtend S.1 '' ball (0 : ℂ) 1 := by
    rintro ⟨w, hw, h0⟩
    rw [bcfZeroExtend_of_mem S.1 hw] at h0
    exact hSnz ⟨w, hw⟩ h0
  obtain ⟨L, hL_hol, hL_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    (isBoundedHolomorphicOn_bcfZeroExtend S).1 h0_notMem
  have hL_re_eq : ∀ w : ball (0 : ℂ) 1, (L w.1).re = Real.log ‖S.1 w‖ := fun w ↦ by
    have h1 : Complex.exp (L w.1) = S.1 w := by
      have := hL_exp w.2; simpa [bcfZeroExtend_of_mem S.1 w.2] using this
    have h2 : Real.exp (L w.1).re = ‖S.1 w‖ := by rw [← h1, Complex.norm_exp]
    rw [← h2, Real.log_exp]
  have hL_re_nonpos : ∀ w : ball (0 : ℂ) 1, (L w.1).re ≤ 0 := fun w ↦ by
    rw [hL_re_eq w]
    exact Real.log_nonpos (norm_nonneg _)
      ((BoundedContinuousFunction.norm_coe_le_norm S.1 w).trans hS_inner.1)
  have hS_lb : ∀ z : ball (0 : ℂ) 1,
      Real.exp (((1 + R₀) / (1 - R₀)) * Real.log c₀) ≤ ‖S.1 z‖ := by
    intro z
    obtain ⟨w₀, hw₀_le, hBw₀⟩ := hmob z
    let ζ : ball (0 : ℂ) 1 := ⟨hMobius z.1 w₀.1, hMobius_mem_ball z.2 w₀.2⟩
    have hSζ : c₀ ≤ ‖S.1 ζ‖ := hBw₀.trans (hB_le_S ζ)
    have hlog_neg_le : -(Real.log ‖S.1 z‖) * (1 - R₀) / (1 + R₀) ≤ -(Real.log c₀) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let g : ℂ → ℂ := fun w ↦ -L (hMobius z.1 w) + (ε : ℂ)
      have hg_hol : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
        (hL_hol.comp (differentiableOn_discMobius (mem_ball_zero_iff.mp z.2))
          (fun w hw ↦ hMobius_mem_ball z.2 hw)).neg.add (differentiableOn_const _)
      have hg_pos : ∀ w ∈ ball (0 : ℂ) 1, 0 < (g w).re := fun w hw ↦ by
        simp only [g, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
        linarith [hL_re_nonpos ⟨hMobius z.1 w, hMobius_mem_ball z.2 hw⟩]
      have hharn := cayley_schwarz_harnack hg_hol hg_pos w₀.2
      have hg0_re : (g 0).re = -Real.log ‖S.1 z‖ + ε := by
        simp only [g, discMobius_zero_right, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
        rw [hL_re_eq z]
      have hgw₀_re : (g w₀.1).re = -Real.log ‖S.1 ζ‖ + ε := by
        simp only [g, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
        rw [show (L (hMobius z.1 w₀.1)).re = Real.log ‖S.1 ζ‖ from hL_re_eq ζ]
      rw [hg0_re, hgw₀_re] at hharn
      have hlog_mono : Real.log c₀ ≤ Real.log ‖S.1 ζ‖ := Real.log_le_log hc₀_pos hSζ
      have hmono_R : (-Real.log ‖S.1 z‖ + ε) * (1 - R₀) / (1 + R₀) ≤
          (-Real.log ‖S.1 z‖ + ε) * (1 - ‖w₀.1‖) / (1 + ‖w₀.1‖) := by
        have hpos1 : 0 < 1 + R₀ := by linarith
        have hpos2 : 0 < 1 + ‖w₀.1‖ := by linarith [norm_nonneg w₀.1]
        have hnn : 0 ≤ -Real.log ‖S.1 z‖ + ε := by linarith [hL_re_eq z ▸ hL_re_nonpos z]
        rw [div_le_div_iff₀ hpos1 hpos2]
        nlinarith
      have hpos1 : 0 < 1 + R₀ := by linarith
      have hdrop : (-Real.log ‖S.1 z‖) * (1 - R₀) / (1 + R₀) ≤
          (-Real.log ‖S.1 z‖ + ε) * (1 - R₀) / (1 + R₀) := by
        rw [div_le_div_iff_of_pos_right hpos1]
        nlinarith
      linarith
    have hlog_ge : ((1 + R₀) / (1 - R₀)) * Real.log c₀ ≤ Real.log ‖S.1 z‖ := by
      have h1R : 0 < 1 - R₀ := by linarith
      have h1pR : 0 < 1 + R₀ := by linarith
      rw [div_le_iff₀ h1pR] at hlog_neg_le
      rw [div_mul_eq_mul_div, div_le_iff₀ h1R]
      linarith
    calc Real.exp (((1 + R₀) / (1 - R₀)) * Real.log c₀)
        ≤ Real.exp (Real.log ‖S.1 z‖) := Real.exp_le_exp.mpr hlog_ge
      _ = ‖S.1 z‖ := Real.exp_log (norm_pos_iff.mpr (hSnz z))
  have hS_unit : IsUnit S :=
    (isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound S).mpr
      ⟨Real.exp (((1 + R₀) / (1 - R₀)) * Real.log c₀), Real.exp_pos _, hS_lb⟩
  obtain ⟨uS, hS_eq⟩ := isUnit_inner_eq_algebraMap_circle hS_inner hS_unit
  -- Step 2: Absorb the unimodular constant `uS` into `B₀` and apply Carleson's CNBP theorem.
  rcases hB₀ with ⟨u, A, hA, rfl⟩ | ⟨u, z_seq, hz_seq, rfl⟩
  · have hB_eq : B = finiteBlaschkeHInfty (u * uS) hA := by
      rw [hBS, hS_eq]
      apply Subtype.ext; ext w
      change blaschkeProduct u A w.1 * (uS : ℂ) = blaschkeProduct (u * uS) A w.1
      simp only [blaschkeProduct_def, Circle.coe_mul]
      ring
    rw [hB_eq]
    exact isCarlesonNewmanBlaschke_finiteBlaschkeHInfty (u * uS) hA
  · have hB_eq : B = blaschkeSeqHInfty (u * uS) hz_seq := by
      rw [hBS, hS_eq]
      apply Subtype.ext; ext w
      change blaschkeSeqMap u z_seq w.1 * (uS : ℂ) = blaschkeSeqMap (u * uS) z_seq w.1
      simp only [blaschkeSeqMap_def, Circle.coe_mul]
      ring
    rw [hB_eq]
    refine isCarlesonNewmanBlaschke_of_carleson_bound (u * uS) hz_seq
      (M := ((1 + R₀) / (1 - R₀)) * (2 * Real.log (1 / c₀))) fun w hw ↦ ?_
    obtain ⟨w₀, hw₀_le, hBw₀⟩ := hmob ⟨w, hw⟩
    let ζ : ball (0 : ℂ) 1 := ⟨hMobius w w₀.1, hMobius_mem_ball hw w₀.2⟩
    have hBζ_ge : c₀ ≤ ‖(blaschkeSeqHInfty (u * uS) hz_seq).1 ζ‖ := hB_eq ▸ hBw₀
    have hBζ_ne : (blaschkeSeqHInfty (u * uS) hz_seq).1 ζ ≠ 0 :=
      norm_pos_iff.mp (hc₀_pos.trans_le hBζ_ge)
    have hsum_ζ : (∑' k : ℕ, (1 - TauCeti.pseudoHyperbolicExpr ζ.1 (z_seq k) ^ 2)) ≤
        2 * Real.log (1 / c₀) := by
      have h1 := tsum_one_sub_pseudoHyperbolicExpr_sq_le_two_mul_log (u * uS) hz_seq hBζ_ne
      have hlog : Real.log (1 / ‖(blaschkeSeqHInfty (u * uS) hz_seq).1 ζ‖) ≤ Real.log (1 / c₀) :=
        Real.log_le_log (div_pos one_pos (norm_pos_iff.mpr hBζ_ne))
          (div_le_div_of_nonneg_left zero_le_one hc₀_pos hBζ_ge)
      linarith
    have hdist_ζw : TauCeti.pseudoHyperbolicExpr ζ.1 w ≤ R₀ := by
      dsimp only [ζ]
      rw [pseudoHyperbolicExpr_hMobius (mem_ball_zero_iff.mp hw) (mem_ball_zero_iff.mp w₀.2)]
      exact hw₀_le
    have hpt : ∀ k : ℕ, 1 - TauCeti.pseudoHyperbolicExpr w (z_seq k) ^ 2 ≤
        ((1 + R₀) / (1 - R₀)) * (1 - TauCeti.pseudoHyperbolicExpr ζ.1 (z_seq k) ^ 2) := fun k ↦ by
      have h1 := one_sub_pseudoHyperbolicExpr_sq_le_mul (mem_ball_zero_iff.mp (hz_seq.1 k))
        (mem_ball_zero_iff.mp ζ.2) (mem_ball_zero_iff.mp hw) hR₀_lt1 hdist_ζw
      rwa [TauCeti.pseudoHyperbolicExpr_comm (z_seq k) w,
        TauCeti.pseudoHyperbolicExpr_comm (z_seq k) ζ.1] at h1
    have hsum_w : (∑' k : ℕ, (1 - TauCeti.pseudoHyperbolicExpr w (z_seq k) ^ 2)) ≤
        ((1 + R₀) / (1 - R₀)) * ∑' k : ℕ, (1 - TauCeti.pseudoHyperbolicExpr ζ.1 (z_seq k) ^ 2) := by
      rw [← tsum_mul_left]
      exact (summable_one_sub_pseudoHyperbolicExpr_sq hz_seq hw).tsum_le_tsum hpt
        ((summable_one_sub_pseudoHyperbolicExpr_sq hz_seq ζ.2).mul_left _)
    exact hsum_w.trans (mul_le_mul_of_nonneg_left hsum_ζ (div_nonneg (by linarith) (by linarith)))

/-- Complete proof under standard Lean axioms of
`Complex.hoffmanGuilloryIzuchiSarason_trivialPart_cnbp`. -/
theorem hoffmanGuilloryIzuchiSarason_trivialPart_cnbp_proof :
    IsCompact trivialGleasonLocus ∧
      ∀ B : HInftyBanachAlg (ball (0 : ℂ) 1), IsInnerElement B →
        (IsCarlesonNewmanBlaschke B ↔ ∀ φ ∈ trivialGleasonLocus, φ B ≠ 0) :=
  ⟨isCompact_trivialGleasonLocus_pure, fun _ hB ↦
    ⟨forall_trivialGleasonLocus_ne_zero_of_isCarlesonNewmanBlaschke,
     isCarlesonNewmanBlaschke_of_forall_trivialGleasonLocus_ne_zero hB⟩⟩

end ConverseCNBP

end Complex
