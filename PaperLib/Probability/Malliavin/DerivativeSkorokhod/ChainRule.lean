module

public import PaperLib.Probability.Malliavin.DerivativeSkorokhod.Basic

import PaperLib.Probability.Malliavin.DerivativeSkorokhod.HermiteSobolev
import Mathlib.Analysis.PSeries

/-!
# Malliavin $C^1$ Chain Rule and Sobolev/Skorokhod Separation Witnesses

$C^1$ bounded-derivative chain rule on the Malliavin–Sobolev space $\mathbb{D}^{1,2}(\gamma^\iota)$,
together with explicit non-Sobolev and Skorokhod-divergence separation witnesses on
$L^2(\gamma^{\mathrm{Fin}\,1})$.

## Main declarations

- `ProbabilityTheory.memLp_comp_of_contDiff_bounded_deriv`,
  `ProbabilityTheory.memLp_deriv_comp_mul_of_contDiff_bounded_deriv`,
  `ProbabilityTheory.hasMalliavinDerivative_comp_contDiff_of_contDiff`,
  `ProbabilityTheory.HasMalliavinDerivative.comp_contDiff_bounded_deriv`: $L^2(\gamma^\iota)$
  closure and weak $C^1$ chain rule on $\mathbb{D}^{1,2}(\gamma^\iota)$ for bounded-derivative
  maps.
- `ProbabilityTheory.memℓp_inv_add_one_fin_one`, `ProbabilityTheory.malliavinNonSobolevWitness`,
  `ProbabilityTheory.gaussianHermitePiBasis_repr_malliavinNonSobolevWitness`,
  `ProbabilityTheory.not_inMalliavinSobolev_malliavinNonSobolevWitness`,
  `ProbabilityTheory.exists_inMalliavinSobolev_and_not_inMalliavinSobolev`,
  `ProbabilityTheory.exists_hasSkorokhodDivergence_and_not_hasSkorokhodDivergence`: explicit
  positive and negative witnesses separating $\mathbb{D}^{1,2}$ from $L^2$ and the range of
  `HasSkorokhodDivergence`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace ProbabilityTheory

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

section ChainRuleAndWitnesses

/-- Composition of a bounded-derivative $C^1(\mathbb{R})$ map with an $L^2(\gamma^\iota)$
observable remains in $L^2(\gamma^\iota)$. -/
theorem memLp_comp_of_contDiff_bounded_deriv {ι : Type*} [Fintype ι]
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B)
    {F : (ι → ℝ) → ℝ} (hF : MemLp F 2 γ^[ι]) : MemLp (fun x ↦ ψ (F x)) 2 γ^[ι] := by
  obtain ⟨B, hB⟩ := hB
  have hlip : LipschitzWith (Real.toNNReal (max B 0)) (fun y ↦ ψ y - ψ 0) :=
    lipschitzWith_of_nnNorm_deriv_le ((hψ.sub contDiff_const).differentiable one_ne_zero)
      fun y ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right B 0),
          Real.norm_eq_abs, deriv_sub_const]
        exact (hB y).trans (le_max_left B 0)
  exact ((hlip.comp_memLp (sub_self (ψ 0)) hF).add (memLp_const (ψ 0))).ae_eq
    (ae_of_all _ fun _ ↦ by
      dsimp only [Pi.add_apply, Function.comp_apply]; exact sub_add_cancel _ _)

/-- Pointwise product $(\psi' \circ F) G$ belongs to $L^2(\gamma^\iota)$ when $|\psi'| \le B$. -/
theorem memLp_deriv_comp_mul_of_contDiff_bounded_deriv {ι : Type*} [Fintype ι]
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B) {F G : (ι → ℝ) → ℝ}
    (hF_meas : AEStronglyMeasurable F γ^[ι]) (hG : MemLp G 2 γ^[ι]) :
    MemLp (fun x ↦ deriv ψ (F x) * G x) 2 γ^[ι] := by
  obtain ⟨B, hB⟩ := hB
  refine hG.of_le_mul (c := max B 0)
    (((hψ.continuous_deriv le_rfl).comp_aestronglyMeasurable hF_meas).mul hG.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hB (F x)).trans (le_max_left B 0)) (abs_nonneg _)

private lemma integral_toLp_mul {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} (hf : MemLp f 2 γ^[ι])
    (g : (ι → ℝ) → ℝ) :
    ∫ x, (hf.toLp f) x * g x ∂γ^[ι] = ∫ x, f x * g x ∂γ^[ι] :=
  integral_congr_ae <| hf.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]

section ChainRule
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Smooth $C^1$ chain rule for weak Malliavin derivatives when $F, \partial_i F \in
L^2(\gamma^\iota)$. -/
theorem hasMalliavinDerivative_comp_contDiff_of_contDiff {F : (ι → ℝ) → ℝ}
    (hF_diff : ContDiff ℝ 1 F) (hF_lp : MemLp F 2 γ^[ι])
    (hdF_lp : ∀ i, MemLp (coordPartial i F) 2 γ^[ι])
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B) :
    HasMalliavinDerivative
      ((memLp_comp_of_contDiff_bounded_deriv hψ hB hF_lp).toLp (fun x ↦ ψ (F x)))
      (fun i ↦ (memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
        hF_diff.continuous.aestronglyMeasurable (hdF_lp i)).toLp
        (fun x ↦ deriv ψ (F x) * coordPartial i F x)) := by
  have hψF_lp := memLp_comp_of_contDiff_bounded_deriv hψ hB hF_lp
  have hdψF_lp := fun i ↦ memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
    hF_diff.continuous.aestronglyMeasurable (hdF_lp i)
  intro u hu
  have hdF := hF_diff.differentiable one_ne_zero; have hdψ := hψ.differentiable one_ne_zero
  have hchain : ∀ i, coordPartial i (fun y ↦ ψ (F y)) =
      fun x ↦ deriv ψ (F x) * coordPartial i F x := fun i ↦ funext fun x ↦
    coordPartial_comp_of_differentiableAt i (hdψ (F x)) (hdF x)
  rw [integral_toLp_mul hψF_lp]
  refine sum_eq_integral_mul_classicalSkorokhodDiv hψF_lp hu fun i ↦ ?_
  rw [integral_toLp_mul (hdψF_lp i), show (fun x ↦ (deriv ψ (F x) * coordPartial i F x) * u i x) =
      fun x ↦ coordPartial i (fun y ↦ ψ (F y)) x * u i x from funext fun x ↦ by rw [hchain i]]
  exact integral_coordPartial_mul_eq_integral_mul_sub_coordPartial i
    (hdψ.comp hdF) ((hu i).contDiff.differentiable (by simp))
    hψF_lp (hu i).memLp_two_pi_gaussianReal (by rw [hchain i]; exact hdψF_lp i)
    ((hu i).memLp_coordPartial_two_pi_gaussianReal i) ((hu i).memLp_eval_mul_two_pi_gaussianReal i)

private lemma exists_admissible_approx_of_hasMalliavinDerivative [hι : Nonempty ι]
    {F : Lp ℝ 2 γ^[ι]} {G : ι → Lp ℝ 2 γ^[ι]} (hFG : HasMalliavinDerivative F G) :
    ∃ (fn : ℕ → (ι → ℝ) → ℝ) (hfn : ∀ n, IsAdmissibleObservable (fn n)),
      Tendsto (fun n ↦ (hfn n).memLp_two_pi_gaussianReal.toLp (fn n)) atTop (𝓝 F) ∧
      (∀ᵐ x ∂γ^[ι], Tendsto (fun n ↦ fn n x) atTop (𝓝 (F x))) ∧
      ∀ i, Tendsto (fun n ↦ ((hfn n).memLp_coordPartial_two_pi_gaussianReal i).toLp
        (coordPartial i (fn n))) atTop (𝓝 (G i)) := by
  obtain ⟨i₀⟩ := hι; have : Infinite (ι → ℕ) := Pi.infinite_of_exists_right i₀
  let B_hb := TauCeti.gaussianHermitePiBasis ℝ ι
  let e : ℕ ≃ (ι → ℕ) := (nonempty_equiv_of_countable (α := ℕ) (β := ι → ℕ)).some
  let c : (ι → ℕ) → ℝ := fun a ↦ B_hb.repr F a
  let fn0 : ℕ → (ι → ℝ) → ℝ := fun n x ↦ ∑ k ∈ Finset.range n, c (e k) * hermitePiFun (e k) x
  have hfn0_adm : ∀ n, IsAdmissibleObservable (fn0 n) := fun n ↦
    isAdmissibleObservable_finsetSum (Finset.range n) fun k _ ↦
      (isAdmissibleObservable_hermitePiFun (e k)).const_mul (c (e k))
  let Fn_lp : ℕ → Lp ℝ 2 γ^[ι] := fun n ↦ ∑ k ∈ Finset.range n, c (e k) • B_hb (e k)
  have hFn_ae : ∀ n, ⇑(Fn_lp n) =ᵐ[γ^[ι]] fn0 n := fun n ↦ by
    have hterms : ∀ᵐ x ∂γ^[ι], ∀ k : ℕ,
        (c (e k) • B_hb (e k)) x = c (e k) * hermitePiFun (e k) x := ae_all_iff.mpr fun k ↦ by
      filter_upwards [Lp.coeFn_smul (c (e k)) (B_hb (e k)),
        coeFn_gaussianHermitePiBasis_eq_hermitePiFun (e k)] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) (fun k ↦ c (e k) • B_hb (e k)),
      hterms] with x hx ht
    rw [hx]; exact Finset.sum_congr rfl fun k _ ↦ ht k
  have hFn_eq : ∀ n, (hfn0_adm n).memLp_two_pi_gaussianReal.toLp (fn0 n) = Fn_lp n := fun n ↦
    Lp.ext ((hfn0_adm n).memLp_two_pi_gaussianReal.coeFn_toLp.trans (hFn_ae n).symm)
  have hFn_tendsto : Tendsto Fn_lp atTop (𝓝 F) :=
    (e.hasSum_iff.mpr (B_hb.hasSum_repr F)).tendsto_sum_nat
  have hdfn_tendsto : ∀ i, Tendsto
      (fun n ↦ ((hfn0_adm n).memLp_coordPartial_two_pi_gaussianReal i).toLp
        (coordPartial i (fn0 n))) atTop (𝓝 (G i)) := fun i ↦ by
    let tv : (ι → ℕ) → Lp ℝ 2 γ^[ι] := fun a ↦
      if a i = 0 then 0 else (c a * Real.sqrt (a i : ℝ)) • B_hb (Function.update a i (a i - 1))
    have hdfn_eq : ∀ n, ((hfn0_adm n).memLp_coordPartial_two_pi_gaussianReal i).toLp
        (coordPartial i (fn0 n)) = ∑ k ∈ Finset.range n, tv (e k) := fun n ↦ by
      rw [Lp.ext_iff]
      have hterms : ∀ᵐ x ∂γ^[ι], ∀ k : ℕ,
          tv (e k) x = c (e k) * coordPartial i (hermitePiFun (e k)) x := ae_all_iff.mpr fun k ↦ by
        dsimp only [tv]; split_ifs with hk0
        · filter_upwards [Lp.coeFn_zero ℝ 2 γ^[ι]] with x hx0
          rw [hx0, Pi.zero_apply, coordPartial_hermitePiFun, ite_eq_left hk0, mul_zero]
        · filter_upwards [Lp.coeFn_smul (c (e k) * Real.sqrt ((e k) i : ℝ))
            (B_hb (Function.update (e k) i ((e k) i - 1))),
            coeFn_gaussianHermitePiBasis_eq_hermitePiFun
              (Function.update (e k) i ((e k) i - 1))] with x hxs hxh
          rw [hxs, Pi.smul_apply, hxh, smul_eq_mul, coordPartial_hermitePiFun,
            ite_eq_right hk0, mul_assoc]
      filter_upwards [((hfn0_adm n).memLp_coordPartial_two_pi_gaussianReal i).coeFn_toLp,
        Lp.coeFn_fun_finsetSum (Finset.range n) (fun k ↦ tv (e k)), hterms] with x hxl hxr hxt
      rw [hxl, hxr, coordPartial_finsetSum_of_differentiableAt (Finset.range n) i
        (F := fun k y ↦ c (e k) * hermitePiFun (e k) y)
        (fun k _ ↦ (differentiableAt_const (c (e k))).mul
          ((isAdmissibleObservable_hermitePiFun (e k)).contDiff.differentiable (by simp) x))]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hxt k, coordPartial_mul_of_differentiableAt i (differentiableAt_const _)
          ((isAdmissibleObservable_hermitePiFun (e k)).contDiff.differentiable (by simp) x),
          coordPartial_const, zero_mul, zero_add]
    have hhas_G : HasSum tv (G i) := by
      let f : (ι → ℕ) → (ι → ℕ) := fun b ↦ Function.update b i (b i + 1)
      rw [← hasSum_update_succ_iff i (f := tv) (fun a ha ↦ by simp [tv, ha])]
      refine (B_hb.hasSum_repr (G i)).congr_fun fun b ↦ ?_
      have hfb_nz : f b i ≠ 0 := by simp [f]
      have hfb_sub : Function.update (f b) i (f b i - 1) = b := by
        ext j; by_cases hj : j = i <;> simp [f, hj]
      have hfb_eq : f b i = b i + 1 := Function.update_self i (b i + 1) b
      have htv_eq : tv (f b) =
          (c (f b) * Real.sqrt ((f b) i : ℝ)) • B_hb (Function.update (f b) i ((f b) i - 1)) :=
        ite_eq_right hfb_nz
      rw [hFG.gaussianHermitePiBasis_repr_eq i b]
      change tv (f b) = (Real.sqrt ((b i + 1 : ℕ) : ℝ) * c (f b)) • B_hb b
      rw [htv_eq, hfb_sub, hfb_eq, mul_comm]
    exact (e.hasSum_iff.mpr hhas_G).tendsto_sum_nat.congr fun n ↦ (hdfn_eq n).symm
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hFn_tendsto).exists_seq_tendsto_ae
  refine ⟨fun k ↦ fn0 (ns k), fun k ↦ hfn0_adm (ns k),
    (hFn_tendsto.comp hns_mono.tendsto_atTop).congr fun k ↦ (hFn_eq (ns k)).symm, ?_,
    fun i ↦ (hdfn_tendsto i).comp hns_mono.tendsto_atTop⟩
  filter_upwards [hns_ae, ae_all_iff.mpr fun k ↦ hFn_ae (ns k)] with x hx heq
  simpa only [heq] using hx

/-- Chain rule on the Malliavin–Sobolev space $\mathbb{D}^{1,2}(\gamma^\iota)$ for
bounded-derivative $C^1(\mathbb{R})$ functions $\psi$. -/
theorem HasMalliavinDerivative.comp_contDiff_bounded_deriv {F : Lp ℝ 2 γ^[ι]}
    {G : ι → Lp ℝ 2 γ^[ι]} (hFG : HasMalliavinDerivative F G)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B) :
    HasMalliavinDerivative
      ((memLp_comp_of_contDiff_bounded_deriv hψ hB (Lp.memLp F)).toLp (fun x ↦ ψ (F x)))
      (fun i ↦ (memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
        (Lp.aestronglyMeasurable F) (Lp.memLp (G i))).toLp (fun x ↦ deriv ψ (F x) * G i x)) := by
  obtain ⟨B₀, hB₀⟩ := (id hB : ∃ B : ℝ, ∀ y, |deriv ψ y| ≤ B)
  let M : ℝ := max B₀ 0
  have hM_nn : 0 ≤ M := le_max_right B₀ 0
  have hM : ∀ y, |deriv ψ y| ≤ M := fun y ↦ (hB₀ y).trans (le_max_left B₀ 0)
  have hψF_lp := memLp_comp_of_contDiff_bounded_deriv hψ hB (Lp.memLp F)
  have hdψG_lp := fun i ↦ memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
    (Lp.aestronglyMeasurable F) (Lp.memLp (G i))
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro u _; rw [Finset.sum_of_isEmpty, integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      (ae_of_all _ fun _ ↦ by dsimp only; simp [classicalSkorokhodDiv_apply]), integral_zero]
  · obtain ⟨fn, hfn, hFn_lim, hfn_ae, hdfn_lim⟩ :=
      exists_admissible_approx_of_hasMalliavinDerivative hFG
    intro u hu
    have hstep : ∀ k : ℕ,
        ∑ i : ι, ∫ x, (deriv ψ (fn k x) * coordPartial i (fn k) x) * u i x ∂γ^[ι] =
          ∫ x, ψ (fn k x) * classicalSkorokhodDiv (fun x i ↦ u i x) x ∂γ^[ι] := fun k ↦ by
      have hfn_c1 : ContDiff ℝ 1 (fn k) := (hfn k).contDiff.of_le (by simp)
      have hsm := hasMalliavinDerivative_comp_contDiff_of_contDiff hfn_c1
        (hfn k).memLp_two_pi_gaussianReal
        (fun i ↦ (hfn k).memLp_coordPartial_two_pi_gaussianReal i) hψ hB u hu
      rwa [Finset.sum_congr rfl fun i _ ↦ integral_toLp_mul
          (memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
            hfn_c1.continuous.aestronglyMeasurable
            ((hfn k).memLp_coordPartial_two_pi_gaussianReal i)) (u i),
        integral_toLp_mul (memLp_comp_of_contDiff_bounded_deriv hψ hB
          (hfn k).memLp_two_pi_gaussianReal)] at hsm
    have hdiv_lp := memLp_two_pi_gaussianReal_of_hasPolynomialGrowth
      (continuous_classicalSkorokhodDiv hu) (classicalSkorokhodDiv_hasPolynomialGrowth hu)
    let D_lp : Lp ℝ 2 γ^[ι] := hdiv_lp.toLp (classicalSkorokhodDiv (fun x i ↦ u i x))
    have hlip0 : LipschitzWith (Real.toNNReal M) (fun y ↦ ψ y - ψ 0) :=
      lipschitzWith_of_nnNorm_deriv_le ((hψ.sub contDiff_const).differentiable one_ne_zero)
        fun y ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM_nn, Real.norm_eq_abs,
            deriv_sub_const]
          exact hM y
    have hrhs_lim : Tendsto
        (fun k ↦ ∫ x, ψ (fn k x) * classicalSkorokhodDiv (fun x i ↦ u i x) x ∂γ^[ι]) atTop
        (𝓝 (∫ x, (hψF_lp.toLp (fun x ↦ ψ (F x))) x *
          classicalSkorokhodDiv (fun x i ↦ u i x) x ∂γ^[ι])) := by
      let Φ : Lp ℝ 2 γ^[ι] → Lp ℝ 2 γ^[ι] :=
        fun H ↦ hlip0.compLp (sub_self (ψ 0)) H + Lp.const 2 γ^[ι] (ψ 0)
      have hcont : Continuous (fun H ↦ inner ℝ D_lp (Φ H)) := (innerSL ℝ D_lp).continuous.comp
          ((hlip0.lipschitzWith_compLp (p := 2) (sub_self (ψ 0))).continuous.add continuous_const)
      have htend := (hcont.tendsto F).comp hFn_lim
      have heval : ∀ (H : Lp ℝ 2 γ^[ι]) (g : (ι → ℝ) → ℝ), ⇑H =ᵐ[γ^[ι]] g → inner ℝ D_lp (Φ H) =
          ∫ x, ψ (g x) * classicalSkorokhodDiv (fun x i ↦ u i x) x ∂γ^[ι] := fun H g hg ↦ by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (hlip0.compLp (sub_self (ψ 0)) H) (Lp.const 2 γ^[ι] (ψ 0)),
          hlip0.coeFn_compLp (sub_self (ψ 0)) H, Lp.coeFn_const 2 γ^[ι] (ψ 0), hg,
          hdiv_lp.coeFn_toLp] with x hadd hc h0 hgx hDx
        change Φ H x * D_lp x = _
        rw [hadd, Pi.add_apply, hc, Function.comp_apply, h0, Function.const_apply,
          sub_add_cancel, hgx, hDx]
      rw [integral_toLp_mul hψF_lp, ← heval F F (EventuallyEq.refl _ _)]
      exact htend.congr fun k ↦ heval _ (fn k) (hfn k).memLp_two_pi_gaussianReal.coeFn_toLp
    have hlhs_lim : ∀ i : ι, Tendsto
        (fun k ↦ ∫ x, (deriv ψ (fn k x) * coordPartial i (fn k) x) * u i x ∂γ^[ι]) atTop
        (𝓝 (∫ x, ((hdψG_lp i).toLp (fun x ↦ deriv ψ (F x) * G i x)) x * u i x ∂γ^[ι])) := fun i ↦ by
      have hui_lp := (hu i).memLp_two_pi_gaussianReal
      let U_lp : Lp ℝ 2 γ^[ι] := hui_lp.toLp (u i)
      have htermA : Tendsto (fun k ↦ ∫ x, (deriv ψ (fn k x) *
          (coordPartial i (fn k) x - G i x)) * u i x ∂γ^[ι]) atTop (𝓝 0) := by
        have hmaj : Tendsto (fun k ↦ M * ‖((hfn k).memLp_coordPartial_two_pi_gaussianReal i).toLp
              (coordPartial i (fn k)) - G i‖ * ‖U_lp‖) atTop (𝓝 0) := by
          simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (hdfn_lim i)).const_mul M).mul_const _
        refine squeeze_zero_norm (fun k ↦ ?_) hmaj
        have hsub_lp : MemLp (fun x ↦ coordPartial i (fn k) x - G i x) 2 γ^[ι] :=
          ((hfn k).memLp_coordPartial_two_pi_gaussianReal i).sub (Lp.memLp (G i))
        have hAk_lp := memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
          (hfn k).contDiff.continuous.aestronglyMeasurable hsub_lp
        let Ak : Lp ℝ 2 γ^[ι] := hAk_lp.toLp _
        have hAk_norm : ‖Ak‖ ≤ M * ‖((hfn k).memLp_coordPartial_two_pi_gaussianReal i).toLp
              (coordPartial i (fn k)) - G i‖ := by
          refine Lp.norm_le_mul_norm_of_ae_le_mul (c := M) ?_
          filter_upwards [hAk_lp.coeFn_toLp,
            Lp.coeFn_sub (((hfn k).memLp_coordPartial_two_pi_gaussianReal i).toLp _) (G i),
            ((hfn k).memLp_coordPartial_two_pi_gaussianReal i).coeFn_toLp] with x h1 hsub hd1
          change Ak x = deriv ψ (fn k x) * (coordPartial i (fn k) x - G i x) at h1
          rw [h1, hsub, Pi.sub_apply, hd1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
        have hin : ∫ x, (deriv ψ (fn k x) * (coordPartial i (fn k) x - G i x)) * u i x ∂γ^[ι] =
            inner ℝ U_lp Ak := by
          rw [L2.inner_def]
          exact integral_congr_ae <| (hAk_lp.coeFn_toLp.and hui_lp.coeFn_toLp).mono
            fun x ⟨h1, h2⟩ ↦ by
              change Ak x = deriv ψ (fn k x) * (coordPartial i (fn k) x - G i x) at h1
              change U_lp x = u i x at h2
              change (deriv ψ (fn k x) * (coordPartial i (fn k) x - G i x)) * u i x = Ak x * U_lp x
              rw [h1, h2]
        rw [hin, real_inner_comm]; exact (norm_inner_le_norm Ak U_lp).trans
          (mul_le_mul_of_nonneg_right hAk_norm (norm_nonneg U_lp))
      have htermB : Tendsto (fun k ↦ ∫ x, (deriv ψ (fn k x) * G i x) * u i x ∂γ^[ι]) atTop
          (𝓝 (∫ x, (deriv ψ (F x) * G i x) * u i x ∂γ^[ι])) :=
        tendsto_integral_of_dominated_convergence (fun x ↦ M * |G i x * u i x|)
          (fun k ↦ ((memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
            (hfn k).contDiff.continuous.aestronglyMeasurable
            (Lp.memLp (G i))).integrable_mul hui_lp).aestronglyMeasurable)
          ((((Lp.memLp (G i)).integrable_mul hui_lp).norm.const_mul M).congr
            (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs]))
          (fun _ ↦ ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, mul_assoc, abs_mul]
            exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _))
          (hfn_ae.mono fun _ hx ↦ (((hψ.continuous_deriv le_rfl).continuousAt.tendsto.comp hx).mul
              tendsto_const_nhds).mul tendsto_const_nhds)
      have hcomb := htermA.add htermB
      rw [zero_add, ← integral_toLp_mul (hdψG_lp i)] at hcomb
      refine hcomb.congr fun k ↦ ?_
      have hsub_lp : MemLp (fun x ↦ coordPartial i (fn k) x - G i x) 2 γ^[ι] :=
        ((hfn k).memLp_coordPartial_two_pi_gaussianReal i).sub (Lp.memLp (G i))
      have hint1 : Integrable (fun x ↦ (deriv ψ (fn k x) *
          (coordPartial i (fn k) x - G i x)) * u i x) γ^[ι] :=
        (memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
          (hfn k).contDiff.continuous.aestronglyMeasurable hsub_lp).integrable_mul hui_lp
      have hint2 : Integrable (fun x ↦ (deriv ψ (fn k x) * G i x) * u i x) γ^[ι] :=
        (memLp_deriv_comp_mul_of_contDiff_bounded_deriv hψ hB
          (hfn k).contDiff.continuous.aestronglyMeasurable (Lp.memLp (G i))).integrable_mul hui_lp
      rw [← integral_add hint1 hint2]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
    exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun i _ ↦ hlhs_lim i)
      (hrhs_lim.congr fun k ↦ (hstep k).symm)

end ChainRule

/-- Square-summability of the reciprocal sequence $a \mapsto (a_0 + 1)^{-1}$ on
$\mathrm{Fin}\,1 \to \mathbb{N}$. -/
theorem memℓp_inv_add_one_fin_one : Memℓp (fun a : Fin 1 → ℕ ↦ (a 0 + 1 : ℝ)⁻¹) 2 := by
  let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
  have he : ∀ n : ℕ, e.symm n 0 = n := fun _ ↦ rfl
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]; rw [← e.symm.summable_iff]
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))).congr fun n ↦ ?_
  simp only [Function.comp_apply, he, Nat.cast_add, Nat.cast_one, Real.norm_eq_abs, sq_abs, inv_pow]

/-- Explicit $L^2(\gamma^{\mathrm{Fin}\,1})$ observable with Hermite coefficients $(a_0 + 1)^{-1}$
outside $\mathbb{D}^{1,2}(\gamma^{\mathrm{Fin}\,1})$. -/
noncomputable def malliavinNonSobolevWitness : Lp ℝ 2 γ^[Fin 1] :=
  (TauCeti.gaussianHermitePiBasis ℝ (Fin 1)).repr.symm
    ⟨fun a : Fin 1 → ℕ ↦ (a 0 + 1 : ℝ)⁻¹, memℓp_inv_add_one_fin_one⟩

/-- Multivariate Hermite coordinates of `malliavinNonSobolevWitness` are `(a 0 + 1 : ℝ)⁻¹`. -/
@[simp, grind =]
theorem gaussianHermitePiBasis_repr_malliavinNonSobolevWitness (a : Fin 1 → ℕ) :
    (TauCeti.gaussianHermitePiBasis ℝ (Fin 1)).repr malliavinNonSobolevWitness a =
      (a 0 + 1 : ℝ)⁻¹ := by simp [malliavinNonSobolevWitness]

/-- Negative witness on $\mathrm{Fin}\,1 \to \mathbb{R}$: `malliavinNonSobolevWitness` fails
`InMalliavinSobolev`. -/
theorem not_inMalliavinSobolev_malliavinNonSobolevWitness :
    ¬ InMalliavinSobolev malliavinNonSobolevWitness := by
  rw [inMalliavinSobolev_iff_summable]
  simp_rw [gaussianHermitePiBasis_repr_malliavinNonSobolevWitness]
  let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
  have he : ∀ n : ℕ, e.symm n 0 = n := fun _ ↦ rfl
  rw [← e.symm.summable_iff]; intro hsum
  have hshift : Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ((n + 2 : ℝ) ^ 2)⁻¹) :=
    ((summable_nat_add_iff 1).mpr hsum).congr fun n ↦ by
      simp only [Function.comp_apply, Fin.sum_univ_one, he, Nat.cast_add, Nat.cast_one,
        Real.norm_eq_abs, sq_abs, inv_pow]; ring
  have hharm : ¬ Summable (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) := fun hh ↦
    Real.not_summable_natCast_inv ((summable_nat_add_iff 2).mp
      (hh.congr fun _ ↦ by push_cast; ring_nf))
  refine hharm (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hshift.mul_left 2))
  have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have h2pos : (0 : ℝ) < (n + 2 : ℝ) ^ 2 := by positivity
  rw [show ((n + 2 : ℝ))⁻¹ = (1 : ℝ) / (n + 2 : ℝ) from (one_div _).symm,
    show 2 * ((n + 1 : ℝ) * ((n + 2 : ℝ) ^ 2)⁻¹) = (2 * (n + 1 : ℝ)) / (n + 2 : ℝ) ^ 2 by ring,
    div_le_div_iff₀ hpos h2pos]; nlinarith

/-- Non-vacuity and strict inclusion witness on $L^2(\gamma^{\mathrm{Fin}\,1})$. -/
theorem exists_inMalliavinSobolev_and_not_inMalliavinSobolev :
    ∃ F₁ F₂ : Lp ℝ 2 γ^[Fin 1], F₁ ≠ 0 ∧ InMalliavinSobolev F₁ ∧ ¬ InMalliavinSobolev F₂ := by
  refine ⟨TauCeti.gaussianHermitePiBasis ℝ (Fin 1) (fun _ ↦ 1), malliavinNonSobolevWitness,
    fun h0 ↦ ?_, inMalliavinSobolev_hermitePiFun (fun _ ↦ 1),
    not_inMalliavinSobolev_malliavinNonSobolevWitness⟩
  have hnorm := (TauCeti.gaussianHermitePiBasis ℝ (Fin 1)).orthonormal.1 (fun _ ↦ 1)
  rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm

/-- Positive and negative witnesses for `HasSkorokhodDivergence` on
$L^2(\gamma^{\mathrm{Fin}\,1})$. -/
theorem exists_hasSkorokhodDivergence_and_not_hasSkorokhodDivergence :
    ∃ (u : Fin 1 → Lp ℝ 2 γ^[Fin 1]) (K₁ K₂ : Lp ℝ 2 γ^[Fin 1]),
      u ≠ 0 ∧ HasSkorokhodDivergence u K₁ ∧ ∀ v, ¬ HasSkorokhodDivergence v K₂ := by
  have hu : ∀ _ : Fin 1, IsAdmissibleObservable (fun _ : Fin 1 → ℝ ↦ (1 : ℝ)) :=
    fun _ ↦ isAdmissibleObservable_const 1
  refine ⟨fun i ↦ (hu i).memLp_two_pi_gaussianReal.toLp (fun _ ↦ 1), _, Lp.const 2 γ^[Fin 1] 1,
    fun h0 ↦ ?_, HasSkorokhodDivergence.of_isAdmissibleObservable hu, fun _ hv ↦ ?_⟩
  · have hi : ∫ x, ((hu 0).memLp_two_pi_gaussianReal.toLp (fun _ ↦ (1 : ℝ))) x ∂γ^[Fin 1] = 1 := by
      rw [integral_congr_ae (hu 0).memLp_two_pi_gaussianReal.coeFn_toLp]; simp
    have h0' : (hu 0).memLp_two_pi_gaussianReal.toLp (fun _ ↦ (1 : ℝ)) = 0 := congrFun h0 0
    rw [h0', integral_congr_ae (Lp.coeFn_zero ℝ 2 γ^[Fin 1])] at hi; norm_num at hi
  · have hz := hv.integral_eq_zero
    rw [integral_congr_ae (Lp.coeFn_const 2 γ^[Fin 1] 1)] at hz; simp at hz

end ChainRuleAndWitnesses

end ProbabilityTheory
