module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_1_1.ModulatedGroup
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

import Mathlib.Analysis.Complex.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Sets.Compacts
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Bochner.LocallyCompactGroup
import TauCeti.Analysis.Fourier.Pontryagin.DualEval
import TauCeti.Analysis.Fourier.Pontryagin.Measure
import TauCeti.Analysis.PositiveDefinite.AddGroup

/-!
# Extending Characters from Compact Subgroups

Every continuous unitary character on a compact subgroup `K` of a locally compact abelian group
`G` extends to a continuous unitary character of `G`, without any second countability or
Hausdorff assumption on `G`.

The proof constructs a compactly supported continuous `K`-equivariant function `u : G → ℂ`
by averaging a Urysohn cutoff against `χ⁻¹` over normalized Haar measure on `K`, forms the
positive-definite convolution `φ(g) = ∫ x, u(g * x) * conj (u x) ∂μG`, applies Bochner's
theorem on general locally compact abelian groups (`TauCeti.Analysis.Bochner.LocallyCompactGroup`)
to represent `φ` by a finite inner-regular measure `μ` on the Pontryagin dual, and finds an
extending character in a compact support of `μ` via a finite open-cover argument.

We also specialize this extension theorem to the compact kernel `IdelicZeta.moduleKernel m` of a
modulated group `(G, m)`, yielding extensions of both unitary characters and quasi-characters. All
declarations in this module are proved under standard Lean axioms.

## Main declarations

* `PontryaginDual.exists_comp_subtype_eq`: every character on a compact subgroup `K ≤ G`
  extends to `PontryaginDual G`.
* `PontryaginDual.comp_subgroupSubtype_surjective`: restriction
  `PontryaginDual G → PontryaginDual K` is surjective for any compact subgroup `K`.
* `PontryaginDual.exists_eq_of_isCompact_subgroup`: elementwise character extension from a compact
  subgroup `K`.
* `IdelicZeta.exists_pontryaginDual_res_eq`: unitary character extension from
  `IdelicZeta.moduleKernel m`.
* `IdelicZeta.exists_quasiChar_res_eq`: extending a unitary character on `IdelicZeta.moduleKernel m`
  to a unitary quasi-character on `G`.
* `IdelicZeta.exists_quasiChar_res_eq_of_quasiChar`: extending an arbitrary quasi-character on
  `IdelicZeta.moduleKernel m` to a unitary quasi-character on `G`.

## Source correspondence

* Companion blueprint `CharacterLift`: `thm:idelic-zeta-character-lift-pontryagin` and
  `cor:idelic-zeta-character-lift-kernel`.
* Literature: G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press (2016),
  Ch. 4, §4.3; W. Rudin, *Fourier Analysis on Groups*, Interscience (1962), Ch. 2, §2.1.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology TauCeti
open scoped ComplexConjugate ComplexOrder NNReal Pointwise

namespace PontryaginDual

section Extension

private lemma exists_urysohn_cutoff {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {K : Subgroup G}
    (χ : PontryaginDual K) :
    ∃ (V₀ : Set G) (f : C(G, ℝ)), IsOpen V₀ ∧ (1 : G) ∈ V₀ ∧
      (Subtype.val ⁻¹' V₀ : Set K) = {k : K | (1 / 2 : ℝ) < (χ k : ℂ).re} ∧
      f 1 = 1 ∧ EqOn f 0 V₀ᶜ ∧ HasCompactSupport f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  let U_K : Set K := {k : K | (1 / 2 : ℝ) < (χ k : ℂ).re}
  have hU_K : IsOpen U_K :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_subtype_val.comp χ.continuous))
  obtain ⟨V₀, hV₀_open, hV₀_pre⟩ := isOpen_induced_iff.mp hU_K
  have h1_UK : (1 : K) ∈ U_K := by
    simp [U_K]
    norm_num
  have h1_V₀ : (1 : G) ∈ V₀ := by
    have : (1 : K) ∈ (Subtype.val : K → G) ⁻¹' V₀ := hV₀_pre ▸ h1_UK
    simpa using this
  have hdisj : Disjoint ({(1 : G)} : Set G) V₀ᶜ :=
    disjoint_singleton_left.mpr (notMem_compl_iff.mpr h1_V₀)
  obtain ⟨f, hf1, hf0, hf_supp, hf_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton hV₀_open.isClosed_compl hdisj
  refine ⟨V₀, f, hV₀_open, h1_V₀, hV₀_pre, ?_, hf0, hf_supp, hf_Icc⟩
  exact hf1 (mem_singleton (1 : G))

private lemma equivariantAvg_properties {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K : Subgroup G}
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (χ : PontryaginDual K)
    {V₀ : Set G} {f : C(G, ℝ)}
    (hV₀_pre : (Subtype.val ⁻¹' V₀ : Set K) = {k : K | (1 / 2 : ℝ) < (χ k : ℂ).re})
    (hf1 : f 1 = 1) (hf0 : EqOn f 0 V₀ᶜ)
    (hf_Icc : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    let μK : Measure K := Measure.haarMeasure (⊤ : PositiveCompacts K)
    let u : G → ℂ := fun x ↦ ∫ k : K, conj (χ k : ℂ) * (f ((k : G) * x) : ℂ) ∂μK
    Continuous u ∧ (∀ x ∉ (K : Set G) * tsupport f, u x = 0) ∧
      u 1 ≠ 0 ∧ ∀ (h : K) (x : G), u ((h : G) * x) = (χ h : ℂ) * u x := by
  let μK : Measure K := Measure.haarMeasure (⊤ : PositiveCompacts K)
  let F : G → K → ℂ := fun x k ↦ conj (χ k : ℂ) * (f ((k : G) * x) : ℂ)
  let u : G → ℂ := fun x ↦ ∫ k : K, F x k ∂μK
  have hF_cont : Continuous F.uncurry := by
    have h1 : Continuous (fun p : G × K ↦ conj (χ p.2 : ℂ)) :=
      Complex.continuous_conj.comp
        (continuous_subtype_val.comp (χ.continuous.comp continuous_snd))
    have h2 : Continuous (fun p : G × K ↦ (f ((p.2 : G) * p.1) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (f.continuous.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst))
    exact h1.mul h2
  have hu_cont : Continuous u := by
    rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support (k := Set.univ) isCompact_univ
      hF_cont.continuousOn (fun _ y _ hy ↦ absurd (mem_univ y) hy)
  have hu_supp : ∀ x ∉ (K : Set G) * tsupport f, u x = 0 := by
    intro x hx
    have hzero : ∀ k : K, F x k = 0 := by
      intro k
      have hkx : (k : G) * x ∉ tsupport f := by
        intro hmem
        apply hx
        refine ⟨(k⁻¹ : K), (k⁻¹ : K).2, (k : G) * x, hmem, ?_⟩
        simp
      have hfx0 : f ((k : G) * x) = 0 :=
        Function.notMem_support.mp fun hs ↦ hkx (subset_tsupport _ hs)
      simp [F, hfx0]
    simp [u, hzero]
  have hu1_pos : 0 < (u 1).re := by
    have hF1_cont : Continuous (F 1) := hF_cont.comp (continuous_const.prodMk continuous_id)
    have hF1_int : Integrable (F 1) μK :=
      hF1_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.intro isCompact_univ fun k hk ↦ absurd (mem_univ k) hk)
    have hre_eq : (u 1).re = ∫ k : K, (χ k : ℂ).re * f (k : G) ∂μK := by
      change Complex.reCLM (∫ k : K, F 1 k ∂μK) = _
      rw [← Complex.reCLM.integral_comp_comm hF1_int]
      congr 1
      funext k
      simp [F]
    rw [hre_eq]
    have hcont_re : Continuous (fun k : K ↦ (χ k : ℂ).re * f (k : G)) :=
      (Complex.continuous_re.comp (continuous_subtype_val.comp χ.continuous)).mul
        (f.continuous.comp continuous_subtype_val)
    refine hcont_re.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.intro isCompact_univ fun k hk ↦ absurd (mem_univ k) hk)
      (fun k ↦ ?_) (x := (1 : K)) ?_
    · by_cases hk : (k : G) ∈ V₀
      · have hk' : k ∈ (Subtype.val : K → G) ⁻¹' V₀ := hk
        rw [hV₀_pre] at hk'
        have hre : 0 < (χ k : ℂ).re := by linarith [show (1 / 2 : ℝ) < (χ k : ℂ).re from hk']
        exact mul_nonneg hre.le (hf_Icc (k : G)).1
      · have hfk : f (k : G) = 0 := hf0 hk
        simp [hfk]
    · simp [OneMemClass.coe_one, hf1]
  have hu1_ne : u 1 ≠ 0 := fun h ↦ by simp [h] at hu1_pos
  have hu_equiv : ∀ (h : K) (x : G), u ((h : G) * x) = (χ h : ℂ) * u x := by
    intro h x
    have h1 : u ((h : G) * x) =
        ∫ k : K, conj (χ (h * k * h⁻¹) : ℂ) * (f (((h * k : K) : G) * x) : ℂ) ∂μK := by
      dsimp only [u, F]
      congr 1
      funext k
      simp [mul_comm h k, mul_assoc]
    have h2 : ∫ k : K, conj (χ (h * k * h⁻¹) : ℂ) * (f (((h * k : K) : G) * x) : ℂ) ∂μK =
        ∫ k : K, conj (χ (k * h⁻¹) : ℂ) * (f ((k : G) * x) : ℂ) ∂μK := by
      simpa using integral_mul_left_eq_self
        (fun k : K ↦ conj (χ (k * h⁻¹) : ℂ) * (f ((k : G) * x) : ℂ)) h
    rw [h1, h2]
    dsimp only [u, F]
    rw [← integral_const_mul]
    congr 1
    funext k
    simp only [_root_.map_mul, _root_.map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
      RingHom.id_apply, RingHomCompTriple.comp_apply]
    ring
  exact ⟨hu_cont, hu_supp, hu1_ne, hu_equiv⟩

private lemma matrixCoeff_properties {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {S : Set G} (hS : IsCompact S) {u : G → ℂ} (hu_cont : Continuous u)
    (hu_supp : ∀ x ∉ S, u x = 0) (hu1_ne : u 1 ≠ 0) (K₀ : PositiveCompacts G) :
    let μG : Measure G := Measure.haarMeasure K₀
    let φ : G → ℂ := fun g ↦ ∫ x : G, u (g * x) * conj (u x) ∂μG
    Continuous φ ∧ TauCeti.IsPositiveDefiniteSub (φ ∘ Additive.toMul) ∧
      0 < (φ 1).re ∧ φ 1 ≠ 0 := by
  let μG : Measure G := Measure.haarMeasure K₀
  let Φ : G → G → ℂ := fun g x ↦ u (g * x) * conj (u x)
  let φ : G → ℂ := fun g ↦ ∫ x : G, Φ g x ∂μG
  have hΦ_cont : Continuous Φ.uncurry :=
    (hu_cont.comp (continuous_fst.mul continuous_snd)).mul
      (Complex.continuous_conj.comp (hu_cont.comp continuous_snd))
  have hΦ_supp : ∀ g x : G, x ∉ S → Φ g x = 0 := fun g x hx ↦ by
    simp [Φ, hu_supp x hx]
  have hφ_cont : Continuous φ := by
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support hS hΦ_cont.continuousOn
      (fun p x _ hx ↦ hΦ_supp p x hx)
  have hφ_pd : TauCeti.IsPositiveDefiniteSub (φ ∘ Additive.toMul) := by
    rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
    intro n c v
    have hint_term : ∀ i j : Fin n,
        Integrable (fun y : G ↦ (c i * conj (c j)) *
          (u ((v i).toMul * y) * conj (u ((v j).toMul * y)))) μG := by
      intro i j
      have hcont : Continuous (fun y : G ↦ (c i * conj (c j)) *
          (u ((v i).toMul * y) * conj (u ((v j).toMul * y)))) :=
        continuous_const.mul
          ((hu_cont.comp (continuous_const_mul _)).mul
            (Complex.continuous_conj.comp (hu_cont.comp (continuous_const_mul _))))
      have hsupp : HasCompactSupport (fun y : G ↦ (c i * conj (c j)) *
          (u ((v i).toMul * y) * conj (u ((v j).toMul * y)))) := by
        refine HasCompactSupport.intro
          ((Homeomorph.mulLeft (v j).toMul).isCompact_preimage.mpr hS) fun y hy ↦ ?_
        have hy' : (v j).toMul * y ∉ S := hy
        simp [hu_supp _ hy']
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hterm_eq : ∀ i j : Fin n,
        c i * conj (c j) * φ ((v i - v j).toMul) =
          ∫ y : G, (c i * conj (c j)) *
            (u ((v i).toMul * y) * conj (u ((v j).toMul * y))) ∂μG := by
      intro i j
      have htrans : φ ((v i - v j).toMul) =
          ∫ y : G, u ((v i).toMul * y) * conj (u ((v j).toMul * y)) ∂μG := by
        have hsub : (v i - v j).toMul = (v i).toMul * ((v j).toMul)⁻¹ := by
          simp [toMul_sub, div_eq_mul_inv]
        change ∫ x : G, u ((v i - v j).toMul * x) * conj (u x) ∂μG = _
        rw [← integral_mul_left_eq_self
          (fun x : G ↦ u ((v i - v j).toMul * x) * conj (u x)) (v j).toMul]
        congr 1
        funext y
        rw [hsub]
        simp [mul_assoc]
      rw [htrans, integral_const_mul]
    have hsum_eq :
        ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * φ ((v i - v j).toMul) =
          ((∫ y : G, Complex.normSq (∑ i : Fin n, c i * u ((v i).toMul * y)) ∂μG : ℝ) : ℂ) := by
      simp_rw [hterm_eq]
      have hinner : ∀ i : Fin n,
          ∑ j : Fin n, ∫ y : G, (c i * conj (c j)) *
            (u ((v i).toMul * y) * conj (u ((v j).toMul * y))) ∂μG =
            ∫ y : G, ∑ j : Fin n, (c i * conj (c j)) *
              (u ((v i).toMul * y) * conj (u ((v j).toMul * y))) ∂μG :=
        fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint_term i j).symm
      simp_rw [hinner]
      have hint_outer : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          Integrable (fun y : G ↦ ∑ j : Fin n, (c i * conj (c j)) *
            (u ((v i).toMul * y) * conj (u ((v j).toMul * y)))) μG :=
        fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint_term i j
      rw [← integral_finsetSum Finset.univ hint_outer, ← integral_complex_ofReal]
      congr 1
      funext y
      rw [← Complex.mul_conj, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [_root_.map_mul]
      ring
    dsimp only [Function.comp_apply]
    rw [hsum_eq]
    exact Complex.zero_le_real.mpr (integral_nonneg fun y ↦ Complex.normSq_nonneg _)
  have hφ1_eq : φ 1 = ((∫ x : G, ‖u x‖ ^ 2 ∂μG : ℝ) : ℂ) := by
    change ∫ x : G, u (1 * x) * conj (u x) ∂μG = _
    rw [← integral_complex_ofReal]
    congr 1
    funext x
    simp [Complex.mul_conj']
  have hφ1_pos_real : 0 < ∫ x : G, ‖u x‖ ^ 2 ∂μG := by
    have hnorm_cont : Continuous (fun x : G ↦ ‖u x‖ ^ 2) := (hu_cont.norm).pow 2
    have hnorm_supp : HasCompactSupport (fun x : G ↦ ‖u x‖ ^ 2) :=
      HasCompactSupport.intro hS fun x hx ↦ by simp [hu_supp x hx]
    exact hnorm_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hnorm_supp (fun x ↦ sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu1_ne))
  have hφ1_re_pos : 0 < (φ 1).re := by
    rw [hφ1_eq, Complex.ofReal_re]
    exact hφ1_pos_real
  have hφ1_ne : φ 1 ≠ 0 := fun h ↦ by simp [h] at hφ1_re_pos
  exact ⟨hφ_cont, hφ_pd, hφ1_re_pos, hφ1_ne⟩

private lemma exists_extension_of_bochner {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {K : Subgroup G}
    (χ : PontryaginDual K) (φ : G → ℂ) (hφ_cont : Continuous φ)
    (hφ_pd : TauCeti.IsPositiveDefiniteSub (φ ∘ Additive.toMul))
    (hφ1_ne : φ 1 ≠ 0) (hφ_eq : ∀ h : K, φ (h : G) = (χ h : ℂ) * φ 1) :
    ∃ ψ : PontryaginDual G, ψ.comp (ContinuousMonoidHom.subgroupSubtype K) = χ := by
  let _ : MeasurableSpace (PontryaginDual (Multiplicative (Additive G))) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative (Additive G))) := ⟨rfl⟩
  let φAdd : Additive G → ℂ := φ ∘ Additive.toMul
  have hφAdd_cont : ContinuousAt φAdd 0 :=
    (hφ_cont.comp continuous_toMul).continuousAt
  obtain ⟨μ, hreg, hμ⟩ := hφ_pd.exists_pontryaginMeasureTransform_eq_of_continuousAt hφAdd_cont
  have hμ_ne : μ.toMeasure ≠ 0 := by
    intro h0
    have hzero := μ.pontryaginMeasureTransform_zero
    rw [hμ] at hzero
    have hreal : μ.toMeasure.real Set.univ = 0 := by simp [h0]
    rw [hreal, Complex.ofReal_zero] at hzero
    exact hφ1_ne (by simpa [φAdd] using hzero)
  have _ : μ.toMeasure.InnerRegular := hreg
  obtain ⟨C, hC_comp, hC_ne⟩ := Measure.InnerRegular.exists_isCompact_not_null.mpr hμ_ne
  let eTo : G →ₜ* Multiplicative (Additive G) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (Additive.ofMul g)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_ofAdd.comp continuous_ofMul }
  let U : K → Set (PontryaginDual (Multiplicative (Additive G))) :=
    fun h ↦ {ψ | (ψ.comp eTo) (h : G) ≠ χ h}
  have hU_open : ∀ h : K, IsOpen (U h) := fun h ↦ by
    have hev : Continuous (fun ψ : PontryaginDual (Multiplicative (Additive G)) ↦
        ψ (Multiplicative.ofAdd (Additive.ofMul (h : G)))) :=
      continuous_eval_const (F := Multiplicative (Additive G) →ₜ* Circle) _
    exact isClosed_singleton.isOpen_compl.preimage hev
  have hU_zero : ∀ h : K, μ.toMeasure (U h) = 0 := by
    intro h
    let z₀ : Multiplicative (Additive G) := Multiplicative.ofAdd (Additive.ofMul (h : G))
    let g_h : PontryaginDual (Multiplicative (Additive G)) → ℝ :=
      fun ψ ↦ 1 - ((ψ z₀ : ℂ) * conj (χ h : ℂ)).re
    have hg_cont : Continuous g_h := by
      have hev : Continuous (fun ψ : PontryaginDual (Multiplicative (Additive G)) ↦
          (ψ z₀ : ℂ)) := TauCeti.PontryaginDual.continuous_coe_eval_const z₀
      exact continuous_const.sub (Complex.continuous_re.comp (hev.mul continuous_const))
    have hg_nonneg : ∀ ψ, 0 ≤ g_h ψ := fun ψ ↦ by
      have hre : ((ψ z₀ : ℂ) * conj (χ h : ℂ)).re ≤ 1 := by
        calc ((ψ z₀ : ℂ) * conj (χ h : ℂ)).re
            ≤ ‖(ψ z₀ : ℂ) * conj (χ h : ℂ)‖ := Complex.re_le_norm _
          _ = 1 := by simp [Circle.norm_coe]
      linarith [show g_h ψ = 1 - ((ψ z₀ : ℂ) * conj (χ h : ℂ)).re from rfl]
    have hg_int : Integrable g_h μ.toMeasure := by
      refine (integrable_const (2 : ℝ)).mono' hg_cont.aestronglyMeasurable (.of_forall fun ψ ↦ ?_)
      have hnonneg := hg_nonneg ψ
      have hle : g_h ψ ≤ 2 := by
        have hre : -1 ≤ ((ψ z₀ : ℂ) * conj (χ h : ℂ)).re := by
          have := Complex.abs_re_le_norm ((ψ z₀ : ℂ) * conj (χ h : ℂ))
          rw [Complex.norm_mul, Complex.norm_conj, Circle.norm_coe, Circle.norm_coe, mul_one]
            at this
          exact (abs_le.mp this).1
        linarith [show g_h ψ = 1 - ((ψ z₀ : ℂ) * conj (χ h : ℂ)).re from rfl]
      rw [Real.norm_of_nonneg hnonneg]
      exact hle
    have hprod_int : Integrable (fun ψ : PontryaginDual (Multiplicative (Additive G)) ↦
        (ψ z₀ : ℂ) * conj (χ h : ℂ)) μ.toMeasure :=
      (TauCeti.PontryaginDual.integrable_coe_eval z₀).mul_const _
    have hunit : (χ h : ℂ) * conj (χ h : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]
      norm_num
    have hprod_val :
        (∫ ψ, (ψ z₀ : ℂ) * conj (χ h : ℂ) ∂μ.toMeasure) = (μ.toMeasure.real Set.univ : ℂ) := by
      rw [integral_mul_const]
      have htr : (∫ ψ : PontryaginDual (Multiplicative (Additive G)), (ψ z₀ : ℂ) ∂μ.toMeasure) =
          μ.pontryaginMeasureTransform (Additive.ofMul (h : G)) := by
        rw [FiniteMeasure.pontryaginMeasureTransform_apply]
      have h0 : μ.pontryaginMeasureTransform 0 = φ 1 := by
        rw [hμ]
        rfl
      rw [htr, hμ]
      change φ (h : G) * conj (χ h : ℂ) = _
      rw [hφ_eq h, mul_assoc, mul_comm (φ 1), ← mul_assoc, hunit, one_mul, ← h0,
        μ.pontryaginMeasureTransform_zero]
    have hint_re :
        (∫ ψ : PontryaginDual (Multiplicative (Additive G)),
          ((ψ z₀ : ℂ) * conj (χ h : ℂ)).re ∂μ.toMeasure) = μ.toMeasure.real Set.univ := by
      change (∫ ψ : PontryaginDual (Multiplicative (Additive G)),
        Complex.reCLM ((ψ z₀ : ℂ) * conj (χ h : ℂ)) ∂μ.toMeasure) = _
      rw [Complex.reCLM.integral_comp_comm hprod_int, hprod_val]
      simp
    have hint_zero : ∫ ψ, g_h ψ ∂μ.toMeasure = 0 := by
      have h1 : Integrable (fun _ : PontryaginDual (Multiplicative (Additive G)) ↦ (1 : ℝ))
          μ.toMeasure := integrable_const 1
      have h2 : Integrable (fun ψ : PontryaginDual (Multiplicative (Additive G)) ↦
          ((ψ z₀ : ℂ) * conj (χ h : ℂ)).re) μ.toMeasure :=
        Complex.reCLM.integrable_comp hprod_int
      change ∫ ψ, (1 : ℝ) - ((ψ z₀ : ℂ) * conj (χ h : ℂ)).re ∂μ.toMeasure = 0
      rw [integral_sub h1 h2, integral_const, smul_eq_mul, mul_one, hint_re, sub_self]
    have hae : g_h =ᵐ[μ.toMeasure] 0 :=
      (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hint_zero
    have hsub : U h ⊆ {ψ | g_h ψ ≠ 0} := by
      intro ψ hψ hg0
      apply hψ
      have hre : ((ψ z₀ : ℂ) * conj (χ h : ℂ)).re = 1 := by linarith [hg0]
      have hnorm : ‖(ψ z₀ : ℂ) * conj (χ h : ℂ)‖ = 1 := by simp [Circle.norm_coe]
      have hns : Complex.normSq ((ψ z₀ : ℂ) * conj (χ h : ℂ)) = 1 := by
        rw [← Complex.norm_mul_self_eq_normSq, hnorm, mul_one]
      have him_sq : ((ψ z₀ : ℂ) * conj (χ h : ℂ)).im ^ 2 = 0 := by
        have hdef := Complex.normSq_apply ((ψ z₀ : ℂ) * conj (χ h : ℂ))
        rw [hns, hre] at hdef
        nlinarith
      have him : ((ψ z₀ : ℂ) * conj (χ h : ℂ)).im = 0 := sq_eq_zero_iff.mp him_sq
      have hw : (ψ z₀ : ℂ) * conj (χ h : ℂ) = 1 := Complex.ext hre him
      have hcoe : (ψ z₀ : ℂ) = (χ h : ℂ) := by
        calc (ψ z₀ : ℂ)
            = (ψ z₀ : ℂ) * (conj (χ h : ℂ) * (χ h : ℂ)) := by
              rw [mul_comm (conj _), hunit, mul_one]
          _ = ((ψ z₀ : ℂ) * conj (χ h : ℂ)) * (χ h : ℂ) := by ring
          _ = (χ h : ℂ) := by rw [hw, one_mul]
      exact Circle.ext hcoe
    exact measure_mono_null hsub (ae_iff.mp hae)
  by_contra hnone
  push Not at hnone
  have hcov : C ⊆ ⋃ h : K, U h := by
    intro ψ _
    have hne : (ψ.comp eTo).comp (ContinuousMonoidHom.subgroupSubtype K) ≠ χ := hnone (ψ.comp eTo)
    obtain ⟨h, hh⟩ : ∃ h : K, (ψ.comp eTo) (h : G) ≠ χ h := by
      by_contra hall
      push Not at hall
      exact hne (PontryaginDual.ext fun h ↦ hall h)
    exact mem_iUnion.mpr ⟨h, hh⟩
  obtain ⟨s, hs⟩ := hC_comp.elim_finite_subcover U hU_open hcov
  have hC0 : μ.toMeasure C = 0 := by
    refine le_antisymm ?_ bot_le
    calc μ.toMeasure C
        ≤ μ.toMeasure (⋃ h ∈ s, U h) := measure_mono hs
      _ ≤ ∑ h ∈ s, μ.toMeasure (U h) := measure_biUnion_finset_le s U
      _ = 0 := by simp [hU_zero]
  exact hC_ne hC0

/-- **Pontryagin character extension from compact subgroups**: every continuous character `χ`
on a compact subgroup `K` of a locally compact abelian group `G` extends to a continuous
character `ψ : PontryaginDual G`, without any second countability or Hausdorff assumption
on `G`. -/
theorem exists_comp_subtype_eq {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {K : Subgroup G}
    (hK : IsCompact (K : Set G)) (χ : PontryaginDual K) :
    ∃ ψ : PontryaginDual G, ψ.comp (ContinuousMonoidHom.subgroupSubtype K) = χ := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  obtain ⟨V₀, f, _, _, hV₀_pre, hf1, hf0, hf_supp, hf_Icc⟩ := exists_urysohn_cutoff χ
  let μK : Measure K := Measure.haarMeasure (⊤ : PositiveCompacts K)
  let u : G → ℂ := fun x ↦ ∫ k : K, conj (χ k : ℂ) * (f ((k : G) * x) : ℂ) ∂μK
  obtain ⟨hu_cont, hu_supp, hu1_ne, hu_equiv⟩ :=
    equivariantAvg_properties χ hV₀_pre hf1 hf0 hf_Icc
  obtain ⟨K₀, -⟩ := exists_positiveCompacts_subset isOpen_univ (Set.univ_nonempty (α := G))
  let μG : Measure G := Measure.haarMeasure K₀
  let φ : G → ℂ := fun g ↦ ∫ x : G, u (g * x) * conj (u x) ∂μG
  have hS_comp : IsCompact ((K : Set G) * tsupport f) := hK.mul hf_supp
  obtain ⟨hφ_cont, hφ_pd, _, hφ1_ne⟩ :=
    matrixCoeff_properties hS_comp hu_cont hu_supp hu1_ne K₀
  have hφ_eq : ∀ h : K, φ (h : G) = (χ h : ℂ) * φ 1 := fun h ↦ by
    dsimp only [φ]
    have hfun : (fun x : G ↦ u ((h : G) * x) * conj (u x)) =
        fun x : G ↦ (χ h : ℂ) * (u (1 * x) * conj (u x)) := by
      funext x
      have h_u : u ((h : G) * x) = (χ h : ℂ) * u x := hu_equiv h x
      rw [h_u, one_mul, mul_assoc]
    rw [hfun, integral_const_mul]
  exact exists_extension_of_bochner χ φ hφ_cont hφ_pd hφ1_ne hφ_eq

/-- For a compact subgroup `K` of a locally compact abelian group `G`, restriction of continuous
characters along `ContinuousMonoidHom.subgroupSubtype K` is surjective. -/
theorem comp_subgroupSubtype_surjective {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {K : Subgroup G}
    (hK : IsCompact (K : Set G)) :
    Function.Surjective
      (fun ψ : PontryaginDual G ↦ ψ.comp (ContinuousMonoidHom.subgroupSubtype K)) :=
  exists_comp_subtype_eq hK

/-- Elementwise Pontryagin character extension from a compact subgroup `K` of a locally compact
abelian group `G`. -/
theorem exists_eq_of_isCompact_subgroup {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {K : Subgroup G}
    (hK : IsCompact (K : Set G)) (χ : PontryaginDual K) :
    ∃ ψ : PontryaginDual G, ∀ (k : G) (hk : k ∈ K), ψ k = χ ⟨k, hk⟩ := by
  obtain ⟨ψ, hψ⟩ := exists_comp_subtype_eq hK χ
  exact ⟨ψ, fun k hk ↦ DFunLike.congr_fun hψ ⟨k, hk⟩⟩

end Extension

end PontryaginDual

namespace IdelicZeta

section CharacterLift

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- Every continuous unitary character on the compact kernel `IdelicZeta.moduleKernel m` of a
modulated locally compact abelian group `(G, m)` extends to `PontryaginDual G`. -/
theorem exists_pontryaginDual_res_eq {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) :
    ∃ χ : PontryaginDual G,
      χ.comp (ContinuousMonoidHom.subgroupSubtype (moduleKernel m)) = ω :=
  PontryaginDual.exists_comp_subtype_eq (isCompact_moduleKernel hm) ω

/-- Every continuous unitary character `ω` on `IdelicZeta.moduleKernel m` extends to a unitary
continuous quasi-character `c : QuasiCharacter G`. -/
theorem exists_quasiChar_res_eq {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (ω : PontryaginDual (moduleKernel m)) :
    ∃ c : QuasiCharacter G,
      c.comp (ContinuousMonoidHom.subgroupSubtype (moduleKernel m)) = ω.toQuasiCharacter ∧
        ∀ g : G, ‖(c g : ℂ)‖ = 1 := by
  obtain ⟨χ, hχ⟩ := exists_pontryaginDual_res_eq hm ω
  refine ⟨χ.toQuasiCharacter, ?_, fun g ↦ ?_⟩
  · ext k
    simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply,
      PontryaginDual.coe_toQuasiCharacter_apply]
    exact congrArg (fun z : Circle ↦ (z : ℂ)) (DFunLike.congr_fun hχ k)
  · rw [PontryaginDual.coe_toQuasiCharacter_apply, Circle.norm_coe]

/-- Every continuous quasi-character `c₁` on the compact kernel `IdelicZeta.moduleKernel m` extends
to a unitary continuous quasi-character `c : QuasiCharacter G`. -/
theorem exists_quasiChar_res_eq_of_quasiChar {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c₁ : QuasiCharacter (moduleKernel m)) :
    ∃ c : QuasiCharacter G,
      c.comp (ContinuousMonoidHom.subgroupSubtype (moduleKernel m)) = c₁ ∧
        ∀ g : G, ‖(c g : ℂ)‖ = 1 := by
  have _ : CompactSpace (moduleKernel m) := compactSpace_moduleKernel hm
  let ω : PontryaginDual (moduleKernel m) :=
    (PontryaginDual.quasiCharacterEquivOfCompact (moduleKernel m)).symm c₁
  obtain ⟨c, hc, hnorm⟩ := exists_quasiChar_res_eq hm ω
  refine ⟨c, hc.trans ?_, hnorm⟩
  have h : ω.toQuasiCharacter =
      PontryaginDual.quasiCharacterEquivOfCompact (moduleKernel m) ω := by
    rw [PontryaginDual.quasiCharacterEquivOfCompact_apply]
  rw [h]
  exact (PontryaginDual.quasiCharacterEquivOfCompact (moduleKernel m)).apply_symm_apply c₁

end CharacterLift

end IdelicZeta
