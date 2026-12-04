module

public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.Basic

import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe
import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.PlancherelDual
import Mathlib.Topology.Instances.ZMod
import TauCeti.MeasureTheory.Group.TypeTags

/-!
# Bruhat Dirac Nets, Type I Plancherel Measure, and Trace-Class Inversion

Building on the Plancherel dual realization API, finite-group realizations, and unimodularity
sharpness counterexamples in `PaperLib.Topology.LocallyCompactGroupLie.Plancherel.Basic`, this
module constructs Bruhat Dirac approximate-identity nets on locally compact Hausdorff topological
groups via Gleason–Yamabe projective Lie approximation, declares the canonical Dixmier–Segal Type I
abstract Plancherel megatheorem (`TopologicalGroup.dixmier_segal_exists_isPlancherelDual`) with its
abelian Plancherel and combined Plancherel-inversion corollaries, and proves the polarized
$L^2$–Hilbert–Schmidt Parseval identity and trace-class Plancherel inversion theorem for Bruhat
convolution-factorizable test functions (as well as for arbitrary Bruhat test functions via
Dixmier–Malliavin and unconditionally under standard Lean axioms on locally profinite groups).

## Main declarations

- `TopologicalGroup.exists_isBruhatSmooth_real_nonneg_tsupport_subset_integral_one`:
  normalized nonnegative real-valued Bruhat test functions supported in arbitrary identity
  neighborhoods (Gleason–Yamabe megatheorem corollary).
- `TopologicalGroup.dixmier_segal_exists_isPlancherelDual`,
  `TopologicalGroup.exists_isPlancherelDual_of_commGroup`,
  `TopologicalGroup.exists_nontrivial_dixmierSegalPlancherel_witness`,
  `TopologicalGroup.exists_isPlancherelDual_with_inversion`: the canonical Dixmier–Segal Type I
  abstract Plancherel megatheorem over standard Borel dual spaces, its abelian Plancherel and
  trace-class inversion corollaries, and its joint `[Nontrivial]` witness in Lean with standard
  axioms.
- `TopologicalGroup.IsPlancherelDual.integrable_hilbertSchmidtInner`,
  `TopologicalGroup.IsPlancherelDual.integral_star_mul_eq_integral_hilbertSchmidtInner`,
  `TopologicalGroup.IsPlancherelDual.ae_nuclearENorm_lt_top_and_hasSummableDiagonalTrace`,
  `TopologicalGroup.IsPlancherelDual.integrable_operatorTrace`,
  `TopologicalGroup.IsPlancherelDual.eval_one_eq_integral_operatorTrace`,
  `TopologicalGroup.IsPlancherelDual.eval_one_eq_integral_operatorTrace_of_isBruhatSmooth`,
  `TopologicalGroup.IsPlancherelDual.eval_one_eq_integral_operatorTrace_of_isLocallyProfinite`:
  polarized $L^2$–Hilbert–Schmidt Parseval identity and trace-class Plancherel inversion at $1$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped CompactlySupported ContDiff ENNReal InnerProductSpace Manifold NNReal Pointwise Topology

namespace TopologicalGroup

universe u v

/-! ### Bruhat Dirac approximate-identity nets under Gleason–Yamabe -/

section BruhatDiracNet

/-- **Bruhat Dirac approximate-identity nets.** On every locally compact Hausdorff topological
group $G$ equipped with its Borel $\sigma$-algebra and a left Haar measure $\mu$, every identity
neighborhood $W \in \mathcal{N}(1)$ contains the topological support of a Bruhat test function
$f \in \mathcal{D}(G)$ with $\mathrm{Im}\,f(g) = 0$ and $\mathrm{Re}\,f(g) \ge 0$ for all
$g \in G$ and $\int_G f(g)\,d\mu(g) = 1$. -/
theorem exists_isBruhatSmooth_real_nonneg_tsupport_subset_integral_one
    {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ f : G → ℂ, IsBruhatSmooth G f ∧ (∀ g : G, (f g).im = 0 ∧ 0 ≤ (f g).re) ∧
      tsupport f ⊆ W ∧ ∫ g, f g ∂μ = 1 := by
  have hbot_comp : CompactSpace (⊥ : Subgroup G) := by
    have _ : Subsingleton (⊥ : Subgroup G) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
    exact Finite.compactSpace
  obtain ⟨U, _, _, _, hadmU⟩ :=
    exists_open_almostConnected_admitsLieApproximation (⊥ : Subgroup G) hbot_comp
  obtain ⟨J, pJ, dJ, neJ, N, htower⟩ := hadmU
  let _ := pJ; have _ := dJ; have _ := neJ
  obtain ⟨hlieN, _, _, hnhdsN⟩ := (Subgroup.isLieApproximationTower_iff N).mp htower
  obtain ⟨C, hC_nhds, hC_sub, hC_comp⟩ :=
    local_compact_nhds (Filter.inter_mem (U.isOpen.mem_nhds U.one_mem) hW)
  have h1_intC : (1 : G) ∈ interior C := mem_interior_iff_mem_nhds.mpr hC_nhds
  have hpre : (fun p : G × G ↦ p.1 * p.2) ⁻¹' interior C ∈ 𝓝 ((1 : G), (1 : G)) :=
    continuous_mul.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by simpa using h1_intC))
  rw [nhds_prod_eq] at hpre
  obtain ⟨A₁, hA₁_nhds, A₂, hA₂_nhds, hA_prod⟩ := Filter.mem_prod_iff.mp hpre
  obtain ⟨V₀, hV₀_sub, hV₀_open, h1V₀⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem hA₁_nhds hA₂_nhds)
      (U.isOpen.mem_nhds U.one_mem))
  have hV₀_mul : ∀ x ∈ V₀, ∀ y ∈ V₀, x * y ∈ C := fun x hx y hy ↦
    interior_subset (@hA_prod (x, y) ⟨(hV₀_sub hx).1.1, (hV₀_sub hy).1.2⟩)
  let V₁ : Set U := (Subtype.val : U → G) ⁻¹' V₀
  have hV₁_open : IsOpen V₁ := hV₀_open.preimage continuous_subtype_val
  obtain ⟨j, hj⟩ := hnhdsN V₁ (hV₁_open.mem_nhds h1V₀)
  obtain ⟨hNj_comp, hNj_norm, hQ_t2, d, cs, hlieQ⟩ :=
    (Subgroup.isLieQuotientKernel_iff (N j)).mp (hlieN j)
  let _ : (N j).Normal := hNj_norm
  let L := U ⧸ N j
  have _ : T2Space L := hQ_t2
  have _ : IsTopologicalGroup L := hlieQ.isTopologicalGroup
  have _ : LocallyCompactSpace L := by
    let _ := cs
    have _ : LieGroup (𝓡 d) ∞ L := (hasSmoothRealLieStructure_iff d L cs).mp hlieQ
    exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) L
  let _ : MeasurableSpace L := borel L
  have _ : BorelSpace L := ⟨rfl⟩
  let μL : Measure L := Measure.haar
  have hqV₁_nhds : (QuotientGroup.mk : U → L) '' V₁ ∈ 𝓝 (1 : L) :=
    (QuotientGroup.isOpenMap_coe _ hV₁_open).mem_nhds ⟨1, h1V₀, rfl⟩
  obtain ⟨η₀, hη₀_sm, hη₀_nn, hη₀_int, hη₀_supp⟩ :=
    exists_smooth_cc_nonneg_integral_one_tsupport_subset hlieQ μL hqV₁_nhds
  have hη₀_ne : (η₀ : L → ℝ) ≠ 0 := fun h0 ↦
    one_ne_zero (hη₀_int.symm.trans (by simp [h0]))
  obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hη₀_ne
  obtain ⟨u₀, rfl⟩ := QuotientGroup.mk_surjective q₀
  let φ₀ : L → ℂ := fun q ↦ (η₀ q : ℂ)
  have hφ₀_sm : IsSmoothCompactlySupported cs φ₀ := by
    let _ := cs
    exact ⟨(Complex.ofRealCLM.contDiff.contMDiff).comp hη₀_sm,
      η₀.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  classical
  let ψ₀ : G → ℂ := fun g ↦
    if hg : g ∈ U then φ₀ (QuotientGroup.mk ⟨g, hg⟩) else 0
  have hψ₀_of_mem {g : G} (hg : g ∈ U) : ψ₀ g = φ₀ (QuotientGroup.mk ⟨g, hg⟩) := dite_eq_left hg
  have hψ₀_of_notMem {g : G} (hg : g ∉ U) : ψ₀ g = 0 := dite_eq_right hg
  have hψ₀_bruhat : IsBruhatSmooth G ψ₀ :=
    IsElementaryBruhatSmooth.isBruhatSmooth
      ⟨U, N j, hNj_norm, d, cs, hNj_comp, hQ_t2, hlieQ,
        fun _ hg ↦ hψ₀_of_notMem hg, φ₀, hφ₀_sm, fun u ↦ hψ₀_of_mem u.2⟩
  have hψ₀_re_nn (g : G) : (ψ₀ g).im = 0 ∧ 0 ≤ (ψ₀ g).re := by
    by_cases hg : g ∈ U
    · rw [hψ₀_of_mem hg]; exact ⟨Complex.ofReal_im _, hη₀_nn _⟩
    · rw [hψ₀_of_notMem hg]; exact ⟨Complex.zero_im, le_rfl⟩
  have hψ₀_eq_ofReal (g : G) : ψ₀ g = ((ψ₀ g).re : ℂ) :=
    Complex.ext rfl ((hψ₀_re_nn g).1.trans (Complex.ofReal_im _).symm)
  have hψ₀_supp_C : Function.support ψ₀ ⊆ C := fun g hg ↦ by
    by_cases hgU : g ∈ U
    · have hφ_ne : η₀ (QuotientGroup.mk ⟨g, hgU⟩) ≠ 0 := fun h0 ↦
        hg (by rw [hψ₀_of_mem hgU]; simp [φ₀, h0])
      obtain ⟨v, hvV₁, hv_eq⟩ := hη₀_supp (subset_tsupport _ hφ_ne)
      have hvinv_V₁ : v⁻¹ * ⟨g, hgU⟩ ∈ V₁ := hj (QuotientGroup.eq.mp hv_eq)
      have hmul_eq : (v : G) * ((v⁻¹ * ⟨g, hgU⟩ : U) : G) = g := by
        change v.1 * (v.1⁻¹ * g) = g; group
      exact hmul_eq ▸ hV₀_mul v.1 hvV₁ (v.1⁻¹ * g) hvinv_V₁
    · exact absurd (hψ₀_of_notMem hgU) hg
  have hψ₀_tsupp_W : tsupport ψ₀ ⊆ W :=
    (closure_minimal hψ₀_supp_C hC_comp.isClosed).trans fun _ hx ↦ (hC_sub hx).2
  have hI₀_pos : 0 < ∫ g, (ψ₀ g).re ∂μ :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := u₀.1)
      (Complex.continuous_re.comp hψ₀_bruhat.continuous)
      (hψ₀_bruhat.hasCompactSupport.comp_left Complex.zero_re)
      (fun g ↦ (hψ₀_re_nn g).2) (by simpa [hψ₀_of_mem u₀.2, φ₀] using hq₀)
  let I₀ : ℝ := ∫ g, (ψ₀ g).re ∂μ
  let f : G → ℂ := ((I₀⁻¹ : ℝ) : ℂ) • ψ₀
  have hf_eq (g : G) : f g = (((I₀⁻¹ * (ψ₀ g).re : ℝ)) : ℂ) := by
    change ((I₀⁻¹ : ℝ) : ℂ) * ψ₀ g = (((I₀⁻¹ * (ψ₀ g).re : ℝ)) : ℂ)
    conv_lhs => rw [hψ₀_eq_ofReal g]
    rw [← Complex.ofReal_mul]
  refine ⟨f, hψ₀_bruhat.const_smul _, fun g ↦ ?_,
    (tsupport_smul_subset_right (fun _ : G ↦ ((I₀⁻¹ : ℝ) : ℂ)) ψ₀).trans hψ₀_tsupp_W, ?_⟩
  · rw [hf_eq g]
    exact ⟨Complex.ofReal_im _, mul_nonneg (inv_nonneg.mpr hI₀_pos.le) (hψ₀_re_nn g).2⟩
  · simp_rw [hf_eq]
    rw [integral_complex_ofReal, integral_const_mul, inv_mul_cancel₀ hI₀_pos.ne',
      Complex.ofReal_one]

end BruhatDiracNet

/-! ### The Dixmier–Segal Type I abstract Plancherel theorem -/

section DixmierSegal

/-- **Dixmier–Segal Type I Abstract Plancherel Theorem** (Segal 1950; Dixmier 1977,
Chapter 18): every second-countable unimodular Type I locally compact Hausdorff topological
group $G$ equipped with its Borel $\sigma$-algebra and a left Haar measure $\mu$ admits a
Plancherel dual realization over a standard Borel space $X$.

In the Segal–Dixmier proof, disintegrating the left regular representation $\lambda$ on
$L^2(G, \mu)$ over the center of $\lambda(G)''$ along Glimm's standard Borel cross-section $X$ of
$\widehat{G}$ and comparing the unimodular left-Hilbert-algebra trace
$\tau(\lambda(f)^* \lambda(f)) = \int_G |f|^2\,d\mu$ against the canonical fiber operator trace
$\mathrm{tr}_{H_x}$ yields $\mu_{\mathrm{Pl}}$ via a positive Radon–Nikodym weight. -/
theorem dixmier_segal_exists_isPlancherelDual
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    (huni : MeasureTheory.IsUnimodularGroup G) (htypeI : IsTypeIGroup G) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μPl : Measure X)
      (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x)) (_ : ∀ x, InnerProductSpace ℂ (H x))
      (_ : ∀ x, CompleteSpace (H x)) (e : ℕ → ∀ x : X, H x)
      (π : ∀ x : X, ContRepresentation ℂ G (H x)),
      IsPlancherelDual μ μPl e π :=
  Plancherel.dixmier_segal_exists_isPlancherelDual_proof.{u, v} G μ huni htypeI

/-- **Abelian Plancherel Theorem**: every second-countable locally compact Hausdorff commutative
topological group $G$ equipped with its Borel $\sigma$-algebra and a left Haar measure $\mu$ admits
a Plancherel dual realization over a standard Borel space $X$. -/
theorem exists_isPlancherelDual_of_commGroup
    (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μPl : Measure X)
      (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x)) (_ : ∀ x, InnerProductSpace ℂ (H x))
      (_ : ∀ x, CompleteSpace (H x)) (e : ℕ → ∀ x : X, H x)
      (π : ∀ x : X, ContRepresentation ℂ G (H x)),
      IsPlancherelDual μ μPl e π :=
  dixmier_segal_exists_isPlancherelDual G μ
    (MeasureTheory.isUnimodularGroup_of_commGroup G) (isTypeIGroup_of_commGroup G)

/-- Joint `[Nontrivial]` (under standard Lean axioms) non-vacuity witness for the hypotheses and
conclusion of
`dixmier_segal_exists_isPlancherelDual`: discrete `Multiplicative (ZMod 2)` is a nontrivial
second-countable unimodular Type I locally compact Hausdorff Borel group admitting a Plancherel
dual realization over the standard Borel space `Bool`. -/
theorem exists_nontrivial_dixmierSegalPlancherel_witness :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : SecondCountableTopology G)
      (_ : MeasurableSpace G) (_ : BorelSpace G) (μ : Measure G) (_ : μ.IsHaarMeasure)
      (_ : Nontrivial G),
      MeasureTheory.IsUnimodularGroup G ∧ IsTypeIGroup G ∧
      ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μPl : Measure X)
        (H : X → Type) (_ : ∀ x, NormedAddCommGroup (H x)) (_ : ∀ x, InnerProductSpace ℂ (H x))
        (_ : ∀ x, CompleteSpace (H x)) (e : ℕ → ∀ x : X, H x)
        (π : ∀ x : X, ContRepresentation ℂ G (H x)),
        IsPlancherelDual μ μPl e π := by
  let G := Multiplicative (ZMod 2)
  have _ : DiscreteTopology G := ⟨DiscreteTopology.eq_bot (α := ZMod 2)⟩
  have _ : BorelSpace (ZMod 2) := ⟨borel_eq_top_of_discrete.symm⟩
  let μ : Measure G := Measure.haar
  have hnt : Nontrivial G :=
    ⟨⟨1, Multiplicative.ofAdd 1, fun h ↦ zero_ne_one (congrArg Multiplicative.toAdd h)⟩⟩
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, μ, inferInstance, hnt,
    MeasureTheory.isUnimodularGroup_of_commGroup G, isTypeIGroup_of_commGroup G,
    Bool, inferInstance, inferInstance, zmodTwoPlancherelMeasure μ, fun _ ↦ ℂ,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ _ ↦ (1 : ℂ), zmodTwoPlancherelRep, isPlancherelDual_zmod_two μ⟩

end DixmierSegal

/-! ### Polarized Parseval identity and trace-class Plancherel inversion -/

section PlancherelInversion

private lemma four_mul_conj_mul_complex (z w : ℂ) :
    4 * (star z * w) =
      (‖w + z‖ : ℂ) ^ 2 - (‖w - z‖ : ℂ) ^ 2 -
        Complex.I * (‖w - Complex.I * z‖ : ℂ) ^ 2 +
        Complex.I * (‖w + Complex.I * z‖ : ℂ) ^ 2 := by
  have hinner : ⟪z, w⟫_ℂ = star z * w := mul_comm w (starRingEnd ℂ z)
  have h3 : ‖w - Complex.I * z‖ = ‖z + Complex.I * w‖ := by
    have heq : w - Complex.I * z = (-Complex.I) * (z + Complex.I * w) := by
      calc w - Complex.I * z
          = -w * (Complex.I * Complex.I) - Complex.I * z := by rw [Complex.I_mul_I]; ring
        _ = (-Complex.I) * (z + Complex.I * w) := by ring
    rw [heq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have h4 : ‖w + Complex.I * z‖ = ‖z - Complex.I * w‖ := by
    have heq : w + Complex.I * z = Complex.I * (z - Complex.I * w) := by
      calc w + Complex.I * z
          = -w * (Complex.I * Complex.I) + Complex.I * z := by rw [Complex.I_mul_I]; ring
        _ = Complex.I * (z - Complex.I * w) := by ring
    rw [heq, norm_mul, Complex.norm_I, one_mul]
  rw [← hinner, inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) z w]
  simp only [RCLike.I_to_complex, smul_eq_mul, add_comm z w, norm_sub_rev z w, ← h3, ← h4]
  calc 4 * (((‖w + z‖ : ℂ) ^ 2 - (‖w - z‖ : ℂ) ^ 2 +
          ((‖w + Complex.I * z‖ : ℂ) ^ 2 -
            (‖w - Complex.I * z‖ : ℂ) ^ 2) * Complex.I) / 4)
      = (‖w + z‖ : ℂ) ^ 2 - (‖w - z‖ : ℂ) ^ 2 -
          Complex.I * (‖w - Complex.I * z‖ : ℂ) ^ 2 +
          Complex.I * (‖w + Complex.I * z‖ : ℂ) ^ 2 := by ring

private lemma integral_polarized_combination {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {a b c d : α → ℂ} (ha : Integrable a ν) (hb : Integrable b ν)
    (hc : Integrable c ν) (hd : Integrable d ν) :
    (∫ x, (a x - b x - Complex.I * c x + Complex.I * d x) ∂ν) =
      (∫ x, a x ∂ν) - (∫ x, b x ∂ν) - Complex.I * (∫ x, c x ∂ν) + Complex.I * (∫ x, d x ∂ν) := by
  have h1 : Integrable (fun x ↦ a x - b x) ν := ha.sub hb
  have h2 : Integrable (fun x ↦ Complex.I * c x) ν := hc.const_mul Complex.I
  have h3 : Integrable (fun x ↦ Complex.I * d x) ν := hd.const_mul Complex.I
  have h12 : Integrable (fun x ↦ a x - b x - Complex.I * c x) ν := h1.sub h2
  rw [integral_add h12 h3, integral_sub h1 h2, integral_sub ha hb,
    integral_const_mul, integral_const_mul]

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]
  {X : Type*} [MeasurableSpace X] {μPl : Measure X}
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]
  {e : ℕ → ∀ x : X, H x} {π : ∀ x : X, ContRepresentation ℂ G (H x)}

private lemma ae_four_mul_hilbertSchmidtInner_fiberOp (hPl : IsPlancherelDual μ μPl e π)
    {f₁ f₂ : G → ℂ} (hf₁ : IsBruhatSmooth G f₁) (hf₂ : IsBruhatSmooth G f₂) :
    (fun x : X ↦ 4 * (hPl.fiberOp hf₁.toCc x).hilbertSchmidtInner (hPl.fiberOp hf₂.toCc x))
      =ᶠ[ae μPl]
      fun x : X ↦
        ((hPl.fiberOp (hf₂.add hf₁).toCc x).hilbertSchmidtNorm : ℂ) ^ 2 -
          ((hPl.fiberOp (hf₂.sub hf₁).toCc x).hilbertSchmidtNorm : ℂ) ^ 2 -
          Complex.I *
            ((hPl.fiberOp (hf₂.sub (hf₁.const_smul Complex.I)).toCc x).hilbertSchmidtNorm : ℂ) ^
              2 +
          Complex.I *
            ((hPl.fiberOp (hf₂.add (hf₁.const_smul Complex.I)).toCc x).hilbertSchmidtNorm : ℂ) ^
              2 := by
  have hcc_add : (hf₂.add hf₁).toCc = hf₂.toCc + hf₁.toCc := by ext; rfl
  have hcc_sub : (hf₂.sub hf₁).toCc = hf₂.toCc - hf₁.toCc := by ext; rfl
  have hcc_subI : (hf₂.sub (hf₁.const_smul Complex.I)).toCc =
      hf₂.toCc - Complex.I • hf₁.toCc := by ext; rfl
  have hcc_addI : (hf₂.add (hf₁.const_smul Complex.I)).toCc =
      hf₂.toCc + Complex.I • hf₁.toCc := by ext; rfl
  filter_upwards [hPl.ae_isHilbertSchmidt (f := hf₁.toCc) hf₁,
    hPl.ae_isHilbertSchmidt (f := hf₂.toCc) hf₂] with x hx₁ hx₂
  rw [hcc_add, hcc_sub, hcc_subI, hcc_addI, hPl.fiberOp_add, hPl.fiberOp_sub, hPl.fiberOp_sub,
    hPl.fiberOp_add, hPl.fiberOp_smul]
  exact ContinuousLinearMap.four_mul_hilbertSchmidtInner hx₁ hx₂

private lemma integrable_complex_sq_hilbertSchmidtNorm_fiberOp (hPl : IsPlancherelDual μ μPl e π)
    {u : G → ℂ} (hu : IsBruhatSmooth G u) :
    Integrable (fun x : X ↦ ((hPl.fiberOp hu.toCc x).hilbertSchmidtNorm : ℂ) ^ 2) μPl := by
  have hr : Integrable
      (fun x : X ↦ (((hPl.fiberOp hu.toCc x).hilbertSchmidtNorm ^ 2 : ℝ) : ℂ)) μPl :=
    (hPl.integrable_sq_hilbertSchmidtNorm (f := hu.toCc) hu).ofReal
  simpa only [Complex.ofReal_pow] using hr

/-- **Integrability of polarized Hilbert–Schmidt fiber inner products.** Under a Plancherel dual
realization, for all Bruhat test functions $f_1, f_2 \in \mathcal{D}(G)$, the map
$x \mapsto \langle \pi_x(f_1), \pi_x(f_2) \rangle_{\mathrm{HS}}$ is $\mu_{\mathrm{Pl}}$-integrable
on $X$. -/
theorem IsPlancherelDual.integrable_hilbertSchmidtInner (hPl : IsPlancherelDual μ μPl e π)
    {f₁ f₂ : G → ℂ} (hf₁ : IsBruhatSmooth G f₁) (hf₂ : IsBruhatSmooth G f₂) :
    Integrable
      (fun x : X ↦ (hPl.fiberOp hf₁.toCc x).hilbertSchmidtInner (hPl.fiberOp hf₂.toCc x)) μPl := by
  have hrhs_int : Integrable (fun x : X ↦
      (((hPl.fiberOp (hf₂.add hf₁).toCc x).hilbertSchmidtNorm : ℂ) ^ 2 -
        ((hPl.fiberOp (hf₂.sub hf₁).toCc x).hilbertSchmidtNorm : ℂ) ^ 2 -
        Complex.I *
          ((hPl.fiberOp (hf₂.sub (hf₁.const_smul Complex.I)).toCc x).hilbertSchmidtNorm : ℂ) ^ 2 +
        Complex.I *
          ((hPl.fiberOp (hf₂.add (hf₁.const_smul Complex.I)).toCc x).hilbertSchmidtNorm : ℂ) ^ 2))
      μPl :=
    (((integrable_complex_sq_hilbertSchmidtNorm_fiberOp hPl (hf₂.add hf₁)).sub
        (integrable_complex_sq_hilbertSchmidtNorm_fiberOp hPl (hf₂.sub hf₁))).sub
      ((integrable_complex_sq_hilbertSchmidtNorm_fiberOp hPl
        (hf₂.sub (hf₁.const_smul Complex.I))).const_mul Complex.I)).add
      ((integrable_complex_sq_hilbertSchmidtNorm_fiberOp hPl
        (hf₂.add (hf₁.const_smul Complex.I))).const_mul Complex.I)
  have h4_int : Integrable
      (fun x : X ↦ 4 * (hPl.fiberOp hf₁.toCc x).hilbertSchmidtInner (hPl.fiberOp hf₂.toCc x))
      μPl :=
    hrhs_int.congr (ae_four_mul_hilbertSchmidtInner_fiberOp hPl hf₁ hf₂).symm
  simpa only [inv_mul_cancel_left₀ (by norm_num : (4 : ℂ) ≠ 0)] using h4_int.const_mul (4 : ℂ)⁻¹

/-- **Polarized $L^2$–Hilbert–Schmidt Parseval Identity.** Under a Plancherel dual realization,
for all Bruhat test functions $f_1, f_2 \in \mathcal{D}(G)$,
$\int_G \overline{f_1(g)}\,f_2(g)\,d\mu(g) =
\int_X \langle \pi_x(f_1), \pi_x(f_2) \rangle_{\mathrm{HS}}\,d\mu_{\mathrm{Pl}}(x)$. -/
theorem IsPlancherelDual.integral_star_mul_eq_integral_hilbertSchmidtInner
    (hPl : IsPlancherelDual μ μPl e π) {f₁ f₂ : G → ℂ}
    (hf₁ : IsBruhatSmooth G f₁) (hf₂ : IsBruhatSmooth G f₂) :
    (∫ g : G, star (f₁ g) * f₂ g ∂μ) =
      ∫ x : X, (hPl.fiberOp hf₁.toCc x).hilbertSchmidtInner (hPl.fiberOp hf₂.toCc x) ∂μPl := by
  have hterm {u : G → ℂ} (hu : IsBruhatSmooth G u) :
      (∫ g : G, (‖u g‖ : ℂ) ^ 2 ∂μ) =
        ∫ x : X, ((hPl.fiberOp hu.toCc x).hilbertSchmidtNorm : ℂ) ^ 2 ∂μPl := by
    simp_rw [← Complex.ofReal_pow]
    rw [integral_complex_ofReal, integral_complex_ofReal]
    exact congrArg Complex.ofReal (hPl.integral_norm_sq_eq (f := hu.toCc) hu)
  have hintG {u : G → ℂ} (hu : IsBruhatSmooth G u) :
      Integrable (fun g : G ↦ (‖u g‖ : ℂ) ^ 2) μ := by
    have hc : Continuous (fun g : G ↦ (‖u g‖ : ℂ) ^ 2) :=
      (Complex.continuous_ofReal.comp (continuous_norm.comp hu.continuous)).pow 2
    have hsupp : HasCompactSupport (fun g : G ↦ (‖u g‖ : ℂ) ^ 2) :=
      HasCompactSupport.comp_left (g := fun z : ℂ ↦ (‖z‖ : ℂ) ^ 2) hu.hasCompactSupport
        (by norm_num)
    exact hc.integrable_of_hasCompactSupport hsupp
  have h4_eq : 4 * (∫ g : G, star (f₁ g) * f₂ g ∂μ) =
      4 * ∫ x : X,
        (hPl.fiberOp hf₁.toCc x).hilbertSchmidtInner (hPl.fiberOp hf₂.toCc x) ∂μPl := by
    rw [← integral_const_mul, ← integral_const_mul,
      integral_congr_ae (ae_four_mul_hilbertSchmidtInner_fiberOp hPl hf₁ hf₂)]
    have hptG : (fun g : G ↦ 4 * (star (f₁ g) * f₂ g)) =
        fun g : G ↦ (‖(f₂ + f₁) g‖ : ℂ) ^ 2 - (‖(f₂ - f₁) g‖ : ℂ) ^ 2 -
          Complex.I * (‖(f₂ - Complex.I • f₁) g‖ : ℂ) ^ 2 +
          Complex.I * (‖(f₂ + Complex.I • f₁) g‖ : ℂ) ^ 2 :=
      funext fun g ↦ four_mul_conj_mul_complex (f₁ g) (f₂ g)
    rw [hptG,
      integral_polarized_combination μ (hintG (hf₂.add hf₁)) (hintG (hf₂.sub hf₁))
        (hintG (hf₂.sub (hf₁.const_smul Complex.I)))
        (hintG (hf₂.add (hf₁.const_smul Complex.I))),
      integral_polarized_combination μPl
        (integrable_complex_sq_hilbertSchmidtNorm_fiberOp hPl (hf₂.add hf₁))
        (integrable_complex_sq_hilbertSchmidtNorm_fiberOp hPl (hf₂.sub hf₁))
        (integrable_complex_sq_hilbertSchmidtNorm_fiberOp hPl
          (hf₂.sub (hf₁.const_smul Complex.I)))
        (integrable_complex_sq_hilbertSchmidtNorm_fiberOp hPl
          (hf₂.add (hf₁.const_smul Complex.I))),
      hterm (hf₂.add hf₁), hterm (hf₂.sub hf₁),
      hterm (hf₂.sub (hf₁.const_smul Complex.I)),
      hterm (hf₂.add (hf₁.const_smul Complex.I))]
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4_eq

private lemma fiberOp_eq_sum_adjoint_comp_of_factorization
    (hPl : IsPlancherelDual μ μPl e π) {φ : G → ℂ} (hφ : IsBruhatSmooth G φ)
    {k : ℕ} {φ₁ φ₂ : Fin k → G → ℂ}
    (h₁ : ∀ r : Fin k, IsBruhatSmooth G (φ₁ r))
    (h₂ : ∀ r : Fin k, IsBruhatSmooth G (φ₂ r))
    (heq : ∀ g : G, φ g = ∑ r : Fin k, MeasureTheory.haarConv μ (h₁ r).toCc (h₂ r).toCc g)
    (x : X) :
    hPl.fiberOp hφ.toCc x =
      ∑ r : Fin k,
        ContinuousLinearMap.adjoint
          (hPl.fiberOp ((h₁ r).haarStar_of_unimodular hPl.isUnimodularGroup).toCc x) ∘L
          hPl.fiberOp (h₂ r).toCc x := by
  let hψ (r : Fin k) : IsBruhatSmooth G (MeasureTheory.haarStar (h₁ r).toCc : G → ℂ) :=
    (h₁ r).haarStar_of_unimodular hPl.isUnimodularGroup
  have hψ_cc (r : Fin k) : (hψ r).toCc = MeasureTheory.haarStar (h₁ r).toCc := by ext; rfl
  have hφ_cc : hφ.toCc = ∑ r : Fin k, MeasureTheory.haarConv μ (h₁ r).toCc (h₂ r).toCc := by
    ext g
    exact (heq g).trans
      (map_sum (AddMonoidHom.mk' (fun u : C_c(G, ℂ) ↦ u g) fun _ _ ↦ rfl) _ Finset.univ).symm
  rw [hφ_cc, hPl.fiberOp_finset_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hstar_inv : MeasureTheory.haarStar (hψ r).toCc = (h₁ r).toCc := by
    rw [hψ_cc r, MeasureTheory.haarStar_haarStar]
  conv_lhs => rw [← hstar_inv]
  rw [hPl.fiberOp_haarConv, hPl.fiberOp_haarStar]

private lemma ae_sum_adjoint_comp_isHilbertSchmidt (hPl : IsPlancherelDual μ μPl e π)
    {k : ℕ} {φ₁ φ₂ : Fin k → G → ℂ}
    (h₁ : ∀ r : Fin k, IsBruhatSmooth G (φ₁ r))
    (h₂ : ∀ r : Fin k, IsBruhatSmooth G (φ₂ r)) :
    ∀ᵐ x ∂μPl, ∀ r : Fin k,
      (hPl.fiberOp ((h₁ r).haarStar_of_unimodular hPl.isUnimodularGroup).toCc x).IsHilbertSchmidt ∧
      (hPl.fiberOp (h₂ r).toCc x).IsHilbertSchmidt :=
  eventually_all.mpr fun r ↦
    (hPl.ae_isHilbertSchmidt
      (f := ((h₁ r).haarStar_of_unimodular hPl.isUnimodularGroup).toCc)
      ((h₁ r).haarStar_of_unimodular hPl.isUnimodularGroup)).and
      (hPl.ae_isHilbertSchmidt (f := (h₂ r).toCc) (h₂ r))

private lemma ae_operatorTrace_fiberOp_eq_sum (hPl : IsPlancherelDual μ μPl e π)
    {φ : G → ℂ} (hφ : IsBruhatSmooth G φ) {k : ℕ} {φ₁ φ₂ : Fin k → G → ℂ}
    (h₁ : ∀ r : Fin k, IsBruhatSmooth G (φ₁ r))
    (h₂ : ∀ r : Fin k, IsBruhatSmooth G (φ₂ r))
    (heq : ∀ g : G, φ g = ∑ r : Fin k, MeasureTheory.haarConv μ (h₁ r).toCc (h₂ r).toCc g) :
    (fun x : X ↦ (hPl.fiberOp hφ.toCc x).operatorTrace) =ᶠ[ae μPl]
      fun x : X ↦ ∑ r : Fin k,
        (hPl.fiberOp ((h₁ r).haarStar_of_unimodular hPl.isUnimodularGroup).toCc
          x).hilbertSchmidtInner (hPl.fiberOp (h₂ r).toCc x) := by
  filter_upwards [ae_sum_adjoint_comp_isHilbertSchmidt hPl h₁ h₂] with x hx
  rw [fiberOp_eq_sum_adjoint_comp_of_factorization hPl hφ h₁ h₂ heq x,
    ContinuousLinearMap.operatorTrace_sum_adjoint_comp
      (fun r _ ↦ (hx r).1) (fun r _ ↦ (hx r).2)]

/-- **Trace-class nuclearity and basis-independent diagonal trace of $\pi_x(\phi)$.** Under a
Plancherel dual realization, for every Bruhat convolution-factorizable test function
$\phi \in \mathcal{D}(G)$, for $\mu_{\mathrm{Pl}}$-almost every $x \in X$ the operator
$\pi_x(\phi)$ has finite nuclear gauge $\|\pi_x(\phi)\|_1 < \infty$ and summable basis-independent
diagonal trace agreeing with `operatorTrace` across every Hilbert basis of $H(x)$. -/
theorem IsPlancherelDual.ae_nuclearENorm_lt_top_and_hasSummableDiagonalTrace
    (hPl : IsPlancherelDual μ μPl e π) {φ : G → ℂ}
    (hφ : IsBruhatSmooth G φ) (hfac : IsBruhatConvFactorizable μ φ) :
    ∀ᵐ x ∂μPl,
      (hPl.fiberOp hφ.toCc x).nuclearENorm < ⊤ ∧
      ∀ (ι : Type v) (b : HilbertBasis ι ℂ (H x)),
        (hPl.fiberOp hφ.toCc x).HasSummableDiagonalTrace b ∧
        (∑' i : ι, ⟪b i, (hPl.fiberOp hφ.toCc x) (b i)⟫_ℂ) =
          (hPl.fiberOp hφ.toCc x).operatorTrace := by
  obtain ⟨k, φ₁, φ₂, h₁, h₂, heq⟩ := hfac
  filter_upwards [ae_sum_adjoint_comp_isHilbertSchmidt hPl h₁ h₂] with x hx
  rw [fiberOp_eq_sum_adjoint_comp_of_factorization hPl hφ h₁ h₂ heq x]
  refine ⟨ContinuousLinearMap.nuclearENorm_sum_adjoint_comp_lt_top
      (fun r _ ↦ (hx r).1) (fun r _ ↦ (hx r).2), fun ι b ↦ ⟨?_, ?_⟩⟩
  · exact ContinuousLinearMap.hasSummableDiagonalTrace_sum_adjoint_comp
      (fun r _ ↦ (hx r).1) (fun r _ ↦ (hx r).2) b
  · rw [ContinuousLinearMap.tsum_inner_sum_adjoint_comp
        (fun r _ ↦ (hx r).1) (fun r _ ↦ (hx r).2) b,
      ContinuousLinearMap.operatorTrace_sum_adjoint_comp
        (fun r _ ↦ (hx r).1) (fun r _ ↦ (hx r).2)]

/-- **Integrability of $x \mapsto \mathrm{tr}\,\pi_x(\phi)$.** Under a Plancherel dual realization,
for every Bruhat convolution-factorizable test function $\phi \in \mathcal{D}(G)$, the map
$x \mapsto \mathrm{tr}\,\pi_x(\phi)$ is $\mu_{\mathrm{Pl}}$-integrable on $X$. -/
theorem IsPlancherelDual.integrable_operatorTrace
    (hPl : IsPlancherelDual μ μPl e π) {φ : G → ℂ}
    (hφ : IsBruhatSmooth G φ) (hfac : IsBruhatConvFactorizable μ φ) :
    Integrable (fun x : X ↦ (hPl.fiberOp hφ.toCc x).operatorTrace) μPl := by
  obtain ⟨k, φ₁, φ₂, h₁, h₂, heq⟩ := hfac
  exact (integrable_finsetSum Finset.univ fun r _ ↦
    hPl.integrable_hilbertSchmidtInner
      ((h₁ r).haarStar_of_unimodular hPl.isUnimodularGroup) (h₂ r)).congr
    (ae_operatorTrace_fiberOp_eq_sum hPl hφ h₁ h₂ heq).symm

/-- **Trace-Class Plancherel Inversion Formula.** Under a Plancherel dual realization, for every
Bruhat convolution-factorizable test function $\phi \in \mathcal{D}(G)$,
$\phi(1) = \int_X \mathrm{tr}\,\pi_x(\phi)\,d\mu_{\mathrm{Pl}}(x)$. -/
theorem IsPlancherelDual.eval_one_eq_integral_operatorTrace
    (hPl : IsPlancherelDual μ μPl e π) {φ : G → ℂ}
    (hφ : IsBruhatSmooth G φ) (hfac : IsBruhatConvFactorizable μ φ) :
    φ 1 = ∫ x : X, (hPl.fiberOp hφ.toCc x).operatorTrace ∂μPl := by
  obtain ⟨k, φ₁, φ₂, h₁, h₂, heq⟩ := hfac
  let hψ (r : Fin k) := (h₁ r).haarStar_of_unimodular hPl.isUnimodularGroup
  rw [integral_congr_ae (ae_operatorTrace_fiberOp_eq_sum hPl hφ h₁ h₂ heq),
    integral_finsetSum Finset.univ fun r _ ↦ hPl.integrable_hilbertSchmidtInner (hψ r) (h₂ r),
    heq 1]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← hPl.integral_star_mul_eq_integral_hilbertSchmidtInner (hψ r) (h₂ r),
    MeasureTheory.haarConv_apply]
  have hstar_ψ (g : G) : star (MeasureTheory.haarStar (h₁ r).toCc g) = φ₁ r g⁻¹ := by
    rw [hPl.isUnimodularGroup.haarStar_apply, star_star, IsBruhatSmooth.toCc_apply]
  simp_rw [hstar_ψ, IsBruhatSmooth.toCc_apply, mul_one]
  let F : G → ℂ := fun t ↦ φ₁ r t * φ₂ r t⁻¹
  have hF_cont : Continuous F := (h₁ r).continuous.mul ((h₂ r).continuous.comp continuous_inv)
  calc (∫ t : G, φ₁ r t * φ₂ r t⁻¹ ∂μ)
      = ∫ t : G, (Measure.modularCharacter t : ℝ) • F t ∂μ := by
          simp_rw [hPl.isUnimodularGroup _, NNReal.coe_one, one_smul, F]
    _ = ∫ g : G, F g⁻¹ ∂μ :=
          (TauCeti.integral_inv_eq_integral_modularCharacter_smul (μ := μ)
            hF_cont (h₁ r).hasCompactSupport.mul_right).symm
    _ = ∫ g : G, φ₁ r g⁻¹ * φ₂ r g ∂μ := by simp_rw [F, inv_inv]

/-- **Dixmier–Malliavin Plancherel Inversion.** Under any Plancherel dual realization on a
Hausdorff group $G$, every Bruhat test function $\phi \in \mathcal{D}(G)$ has almost-everywhere
trace-class fiber operators $\pi_x(\phi)$, $\mu_{\mathrm{Pl}}$-integrable operator trace, and
satisfies $\phi(1) = \int_X \mathrm{tr}\,\pi_x(\phi)\,d\mu_{\mathrm{Pl}}(x)$. -/
theorem IsPlancherelDual.eval_one_eq_integral_operatorTrace_of_isBruhatSmooth [T2Space G]
    (hPl : IsPlancherelDual μ μPl e π) {φ : G → ℂ} (hφ : IsBruhatSmooth G φ) :
    (∀ᵐ x ∂μPl, (hPl.fiberOp hφ.toCc x).nuclearENorm < ⊤ ∧
      ∀ (ι : Type v) (b : HilbertBasis ι ℂ (H x)),
        (hPl.fiberOp hφ.toCc x).HasSummableDiagonalTrace b ∧
        (∑' i : ι, ⟪b i, (hPl.fiberOp hφ.toCc x) (b i)⟫_ℂ) =
          (hPl.fiberOp hφ.toCc x).operatorTrace) ∧
    Integrable (fun x : X ↦ (hPl.fiberOp hφ.toCc x).operatorTrace) μPl ∧
    φ 1 = ∫ x : X, (hPl.fiberOp hφ.toCc x).operatorTrace ∂μPl := by
  have hfac := dixmier_malliavin_isBruhatConvFactorizable μ hφ
  exact ⟨hPl.ae_nuclearENorm_lt_top_and_hasSummableDiagonalTrace hφ hfac,
    hPl.integrable_operatorTrace hφ hfac,
    hPl.eval_one_eq_integral_operatorTrace hφ hfac⟩

/-- **Unconditional Locally Profinite Plancherel Inversion.** On every locally profinite group $G$,
under any Plancherel dual realization, every Bruhat test function $\phi \in \mathcal{D}(G)$
unconditionally has almost-everywhere trace-class fiber operators $\pi_x(\phi)$,
$\mu_{\mathrm{Pl}}$-integrable operator trace, and satisfies
$\phi(1) = \int_X \mathrm{tr}\,\pi_x(\phi)\,d\mu_{\mathrm{Pl}}(x)$. -/
theorem IsPlancherelDual.eval_one_eq_integral_operatorTrace_of_isLocallyProfinite
    (hLP : IsLocallyProfinite G) (hPl : IsPlancherelDual μ μPl e π)
    {φ : G → ℂ} (hφ : IsBruhatSmooth G φ) :
    (∀ᵐ x ∂μPl, (hPl.fiberOp hφ.toCc x).nuclearENorm < ⊤ ∧
      ∀ (ι : Type v) (b : HilbertBasis ι ℂ (H x)),
        (hPl.fiberOp hφ.toCc x).HasSummableDiagonalTrace b ∧
        (∑' i : ι, ⟪b i, (hPl.fiberOp hφ.toCc x) (b i)⟫_ℂ) =
          (hPl.fiberOp hφ.toCc x).operatorTrace) ∧
    Integrable (fun x : X ↦ (hPl.fiberOp hφ.toCc x).operatorTrace) μPl ∧
    φ 1 = ∫ x : X, (hPl.fiberOp hφ.toCc x).operatorTrace ∂μPl := by
  have hfac := isBruhatConvFactorizable_of_isLocallyProfinite hLP μ hφ
  exact ⟨hPl.ae_nuclearENorm_lt_top_and_hasSummableDiagonalTrace hφ hfac,
    hPl.integrable_operatorTrace hφ hfac,
    hPl.eval_one_eq_integral_operatorTrace hφ hfac⟩

end PlancherelInversion

/-- **Type I Plancherel Theorem with Trace-Class Inversion.** Every second-countable unimodular
Type I locally compact Hausdorff topological group $G$ equipped with its Borel $\sigma$-algebra and
a left Haar measure $\mu$ admits a Plancherel dual realization over a standard Borel space $X$ for
which every Bruhat test function $\phi \in \mathcal{D}(G)$ has $\mu_{\mathrm{Pl}}$-integrable
operator trace and satisfies $\phi(1) = \int_X \mathrm{tr}\,\pi_x(\phi)\,d\mu_{\mathrm{Pl}}(x)$. -/
@[megatheorem_corollary]
theorem exists_isPlancherelDual_with_inversion
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    (huni : MeasureTheory.IsUnimodularGroup G) (htypeI : IsTypeIGroup G) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μPl : Measure X)
      (H : X → Type v) (_ : ∀ x, NormedAddCommGroup (H x)) (_ : ∀ x, InnerProductSpace ℂ (H x))
      (_ : ∀ x, CompleteSpace (H x)) (e : ℕ → ∀ x : X, H x)
      (π : ∀ x : X, ContRepresentation ℂ G (H x)) (hPl : IsPlancherelDual μ μPl e π),
      ∀ {φ : G → ℂ} (hφ : IsBruhatSmooth G φ),
        Integrable (fun x : X ↦ (hPl.fiberOp hφ.toCc x).operatorTrace) μPl ∧
        φ 1 = ∫ x : X, (hPl.fiberOp hφ.toCc x).operatorTrace ∂μPl := by
  obtain ⟨X, mX, sbX, μPl, H, nH, iH, cH, e, π, hPl⟩ :=
    dixmier_segal_exists_isPlancherelDual.{u, v} G μ huni htypeI
  exact ⟨X, mX, sbX, μPl, H, nH, iH, cH, e, π, hPl, fun hφ ↦
    let ⟨_, hint, hinv⟩ := hPl.eval_one_eq_integral_operatorTrace_of_isBruhatSmooth hφ
    ⟨hint, hinv⟩⟩

end TopologicalGroup
