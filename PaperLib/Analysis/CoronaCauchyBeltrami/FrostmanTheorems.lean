/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Dyadic
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Frostman

import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanProof
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import PaperLib.Analysis.CoronaCauchyBeltrami.StolzFrostmanProof
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz

/-!
# Hoffman–Guillory–Izuchi–Sarason and Mortini–Nicolau CNBP Theorems

Unconditional proofs (under standard Lean axioms) of the Hoffman–Guillory–Izuchi–Sarason
trivial-part Carleson–Newman Blaschke characterization and the Mortini–Nicolau Stolz-angle
Frostman shift theorem on $H^\infty_b(B(0, 1))$ (`Complex.HInftyBanachAlg`), together with
base-case witnesses, hypothesis-sharpness counterexamples, and structural consequences:

1. **Base-case witnesses and hypothesis-sharpness counterexamples**:
   - For the Hoffman–Guillory–Izuchi–Sarason trivial-part CNBP characterization: unimodular
     constants `algebraMap ℂ _ u` ($\|u\| = 1$) and the non-constant coordinate inner function
     `hInftyCoord` ($z \mapsto z$, whose non-vanishing on $X_{\mathrm{triv}}$ is proved via
     removable-singularity division $f - f(0) = z \cdot g$ in $H^\infty_b(B(0, 1))$); and the
     sharpness counterexample $1 + \frac{1}{2} z_{\mathbb{D}}$, which is a unit (hence
     non-vanishing on $X_{\mathrm{triv}}$) yet neither inner nor Carleson–Newman.
   - For the Mortini–Nicolau Stolz-angle Frostman shift theorem: the degree-$1$ Blaschke product
     `hInftyCoord` and the nontrivial degree-$2$ finite Blaschke product `hInftyCoord ^ 2` (whose
     Frostman shift at $w \in B(0, 1) \setminus \{0\}$ factors explicitly as the degree-$2$ finite
     Blaschke product with zeros $\pm \sqrt{w}$); and the sharpness counterexample
     $\frac{1}{2} z_{\mathbb{D}}$, which satisfies $\|B\| \le 1$ and has its unique zero $0$ in
     $\Gamma_2(1)$ (`PaperLib.Complex.HasZerosInFiniteStolzUnion`), fails `IsBlaschkeElement`, and
     has a nowhere-vanishing non-unimodular Frostman shift at $w = \frac{1}{2}$ outside
     $\mathcal{F}$.
2. **Main theorems**:
   - `Complex.hoffmanGuilloryIzuchiSarason_trivialPart_cnbp` (Hoffman 1967;
     Guillory–Izuchi–Sarason 1984): compactness of $X_{\mathrm{triv}}$ in
     $\mathfrak{M}(H^\infty_b(B(0, 1)))$ and the characterization
     $B \in \mathcal{F} \iff \forall \varphi \in X_{\mathrm{triv}}, \varphi(B) \ne 0$ for inner
     elements $B$.
   - `Complex.mortiniNicolau_stolzFrostman_cnbp` (Mortini–Nicolau 2004): every nonzero Frostman
     shift $B_w$ ($w \in B(0, 1) \setminus \{0\}$) of a Blaschke element $B$ whose interior zeros
     lie in a finite union of Stolz angles belongs to $\mathcal{F}$.
3. **Unconditional consequences**: compactness of $X_{\mathrm{triv}}$, the inner CNBP non-vanishing
   criterion, uniform lower bounds and small perturbation non-vanishing on $X_{\mathrm{triv}}$,
   CNBP–outer perturbation factorizations, and the real-zero real Frostman shift specialization.

## Main results

- `Complex.hoffmanGuilloryIzuchiSarason_baseCase_unitConst`,
  `Complex.hoffmanGuilloryIzuchiSarason_baseCase_hInftyCoord`,
  `Complex.not_isCarlesonNewmanBlaschke_one_add_half_hInftyCoord`
- `Complex.mortiniNicolau_baseCase_hInftyCoord`,
  `Complex.isBlaschkeElement_hInftyCoord_sq`,
  `Complex.mortiniNicolau_baseCase_hInftyCoord_sq`,
  `Complex.not_isCarlesonNewmanBlaschke_frostmanShift_half_hInftyCoord`
- `Complex.hoffmanGuilloryIzuchiSarason_trivialPart_cnbp`,
  `Complex.mortiniNicolau_stolzFrostman_cnbp`
- `Complex.isCompact_trivialGleasonLocus`,
  `Complex.isCarlesonNewmanBlaschke_iff_forall_trivialGleasonLocus_ne_zero`,
  `Complex.exists_pos_le_norm_trivialGleasonLocus_of_isInner`,
  `Complex.exists_pos_forall_apply_add_smul_ne_zero`,
  `Complex.exists_pos_le_norm_trivialGleasonLocus_of_cnbp`,
  `Complex.exists_pos_forall_apply_add_smul_ne_zero_of_cnbp`,
  `Complex.exists_inner_outer_isUnit_of_forall_trivialGleasonLocus_ne_zero`,
  `Complex.exists_cnbp_outer_isUnit_perturbation_of_isInner`,
  `Complex.exists_cnbp_mul_isUnit_perturbation`,
  `Complex.isCarlesonNewmanBlaschke_real_frostmanShift`

## References

- K. Hoffman, *Bounded Analytic Functions and Gleason Parts*, Ann. of Math. **86** (1967),
  74–111 (doi:10.2307/1970361).
- C. Guillory, K. Izuchi, and D. Sarason, *Interpolating Blaschke products and division in
  Douglas algebras*, Proc. Roy. Irish Acad. Sect. A **84** (1984), 1–7.
- R. Mortini and A. Nicolau, *Frostman shifts of inner functions*, J. Anal. Math. **92** (2004),
  285–326 (doi:10.1007/bf02787765).
-/

public section

open Set Metric
open scoped ComplexConjugate

namespace Complex

open PaperLib.Complex

/-! ### 1. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section StandardAxiomsBaseCasesAndSharpness

private lemma exists_sub_eval_zero_eq_hInftyCoord_mul (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∃ g : HInftyBanachAlg (ball (0 : ℂ) 1),
      f - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))
        (f.1 ⟨0, mem_ball_self zero_lt_one⟩) = hInftyCoord * g := by
  let z₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  let F : ℂ → ℂ := bcfZeroExtend f.1
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) := f.2
  have hmaps : MapsTo F (ball (0 : ℂ) 1) (closedBall (F 0) (2 * ‖f‖)) := fun z _ ↦ by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖F z - F 0‖ ≤ ‖F z‖ + ‖F 0‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ :=
        add_le_add (norm_bcfZeroExtend_le_norm f z) (norm_bcfZeroExtend_le_norm f 0)
      _ = 2 * ‖f‖ := (two_mul _).symm
  have hdslope_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (dslope F 0) := by
    refine ⟨(differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr
        hF_diff, 2 * ‖f‖, by positivity, fun z hz ↦ ?_⟩
    simpa only [div_one] using norm_dslope_le_div_of_mapsTo_ball hF_diff hmaps hz
  refine ⟨toHInftyBanachAlg hdslope_hol, Subtype.ext ?_⟩
  ext z
  have hsub := sub_smul_dslope F 0 z.1
  simp only [sub_zero, smul_eq_mul] at hsub
  change f.1 z - (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (f.1 z₀)).1 z =
    z.1 * dslope F 0 z.1
  rw [Algebra.algebraMap_eq_smul_one]
  have hFz : F z.1 = f.1 z := bcfZeroExtend_of_mem f.1 z.2
  have hF0 : F 0 = f.1 z₀ := bcfZeroExtend_of_mem f.1 z₀.2
  simpa [hFz, hF0] using hsub.symm

/-- Base case (under standard Lean axioms) 1 for Hoffman–Guillory–Izuchi–Sarason: every unimodular
constant
`algebraMap ℂ _ u` ($\|u\| = 1$) is inner, belongs to the Carleson–Newman class $\mathcal{F}$,
and is non-vanishing on the trivial Gleason locus $X_{\mathrm{triv}}$. -/
theorem hoffmanGuilloryIzuchiSarason_baseCase_unitConst {u : ℂ} (hu : ‖u‖ = 1) :
    IsInnerElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) u) ∧
    IsCarlesonNewmanBlaschke (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) u) ∧
    ∀ φ ∈ trivialGleasonLocus,
      φ (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) u) ≠ 0 := by
  let u' : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  refine ⟨isInnerElement_algebraMap hu,
    (isInterpolatingBlaschkeElement_algebraMap u').isCarlesonNewmanBlaschke, fun φ _ ↦ ?_⟩
  rw [AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  exact norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)

/-- Base case (under standard Lean axioms) 2 for Hoffman–Guillory–Izuchi–Sarason: the non-constant
coordinate
element `hInftyCoord` ($z \mapsto z$) is inner, belongs to the Carleson–Newman class
$\mathcal{F}$, and satisfies $\varphi(z_{\mathbb{D}}) \ne 0$ for every
$\varphi \in X_{\mathrm{triv}}$ (since any character annihilating $z_{\mathbb{D}}$ equals
$\delta_0 \notin X_{\mathrm{triv}}$ via removable-singularity factorization
$f - f(0) = z_{\mathbb{D}} \cdot g$). -/
theorem hoffmanGuilloryIzuchiSarason_baseCase_hInftyCoord :
    IsInnerElement hInftyCoord ∧
    IsCarlesonNewmanBlaschke hInftyCoord ∧
    ∀ φ ∈ trivialGleasonLocus, φ hInftyCoord ≠ 0 := by
  refine ⟨isInnerElement_hInftyCoord, isCarlesonNewmanBlaschke_hInftyCoord,
    fun φ hφ hzero ↦ ?_⟩
  let z₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  have hφ_eq : φ = evalCharacter z₀ := by
    ext f
    obtain ⟨g, hg⟩ := exists_sub_eval_zero_eq_hInftyCoord_mul f
    have hmap := congrArg φ hg
    rw [map_sub, AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply, map_mul, hzero,
      zero_mul, sub_eq_zero] at hmap
    simpa [evalCharacter_apply] using hmap
  exact evalCharacter_notMem_trivialGleasonLocus z₀ (hφ_eq ▸ hφ)

/-- Under standard Lean axioms, hypothesis-sharpness counterexample for
Hoffman–Guillory–Izuchi–Sarason (dropping
`IsInnerElement`): the element $1 + \frac{1}{2} z_{\mathbb{D}} \in H^\infty_b(B(0, 1))$ is a
unit (hence non-vanishing on $X_{\mathrm{triv}}$), yet fails both `IsInnerElement` and
`IsCarlesonNewmanBlaschke`. -/
theorem not_isCarlesonNewmanBlaschke_one_add_half_hInftyCoord :
    ¬ IsInnerElement (1 + (1 / 2 : ℂ) • hInftyCoord) ∧
    IsUnit (1 + (1 / 2 : ℂ) • hInftyCoord) ∧
    (∀ φ ∈ trivialGleasonLocus, φ (1 + (1 / 2 : ℂ) • hInftyCoord) ≠ 0) ∧
    ¬ IsCarlesonNewmanBlaschke (1 + (1 / 2 : ℂ) • hInftyCoord) := by
  let f : HInftyBanachAlg (ball (0 : ℂ) 1) := 1 + (1 / 2 : ℂ) • hInftyCoord
  let z₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  let z₁ : ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), by
    rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_ofNat]; norm_num⟩
  have hf_z₁ : f.1 z₁ = (5 / 4 : ℂ) := by
    change (1 : ℂ) + (1 / 2 : ℂ) * (1 / 2 : ℂ) = 5 / 4; norm_num
  have hnot_inner : ¬ IsInnerElement f := fun hinner ↦ by
    have hle : ‖f.1 z₁‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_coe_le_norm f.1 z₁).trans hinner.norm_le_one
    rw [hf_z₁] at hle
    have h54 : ‖(5 / 4 : ℂ)‖ = 5 / 4 := by
      rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    linarith
  have hne_triv : ∀ φ ∈ trivialGleasonLocus, φ f ≠ 0 := fun φ _ h0 ↦ by
    rcases isUnit_one_add_half_coord with ⟨u, hu⟩
    have h1 : φ ((u : HInftyBanachAlg (ball (0 : ℂ) 1)) *
        (↑(u⁻¹) : HInftyBanachAlg (ball (0 : ℂ) 1))) = 1 := by rw [Units.mul_inv, map_one]
    rw [map_mul, hu, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hnot_cnbp : ¬ IsCarlesonNewmanBlaschke f := fun hcnbp ↦ by
    obtain ⟨u, hu⟩ := hcnbp.exists_algebraMap_of_forall_ne_zero
      isOuterElement_one_add_half_coord.apply_ne_zero
    have h0 := congrArg (fun g : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ g.1 z₀) hu
    have h1 := congrArg (fun g : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ g.1 z₁) hu
    have hu0 : (1 : ℂ) = (u : ℂ) := by
      simpa [f, z₀, Algebra.algebraMap_eq_smul_one] using h0
    have hu1 : (5 / 4 : ℂ) = (u : ℂ) := by
      simpa [hf_z₁, Algebra.algebraMap_eq_smul_one] using h1
    have hbad : (1 : ℂ) = 5 / 4 := hu0.trans hu1.symm
    norm_num at hbad
  exact ⟨hnot_inner, isUnit_one_add_half_coord, hne_triv, hnot_cnbp⟩

/-- Base case (under standard Lean axioms) 1 for Mortini–Nicolau: the degree-$1$ coordinate Blaschke
product
`hInftyCoord` is a Blaschke element with unique interior zero $0 \in \Gamma_2(1)$ whose Frostman
shift at every $w \in B(0, 1) \setminus \{0\}$ belongs to the Carleson–Newman class
$\mathcal{F}$. -/
theorem mortiniNicolau_baseCase_hInftyCoord :
    IsBlaschkeElement hInftyCoord ∧
    HasZerosInFiniteStolzUnion hInftyCoord ∧
    ∀ w : ball (0 : ℂ) 1, w.1 ≠ 0 →
      IsCarlesonNewmanBlaschke (frostmanShift w hInftyCoord
        isInterpolatingBlaschkeElement_hInftyCoord.isBlaschkeElement.norm_le_one) :=
  ⟨isInterpolatingBlaschkeElement_hInftyCoord.isBlaschkeElement,
    hasZerosInFiniteStolzUnion_hInftyCoord,
    fun w _ ↦ isCarlesonNewmanBlaschke_frostmanShift_hInftyCoord w⟩

/-- The squared coordinate element `hInftyCoord ^ 2` ($z \mapsto z^2$) is a finite Blaschke
element of degree $2$ in $H^\infty_b(B(0, 1))$. -/
theorem isBlaschkeElement_hInftyCoord_sq : IsBlaschkeElement (hInftyCoord ^ 2) := by
  have hA : ∀ a ∈ ((0 : ℂ) ::ₘ (0 : ℂ) ::ₘ 0), ‖a‖ < 1 := by
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | ha'
    · simp
    · rcases Multiset.mem_cons.mp ha' with rfl | ha''
      · simp
      · exact False.elim (Multiset.notMem_zero a ha'')
  refine Or.inl ⟨1, (0 : ℂ) ::ₘ (0 : ℂ) ::ₘ 0, hA, Subtype.ext ?_⟩
  ext z
  change z.1 ^ 2 = blaschkeProduct 1 ((0 : ℂ) ::ₘ (0 : ℂ) ::ₘ 0) z.1
  rw [blaschkeProduct_cons, blaschkeProduct_cons, blaschkeProduct_zero, blaschkeFactor_zero,
    Circle.coe_one, mul_one, sq]

/-- Base case (under standard Lean axioms) 2 for Mortini–Nicolau: the nontrivial degree-$2$ finite
Blaschke product
`hInftyCoord ^ 2` ($z \mapsto z^2$) is a Blaschke element with unique interior zero $0 \in
\Gamma_2(1)$, and for every $w \in B(0, 1) \setminus \{0\}$ its Frostman shift
$(z^2 - w)/(1 - \bar{w} z^2)$ factors explicitly as the degree-$2$ finite Blaschke product with
zeros $\pm \sqrt{w}$ and hence belongs to $\mathcal{F}$. -/
theorem mortiniNicolau_baseCase_hInftyCoord_sq :
    IsBlaschkeElement (hInftyCoord ^ 2) ∧
    HasZerosInFiniteStolzUnion (hInftyCoord ^ 2) ∧
    ∀ w : ball (0 : ℂ) 1, w.1 ≠ 0 →
      IsCarlesonNewmanBlaschke
        (frostmanShift w (hInftyCoord ^ 2) isBlaschkeElement_hInftyCoord_sq.norm_le_one) := by
  have hstolz : HasZerosInFiniteStolzUnion (hInftyCoord ^ 2) := by
    refine ⟨1, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ norm_one, fun z hz ↦ ?_⟩
    have hz0 : z.1 = 0 := by
      have hsq : z.1 ^ 2 = 0 := by simpa [sq] using hz
      exact sq_eq_zero_iff.mp hsq
    rw [Set.mem_iUnion, hz0]
    exact ⟨0, zero_mem_stolzAngle_one_two⟩
  refine ⟨isBlaschkeElement_hInftyCoord_sq, hstolz, fun w hw ↦ ?_⟩
  let a : ℂ := Complex.exp (Complex.log w.1 / 2)
  have ha_sq : a ^ 2 = w.1 := by
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw]
  have ha_lt : ‖a‖ < 1 := by
    have hsq_lt : ‖a‖ ^ 2 < 1 := by
      rw [← norm_pow, ha_sq]
      exact mem_ball_zero_iff.mp w.2
    nlinarith [norm_nonneg a]
  have hA : ∀ x ∈ (a ::ₘ (-a) ::ₘ 0), ‖x‖ < 1 := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact ha_lt
    · rcases Multiset.mem_cons.mp hx' with rfl | hx''
      · rwa [norm_neg]
      · exact False.elim (Multiset.notMem_zero x hx'')
  have heq : frostmanShift w (hInftyCoord ^ 2) isBlaschkeElement_hInftyCoord_sq.norm_le_one =
      finiteBlaschkeHInfty 1 hA := by
    refine Subtype.ext ?_
    ext z
    rw [coe_frostmanShift_apply, coe_finiteBlaschkeHInfty_apply, blaschkeProduct_cons,
      blaschkeProduct_cons, blaschkeProduct_zero, Circle.coe_one, mul_one, blaschkeFactor_def,
      blaschkeFactor_def, div_mul_div_comm]
    change (z.1 ^ 2 - w.1) / (1 - starRingEnd ℂ w.1 * z.1 ^ 2) =
      ((z.1 - a) * (z.1 - -a)) / ((1 - starRingEnd ℂ a * z.1) * (1 - starRingEnd ℂ (-a) * z.1))
    rw [map_neg, ← ha_sq, map_pow]
    congr 1 <;> ring
  rw [heq]
  exact isCarlesonNewmanBlaschke_finiteBlaschkeHInfty 1 hA

/-- Under standard Lean axioms, hypothesis-sharpness counterexample for Mortini–Nicolau (isolating
`IsBlaschkeElement` while retaining $\|B\| \le 1$ and `HasZerosInFiniteStolzUnion B`):
$B = \frac{1}{2} z_{\mathbb{D}}$ satisfies $\|B\| \le 1$ and has its unique interior zero $0 \in
\Gamma_2(1)$, fails `IsBlaschkeElement`, and at $w = \frac{1}{2} \in B(0, 1) \setminus \{0\}$ its
Frostman shift $(z / 2 - 1 / 2)/(1 - z / 4)$ is nowhere-vanishing on $B(0, 1)$ yet non-unimodular
at $0$, hence does not belong to $\mathcal{F}$. -/
theorem not_isCarlesonNewmanBlaschke_frostmanShift_half_hInftyCoord :
    ∃ (hB : ‖(1 / 2 : ℂ) • hInftyCoord‖ ≤ 1) (w : ball (0 : ℂ) 1),
      w.1 ≠ 0 ∧
      HasZerosInFiniteStolzUnion ((1 / 2 : ℂ) • hInftyCoord) ∧
      ¬ IsBlaschkeElement ((1 / 2 : ℂ) • hInftyCoord) ∧
      ¬ IsCarlesonNewmanBlaschke (frostmanShift w ((1 / 2 : ℂ) • hInftyCoord) hB) := by
  let B : HInftyBanachAlg (ball (0 : ℂ) 1) := (1 / 2 : ℂ) • hInftyCoord
  have hB_norm_eq : ‖B‖ = 1 / 2 := by
    have hsm : ‖B‖ = ‖(1 / 2 : ℂ)‖ * ‖hInftyCoord‖ :=
      norm_smul (1 / 2 : ℂ) hInftyCoord
    rw [hsm, norm_hInftyCoord, mul_one, norm_div, norm_one, Complex.norm_ofNat]
  have hB_norm : ‖B‖ ≤ 1 := by linarith
  let w : ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), by
    rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_ofNat]; norm_num⟩
  have hw0 : w.1 ≠ 0 := by dsimp [w]; norm_num
  have hstolz : HasZerosInFiniteStolzUnion B := by
    refine ⟨1, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ norm_one, fun z hz ↦ ?_⟩
    have hz0 : z.1 = 0 := by
      have hmul : (1 / 2 : ℂ) * z.1 = 0 := by simpa [B] using hz
      exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
    rw [Set.mem_iUnion, hz0]
    exact ⟨0, zero_mem_stolzAngle_one_two⟩
  have hnot_blaschke : ¬ IsBlaschkeElement B := by
    rintro (⟨u, A, hA, heq⟩ | ⟨u, z, hz, heq⟩)
    · have h1 : ‖B‖ = 1 := heq ▸ (isInnerElement_finiteBlaschkeHInfty u hA).norm_eq_one
      linarith
    · have hz_zero : z = fun _ : ℕ ↦ (0 : ℂ) := by
        funext k
        have hk0 : (blaschkeSeqHInfty u hz).1 ⟨z k, hz.1 k⟩ = 0 :=
          (coe_blaschkeSeqHInfty_eq_zero_iff u hz ⟨z k, hz.1 k⟩).mpr ⟨k, rfl⟩
        rw [← heq] at hk0
        have hmul : (1 / 2 : ℂ) * z k = 0 := by simpa [B] using hk0
        exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
      exact not_isBlaschkeSeq_const_zero (hz_zero ▸ hz)
  have hnot_cnbp : ¬ IsCarlesonNewmanBlaschke (frostmanShift w B hB_norm) := fun hcnbp ↦ by
    have hne : ∀ z : ball (0 : ℂ) 1, (frostmanShift w B hB_norm).1 z ≠ 0 := fun z hz0 ↦ by
      rw [coe_frostmanShift_apply] at hz0
      have hden_ne : 1 - starRingEnd ℂ w.1 * B.1 z ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          ((BoundedContinuousFunction.norm_coe_le_norm B.1 z).trans hB_norm)
          (mem_ball_zero_iff.mp w.2)
      have hnum0 : B.1 z - w.1 = 0 := (div_eq_zero_iff.mp hz0).resolve_right hden_ne
      have hz1 : z.1 = 1 := by
        have hmul : (1 / 2 : ℂ) * z.1 = 1 / 2 := sub_eq_zero.mp (by simpa [B, w] using hnum0)
        exact mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) (by simpa using hmul)
      have hlt : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
      rw [hz1, norm_one] at hlt
      exact lt_irrefl 1 hlt
    obtain ⟨u, hu⟩ := hcnbp.exists_algebraMap_of_forall_ne_zero hne
    have hval := congrArg (fun f : HInftyBanachAlg (ball (0 : ℂ) 1) ↦
      f.1 ⟨0, mem_ball_self zero_lt_one⟩) hu
    rw [coe_frostmanShift_apply] at hval
    have hu_eq : -(1 / 2 : ℂ) = (u : ℂ) := by
      simpa [B, w, Algebra.algebraMap_eq_smul_one] using hval
    have hnorm_u : ‖-(1 / 2 : ℂ)‖ = 1 := by rw [hu_eq, Circle.norm_coe]
    rw [norm_neg, norm_div, norm_one, Complex.norm_ofNat] at hnorm_u
    norm_num at hnorm_u
  exact ⟨hB_norm, w, hw0, hstolz, hnot_blaschke, hnot_cnbp⟩

end StandardAxiomsBaseCasesAndSharpness

/-! ### 2. Main CNBP Theorems and Standard Corollaries -/

section MainTheoremsAndCorollaries

/-- **Hoffman–Guillory–Izuchi–Sarason trivial-part CNBP theorem** (Hoffman 1967,
*Ann. of Math.* 86, 74–111; Guillory–Izuchi–Sarason 1984, *Proc. Roy. Irish Acad. Sect. A* 84,
1–7): the trivial Gleason locus $X_{\mathrm{triv}}$ is compact in the Gelfand maximal ideal space
$\mathfrak{M}(H^\infty_b(B(0, 1)))$, and an inner element $B \in H^\infty_b(B(0, 1))$ belongs to
the Carleson–Newman Blaschke class $\mathcal{F}$ if and only if $\varphi(B) \ne 0$ for every
$\varphi \in X_{\mathrm{triv}}$. -/
theorem hoffmanGuilloryIzuchiSarason_trivialPart_cnbp :
    IsCompact trivialGleasonLocus ∧
      ∀ B : HInftyBanachAlg (ball (0 : ℂ) 1), IsInnerElement B →
        (IsCarlesonNewmanBlaschke B ↔ ∀ φ ∈ trivialGleasonLocus, φ B ≠ 0) :=
  hoffmanGuilloryIzuchiSarason_trivialPart_cnbp_proof

/-- **Mortini–Nicolau Stolz-angle Frostman shift theorem** (Mortini–Nicolau 2004,
*J. Anal. Math.* 92, 285–326): for every Blaschke element $B \in H^\infty_b(B(0, 1))$ whose
interior zeros in $B(0, 1)$ lie in a finite union of Stolz angles and every
$w \in B(0, 1) \setminus \{0\}$, the Frostman shift $B_w = (B - w)/(1 - \bar{w} B)$ belongs to
the Carleson–Newman Blaschke class $\mathcal{F}$. -/
theorem mortiniNicolau_stolzFrostman_cnbp (B : HInftyBanachAlg (ball (0 : ℂ) 1))
    (hB : IsBlaschkeElement B) (hS : HasZerosInFiniteStolzUnion B)
    (w : ball (0 : ℂ) 1) (hw : w.1 ≠ 0) :
    IsCarlesonNewmanBlaschke (frostmanShift w B hB.norm_le_one) :=
  mortiniNicolau_stolzFrostman_cnbp_proof B hB hS w hw

/-- The trivial Gleason locus $X_{\mathrm{triv}}$ is compact in
$\mathfrak{M}(H^\infty_b(B(0, 1)))$. -/
theorem isCompact_trivialGleasonLocus : IsCompact trivialGleasonLocus :=
  hoffmanGuilloryIzuchiSarason_trivialPart_cnbp.1

/-- An inner element $B \in H^\infty_b(B(0, 1))$ belongs to the Carleson–Newman class
$\mathcal{F}$ if and only if $\varphi(B) \ne 0$ for every $\varphi \in X_{\mathrm{triv}}$. -/
theorem isCarlesonNewmanBlaschke_iff_forall_trivialGleasonLocus_ne_zero
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsInnerElement B) :
    IsCarlesonNewmanBlaschke B ↔ ∀ φ ∈ trivialGleasonLocus, φ B ≠ 0 :=
  hoffmanGuilloryIzuchiSarason_trivialPart_cnbp.2 B hB

/-- Every inner Carleson–Newman Blaschke element $B \in \mathcal{F}$ admits a uniform strictly
positive lower bound $\eta \le \|\varphi(B)\|$ on the trivial Gleason locus $X_{\mathrm{triv}}$.
-/
theorem exists_pos_le_norm_trivialGleasonLocus_of_isInner
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsCarlesonNewmanBlaschke B) (hinner : IsInnerElement B) :
    ∃ η : ℝ, 0 < η ∧ ∀ φ ∈ trivialGleasonLocus, η ≤ ‖φ B‖ := by
  by_cases hne : trivialGleasonLocus.Nonempty
  · have hcont : Continuous
        (fun φ : WeakDual.characterSpace ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) ↦ ‖φ B‖) :=
      continuous_norm.comp ((WeakDual.eval_continuous B).comp continuous_subtype_val)
    obtain ⟨φ₀, hφ₀_mem, hmin⟩ :=
      hoffmanGuilloryIzuchiSarason_trivialPart_cnbp.1.exists_isMinOn hne hcont.continuousOn
    exact ⟨‖φ₀ B‖, norm_pos_iff.mpr
        ((hoffmanGuilloryIzuchiSarason_trivialPart_cnbp.2 B hinner).mp hB φ₀ hφ₀_mem),
      fun _ hφ ↦ hmin hφ⟩
  · exact ⟨1, zero_lt_one, fun φ hφ ↦ False.elim (hne ⟨φ, hφ⟩)⟩

/-- Small additive perturbations $B + w \cdot f$ of any inner Carleson–Newman Blaschke element
$B \in \mathcal{F}$ remain non-vanishing throughout the trivial Gleason locus $X_{\mathrm{triv}}$.
-/
theorem exists_pos_forall_apply_add_smul_ne_zero
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsCarlesonNewmanBlaschke B) (hinner : IsInnerElement B)
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ w : ℂ, ‖w‖ < ε₀ →
      ∀ φ ∈ trivialGleasonLocus, φ (B + w • f) ≠ 0 := by
  obtain ⟨η, hη_pos, hη_le⟩ := exists_pos_le_norm_trivialGleasonLocus_of_isInner hB hinner
  have hden_pos : 0 < ‖f‖ + 1 := by linarith [norm_nonneg f]
  refine ⟨η / (‖f‖ + 1), div_pos hη_pos hden_pos, fun w hw φ hφ h0 ↦ ?_⟩
  have hwf_lt : ‖w‖ * ‖f‖ < η :=
    (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg w)).trans_lt
      ((mul_lt_mul_of_pos_right hw hden_pos).trans_eq (div_mul_cancel₀ η hden_pos.ne'))
  have hφB_eq : φ B = -(w * φ f) := by
    rwa [map_add, map_smul, smul_eq_mul, add_eq_zero_iff_eq_neg] at h0
  linarith [hη_le φ hφ, show ‖φ B‖ ≤ ‖w‖ * ‖f‖ by
    rw [hφB_eq, norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_character_apply_le φ f) (norm_nonneg w)]

/-- Every Carleson–Newman Blaschke element $B \in \mathcal{F}$ admits a uniform strictly positive
lower bound $\eta \le \|\varphi(B)\|$ on the trivial Gleason locus $X_{\mathrm{triv}}$. -/
theorem exists_pos_le_norm_trivialGleasonLocus_of_cnbp
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsCarlesonNewmanBlaschke B) :
    ∃ η : ℝ, 0 < η ∧ ∀ φ ∈ trivialGleasonLocus, η ≤ ‖φ B‖ :=
  exists_pos_le_norm_trivialGleasonLocus_of_isInner hB hB.isInnerElement

/-- Small additive perturbations $B + w \cdot f$ of any Carleson–Newman Blaschke element
$B \in \mathcal{F}$ remain non-vanishing throughout the trivial Gleason locus $X_{\mathrm{triv}}$.
-/
theorem exists_pos_forall_apply_add_smul_ne_zero_of_cnbp
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsCarlesonNewmanBlaschke B)
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ w : ℂ, ‖w‖ < ε₀ →
      ∀ φ ∈ trivialGleasonLocus, φ (B + w • f) ≠ 0 :=
  exists_pos_forall_apply_add_smul_ne_zero hB hB.isInnerElement f

/-- Uniform lower-bound factorization on $X_{\mathrm{triv}}$: if $g \in H^\infty_b(B(0, 1))$
satisfies $\varphi(g) \ne 0$ for all $\varphi \in X_{\mathrm{triv}}$, then $g$ factors as
$g = C v$ with $C$ inner, $v$ an outer unit in $(H^\infty_b(B(0, 1)))^\times$, and
$\varphi(C) \ne 0$ for all $\varphi \in X_{\mathrm{triv}}$. -/
theorem exists_inner_outer_isUnit_of_forall_trivialGleasonLocus_ne_zero
    {g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hne : ∀ φ ∈ trivialGleasonLocus, φ g ≠ 0) :
    ∃ C v : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsInnerElement C ∧ IsOuterElement v ∧ IsUnit v ∧
        (∀ φ ∈ trivialGleasonLocus, φ C ≠ 0) ∧ g = C * v := by
  obtain ⟨φ₀, hφ₀⟩ := nonempty_trivialGleasonLocus
  have hg0 : g ≠ 0 := fun h0 ↦ hne φ₀ hφ₀ (h0 ▸ map_zero φ₀)
  obtain ⟨C, v, hC, hv, rfl⟩ := exists_inner_outer_mul_eq hg0
  have hv_ne : ∀ φ ∈ trivialGleasonLocus, φ v ≠ 0 := fun φ hφ hv0 ↦
    hne φ hφ (by rw [map_mul, hv0, mul_zero])
  have hC_ne : ∀ φ ∈ trivialGleasonLocus, φ C ≠ 0 := fun φ hφ hC0 ↦
    hne φ hφ (by rw [map_mul, hC0, zero_mul])
  exact ⟨C, v, hC, hv,
    (isUnit_of_isOuterElement_iff_forall_trivialGleasonLocus_ne_zero hv).mpr hv_ne,
    hC_ne, rfl⟩

/-- Small $H^\infty_b(B(0, 1))$ perturbations of an inner Carleson–Newman Blaschke element
$B \in \mathcal{F}$ factor as $B + w \cdot f = C \cdot v$ with $C \in \mathcal{F}$ and $v$ an
outer unit in $(H^\infty_b(B(0, 1)))^\times$. -/
theorem exists_cnbp_outer_isUnit_perturbation_of_isInner
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsCarlesonNewmanBlaschke B)
    (hinner : IsInnerElement B) (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ w : ℂ, ‖w‖ < ε₀ → ∃ C v : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsCarlesonNewmanBlaschke C ∧ IsOuterElement v ∧ IsUnit v ∧ B + w • f = C * v := by
  obtain ⟨ε₀, hε₀_pos, hne⟩ := exists_pos_forall_apply_add_smul_ne_zero hB hinner f
  refine ⟨ε₀, hε₀_pos, fun w hw ↦ ?_⟩
  obtain ⟨C, v, hC_in, hv_out, hv_unit, hC_ne, hfac⟩ :=
    exists_inner_outer_isUnit_of_forall_trivialGleasonLocus_ne_zero (hne w hw)
  exact ⟨C, v, (hoffmanGuilloryIzuchiSarason_trivialPart_cnbp.2 C hC_in).mpr hC_ne,
    hv_out, hv_unit, hfac⟩

/-- Unconditional CNBP–outer perturbation factorization: for every Carleson–Newman Blaschke element
$B \in \mathcal{F}$ and every $f \in H^\infty_b(B(0, 1))$, sufficiently small additive
perturbations $B + w \cdot f$ factor as $C \cdot v$ with $C \in \mathcal{F}$ and $v$ an outer unit
in $(H^\infty_b(B(0, 1)))^\times$. -/
theorem exists_cnbp_mul_isUnit_perturbation
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsCarlesonNewmanBlaschke B)
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ w : ℂ, ‖w‖ < ε₀ → ∃ C v : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsCarlesonNewmanBlaschke C ∧ IsOuterElement v ∧ IsUnit v ∧ B + w • f = C * v :=
  exists_cnbp_outer_isUnit_perturbation_of_isInner hB hB.isInnerElement f

/-- Real-zero specialization of Mortini–Nicolau: for every Blaschke element
$B \in H^\infty_b(B(0, 1))$ whose interior zeros in $B(0, 1)$ are purely real and every
$r \in (0, 1)$, the real Frostman shift $B_r = (B - r)/(1 - r B)$ belongs to the Carleson–Newman
class $\mathcal{F}$. -/
theorem isCarlesonNewmanBlaschke_real_frostmanShift
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B)
    (hreal : ∀ z : ball (0 : ℂ) 1, B.1 z = 0 → z.1.im = 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    IsCarlesonNewmanBlaschke (frostmanShift
      ⟨(r : ℂ), by rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1.le]; exact hr.2⟩
      B hB.norm_le_one) :=
  mortiniNicolau_stolzFrostman_cnbp B hB (hasZerosInFiniteStolzUnion_of_im_eq_zero hreal) _
    (Complex.ofReal_ne_zero.mpr hr.1.ne')

end MainTheoremsAndCorollaries

end Complex

end
