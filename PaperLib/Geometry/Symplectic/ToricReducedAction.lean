module

public import PaperLib.Geometry.Symplectic.PlanarSubgraph

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spinor-Polar Coordinates and Reduced Action Branch for Smoothed $\ell_p$-Sums

This module establishes the coordinate and implicit-function foundations for global action-angle
coordinates on smoothed four-dimensional $\ell_p$-sums of Euclidean discs ($p \ge 2$) under
standard Lean axioms:

1. **Parametric Banach partial inversion (`Symplectic.exists_smooth_partial_inv`)**: given a
   $C^\infty$ real-valued function $F(t, y)$ on an open subset $U \subseteq \mathbb{R} \times P$
   with $\partial_t F > 0$ and fiberwise strict monotonicity, the partial inverse $G(w, y)$
   solving $F(G(w, y), y) = w$ is $C^\infty$ on any subset $V$ of the fiberwise image, with
   $\partial_w G(w, y) = (\partial_t F(G(w, y), y))^{-1}$.
2. **Global spinor symplectomorphism and polar action-angle coordinates**: the linear unitary
   symplectomorphism `Symplectic.spinorUnitaryMap` composed with coordinatewise polar action-angle
   coordinates `Symplectic.polarActionAngleMap` transforms the inner-smoothed Hamiltonian
   `Symplectic.smoothedLpHamiltonian` into `Symplectic.reducedLpHamiltonian`, which is $C^\infty$
   across the zero-angular-momentum locus $D = 0$ on the open cone $\{|D| < S\}$.
3. **Reduced action branch (`Symplectic.exists_reducedLpAction_inv`)**: for $p \ge 2$ and
   $\delta > 0$, inverting `reducedLpHamiltonian` in $S > |D|$ produces a $C^\infty$,
   $2\pi$-periodic reduced action branch $\mathcal{S}_\delta(E, D, \psi)$ satisfying
   $\mathcal{S}_\delta(E, 0, \psi) \le \mathcal{S}_\delta(E, D, \psi)$ and $\partial_E
   \mathcal{S}_\delta > 0$.

## Main declarations

* `Symplectic.exists_smooth_partial_inv`: parametric Banach smooth partial inverse theorem.
* `Symplectic.spinorUnitaryMap`, `Symplectic.spinorUnitaryMap_def`,
  `Symplectic.isSymplecticEmbeddingOn_spinorUnitaryMap`,
  `Symplectic.bijective_spinorUnitaryMap`: global linear unitary symplectomorphism on
  $\mathbb{R}^2 \times \mathbb{R}^2$.
* `Symplectic.polarActionAngleMap`, `Symplectic.polarActionAngleMap_def`,
  `Symplectic.posActionsSet`, `Symplectic.posActionsSet_def`, `Symplectic.mem_posActionsSet_iff`,
  `Symplectic.isOpen_posActionsSet`,
  `Symplectic.contDiffOn_polarActionAngleMap`,
  `Symplectic.stdSymplecticForm_fderiv_polarActionAngleMap`,
  `Symplectic.polarActionAngleMap_eq_iff`,
  `Symplectic.polarActionAngleMap_eq_polarActionAngleMap_iff`: polar action-angle map on
  $(0, \infty)^2 \times \mathbb{R}^2$.
* `Symplectic.smoothedLpHamiltonian`, `Symplectic.smoothedLpHamiltonian_def`,
  `Symplectic.norm_rpow_sum_le_smoothedLpHamiltonian`,
  `Symplectic.norm_rpow_sum_lt_one_of_smoothed`, `Symplectic.reducedLpHamiltonian`,
  `Symplectic.reducedLpHamiltonian_def`, `Symplectic.spinor_polar_smoothedLpHamiltonian`,
  `Symplectic.exists_reducedLpAction_inv`: smoothed and reduced $\ell_p$-Hamiltonians and smooth
  reduced action branch.
-/

public section

open Set
open scoped ContDiff InnerProductSpace

namespace Symplectic

/-! ### 1. Parametric Banach Partial Inversion -/

section PartialInversion

private noncomputable def partialShearCLE {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : (ℝ × P) →L[ℝ] ℝ) {c : ℝ} (hc : c = L (1, 0)) (hc_ne : c ≠ 0) :
    (ℝ × P) ≃L[ℝ] (ℝ × P) :=
  ContinuousLinearEquiv.equivOfInverse
    (L.prod (ContinuousLinearMap.snd ℝ ℝ P))
    (((c⁻¹ • (ContinuousLinearMap.fst ℝ ℝ P -
        (L.comp (ContinuousLinearMap.inr ℝ ℝ P)).comp
          (ContinuousLinearMap.snd ℝ ℝ P)))).prod
      (ContinuousLinearMap.snd ℝ ℝ P))
    (fun ⟨u, v⟩ ↦ by
      have hsplit : (u, v) = u • ((1 : ℝ), (0 : P)) + (0, v) := by ext <;> simp
      have hLv : L (u, v) = u * c + L (0, v) := by
        conv_lhs => rw [hsplit]
        rw [map_add, map_smul, smul_eq_mul, ← hc]
      ext
      · simp only [ContinuousLinearMap.prod_apply, smul_apply, sub_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply, smul_eq_mul, hLv]
        field_simp [hc_ne]; ring
      · simp)
    (fun ⟨w, v⟩ ↦ by
      let t := c⁻¹ * (w - L (0, v))
      have hsplit : (t, v) = t • ((1 : ℝ), (0 : P)) + (0, v) := by ext <;> simp
      have hLt : L (t, v) = t * c + L (0, v) := by
        conv_lhs => rw [hsplit]
        rw [map_add, map_smul, smul_eq_mul, ← hc]
      ext
      · change L (t, v) = w
        rw [hLt]; dsimp [t]; field_simp [hc_ne]; ring
      · simp)

/-- **Parametric smooth partial inverse theorem on Banach spaces:** if $F \colon \mathbb{R} \times P
\to \mathbb{R}$ is $C^\infty$ on an open set $U \subseteq \mathbb{R} \times P$ with
$\partial_1 F > 0$ and fiberwise strict monotonicity on $U$, and $V$ lies in the image of $U$ under
$(t, y) \mapsto (F(t, y), y)$, then there exists a $C^\infty$ partial inverse
$G \colon \mathbb{R} \times P \to \mathbb{R}$ on $V$ solving $F(G(w, y), y) = w$ with
$\partial_1 G(w, y) = (\partial_1 F(G(w, y), y))^{-1}$. -/
theorem exists_smooth_partial_inv {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {U V : Set (ℝ × P)} {F : ℝ × P → ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hpos : ∀ z ∈ U, 0 < fderiv ℝ F z (1, 0))
    (hmono : ∀ y : P, StrictMonoOn (fun t ↦ F (t, y)) {t | (t, y) ∈ U})
    (hsurj : V ⊆ (fun z : ℝ × P ↦ (F z, z.2)) '' U) :
    ∃ G : ℝ × P → ℝ,
      ContDiffOn ℝ ∞ G V ∧
      (∀ z ∈ V, (G z, z.2) ∈ U ∧ F (G z, z.2) = z.1) ∧
      (∀ z ∈ U, G (F z, z.2) = z.1) ∧
      (∀ z ∈ V, HasDerivAt (fun w ↦ G (w, z.2))
        (fderiv ℝ F (G z, z.2) (1, 0))⁻¹ z.1) := by
  let Φ : ℝ × P → ℝ × P := fun z ↦ (F z, z.2)
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ U := hF.prodMk contDiffOn_snd
  have hΦ_inj : InjOn Φ U := by
    rintro ⟨t₁, y₁⟩ h₁ ⟨t₂, y₂⟩ h₂ heq
    have hy : y₁ = y₂ := (Prod.ext_iff.mp heq).2
    subst hy
    exact Prod.ext ((hmono y₁).injOn h₁ h₂ (Prod.ext_iff.mp heq).1) rfl
  let invΦ : ℝ × P → ℝ × P := Function.invFunOn Φ U
  have hleft : ∀ z ∈ U, invΦ (Φ z) = z := fun z hz ↦
    hΦ_inj (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz (Function.invFunOn_eq ⟨z, hz, rfl⟩)
  have hΦ_fderiv : ∀ z ∈ U, ∃ e : (ℝ × P) ≃L[ℝ] (ℝ × P),
      HasFDerivAt Φ (e : (ℝ × P) →L[ℝ] (ℝ × P)) z := fun z hz ↦ by
    have hdF : DifferentiableAt ℝ F z :=
      (hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hc_ne : fderiv ℝ F z (1, 0) ≠ 0 := (hpos z hz).ne'
    refine ⟨partialShearCLE (fderiv ℝ F z) rfl hc_ne, ?_⟩
    exact hdF.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ P).hasFDerivAt
  obtain ⟨_, hinv_smooth, hinv_fd⟩ :=
    hΦ_smooth.isOpen_image_and_inv hU hΦ_fderiv hleft
  let G : ℝ × P → ℝ := fun z ↦ (invΦ z).1
  have hG_smooth : ContDiffOn ℝ ∞ G V :=
    contDiff_fst.contDiffOn.comp (hinv_smooth.mono hsurj) (mapsTo_univ _ _)
  have hinv_spec : ∀ z ∈ V, invΦ z ∈ U ∧ Φ (invΦ z) = z := fun z hz ↦
    ⟨Function.invFunOn_mem (hsurj hz), Function.invFunOn_eq (hsurj hz)⟩
  have hinv_snd : ∀ z ∈ V, (invΦ z).2 = z.2 := fun z hz ↦
    (Prod.ext_iff.mp (hinv_spec z hz).2).2
  have hG_spec : ∀ z ∈ V, (G z, z.2) ∈ U ∧ F (G z, z.2) = z.1 := fun z hz ↦ by
    obtain ⟨hm, heq⟩ := hinv_spec z hz
    have hsnd := hinv_snd z hz
    have hp_eq : (G z, z.2) = invΦ z := Prod.ext rfl hsnd.symm
    rw [hp_eq]
    exact ⟨hm, (Prod.ext_iff.mp heq).1⟩
  refine ⟨G, hG_smooth, hG_spec, fun z hz ↦ congr_arg Prod.fst (hleft z hz), fun z hz ↦ ?_⟩
  let x := (G z, z.2)
  have hxU : x ∈ U := (hG_spec z hz).1
  have hΦx : Φ x = z := Prod.ext (hG_spec z hz).2 rfl
  have hdF : DifferentiableAt ℝ F x :=
    (hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hc_ne : fderiv ℝ F x (1, 0) ≠ 0 := (hpos x hxU).ne'
  let e := partialShearCLE (fderiv ℝ F x) rfl hc_ne
  have he : HasFDerivAt Φ (e : (ℝ × P) →L[ℝ] (ℝ × P)) x :=
    hdF.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ P).hasFDerivAt
  have hfd_inv := hinv_fd x hxU e he
  rw [hΦx] at hfd_inv
  have hfd_G : HasFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ P).comp (e.symm : _ →L[ℝ] _)) z :=
    (ContinuousLinearMap.fst ℝ ℝ P).hasFDerivAt.comp z hfd_inv
  have h1 : HasFDerivAt (fun w : ℝ ↦ (w, z.2))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] P)) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hdir := (hfd_G.comp z.1 h1).hasDerivAt
  refine hdir.congr_deriv ?_
  have hsymm_apply : (e.symm : (ℝ × P) →L[ℝ] (ℝ × P)) (1, 0) =
      ((fderiv ℝ F x (1, 0))⁻¹ * (1 - fderiv ℝ F x (0, 0)), 0) := rfl
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, hsymm_apply,
    ContinuousLinearMap.coe_fst']
  have hz0 : ((0 : ℝ), (0 : P)) = 0 := rfl
  rw [hz0, map_zero, sub_zero, mul_one]

private lemma hasDerivAt_fst_coord {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : ℝ × P → ℝ} {z : ℝ × P} (hd : DifferentiableAt ℝ f z) :
    HasDerivAt (fun w ↦ f (w, z.2)) (fderiv ℝ f z (1, 0)) z.1 := by
  have h1 : HasFDerivAt (fun w : ℝ ↦ (w, z.2))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] P)) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  exact (hd.hasFDerivAt.comp z.1 h1).hasDerivAt.congr_deriv (by simp)

end PartialInversion

/-! ### 2. Spinor Unitary Map, Polar Action-Angle Coordinates, and Smoothed Hamiltonian -/

section SpinorAndPolar

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def pairToEuc2 : (ℝ × ℝ) →L[ℝ] E2 :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1)) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1))

private lemma pairToEuc2_apply_zero (p : ℝ × ℝ) : pairToEuc2 p 0 = p.1 := by
  simp [pairToEuc2, EuclideanSpace.single]

private lemma pairToEuc2_apply_one (p : ℝ × ℝ) : pairToEuc2 p 1 = p.2 := by
  simp [pairToEuc2, EuclideanSpace.single]

private lemma norm_sq_pairToEuc2 (p : ℝ × ℝ) : ‖pairToEuc2 p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : (pairToEuc2 p).ofLp 0 = pairToEuc2 p 0 := rfl
  have h1 : (pairToEuc2 p).ofLp 1 = pairToEuc2 p 1 := rfl
  rw [h0, h1, pairToEuc2_apply_zero, pairToEuc2_apply_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

private lemma inner_euc2_eq (x y : E2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [Pi.star_apply, star_trivial]
  change y 0 * x 0 + y 1 * x 1 = x 0 * y 0 + x 1 * y 1
  ring

private lemma ext_euc2 {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private noncomputable def spinorUnitaryCLM : (E2 × E2) →L[ℝ] (E2 × E2) :=
  let u0 := (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ E2 E2)
  let u1 := (EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ E2 E2)
  let v0 := (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ E2 E2)
  let v1 := (EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ E2 E2)
  let c : ℝ := (√2)⁻¹
  ((pairToEuc2.comp ((c • (u0 + u1)).prod (c • (v1 - v0)))).prod
    (pairToEuc2.comp ((c • (v0 + v1)).prod (c • (u0 - u1)))))

/-- Global linear unitary symplectomorphism $\mathcal{U} \colon \mathbb{R}^2 \times \mathbb{R}^2
\to \mathbb{R}^2 \times \mathbb{R}^2$ given by
$q_0 = (u_0 + u_1)/\sqrt{2}$, $q_1 = (v_1 - v_0)/\sqrt{2}$,
$p_0 = (v_0 + v_1)/\sqrt{2}$, $p_1 = (u_0 - u_1)/\sqrt{2}$. -/
noncomputable def spinorUnitaryMap (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  spinorUnitaryCLM z

/-- Definitional coordinate formula for `spinorUnitaryMap`. -/
theorem spinorUnitaryMap_def (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (spinorUnitaryMap z).1 0 = (√2)⁻¹ * (z.1 0 + z.1 1) ∧
    (spinorUnitaryMap z).1 1 = (√2)⁻¹ * (z.2 1 - z.2 0) ∧
    (spinorUnitaryMap z).2 0 = (√2)⁻¹ * (z.2 0 + z.2 1) ∧
    (spinorUnitaryMap z).2 1 = (√2)⁻¹ * (z.1 0 - z.1 1) := by
  have hp : ∀ (w : E2) (i : Fin 2), EuclideanSpace.proj i w = w i := fun _ _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [spinorUnitaryMap, spinorUnitaryCLM, pairToEuc2_apply_zero, pairToEuc2_apply_one, hp] <;>
    ring

/-- `spinorUnitaryMap` is a global symplectic embedding of $\mathbb{R}^2 \times \mathbb{R}^2$ into
itself (see `bijective_spinorUnitaryMap` for surjectivity and bijectivity). -/
theorem isSymplecticEmbeddingOn_spinorUnitaryMap :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).IsSymplecticEmbeddingOn
      univ univ spinorUnitaryMap := by
  have hrt2_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hrt2_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  refine TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mpr
    ⟨spinorUnitaryCLM.contDiff.contDiffOn, mapsTo_univ _ _, ?_, fun z _ a b ↦ ?_⟩
  · intro z₁ _ z₂ _ heq
    obtain ⟨hq10, hq11, hp10, hp11⟩ := spinorUnitaryMap_def z₁
    obtain ⟨hq20, hq21, hp20, hp21⟩ := spinorUnitaryMap_def z₂
    have e10 : (spinorUnitaryMap z₁).1 0 = (spinorUnitaryMap z₂).1 0 := by rw [heq]
    have e11 : (spinorUnitaryMap z₁).1 1 = (spinorUnitaryMap z₂).1 1 := by rw [heq]
    have e20 : (spinorUnitaryMap z₁).2 0 = (spinorUnitaryMap z₂).2 0 := by rw [heq]
    have e21 : (spinorUnitaryMap z₁).2 1 = (spinorUnitaryMap z₂).2 1 := by rw [heq]
    rw [hq10, hq20] at e10; rw [hq11, hq21] at e11
    rw [hp10, hp20] at e20; rw [hp11, hp21] at e21
    have hsum_u := mul_left_cancel₀ (inv_ne_zero hrt2_ne) e10
    have hdiff_v := mul_left_cancel₀ (inv_ne_zero hrt2_ne) e11
    have hsum_v := mul_left_cancel₀ (inv_ne_zero hrt2_ne) e20
    have hdiff_u := mul_left_cancel₀ (inv_ne_zero hrt2_ne) e21
    exact Prod.ext (ext_euc2 (by linarith) (by linarith)) (ext_euc2 (by linarith) (by linarith))
  · have hdf : HasFDerivAt spinorUnitaryMap spinorUnitaryCLM z := spinorUnitaryCLM.hasFDerivAt
    rw [hdf.fderiv]
    change TauCeti.stdSymplecticForm (spinorUnitaryMap a) (spinorUnitaryMap b) =
      TauCeti.stdSymplecticForm a b
    simp only [TauCeti.stdSymplecticForm_apply, inner_euc2_eq]
    obtain ⟨aq0, aq1, ap0, ap1⟩ := spinorUnitaryMap_def a
    obtain ⟨bq0, bq1, bp0, bp1⟩ := spinorUnitaryMap_def b
    rw [aq0, aq1, ap0, ap1, bq0, bq1, bp0, bp1]
    field_simp [hrt2_ne]
    rw [hrt2_sq]; ring

/-- `spinorUnitaryMap` is bijective on $\mathbb{R}^2 \times \mathbb{R}^2$ (hence a global linear
symplectomorphism together with `isSymplecticEmbeddingOn_spinorUnitaryMap`). -/
theorem bijective_spinorUnitaryMap : Function.Bijective spinorUnitaryMap := by
  have hinv : (√2 : ℝ)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt two_pos.le, one_div]
  refine ⟨fun z₁ z₂ heq ↦
    (TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff.mp
      isSymplecticEmbeddingOn_spinorUnitaryMap).2.2.1 (mem_univ z₁) (mem_univ z₂) heq,
    fun w ↦ ?_⟩
  let z : E2 × E2 :=
    (pairToEuc2 ((√2)⁻¹ * (w.1 0 + w.2 1), (√2)⁻¹ * (w.1 0 - w.2 1)),
      pairToEuc2 ((√2)⁻¹ * (w.2 0 - w.1 1), (√2)⁻¹ * (w.2 0 + w.1 1)))
  refine ⟨z, ?_⟩
  obtain ⟨hq0, hq1, hp0, hp1⟩ := spinorUnitaryMap_def z
  have hz10 : z.1 0 = (√2)⁻¹ * (w.1 0 + w.2 1) := pairToEuc2_apply_zero _
  have hz11 : z.1 1 = (√2)⁻¹ * (w.1 0 - w.2 1) := pairToEuc2_apply_one _
  have hz20 : z.2 0 = (√2)⁻¹ * (w.2 0 - w.1 1) := pairToEuc2_apply_zero _
  have hz21 : z.2 1 = (√2)⁻¹ * (w.2 0 + w.1 1) := pairToEuc2_apply_one _
  rw [hz10, hz11] at hq0 hp1
  rw [hz20, hz21] at hq1 hp0
  refine Prod.ext (ext_euc2 ?_ ?_) (ext_euc2 ?_ ?_)
  · rw [hq0]; linear_combination 2 * w.1 0 * hinv
  · rw [hq1]; linear_combination 2 * w.1 1 * hinv
  · rw [hp0]; linear_combination 2 * w.2 0 * hinv
  · rw [hp1]; linear_combination 2 * w.2 1 * hinv

/-- Coordinatewise polar action-angle map $(I, \alpha) \mapsto
(\sqrt{2 I_i}\cos\alpha_i,\; \sqrt{2 I_i}\sin\alpha_i)$ on
$\mathbb{R}^2 \times \mathbb{R}^2$. -/
noncomputable def polarActionAngleMap
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (pairToEuc2 (√(2 * z.1 0) * Real.cos (z.2 0), √(2 * z.1 1) * Real.cos (z.2 1)),
    pairToEuc2 (√(2 * z.1 0) * Real.sin (z.2 0), √(2 * z.1 1) * Real.sin (z.2 1)))

/-- Definitional coordinate characterization of `polarActionAngleMap`. -/
theorem polarActionAngleMap_def
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (polarActionAngleMap z).1 0 = √(2 * z.1 0) * Real.cos (z.2 0) ∧
    (polarActionAngleMap z).1 1 = √(2 * z.1 1) * Real.cos (z.2 1) ∧
    (polarActionAngleMap z).2 0 = √(2 * z.1 0) * Real.sin (z.2 0) ∧
    (polarActionAngleMap z).2 1 = √(2 * z.1 1) * Real.sin (z.2 1) :=
  ⟨pairToEuc2_apply_zero _, pairToEuc2_apply_one _,
    pairToEuc2_apply_zero _, pairToEuc2_apply_one _⟩

/-- Open positive-action quadrant $(0, \infty)^2 \times \mathbb{R}^2 \subseteq \mathbb{R}^2 \times
\mathbb{R}^2$. -/
def posActionsSet : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  {z | ∀ i, 0 < z.1 i}

/-- Definitional characterization of `posActionsSet`. -/
theorem posActionsSet_def :
    posActionsSet =
      {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | ∀ i, 0 < z.1 i} := by rfl

/-- Membership criterion for `posActionsSet`. -/
@[simp]
theorem mem_posActionsSet_iff
    {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    z ∈ posActionsSet ↔ ∀ i, 0 < z.1 i := by rfl

/-- `posActionsSet` is open in $\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem isOpen_posActionsSet : IsOpen posActionsSet := by
  have heq : posActionsSet = ⋂ i : Fin 2, {z : E2 × E2 | 0 < z.1 i} := by
    ext z; simp [posActionsSet]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const ((EuclideanSpace.proj i).continuous.comp continuous_fst)

/-- `polarActionAngleMap` is $C^\infty$ on `posActionsSet`. -/
theorem contDiffOn_polarActionAngleMap :
    ContDiffOn ℝ ∞ polarActionAngleMap posActionsSet := by
  let pI : Fin 2 → (E2 × E2) →L[ℝ] ℝ := fun i ↦
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ E2 E2)
  let pα : Fin 2 → (E2 × E2) →L[ℝ] ℝ := fun i ↦
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ E2 E2)
  have hrt : ∀ i, ContDiffOn ℝ ∞ (fun z ↦ √(2 * pI i z)) posActionsSet := fun i ↦
    ContDiffOn.sqrt (contDiffOn_const.mul (pI i).contDiff.contDiffOn) fun z hz ↦
      (mul_pos two_pos (hz i)).ne'
  have hc : ∀ i, ContDiffOn ℝ ∞ (fun z ↦ √(2 * pI i z) * Real.cos (pα i z)) posActionsSet :=
    fun i ↦ (hrt i).mul (Real.contDiff_cos.comp (pα i).contDiff).contDiffOn
  have hs : ∀ i, ContDiffOn ℝ ∞ (fun z ↦ √(2 * pI i z) * Real.sin (pα i z)) posActionsSet :=
    fun i ↦ (hrt i).mul (Real.contDiff_sin.comp (pα i).contDiff).contDiffOn
  exact (pairToEuc2.contDiff.comp_contDiffOn ((hc 0).prodMk (hc 1))).prodMk
    (pairToEuc2.contDiff.comp_contDiffOn ((hs 0).prodMk (hs 1)))

/-- `polarActionAngleMap` preserves `TauCeti.stdSymplecticForm` at every point of
`posActionsSet`. -/
theorem stdSymplecticForm_fderiv_polarActionAngleMap
    {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ posActionsSet)
    (u v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    TauCeti.stdSymplecticForm (fderiv ℝ polarActionAngleMap z u)
      (fderiv ℝ polarActionAngleMap z v) = TauCeti.stdSymplecticForm u v := by
  let pI : Fin 2 → (E2 × E2) →L[ℝ] ℝ := fun i ↦
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ E2 E2)
  let pα : Fin 2 → (E2 × E2) →L[ℝ] ℝ := fun i ↦
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ E2 E2)
  have h1d : ∀ i : Fin 2,
      HasFDerivAt (fun w : E2 × E2 ↦ √(2 * pI i w) * Real.cos (pα i w))
        ((Real.cos (z.2 i) / √(2 * z.1 i)) • pI i -
          (√(2 * z.1 i) * Real.sin (z.2 i)) • pα i) z ∧
      HasFDerivAt (fun w : E2 × E2 ↦ √(2 * pI i w) * Real.sin (pα i w))
        ((Real.sin (z.2 i) / √(2 * z.1 i)) • pI i +
          (√(2 * z.1 i) * Real.cos (z.2 i)) • pα i) z := fun i ↦ by
    have h2pos : 0 < 2 * z.1 i := mul_pos two_pos (hz i)
    set rt := √(2 * z.1 i)
    have hrt_ne : rt ≠ 0 := (Real.sqrt_pos.mpr h2pos).ne'
    have hd_rt : HasFDerivAt (fun w ↦ √(2 * pI i w)) ((1 / rt) • pI i) z := by
      have h := HasDerivAt.comp_hasFDerivAt (h₂ := Real.sqrt) z
        (Real.hasDerivAt_sqrt h2pos.ne') ((pI i).hasFDerivAt.const_mul 2)
      refine h.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [smul_apply, smul_eq_mul]
      change 1 / (2 * rt) * (2 * pI i w) = 1 / rt * pI i w
      field_simp [hrt_ne]
    have hd_cos : HasFDerivAt (fun w ↦ Real.cos (pα i w)) ((-Real.sin (z.2 i)) • pα i) z :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) z (Real.hasDerivAt_cos (z.2 i))
        (pα i).hasFDerivAt
    have hd_sin : HasFDerivAt (fun w ↦ Real.sin (pα i w)) (Real.cos (z.2 i) • pα i) z :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) z (Real.hasDerivAt_sin (z.2 i))
        (pα i).hasFDerivAt
    have hpIz : pI i z = z.1 i := rfl
    have hpαz : pα i z = z.2 i := rfl
    refine ⟨(hd_rt.mul hd_cos).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
        simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hpIz, hpαz]; dsimp [rt]; ring),
      (hd_rt.mul hd_sin).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
        simp only [add_apply, smul_apply, smul_eq_mul, hpIz, hpαz]; dsimp [rt]; ring)⟩
  have hdf : HasFDerivAt polarActionAngleMap _ z :=
    (pairToEuc2.hasFDerivAt.comp z ((h1d 0).1.prodMk (h1d 1).1)).prodMk
      (pairToEuc2.hasFDerivAt.comp z ((h1d 0).2.prodMk (h1d 1).2))
  rw [hdf.fderiv]
  simp only [TauCeti.stdSymplecticForm_apply, inner_euc2_eq, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, pairToEuc2_apply_zero, pairToEuc2_apply_one]
  have hp : ∀ (w : E2) (i : Fin 2), EuclideanSpace.proj i w = w i := fun _ _ ↦ rfl
  simp only [pI, pα, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hp, smul_eq_mul]
  set r0 := √(2 * z.1 0); set r1 := √(2 * z.1 1)
  have hr0_ne : r0 ≠ 0 := (Real.sqrt_pos.mpr (mul_pos two_pos (hz 0))).ne'
  have hr1_ne : r1 ≠ 0 := (Real.sqrt_pos.mpr (mul_pos two_pos (hz 1))).ne'
  have hcs0 : Real.cos (z.2 0) ^ 2 + Real.sin (z.2 0) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hcs1 : Real.cos (z.2 1) ^ 2 + Real.sin (z.2 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  field_simp [hr0_ne, hr1_ne]
  linear_combination
    r0 ^ 2 * r1 ^ 2 * (v.2 0 * u.1 0 - v.1 0 * u.2 0) * hcs0 +
    r0 ^ 2 * r1 ^ 2 * (v.2 1 * u.1 1 - v.1 1 * u.2 1) * hcs1

/-- Forward fiber implication for `polarActionAngleMap` on `posActionsSet`: equal images imply equal
actions and $2\pi\mathbb{Z}$-congruent angles (see
`polarActionAngleMap_eq_polarActionAngleMap_iff` for the full biconditional). -/
theorem polarActionAngleMap_eq_iff
    {z w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ posActionsSet) (hw : w ∈ posActionsSet)
    (heq : polarActionAngleMap z = polarActionAngleMap w) :
    z.1 = w.1 ∧ ∀ i : Fin 2, ∃ m : ℤ, z.2 i = w.2 i + m * (2 * Real.pi) := by
  obtain ⟨zc0, zc1, zs0, zs1⟩ := polarActionAngleMap_def z
  obtain ⟨wc0, wc1, ws0, ws1⟩ := polarActionAngleMap_def w
  have hc : ∀ i : Fin 2, √(2 * z.1 i) * Real.cos (z.2 i) = √(2 * w.1 i) * Real.cos (w.2 i) := by
    intro i; fin_cases i <;> dsimp
    · rw [← zc0, ← wc0, heq]
    · rw [← zc1, ← wc1, heq]
  have hs : ∀ i : Fin 2, √(2 * z.1 i) * Real.sin (z.2 i) = √(2 * w.1 i) * Real.sin (w.2 i) := by
    intro i; fin_cases i <;> dsimp
    · rw [← zs0, ← ws0, heq]
    · rw [← zs1, ← ws1, heq]
  have hI : ∀ i : Fin 2, z.1 i = w.1 i := fun i ↦ by
    have hsqz : (√(2 * z.1 i) * Real.cos (z.2 i)) ^ 2 +
        (√(2 * z.1 i) * Real.sin (z.2 i)) ^ 2 = 2 * z.1 i := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos two_pos (hz i)).le, ← mul_add,
        Real.cos_sq_add_sin_sq, mul_one]
    have hsqw : (√(2 * w.1 i) * Real.cos (w.2 i)) ^ 2 +
        (√(2 * w.1 i) * Real.sin (w.2 i)) ^ 2 = 2 * w.1 i := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos two_pos (hw i)).le, ← mul_add,
        Real.cos_sq_add_sin_sq, mul_one]
    linarith [congr_arg (· ^ 2) (hc i), congr_arg (· ^ 2) (hs i)]
  refine ⟨ext_euc2 (hI 0) (hI 1), fun i ↦ ?_⟩
  have hrt_ne : √(2 * z.1 i) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos two_pos (hz i))).ne'
  have hci := hc i; have hsi := hs i
  rw [← hI i] at hci hsi
  have hexp : Complex.exp ((z.2 i : ℂ) * Complex.I) =
      Complex.exp ((w.2 i : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      mul_left_cancel₀ hrt_ne hci, mul_left_cancel₀ hrt_ne hsi]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  exact ⟨m, by simpa [mul_assoc] using congr_arg Complex.im hm⟩

/-- Full fiber characterization of `polarActionAngleMap` on `posActionsSet`: two points have the
same image if and only if they have equal actions and $2\pi\mathbb{Z}$-congruent angles. -/
theorem polarActionAngleMap_eq_polarActionAngleMap_iff
    {z w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ posActionsSet) (hw : w ∈ posActionsSet) :
    polarActionAngleMap z = polarActionAngleMap w ↔
      z.1 = w.1 ∧ ∀ i : Fin 2, ∃ m : ℤ, z.2 i = w.2 i + m * (2 * Real.pi) := by
  refine ⟨polarActionAngleMap_eq_iff hz hw, ?_⟩
  rintro ⟨hI, hα⟩
  obtain ⟨zc0, zc1, zs0, zs1⟩ := polarActionAngleMap_def z
  obtain ⟨wc0, wc1, ws0, ws1⟩ := polarActionAngleMap_def w
  have hexp : ∀ i : Fin 2,
      Complex.exp ((z.2 i : ℂ) * Complex.I) = Complex.exp ((w.2 i : ℂ) * Complex.I) := fun i ↦ by
    obtain ⟨m, hm⟩ := hα i
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨m, ?_⟩
    rw [hm]
    push_cast
    ring
  have hcs : ∀ i : Fin 2, Real.cos (z.2 i) = Real.cos (w.2 i) ∧
      Real.sin (z.2 i) = Real.sin (w.2 i) := fun i ↦ by
    have h := hexp i
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    generalize Real.cos (z.2 i) = cz at h ⊢
    generalize Real.sin (z.2 i) = sz at h ⊢
    generalize Real.cos (w.2 i) = cw at h ⊢
    generalize Real.sin (w.2 i) = sw at h ⊢
    exact ⟨by simpa using congr_arg Complex.re h, by simpa using congr_arg Complex.im h⟩
  refine Prod.ext (ext_euc2 ?_ ?_) (ext_euc2 ?_ ?_)
  · rw [zc0, wc0, hI, (hcs 0).1]
  · rw [zc1, wc1, hI, (hcs 1).1]
  · rw [zs0, ws0, hI, (hcs 0).2]
  · rw [zs1, ws1, hI, (hcs 1).2]

/-- Inner-smoothed $\ell_p$-Hamiltonian
$H_\delta(q, p_{\mathrm{mom}}) = (\|q\|^2 + \delta^2)^{p/2} +
(\|p_{\mathrm{mom}}\|^2 + \delta^2)^{p/2}$ on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
noncomputable def smoothedLpHamiltonian (p δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖z.1‖ ^ 2 + δ ^ 2) ^ (p / 2) + (‖z.2‖ ^ 2 + δ ^ 2) ^ (p / 2)

/-- Definitional characterization of `smoothedLpHamiltonian`. -/
theorem smoothedLpHamiltonian_def (p δ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    smoothedLpHamiltonian p δ z =
      (‖z.1‖ ^ 2 + δ ^ 2) ^ (p / 2) + (‖z.2‖ ^ 2 + δ ^ 2) ^ (p / 2) := by rfl

/-- Canonical monotonicity bound $\|z_1\|^p + \|z_2\|^p \le H_{p, \delta}(z)$ for $p \ge 0$. -/
theorem norm_rpow_sum_le_smoothedLpHamiltonian {p δ : ℝ} (hp : 0 ≤ p)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ‖z.1‖ ^ p + ‖z.2‖ ^ p ≤ smoothedLpHamiltonian p δ z := by
  have hterm : ∀ x : E2, ‖x‖ ^ p ≤ (‖x‖ ^ 2 + δ ^ 2) ^ (p / 2) := fun x ↦ by
    have h1 : ‖x‖ ^ p = (‖x‖ ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg x)]; congr 1; ring
    rw [h1]
    exact Real.rpow_le_rpow (sq_nonneg ‖x‖) (by linarith [sq_nonneg δ]) (by positivity)
  rw [smoothedLpHamiltonian_def]
  linarith [hterm z.1, hterm z.2]

/-- Sublevel inclusion $\{H_\delta < 1\} \subseteq \{z \mid \|z_1\|^p + \|z_2\|^p < 1\}$ for
$p > 0$. -/
theorem norm_rpow_sum_lt_one_of_smoothed {p δ : ℝ} (hp : 0 < p)
    {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hz : smoothedLpHamiltonian p δ z < 1) : ‖z.1‖ ^ p + ‖z.2‖ ^ p < 1 :=
  lt_of_le_of_lt (norm_rpow_sum_le_smoothedLpHamiltonian hp.le z) hz

/-- Reduced smoothed $\ell_p$-Hamiltonian
$$h_\delta(S, D, \psi) = \bigl(2S + \delta^2 + 2\sqrt{S^2 - D^2}\cos\psi\bigr)^{p/2} +
\bigl(2S + \delta^2 - 2\sqrt{S^2 - D^2}\cos\psi\bigr)^{p/2}.$$ -/
noncomputable def reducedLpHamiltonian (p δ : ℝ) (x : ℝ × (ℝ × ℝ)) : ℝ :=
  (2 * x.1 + δ ^ 2 + 2 * √(x.1 ^ 2 - x.2.1 ^ 2) * Real.cos x.2.2) ^ (p / 2) +
    (2 * x.1 + δ ^ 2 - 2 * √(x.1 ^ 2 - x.2.1 ^ 2) * Real.cos x.2.2) ^ (p / 2)

/-- Definitional characterization of `reducedLpHamiltonian`. -/
theorem reducedLpHamiltonian_def (p δ : ℝ) (x : ℝ × (ℝ × ℝ)) :
    reducedLpHamiltonian p δ x =
      (2 * x.1 + δ ^ 2 + 2 * √(x.1 ^ 2 - x.2.1 ^ 2) * Real.cos x.2.2) ^ (p / 2) +
        (2 * x.1 + δ ^ 2 - 2 * √(x.1 ^ 2 - x.2.1 ^ 2) * Real.cos x.2.2) ^ (p / 2) := by rfl

/-- Exact reduction of `smoothedLpHamiltonian` under `spinorUnitaryMap ∘ polarActionAngleMap`. -/
theorem spinor_polar_smoothedLpHamiltonian (p δ : ℝ)
    {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ posActionsSet) :
    smoothedLpHamiltonian p δ (spinorUnitaryMap (polarActionAngleMap z)) =
      reducedLpHamiltonian p δ ((z.1 0 + z.1 1) / 2, ((z.1 0 - z.1 1) / 2, z.2 0 + z.2 1)) := by
  obtain ⟨pc0, pc1, ps0, ps1⟩ := polarActionAngleMap_def z
  obtain ⟨uq0, uq1, up0, up1⟩ := spinorUnitaryMap_def (polarActionAngleMap z)
  simp only [pc0, pc1, ps0, ps1] at uq0 uq1 up0 up1
  have hI0 : 0 ≤ z.1 0 := (hz 0).le
  have hI1 : 0 ≤ z.1 1 := (hz 1).le
  have hrt2_ne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hrt2_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hrt_prod : √(2 * z.1 0) * √(2 * z.1 1) =
      2 * √(((z.1 0 + z.1 1) / 2) ^ 2 - ((z.1 0 - z.1 1) / 2) ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    have h4 : (2 * z.1 0) * (2 * z.1 1) =
        (2 : ℝ) ^ 2 * (((z.1 0 + z.1 1) / 2) ^ 2 - ((z.1 0 - z.1 1) / 2) ^ 2) := by ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
  let w := spinorUnitaryMap (polarActionAngleMap z)
  have hnorm1 : ‖w.1‖ ^ 2 = z.1 0 + z.1 1 +
      2 * √(((z.1 0 + z.1 1) / 2) ^ 2 - ((z.1 0 - z.1 1) / 2) ^ 2) *
        Real.cos (z.2 0 + z.2 1) := by
    have hw1 : w.1 = pairToEuc2 (w.1 0, w.1 1) :=
      ext_euc2 (pairToEuc2_apply_zero (w.1 0, w.1 1)).symm
        (pairToEuc2_apply_one (w.1 0, w.1 1)).symm
    conv_lhs => rw [hw1, norm_sq_pairToEuc2]
    change (spinorUnitaryMap (polarActionAngleMap z)).1 0 ^ 2 +
      (spinorUnitaryMap (polarActionAngleMap z)).1 1 ^ 2 = _
    rw [uq0, uq1, Real.cos_add]
    have hcs0 := Real.cos_sq_add_sin_sq (z.2 0)
    have hcs1 := Real.cos_sq_add_sin_sq (z.2 1)
    have hs0 := Real.sq_sqrt (mul_nonneg zero_le_two hI0)
    have hs1 := Real.sq_sqrt (mul_nonneg zero_le_two hI1)
    generalize √(((z.1 0 + z.1 1) / 2) ^ 2 - ((z.1 0 - z.1 1) / 2) ^ 2) = rad at hrt_prod ⊢
    field_simp [hrt2_ne]; rw [hrt2_sq]
    linear_combination
      (2 * z.1 0) * hcs0 + (2 * z.1 1) * hcs1 +
      (Real.cos (z.2 0) ^ 2 + Real.sin (z.2 0) ^ 2) * hs0 +
      (Real.cos (z.2 1) ^ 2 + Real.sin (z.2 1) ^ 2) * hs1 +
      2 * (Real.cos (z.2 0) * Real.cos (z.2 1) - Real.sin (z.2 0) * Real.sin (z.2 1)) * hrt_prod
  have hnorm2 : ‖w.2‖ ^ 2 = z.1 0 + z.1 1 -
      2 * √(((z.1 0 + z.1 1) / 2) ^ 2 - ((z.1 0 - z.1 1) / 2) ^ 2) *
        Real.cos (z.2 0 + z.2 1) := by
    have hw2 : w.2 = pairToEuc2 (w.2 0, w.2 1) :=
      ext_euc2 (pairToEuc2_apply_zero (w.2 0, w.2 1)).symm
        (pairToEuc2_apply_one (w.2 0, w.2 1)).symm
    conv_lhs => rw [hw2, norm_sq_pairToEuc2]
    change (spinorUnitaryMap (polarActionAngleMap z)).2 0 ^ 2 +
      (spinorUnitaryMap (polarActionAngleMap z)).2 1 ^ 2 = _
    rw [up0, up1, Real.cos_add]
    have hcs0 := Real.cos_sq_add_sin_sq (z.2 0)
    have hcs1 := Real.cos_sq_add_sin_sq (z.2 1)
    have hs0 := Real.sq_sqrt (mul_nonneg zero_le_two hI0)
    have hs1 := Real.sq_sqrt (mul_nonneg zero_le_two hI1)
    generalize √(((z.1 0 + z.1 1) / 2) ^ 2 - ((z.1 0 - z.1 1) / 2) ^ 2) = rad at hrt_prod ⊢
    field_simp [hrt2_ne]; rw [hrt2_sq]
    linear_combination
      (2 * z.1 0) * hcs0 + (2 * z.1 1) * hcs1 +
      (Real.cos (z.2 0) ^ 2 + Real.sin (z.2 0) ^ 2) * hs0 +
      (Real.cos (z.2 1) ^ 2 + Real.sin (z.2 1) ^ 2) * hs1 -
      2 * (Real.cos (z.2 0) * Real.cos (z.2 1) - Real.sin (z.2 0) * Real.sin (z.2 1)) * hrt_prod
  simp only [smoothedLpHamiltonian, reducedLpHamiltonian, w, hnorm1, hnorm2]
  congr 1 <;> congr 1 <;> ring

end SpinorAndPolar

/-! ### 3. Reduced Action Branch $\mathcal{S}_\delta$ -/

section ReducedAction

private def redDom : Set (ℝ × (ℝ × ℝ)) := {x | |x.2.1| < x.1}

private def energyAngDom (p δ : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  {x | 2 * (2 * |x.2.1| + δ ^ 2) ^ (p / 2) < x.1}

private lemma isOpen_redDom : IsOpen redDom :=
  isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd)) continuous_fst

private lemma isOpen_energyAngDom {p δ : ℝ} (hδ : 0 < δ) : IsOpen (energyAngDom p δ) :=
  isOpen_lt
    (continuous_const.mul
      (((continuous_const.mul (continuous_abs.comp (continuous_fst.comp continuous_snd))).add
        continuous_const).rpow_const fun x ↦ Or.inl
          (by dsimp; linarith [abs_nonneg x.2.1, sq_pos_of_pos hδ])))
    continuous_fst

private lemma sqrt_sq_sub_sq_le {S D : ℝ} (hSD : |D| ≤ S) : √(S ^ 2 - D ^ 2) ≤ S := by
  have hS0 : 0 ≤ S := (abs_nonneg D).trans hSD
  have hD2 : D ^ 2 ≤ S ^ 2 := by
    rw [← sq_abs D, ← sq_abs S, abs_of_nonneg hS0]
    exact pow_le_pow_left₀ (abs_nonneg D) hSD 2
  conv_rhs => rw [← Real.sqrt_sq hS0]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg D])

private lemma reducedLpHamiltonian_bases_pos {δ S D ψ : ℝ} (hSD : |D| ≤ S) :
    δ ^ 2 ≤ 2 * S + δ ^ 2 + 2 * √(S ^ 2 - D ^ 2) * Real.cos ψ ∧
    δ ^ 2 ≤ 2 * S + δ ^ 2 - 2 * √(S ^ 2 - D ^ 2) * Real.cos ψ := by
  have hrt_le : √(S ^ 2 - D ^ 2) ≤ S := sqrt_sq_sub_sq_le hSD
  have hcos_abs : |Real.cos ψ| ≤ 1 := Real.abs_cos_le_one ψ
  have hprod_abs : |2 * √(S ^ 2 - D ^ 2) * Real.cos ψ| ≤ 2 * S := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hmul : 2 * √(S ^ 2 - D ^ 2) * |Real.cos ψ| ≤ 2 * √(S ^ 2 - D ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hcos_abs (by positivity)
    linarith
  rcases abs_le.mp hprod_abs with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

private lemma reducedLpHamiltonian_bounds {p δ S D ψ : ℝ} (hp : 2 ≤ p) (hδ : 0 < δ)
    (hSD : |D| ≤ S) :
    2 * (2 * S + δ ^ 2) ^ (p / 2) ≤ reducedLpHamiltonian p δ (S, (D, ψ)) ∧
    reducedLpHamiltonian p δ (S, (D, ψ)) ≤
      2 * (2 * S + δ ^ 2 + 2 * √(S ^ 2 - D ^ 2)) ^ (p / 2) := by
  obtain ⟨hb1, hb2⟩ := reducedLpHamiltonian_bases_pos (δ := δ) (ψ := ψ) hSD
  have hd2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hp2_ge : 1 ≤ p / 2 := by linarith
  have hp2_nn : 0 ≤ p / 2 := by linarith
  set A₁ := 2 * S + δ ^ 2 + 2 * √(S ^ 2 - D ^ 2) * Real.cos ψ
  set A₂ := 2 * S + δ ^ 2 - 2 * √(S ^ 2 - D ^ 2) * Real.cos ψ
  refine ⟨?_, ?_⟩
  · have hconv := (convexOn_rpow hp2_ge).2 (mem_Ici.mpr (hd2_pos.le.trans hb1))
      (mem_Ici.mpr (hd2_pos.le.trans hb2)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂ = 2 * S + δ ^ 2 := by
      dsimp [A₁, A₂]; ring
    rw [hmid] at hconv
    simp only [smul_eq_mul] at hconv
    change 2 * (2 * S + δ ^ 2) ^ (p / 2) ≤ A₁ ^ (p / 2) + A₂ ^ (p / 2)
    linarith
  · rcases abs_le.mp (Real.abs_cos_le_one ψ) with ⟨hc1, hc2⟩
    have hrt_nn := Real.sqrt_nonneg (S ^ 2 - D ^ 2)
    have hu1 : A₁ ≤ 2 * S + δ ^ 2 + 2 * √(S ^ 2 - D ^ 2) := by dsimp [A₁]; nlinarith
    have hu2 : A₂ ≤ 2 * S + δ ^ 2 + 2 * √(S ^ 2 - D ^ 2) := by dsimp [A₂]; nlinarith
    have hr1 := Real.rpow_le_rpow (hd2_pos.le.trans hb1) hu1 hp2_nn
    have hr2 := Real.rpow_le_rpow (hd2_pos.le.trans hb2) hu2 hp2_nn
    change A₁ ^ (p / 2) + A₂ ^ (p / 2) ≤ _
    linarith

private lemma reducedLpHamiltonian_le_zero_diff {p δ S D ψ : ℝ} (hp : 2 ≤ p) (hδ : 0 < δ)
    (hSD : |D| ≤ S) :
    reducedLpHamiltonian p δ (S, (D, ψ)) ≤ reducedLpHamiltonian p δ (S, (0, ψ)) := by
  have hS0 : 0 ≤ S := (abs_nonneg D).trans hSD
  set c := 2 * S + δ ^ 2
  set t₁ := 2 * √(S ^ 2 - D ^ 2) * |Real.cos ψ|
  set t₀ := 2 * S * |Real.cos ψ|
  have ht₁_nn : 0 ≤ t₁ := by positivity
  have ht₁_le_t₀ : t₁ ≤ t₀ := by
    have hrt := sqrt_sq_sub_sq_le hSD
    dsimp [t₁, t₀]; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have ht₀_lt_c : t₀ < c := by
    have hmul : 2 * S * |Real.cos ψ| ≤ 2 * S * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ψ) (by positivity)
    dsimp [t₀, c]; linarith [sq_pos_of_pos hδ]
  have hsym : ∀ u : ℝ, (c + u) ^ (p / 2) + (c - u) ^ (p / 2) =
      (c + |u|) ^ (p / 2) + (c - |u|) ^ (p / 2) := fun u ↦ by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu]; ring_nf
  have hlhs : reducedLpHamiltonian p δ (S, (D, ψ)) =
      (c + t₁) ^ (p / 2) + (c - t₁) ^ (p / 2) := by
    dsimp [reducedLpHamiltonian, c]
    rw [hsym (2 * √(S ^ 2 - D ^ 2) * Real.cos ψ), abs_mul, abs_mul,
      abs_of_pos two_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hrhs : reducedLpHamiltonian p δ (S, (0, ψ)) =
      (c + t₀) ^ (p / 2) + (c - t₀) ^ (p / 2) := by
    dsimp [reducedLpHamiltonian, c]
    have hrad0 : S ^ 2 - (0 : ℝ) ^ 2 = S ^ 2 := by ring
    rw [hrad0, Real.sqrt_sq hS0, hsym (2 * S * Real.cos ψ),
      abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hS0]
  rw [hlhs, hrhs]
  let g : ℝ → ℝ := fun t ↦ (c + t) ^ (p / 2) + (c - t) ^ (p / 2)
  have hg_deriv : ∀ t ∈ Icc 0 t₀,
      HasDerivAt g ((p / 2) * ((c + t) ^ (p / 2 - 1) - (c - t) ^ (p / 2 - 1))) t ∧
      0 ≤ (p / 2) * ((c + t) ^ (p / 2 - 1) - (c - t) ^ (p / 2 - 1)) := fun t ht ↦ by
    have hct_pos : 0 < c - t := by linarith [ht.2]
    have hcp_pos : 0 < c + t := by linarith [ht.1]
    have hd1 := ((hasDerivAt_const t c).add (hasDerivAt_id t)).rpow_const
      (p := p / 2) (Or.inl hcp_pos.ne')
    have hd2 := ((hasDerivAt_const t c).sub (hasDerivAt_id t)).rpow_const
      (p := p / 2) (Or.inl hct_pos.ne')
    refine ⟨(hd1.add hd2).congr_deriv (by dsimp; ring),
      mul_nonneg (by positivity) (sub_nonneg.mpr ?_)⟩
    exact Real.rpow_le_rpow hct_pos.le (by linarith [ht.1]) (by linarith)
  have hg_cont : ContinuousOn g (Icc 0 t₀) := fun t ht ↦
    (hg_deriv t ht).1.continuousAt.continuousWithinAt
  have hg_mono : MonotoneOn g (Icc 0 t₀) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀) hg_cont
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hg_deriv t (interior_subset ht)).1.deriv]
        exact (hg_deriv t (interior_subset ht)).2
  exact hg_mono ⟨ht₁_nn, ht₁_le_t₀⟩ ⟨ht₁_nn.trans ht₁_le_t₀, le_rfl⟩ ht₁_le_t₀

/-- **Smooth reduced action branch:** for $p \ge 2$ and $\delta > 0$, inverting
`reducedLpHamiltonian p δ` in $S > |D|$ produces a $C^\infty$, $2\pi$-periodic reduced action map
`Sfn` on $\{x \mid 2(2|D| + \delta^2)^{p/2} < E\}$ with $\partial_E \mathrm{Sfn} > 0$ and
$\mathrm{Sfn}(E, 0, \psi) \le \mathrm{Sfn}(E, D, \psi)$. -/
theorem exists_reducedLpAction_inv {p δ : ℝ} (hp : 2 ≤ p) (hδ : 0 < δ) :
    (∀ S D ψ : ℝ, |D| ≤ S →
      2 * (2 * S + δ ^ 2) ^ (p / 2) ≤ reducedLpHamiltonian p δ (S, (D, ψ)) ∧
      reducedLpHamiltonian p δ (S, (D, ψ)) ≤
        2 * (2 * S + δ ^ 2 + 2 * √(S ^ 2 - D ^ 2)) ^ (p / 2)) ∧
    ∃ Sfn : ℝ × (ℝ × ℝ) → ℝ,
      ContDiffOn ℝ ∞ Sfn {x | 2 * (2 * |x.2.1| + δ ^ 2) ^ (p / 2) < x.1} ∧
      (∀ x : ℝ × (ℝ × ℝ), 2 * (2 * |x.2.1| + δ ^ 2) ^ (p / 2) < x.1 →
        |x.2.1| < Sfn x ∧ reducedLpHamiltonian p δ (Sfn x, x.2) = x.1) ∧
      (∀ x : ℝ × (ℝ × ℝ), |x.2.1| < x.1 → Sfn (reducedLpHamiltonian p δ x, x.2) = x.1) ∧
      (∀ x : ℝ × (ℝ × ℝ), 2 * (2 * |x.2.1| + δ ^ 2) ^ (p / 2) < x.1 →
        Sfn (x.1, (x.2.1, x.2.2 + 2 * Real.pi)) = Sfn x) ∧
      (∀ x : ℝ × (ℝ × ℝ), 2 * (2 * |x.2.1| + δ ^ 2) ^ (p / 2) < x.1 →
        Sfn (x.1, (0, x.2.2)) ≤ Sfn x) ∧
      (∀ x : ℝ × (ℝ × ℝ), 2 * (2 * |x.2.1| + δ ^ 2) ^ (p / 2) < x.1 →
        0 < fderiv ℝ Sfn x (1, 0)) := by
  refine ⟨fun S D ψ hSD ↦ reducedLpHamiltonian_bounds hp hδ hSD, ?_⟩
  have hp_pos : 0 < p := two_pos.trans_le hp
  have hrad_pos : ∀ x ∈ redDom, 0 < x.1 ^ 2 - x.2.1 ^ 2 := fun x hx ↦ by
    have h1 : |x.2.1| < |x.1| := hx.trans_le (le_abs_self x.1)
    have hsq := sq_lt_sq.mpr h1; linarith
  have hrt_sm : ContDiffOn ℝ ∞ (fun x : ℝ × (ℝ × ℝ) ↦ √(x.1 ^ 2 - x.2.1 ^ 2)) redDom :=
    ContDiffOn.sqrt
      ((contDiff_fst.pow 2).sub ((contDiff_fst.comp contDiff_snd).pow 2)).contDiffOn
      fun x hx ↦ (hrad_pos x hx).ne'
  have hc_cos : ContDiffOn ℝ ∞ (fun x : ℝ × (ℝ × ℝ) ↦ Real.cos x.2.2) redDom :=
    (Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hb1_sm : ContDiffOn ℝ ∞
      (fun x : ℝ × (ℝ × ℝ) ↦ 2 * x.1 + δ ^ 2 + 2 * √(x.1 ^ 2 - x.2.1 ^ 2) * Real.cos x.2.2)
      redDom :=
    ((contDiffOn_const.mul contDiffOn_fst).add contDiffOn_const).add
      ((contDiffOn_const.mul hrt_sm).mul hc_cos)
  have hb2_sm : ContDiffOn ℝ ∞
      (fun x : ℝ × (ℝ × ℝ) ↦ 2 * x.1 + δ ^ 2 - 2 * √(x.1 ^ 2 - x.2.1 ^ 2) * Real.cos x.2.2)
      redDom :=
    ((contDiffOn_const.mul contDiffOn_fst).add contDiffOn_const).sub
      ((contDiffOn_const.mul hrt_sm).mul hc_cos)
  have hred_sm : ContDiffOn ℝ ∞ (reducedLpHamiltonian p δ) redDom :=
    (hb1_sm.rpow_const_of_ne fun x hx ↦ by
        linarith [(reducedLpHamiltonian_bases_pos (δ := δ) (ψ := x.2.2) hx.le).1,
          sq_pos_of_pos hδ]).add
      (hb2_sm.rpow_const_of_ne fun x hx ↦ by
        linarith [(reducedLpHamiltonian_bases_pos (δ := δ) (ψ := x.2.2) hx.le).2,
          sq_pos_of_pos hδ])
  have hderiv_S : ∀ (S D ψ : ℝ), |D| < S →
      ∃ d > 0, HasDerivAt (fun s ↦ reducedLpHamiltonian p δ (s, (D, ψ))) d S := fun S D ψ hSD ↦ by
    have hS_pos : 0 < S := (abs_nonneg D).trans_lt hSD
    have hrad : 0 < S ^ 2 - D ^ 2 := hrad_pos (S, (D, ψ)) hSD
    set r := √(S ^ 2 - D ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hrad
    set c := Real.cos ψ
    obtain ⟨hb1, hb2⟩ := reducedLpHamiltonian_bases_pos (δ := δ) (ψ := ψ) hSD.le
    have hd2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
    set A₁ := 2 * S + δ ^ 2 + 2 * r * c
    set A₂ := 2 * S + δ ^ 2 - 2 * r * c
    have hA₁_pos : 0 < A₁ := lt_of_lt_of_le hd2_pos hb1
    have hA₂_pos : 0 < A₂ := lt_of_lt_of_le hd2_pos hb2
    have hdrt : HasDerivAt (fun s ↦ √(s ^ 2 - D ^ 2)) (S / r) S := by
      have hsq : HasDerivAt (fun s ↦ s ^ 2 - D ^ 2) (2 * S) S := by
        simpa using (hasDerivAt_pow 2 S).sub_const (D ^ 2)
      exact (hsq.sqrt hrad.ne').congr_deriv (by dsimp [r]; field_simp [hr_pos.ne'])
    have hdA₁ : HasDerivAt (fun s ↦ 2 * s + δ ^ 2 + 2 * √(s ^ 2 - D ^ 2) * c)
        (2 + 2 * (S / r) * c) S := by
      have hlin : HasDerivAt (fun s ↦ 2 * s + δ ^ 2) 2 S := by
        simpa using ((hasDerivAt_id S).const_mul 2).add_const (δ ^ 2)
      exact hlin.add ((hdrt.const_mul 2).mul_const c)
    have hdA₂ : HasDerivAt (fun s ↦ 2 * s + δ ^ 2 - 2 * √(s ^ 2 - D ^ 2) * c)
        (2 - 2 * (S / r) * c) S := by
      have hlin : HasDerivAt (fun s ↦ 2 * s + δ ^ 2) 2 S := by
        simpa using ((hasDerivAt_id S).const_mul 2).add_const (δ ^ 2)
      exact hlin.sub ((hdrt.const_mul 2).mul_const c)
    have hd1 := hdA₁.rpow_const (p := p / 2) (Or.inl hA₁_pos.ne')
    have hd2 := hdA₂.rpow_const (p := p / 2) (Or.inl hA₂_pos.ne')
    refine ⟨_, ?_, hd1.add hd2⟩
    have heq_d : (2 + 2 * (S / r) * c) * (p / 2) * A₁ ^ (p / 2 - 1) +
        (2 - 2 * (S / r) * c) * (p / 2) * A₂ ^ (p / 2 - 1) =
        (p / r) * (r * (A₁ ^ (p / 2 - 1) + A₂ ^ (p / 2 - 1)) +
          S * c * (A₁ ^ (p / 2 - 1) - A₂ ^ (p / 2 - 1))) := by
      field_simp [hr_pos.ne']; ring
    rw [heq_d]
    have hterm_pos : 0 < r * (A₁ ^ (p / 2 - 1) + A₂ ^ (p / 2 - 1)) :=
      mul_pos hr_pos (add_pos (Real.rpow_pos_of_pos hA₁_pos _) (Real.rpow_pos_of_pos hA₂_pos _))
    have hterm_nn : 0 ≤ S * c * (A₁ ^ (p / 2 - 1) - A₂ ^ (p / 2 - 1)) := by
      rcases le_total 0 c with hc | hc
      · have hle : A₂ ≤ A₁ := by dsimp [A₁, A₂]; nlinarith
        exact mul_nonneg (mul_nonneg hS_pos.le hc)
          (sub_nonneg.mpr (Real.rpow_le_rpow hA₂_pos.le hle (by linarith)))
      · have hle : A₁ ≤ A₂ := by dsimp [A₁, A₂]; nlinarith
        exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hS_pos.le hc)
          (sub_nonpos.mpr (Real.rpow_le_rpow hA₁_pos.le hle (by linarith)))
    exact mul_pos (div_pos hp_pos hr_pos) (by linarith)
  have hfderiv_pos : ∀ x ∈ redDom, 0 < fderiv ℝ (reducedLpHamiltonian p δ) x (1, 0) :=
    fun x hx ↦ by
      obtain ⟨d, hd_pos, hd⟩ := hderiv_S x.1 x.2.1 x.2.2 hx
      have hdiff : DifferentiableAt ℝ (reducedLpHamiltonian p δ) x :=
        (hred_sm.contDiffAt (isOpen_redDom.mem_nhds hx)).differentiableAt (by simp)
      rwa [(hasDerivAt_fst_coord hdiff).unique hd]
  have hmono_S : ∀ y : ℝ × ℝ,
      StrictMonoOn (fun s ↦ reducedLpHamiltonian p δ (s, y)) {s | (s, y) ∈ redDom} := fun y ↦ by
    have hset : {s : ℝ | (s, y) ∈ redDom} = Ioi |y.1| := rfl
    rw [hset]
    refine strictMonoOn_of_deriv_pos (convex_Ioi |y.1|) ?_ fun s hs ↦ ?_
    · exact hred_sm.continuousOn.comp (Continuous.prodMk_left y).continuousOn fun s hs ↦ hs
    · rw [interior_Ioi] at hs
      obtain ⟨d, hd_pos, hd⟩ := hderiv_S s y.1 y.2 hs
      rwa [hd.deriv]
  have hsurj : energyAngDom p δ ⊆
      (fun x : ℝ × (ℝ × ℝ) ↦ (reducedLpHamiltonian p δ x, x.2)) '' redDom := by
    rintro ⟨E, D, ψ⟩ hE
    change 2 * (2 * |D| + δ ^ 2) ^ (p / 2) < E at hE
    have hE_pos : 0 < E :=
      lt_of_le_of_lt (mul_nonneg zero_le_two
        (Real.rpow_nonneg (by linarith [abs_nonneg D, sq_pos_of_pos hδ]) _)) hE
    let S_hi : ℝ := |D| + (E / 2) ^ (2 / p) + 1
    have hE2_nn : 0 ≤ (E / 2) ^ (2 / p) := Real.rpow_nonneg (by positivity) _
    have hlo_le_hi : |D| ≤ S_hi := by dsimp [S_hi]; linarith
    have hcont : ContinuousOn (fun s ↦ reducedLpHamiltonian p δ (s, (D, ψ))) (Icc |D| S_hi) := by
      let b1 := fun s : ℝ ↦ 2 * s + δ ^ 2 + 2 * √(s ^ 2 - D ^ 2) * Real.cos ψ
      let b2 := fun s : ℝ ↦ 2 * s + δ ^ 2 - 2 * √(s ^ 2 - D ^ 2) * Real.cos ψ
      have hcb1 : Continuous b1 :=
        ((continuous_const.mul continuous_id).add continuous_const).add
          ((continuous_const.mul (Real.continuous_sqrt.comp
            ((continuous_id.pow 2).sub continuous_const))).mul continuous_const)
      have hcb2 : Continuous b2 :=
        ((continuous_const.mul continuous_id).add continuous_const).sub
          ((continuous_const.mul (Real.continuous_sqrt.comp
            ((continuous_id.pow 2).sub continuous_const))).mul continuous_const)
      exact (hcb1.continuousOn.rpow_const fun s hs ↦ Or.inl
          (by dsimp [b1]; linarith [(reducedLpHamiltonian_bases_pos (δ := δ) (ψ := ψ) hs.1).1,
            sq_pos_of_pos hδ])).add
        (hcb2.continuousOn.rpow_const fun s hs ↦ Or.inl
          (by dsimp [b2]; linarith [(reducedLpHamiltonian_bases_pos (δ := δ) (ψ := ψ) hs.1).2,
            sq_pos_of_pos hδ]))
    have hval_lo : reducedLpHamiltonian p δ (|D|, (D, ψ)) = 2 * (2 * |D| + δ ^ 2) ^ (p / 2) := by
      simp [reducedLpHamiltonian, sq_abs]
      ring
    have hval_hi : E ≤ reducedLpHamiltonian p δ (S_hi, (D, ψ)) := by
      have hlb := (reducedLpHamiltonian_bounds (ψ := ψ) hp hδ hlo_le_hi).1
      have hgt : (E / 2) ^ (2 / p) < 2 * S_hi + δ ^ 2 := by
        dsimp [S_hi]; linarith [abs_nonneg D, sq_pos_of_pos hδ]
      have hrp : E / 2 < (2 * S_hi + δ ^ 2) ^ (p / 2) := by
        have hexp : 2 / p * (p / 2) = 1 := by field_simp [hp_pos.ne']
        have h1 : ((E / 2) ^ (2 / p)) ^ (p / 2) = E / 2 := by
          rw [← Real.rpow_mul (by positivity), hexp, Real.rpow_one]
        rw [← h1]
        exact Real.rpow_lt_rpow hE2_nn hgt (half_pos hp_pos)
      linarith
    have hlo_le_E : (fun s ↦ reducedLpHamiltonian p δ (s, (D, ψ))) |D| ≤ E := by
      change reducedLpHamiltonian p δ (|D|, (D, ψ)) ≤ E
      rw [hval_lo]; exact hE.le
    obtain ⟨S, hS_mem, hS_eq⟩ :=
      intermediate_value_Icc hlo_le_hi hcont ⟨hlo_le_E, hval_hi⟩
    have hS_gt : |D| < S := lt_of_le_of_ne hS_mem.1 fun heq ↦ by
      change reducedLpHamiltonian p δ (S, (D, ψ)) = E at hS_eq
      rw [← heq, hval_lo] at hS_eq; linarith
    exact ⟨(S, (D, ψ)), hS_gt, Prod.ext hS_eq rfl⟩
  obtain ⟨Sfn, hS_sm, hS_spec, hS_left, hS_deriv⟩ :=
    exists_smooth_partial_inv isOpen_redDom hred_sm hfderiv_pos hmono_S hsurj
  refine ⟨Sfn, hS_sm, fun x hx ↦ hS_spec x hx, fun x hx ↦ hS_left x hx,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hdom, heq⟩ := hS_spec x hx
    have hper : reducedLpHamiltonian p δ (Sfn x, (x.2.1, x.2.2 + 2 * Real.pi)) = x.1 := by
      simpa [reducedLpHamiltonian, Real.cos_add_two_pi] using heq
    have hleft_x := hS_left (Sfn x, (x.2.1, x.2.2 + 2 * Real.pi)) hdom
    rwa [hper] at hleft_x
  · obtain ⟨hdom, heq⟩ := hS_spec x hx
    have hx0_mem : (x.1, ((0 : ℝ), x.2.2)) ∈ energyAngDom p δ := by
      change 2 * (2 * |(0 : ℝ)| + δ ^ 2) ^ (p / 2) < x.1
      have hle : 2 * (2 * |(0 : ℝ)| + δ ^ 2) ^ (p / 2) ≤
          2 * (2 * |x.2.1| + δ ^ 2) ^ (p / 2) := by
        rw [abs_zero, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sq_pos_of_pos hδ).le
            (by linarith [abs_nonneg x.2.1]) (half_pos hp_pos).le) zero_le_two
      exact lt_of_le_of_lt hle hx
    obtain ⟨hdom0, heq0⟩ := hS_spec (x.1, (0, x.2.2)) hx0_mem
    have hSD_pos : |(0 : ℝ)| < Sfn x := by rw [abs_zero]; exact (abs_nonneg x.2.1).trans_lt hdom
    have hle_ham : reducedLpHamiltonian p δ (Sfn (x.1, (0, x.2.2)), (0, x.2.2)) ≤
        reducedLpHamiltonian p δ (Sfn x, (0, x.2.2)) := by
      rw [heq0, ← heq]
      exact reducedLpHamiltonian_le_zero_diff hp hδ hdom.le
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge hle_ham (hmono_S (0, x.2.2) hSD_pos hdom0 hgt)
  · have hdS : DifferentiableAt ℝ Sfn x :=
      (hS_sm.contDiffAt ((isOpen_energyAngDom hδ).mem_nhds hx)).differentiableAt (by simp)
    rw [(hasDerivAt_fst_coord hdS).unique (hS_deriv x hx)]
    exact inv_pos.mpr (hfderiv_pos (Sfn x, x.2) (hS_spec x hx).1)

end ReducedAction

end Symplectic
