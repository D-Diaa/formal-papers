/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P2.GroupPeriodization

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Group.Integral

/-!
# $\chi$-Twisted Periodization $\Phi_{\gamma,\chi}$, Intertwining, and Character Functionals

Develops the isotypic intertwining and character-functional duality on an
$\mathbb{R}_{>0}$-modulated LCA group $(G, |\cdot|_G, \tau)$ with $\gamma \in G$ satisfying
$\log|\gamma|_G \neq 0$ and unitary character $\chi \in \widehat{G}$:

1. **Exponential twist equivalence on $\mathcal{S}_E(\mathbb{R})$**:
   `ExpSchwartzReal.twistCLM`, `ExpSchwartzReal.twistEquiv`, and `ExpSchwartzReal.negArgEquiv`.
2. **$\chi$-twisted periodization $\Phi_{\gamma,\chi}$ and intertwining**:
   `ExpSchwartzModulated.periodizeIsotypicCLM` ($\Phi_{\gamma,\chi} = \Phi_\gamma \circ
   \Phi_{\chi|_{G_1}}$), commutation `periodizeCLM_comp_isotypicProjCLM`
   ($\Phi_\gamma \circ \Phi_{\chi|_{G_1}} = \Psi_\chi \circ \Phi_\gamma$), intertwining
   `isotypicEquivPeriodic_comp_periodizeOnIsotypicCLM` between $\Psi_\gamma$ and $\Phi_L$
   ($L = |\log|\gamma|_G|$), exact closedness and characterization of $\ker(\Phi_{\gamma,\chi})$
   and $\ker(\Psi_\gamma) = \mathrm{range}(I - T_\gamma|_{H^0})$, and relative openness of
   $\Phi_{\gamma,\chi}$ onto $\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$.
3. **Character integration functionals $e'_\xi$ and adjoint identification**:
   `ExpSchwartzModulated.charFunctionalCLM`
   ($e'_\xi(\varphi) = \int_G \varphi(g)\overline{\xi(g)}\,d\mu_G(g)$), invariance under
   `isotypicProjCLM`, and the exact adjoint formula
   $e'_{\xi_{\chi,m}}(\varphi) = |\log|\gamma|_G| \cdot a_{\chi,m}(\Phi_\gamma \varphi)$
   (`charFunctionalCLM_fiberCharacter_eq`).

## Main declarations

- `PeriodicSchauder.Monogenic.ExpSchwartzReal.twistCLM`,
  `PeriodicSchauder.Monogenic.ExpSchwartzReal.twistEquiv`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.periodizeIsotypicCLM`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.periodizeCLM_comp_isotypicProjCLM`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.periodizeOnIsotypicCLM`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.isotypicRealIntertwineEquiv` and
`PeriodicSchauder.Monogenic.ExpSchwartzModulated.isotypicEquivPeriodic_comp_periodizeOnIsotypicCLM`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.ker_periodizeOnIsotypicCLM_eq_range_diffOp`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.ker_periodizeIsotypicCLM_eq`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.isClosed_range_periodizeIsotypicCLM`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.isOpenMap_rangeRestrict_periodizeIsotypicCLM`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.charFunctionalCLM`
- `PeriodicSchauder.Monogenic.ExpSchwartzModulated.charFunctionalCLM_fiberCharacter_eq`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ContDiff NNReal
open scoped PeriodicSchauder.Monogenic.SmoothPeriodicModulated

namespace PeriodicSchauder.Monogenic

open PaperLib.PeriodicSchauder

/-! ### 1. Exponential twist equivalence on $\mathcal{S}_E(\mathbb{R})$ -/

namespace ExpSchwartzReal

/-- Multiplication by the unitary exponential $u \mapsto e^{i t u}$ as a continuous linear map on
`ExpSchwartzReal`. -/
noncomputable def twistCLM (t : ℝ) : ExpSchwartzReal →L[ℂ] ExpSchwartzReal :=
  let e : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ((t * u : ℝ) : ℂ))
  have he_smooth : ContDiff ℝ (⊤ : ℕ∞) e := SmoothPeriodicModulated.contDiff_twistExp t
  have hleib_bound : ∀ (k n : ℕ) (f : ExpSchwartzReal) (u : ℝ),
      Real.exp ((k : ℝ) * |u|) * ‖iteratedDeriv n (fun v : ℝ ↦ e v * f v) u‖ ≤
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |t| ^ j * expSeminorm k (n - j) f := by
    intro k n f u
    have hleib : iteratedDeriv n (fun v : ℝ ↦ e v * f v) u =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * iteratedDeriv j e u * iteratedDeriv (n - j) f u := by
      have h1 := iteratedDeriv_mul (n := n) (x := u)
        (he_smooth.contDiffAt.of_le (mod_cast le_top))
        (f.smooth.contDiffAt.of_le (mod_cast le_top))
      change iteratedDeriv n (e * ⇑f) u = _
      rw [h1]
    rw [hleib]
    calc Real.exp ((k : ℝ) * |u|) *
          ‖∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℂ) * iteratedDeriv j e u * iteratedDeriv (n - j) f u‖
        ≤ Real.exp ((k : ℝ) * |u|) *
            ∑ j ∈ Finset.range (n + 1),
              ‖(n.choose j : ℂ) * iteratedDeriv j e u * iteratedDeriv (n - j) f u‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
      _ = ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * |t| ^ j *
              (Real.exp ((k : ℝ) * |u|) * ‖iteratedDeriv (n - j) f u‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [SmoothPeriodicModulated.iteratedDeriv_twistExp t j u, norm_mul, norm_mul, norm_mul,
            norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_natCast]
          have hn1 : ‖Complex.exp (Complex.I * ((t * u : ℝ) : ℂ))‖ = 1 := by
            rw [show Complex.I * ((t * u : ℝ) : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I]
          rw [hn1, mul_one]; ring
      _ ≤ ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * |t| ^ j * expSeminorm k (n - j) f := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (exp_mul_norm_iteratedDeriv_le k (n - j) f u)
            (by positivity)
  let toLin : ExpSchwartzReal →ₗ[ℂ] ExpSchwartzReal :=
    { toFun := fun f ↦
        ⟨fun u ↦ e u * f u, he_smooth.mul f.smooth, fun k n ↦
          ⟨∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |t| ^ j * expSeminorm k (n - j) f,
            fun u ↦ hleib_bound k n f u⟩⟩
      map_add' := fun f₁ f₂ ↦ by
        refine DFunLike.ext _ _ fun u ↦ ?_
        change e u * (f₁ u + f₂ u) = e u * f₁ u + e u * f₂ u; ring
      map_smul' := fun c f ↦ by
        refine DFunLike.ext _ _ fun u ↦ ?_
        change e u * (c * f u) = c * (e u * f u); ring }
  { toLinearMap := toLin
    cont := withSeminorms.continuous_of_isBounded withSeminorms toLin fun r ↦ by
      set C : ℝ := ∑ n ∈ Finset.range (r + 1),
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |t| ^ j
      have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      refine ⟨{r}, ⟨C, hC_nn⟩, fun f ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton]
      change seminorm r (toLin f) ≤ C * seminorm r f
      rw [seminorm_apply]
      calc ∑ k ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (r + 1), expSeminorm k n (toLin f)
          ≤ ∑ k ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (r + 1),
              ∑ j ∈ Finset.range (n + 1),
                (n.choose j : ℝ) * |t| ^ j * expSeminorm k (n - j) f := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
            exact expSeminorm_le_of_forall k n (toLin f) (fun u ↦ hleib_bound k n f u)
        _ ≤ ∑ k ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (r + 1),
              (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * |t| ^ j) *
                (∑ m ∈ Finset.range (r + 1), expSeminorm k m f) := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n hn ↦ ?_
            have hnr : n ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hnj : n - j ≤ r := (Nat.sub_le n j).trans hnr
            have hle : expSeminorm k (n - j) f ≤
                ∑ m ∈ Finset.range (r + 1), expSeminorm k m f :=
              Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hnj))
            exact mul_le_mul_of_nonneg_left hle (by positivity)
        _ = C * seminorm r f := by
            simp_rw [← Finset.sum_mul]
            rw [seminorm_apply, Finset.mul_sum] }

@[simp, grind =]
theorem twistCLM_apply (t : ℝ) (f : ExpSchwartzReal) (u : ℝ) :
    twistCLM t f u = Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * f u := rfl

/-- Topological linear automorphism `u ↦ exp(i t u) * f(u)` on `ExpSchwartzReal`. -/
noncomputable def twistEquiv (t : ℝ) : ExpSchwartzReal ≃L[ℂ] ExpSchwartzReal :=
  { toLinearEquiv := LinearEquiv.ofLinearMap (twistCLM t).toLinearMap (twistCLM (-t)).toLinearMap
      (by
        ext f u
        change Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((-t * u : ℝ) : ℂ)) * f u) = f u
        rw [← mul_assoc, ← Complex.exp_add]
        have h0 : Complex.I * ((t * u : ℝ) : ℂ) + Complex.I * ((-t * u : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero, one_mul])
      (by
        ext f u
        change Complex.exp (Complex.I * ((-t * u : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * f u) = f u
        rw [← mul_assoc, ← Complex.exp_add]
        have h0 : Complex.I * ((-t * u : ℝ) : ℂ) + Complex.I * ((t * u : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero, one_mul])
    continuous_toFun := (twistCLM t).continuous
    continuous_invFun := (twistCLM (-t)).continuous }

@[simp, grind =]
theorem twistEquiv_apply (t : ℝ) (f : ExpSchwartzReal) (u : ℝ) :
    twistEquiv t f u = Complex.exp (Complex.I * ((t * u : ℝ) : ℂ)) * f u := rfl

@[simp, grind =]
theorem twistEquiv_symm_apply (t : ℝ) (f : ExpSchwartzReal) (u : ℝ) :
    (twistEquiv t).symm f u = Complex.exp (Complex.I * ((-t * u : ℝ) : ℂ)) * f u := rfl

/-- Sign-reflection equivalence `f ↦ (u ↦ f (-u))` on `ExpSchwartzReal`. -/
noncomputable def negArgCLM : ExpSchwartzReal →L[ℂ] ExpSchwartzReal :=
  let hiter : ∀ (n : ℕ) (f : ExpSchwartzReal) (u : ℝ),
      iteratedDeriv n (fun v : ℝ ↦ f (-v)) u = (-1 : ℂ) ^ n * iteratedDeriv n f (-u) := fun n f ↦ by
    induction n with
    | zero => intro u; simp [iteratedDeriv_zero]
    | succ n ih =>
      intro u
      rw [iteratedDeriv_succ]
      have hfn : iteratedDeriv n (fun v : ℝ ↦ f (-v)) =
          fun v : ℝ ↦ (-1 : ℂ) ^ n * iteratedDeriv n f (-v) := funext ih
      rw [hfn]
      have hd1 : HasDerivAt (fun v : ℝ ↦ -v) (-1 : ℝ) u := (hasDerivAt_id' u).neg
      have hd2 : HasDerivAt (iteratedDeriv n f) (deriv (iteratedDeriv n f) (-u)) (-u) :=
        (f.differentiable_iteratedDeriv n (-u)).hasDerivAt
      have hd : HasDerivAt (fun v : ℝ ↦ (-1 : ℂ) ^ n * iteratedDeriv n f (-v))
          ((-1 : ℂ) ^ n * (deriv (iteratedDeriv n f) (-u) * ((-1 : ℝ) : ℂ))) u := by
        have hcomp : HasDerivAt (fun v : ℝ ↦ iteratedDeriv n f (-v))
            ((-1 : ℝ) • deriv (iteratedDeriv n f) (-u)) u := hd2.scomp u hd1
        have hcomp' : HasDerivAt (fun v : ℝ ↦ iteratedDeriv n f (-v))
            (deriv (iteratedDeriv n f) (-u) * ((-1 : ℝ) : ℂ)) u := by
          simpa [Complex.real_smul, mul_comm] using hcomp
        exact hcomp'.const_mul ((-1 : ℂ) ^ n)
      rw [hd.deriv, pow_succ, ← iteratedDeriv_succ]
      push_cast; ring
  let toLin : ExpSchwartzReal →ₗ[ℂ] ExpSchwartzReal :=
    { toFun := fun f ↦
        ⟨fun u ↦ f (-u), f.smooth.comp contDiff_neg, fun k n ↦ by
          obtain ⟨C, hC⟩ := f.decay' k n
          refine ⟨C, fun u ↦ ?_⟩
          rw [hiter n f u, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← abs_neg u]
          exact hC (-u)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := toLin
    cont := withSeminorms.continuous_of_isBounded withSeminorms toLin fun r ↦
      ⟨{r}, 1, fun f ↦ by
        simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
        change seminorm r (toLin f) ≤ seminorm r f
        rw [seminorm_apply, seminorm_apply]
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
        refine expSeminorm_le_of_forall k n (toLin f) fun u ↦ ?_
        change Real.exp ((k : ℝ) * |u|) * ‖iteratedDeriv n (fun v ↦ f (-v)) u‖ ≤ _
        rw [hiter n f u, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← abs_neg u]
        exact exp_mul_norm_iteratedDeriv_le k n f (-u)⟩ }

@[simp, grind =]
theorem negArgCLM_apply (f : ExpSchwartzReal) (u : ℝ) : negArgCLM f u = f (-u) := rfl

/-- Sign-reflection automorphism `u ↦ f(-u)` on `ExpSchwartzReal`. -/
noncomputable def negArgEquiv : ExpSchwartzReal ≃L[ℂ] ExpSchwartzReal :=
  { toLinearEquiv := LinearEquiv.ofLinearMap negArgCLM.toLinearMap negArgCLM.toLinearMap
      (by ext f u; change f (-(-u)) = f u; simp)
      (by ext f u; change f (-(-u)) = f u; simp)
    continuous_toFun := negArgCLM.continuous
    continuous_invFun := negArgCLM.continuous }

/-- Periodization of `diffOpCLM s f` is zero for any nonzero `s : ℝ` (handling both `s > 0`
and `s < 0` cleanly with `|s|` as period). -/
theorem periodizeCLM_comp_diffOpCLM_signed {s : ℝ} (hs : s ≠ 0) (f : ExpSchwartzReal) :
    let hpos : Fact (0 < |s|) := ⟨abs_pos.mpr hs⟩
    @periodizeCLM |s| hpos (diffOpCLM s f) = 0 := by
  have _ : Fact (0 < |s|) := ⟨abs_pos.mpr hs⟩
  dsimp only
  rcases lt_or_gt_of_ne hs with hneg | hgt
  · have hd : diffOpCLM s f = -diffOpCLM |s| (translateCLM s f) := by
      refine DFunLike.ext _ _ fun u ↦ ?_
      rw [diffOpCLM_apply, coe_neg, Pi.neg_apply, diffOpCLM_apply, translateCLM_apply,
        translateCLM_apply, abs_of_neg hneg]
      have hlin : u + -s + s = u := by ring
      rw [hlin]
      ring
    rw [hd, map_neg, periodizeCLM_comp_diffOpCLM, neg_zero]
  · have heq : |s| = s := abs_of_pos hgt
    have hd : diffOpCLM s f = diffOpCLM |s| f := by rw [heq]
    rw [hd]
    exact periodizeCLM_comp_diffOpCLM f

end ExpSchwartzReal

/-! ### 2. $\chi$-Twisted Operator $\Phi_{\gamma,\chi}$ and Intertwining Diagram -/

section TwistedIntertwining

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

namespace ExpSchwartzModulated

variable {M : ModulatedLCA G} {γ : G}

/-- The **$\chi$-twisted periodization operator**
$\Phi_{\gamma,\chi} = \Phi_\gamma \circ \Phi_{\chi|_{G_1}} : \mathcal{S}_E(G) \to
\mathcal{S}(G/\gamma^{\mathbb{Z}})$. -/
noncomputable def periodizeIsotypicCLM [MeasurableSpace G] [BorelSpace G] (M : ModulatedLCA G)
    {γ : G} [Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    ExpSchwartzModulated M →L[ℂ] SmoothPeriodicModulated M γ :=
  (periodizeCLM M (γ := γ)).comp (isotypicProjCLM M χ)

@[simp, grind =]
theorem periodizeIsotypicCLM_apply [MeasurableSpace G] [BorelSpace G] (M : ModulatedLCA G)
    {γ : G} [Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G)
    (φ : ExpSchwartzModulated M) :
    periodizeIsotypicCLM M (γ := γ) χ φ = periodizeCLM M (isotypicProjCLM M χ φ) := rfl

/-- **Intertwining of periodization and isotypic projections**:
$\Phi_\gamma \circ \Phi_{\chi|_{G_1}} = \Psi_\chi \circ \Phi_\gamma$. -/
theorem periodizeCLM_comp_isotypicProjCLM [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCA G) {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G)
    (φ : ExpSchwartzModulated M) :
    periodizeCLM M (γ := γ) (isotypicProjCLM M χ φ) =
      SmoothPeriodicModulated.isotypicProjCLM M χ (periodizeCLM M (γ := γ) φ) := by
  refine DFunLike.ext _ _ fun g ↦ ?_
  rw [periodizeCLM_apply, SmoothPeriodicModulated.isotypicProjCLM_apply]
  change (∑' n : ℤ, ∫ h : M.normOne,
      (star (χ (h : G) : ℂ)) * φ ((h : G) * (γ ^ n * g)) ∂TauCeti.haarProb M.normOne) =
    ∫ h : M.normOne, (star (χ (h : G) : ℂ)) * (∑' n : ℤ, φ (γ ^ n * ((h : G) * g)))
      ∂TauCeti.haarProb M.normOne
  let μ₁ : Measure M.normOne := TauCeti.haarProb M.normOne
  have hint : ∀ n : ℤ, Integrable
      (fun h : M.normOne ↦ (star (χ (h : G) : ℂ)) * φ (γ ^ n * ((h : G) * g))) μ₁ := fun n ↦
    ((continuous_star.comp
        (continuous_subtype_val.comp (χ.continuous.comp continuous_subtype_val))).mul
      (φ.continuous.comp (continuous_const.mul
        (continuous_subtype_val.mul continuous_const)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_norm : Summable (fun n : ℤ ↦
      ∫ h : M.normOne, ‖(star (χ (h : G) : ℂ)) * φ (γ ^ n * ((h : G) * g))‖ ∂μ₁) := by
    have hq : Real.exp (-|M.logNorm γ|) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith [abs_pos.mpr hγ.out]
    have hgeom_int : Summable (fun m : ℤ ↦ (Real.exp (-|M.logNorm γ|)) ^ m.natAbs) := by
      have hgeom := summable_geometric_of_lt_one (Real.exp_pos _).le hq
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hgeom.congr fun _ ↦ by simp, hgeom.congr fun _ ↦ by simp⟩
    have hbound_unif : ∀ (n : ℤ) (h : M.normOne),
        ‖(star (χ (h : G) : ℂ)) * φ (γ ^ n * ((h : G) * g))‖ ≤
          expSeminorm M 1 0 φ * Real.exp |M.logNorm g| *
            (Real.exp (-|M.logNorm γ|)) ^ n.natAbs := fun n h ↦ by
      rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
      have hg_arg : γ ^ n * ((h : G) * g) =
          ((M.projNormOne (γ ^ n) * (h * M.projNormOne g) : M.normOne) : G) *
            M.expSection (M.logNorm g + (n : ℝ) * M.logNorm γ) := by
        have hgm : γ ^ n = (M.projNormOne (γ ^ n) : G) * M.expSection (M.logNorm (γ ^ n)) :=
          M.eq_projNormOne_mul_expSection _
        have hg0 : g = (M.projNormOne g : G) * M.expSection (M.logNorm g) :=
          M.eq_projNormOne_mul_expSection g
        conv_lhs => rw [hgm, hg0]
        rw [M.logNorm_zpow, Subgroup.coe_mul, Subgroup.coe_mul, M.expSection_add]
        ac_rfl
      have hraw := norm_iteratedDeriv_le_exp_neg 1 0 φ
        (M.projNormOne (γ ^ n) * (h * M.projNormOne g))
        (M.logNorm g + (n : ℝ) * M.logNorm γ)
      simp only [Nat.cast_one, one_mul, iteratedDeriv_zero, slice_apply] at hraw
      rw [← hg_arg] at hraw
      have htri : (n.natAbs : ℝ) * |M.logNorm γ| - |M.logNorm g| ≤
          |M.logNorm g + (n : ℝ) * M.logNorm γ| := by
        have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) * M.logNorm γ) (-M.logNorm g)
        have hnat : (n.natAbs : ℝ) = |(n : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [sub_neg_eq_add, add_comm, abs_mul, abs_neg, ← hnat] at h1
        exact h1
      calc ‖φ (γ ^ n * ((h : G) * g))‖
          ≤ expSeminorm M 1 0 φ * Real.exp (-|M.logNorm g + (n : ℝ) * M.logNorm γ|) := hraw
        _ ≤ expSeminorm M 1 0 φ *
              Real.exp (|M.logNorm g| + (n.natAbs : ℝ) * (-|M.logNorm γ|)) := by
            gcongr; linarith
        _ = (expSeminorm M 1 0 φ * Real.exp |M.logNorm g|) *
              (Real.exp (-|M.logNorm γ|)) ^ n.natAbs := by
            rw [Real.exp_add, Real.exp_nat_mul]; ring
    refine (hgeom_int.mul_left
        (expSeminorm M 1 0 φ * Real.exp |M.logNorm g|)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    calc ∫ h : M.normOne, ‖(star (χ (h : G) : ℂ)) * φ (γ ^ n * ((h : G) * g))‖ ∂μ₁
        ≤ ∫ _ : M.normOne,
            expSeminorm M 1 0 φ * Real.exp |M.logNorm g| *
              (Real.exp (-|M.logNorm γ|)) ^ n.natAbs ∂μ₁ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun h ↦ hbound_unif n h)
      _ = expSeminorm M 1 0 φ * Real.exp |M.logNorm g| *
            (Real.exp (-|M.logNorm γ|)) ^ n.natAbs := by
          rw [integral_const, probReal_univ, one_smul]
  have hswap : (∫ h : M.normOne, ∑' n : ℤ,
        (star (χ (h : G) : ℂ)) * φ (γ ^ n * ((h : G) * g)) ∂μ₁) =
      ∑' n : ℤ, ∫ h : M.normOne,
        (star (χ (h : G) : ℂ)) * φ (γ ^ n * ((h : G) * g)) ∂μ₁ := by
    let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
    have h1 := MeasureTheory.integral_tsum_of_summable_integral_norm
      (F := fun (k : ℕ) (h : M.normOne) ↦
        (star (χ (h : G) : ℂ)) * φ (γ ^ e k * ((h : G) * g)))
      (fun k ↦ hint (e k)) ((e.summable_iff).mpr hsum_norm)
    have hL_eq : (fun h : M.normOne ↦ ∑' n : ℤ,
          (star (χ (h : G) : ℂ)) * φ (γ ^ n * ((h : G) * g))) =
        fun h : M.normOne ↦ ∑' k : ℕ,
          (star (χ (h : G) : ℂ)) * φ (γ ^ e k * ((h : G) * g)) := by
      ext h
      exact (e.tsum_eq (fun n : ℤ ↦ (star (χ (h : G) : ℂ)) * φ (γ ^ n * ((h : G) * g)))).symm
    have hR_eq : (∑' n : ℤ, ∫ h : M.normOne,
          (star (χ (h : G) : ℂ)) * φ (γ ^ n * ((h : G) * g)) ∂μ₁) =
        ∑' k : ℕ, ∫ h : M.normOne,
          (star (χ (h : G) : ℂ)) * φ (γ ^ e k * ((h : G) * g)) ∂μ₁ :=
      (e.tsum_eq (fun n : ℤ ↦ ∫ h : M.normOne,
        (star (χ (h : G) : ℂ)) * φ (γ ^ n * ((h : G) * g)) ∂μ₁)).symm
    rw [hL_eq, hR_eq]
    exact h1.symm
  have hcomm : (fun n : ℤ ↦ ∫ h : M.normOne,
        (star (χ (h : G) : ℂ)) * φ ((h : G) * (γ ^ n * g)) ∂μ₁) =
      fun n : ℤ ↦ ∫ h : M.normOne,
        (star (χ (h : G) : ℂ)) * φ (γ ^ n * ((h : G) * g)) ∂μ₁ := by
    ext n; congr 1; ext h; rw [mul_left_comm]
  rw [hcomm]
  refine hswap.symm.trans ?_
  congr 1; ext h
  have hsumm_h : Summable (fun n : ℤ ↦ φ (γ ^ n * ((h : G) * g))) := by
    have hq : Real.exp (-|M.logNorm γ|) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith [abs_pos.mpr hγ.out]
    have hgeom_int : Summable (fun m : ℤ ↦ (Real.exp (-|M.logNorm γ|)) ^ m.natAbs) := by
      have hgeom := summable_geometric_of_lt_one (Real.exp_pos _).le hq
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hgeom.congr fun _ ↦ by simp, hgeom.congr fun _ ↦ by simp⟩
    have hsum_bd : ∀ n : ℤ, ‖φ (γ ^ n * ((h : G) * g))‖ ≤
        (expSeminorm M 1 0 φ * Real.exp |M.logNorm g|) * (Real.exp (-|M.logNorm γ|)) ^ n.natAbs :=
      fun n ↦ by
        have hraw := norm_iteratedDeriv_le_exp_neg 1 0 φ
          (M.projNormOne (γ ^ n) * (h * M.projNormOne g))
          (M.logNorm g + (n : ℝ) * M.logNorm γ)
        simp only [Nat.cast_one, one_mul, iteratedDeriv_zero, slice_apply] at hraw
        have hg_arg : γ ^ n * ((h : G) * g) =
            ((M.projNormOne (γ ^ n) * (h * M.projNormOne g) : M.normOne) : G) *
              M.expSection (M.logNorm g + (n : ℝ) * M.logNorm γ) := by
          have hgm : γ ^ n = (M.projNormOne (γ ^ n) : G) * M.expSection (M.logNorm (γ ^ n)) :=
            M.eq_projNormOne_mul_expSection _
          have hg0 : g = (M.projNormOne g : G) * M.expSection (M.logNorm g) :=
            M.eq_projNormOne_mul_expSection g
          conv_lhs => rw [hgm, hg0]
          rw [M.logNorm_zpow, Subgroup.coe_mul, Subgroup.coe_mul, M.expSection_add]
          ac_rfl
        rw [← hg_arg] at hraw
        have htri : (n.natAbs : ℝ) * |M.logNorm γ| - |M.logNorm g| ≤
            |M.logNorm g + (n : ℝ) * M.logNorm γ| := by
          have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) * M.logNorm γ) (-M.logNorm g)
          have hnat : (n.natAbs : ℝ) = |(n : ℝ)| := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
          rw [sub_neg_eq_add, add_comm, abs_mul, abs_neg, ← hnat] at h1
          exact h1
        calc ‖φ (γ ^ n * ((h : G) * g))‖
            ≤ expSeminorm M 1 0 φ * Real.exp (-|M.logNorm g + (n : ℝ) * M.logNorm γ|) := hraw
          _ ≤ expSeminorm M 1 0 φ *
                Real.exp (|M.logNorm g| + (n.natAbs : ℝ) * (-|M.logNorm γ|)) := by
              gcongr; linarith
          _ = (expSeminorm M 1 0 φ * Real.exp |M.logNorm g|) *
                (Real.exp (-|M.logNorm γ|)) ^ n.natAbs := by
              rw [Real.exp_add, Real.exp_nat_mul]; ring
    exact Summable.of_norm_bounded (hgeom_int.mul_left _) hsum_bd
  exact hsumm_h.tsum_mul_left (star (χ (h : G) : ℂ))

/-- `periodizeIsotypicCLM M χ φ` lies in `SmoothPeriodicModulated.isotypicSubspace M γ χ`. -/
theorem periodizeIsotypicCLM_mem_isotypicSubspace [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCA G) {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G)
    (φ : ExpSchwartzModulated M) :
    periodizeIsotypicCLM M (γ := γ) χ φ ∈ SmoothPeriodicModulated.isotypicSubspace M γ χ := by
  rw [periodizeIsotypicCLM_apply, periodizeCLM_comp_isotypicProjCLM]
  exact SmoothPeriodicModulated.isotypicProjCLM_mem_isotypicSubspace M χ _

/-- Restriction of `periodizeCLM M` to the closed subspace `isotypicSubspace M χ`, valued in
`SmoothPeriodicModulated.isotypicSubspace M γ χ`. -/
noncomputable def periodizeOnIsotypicCLM (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    isotypicSubspace M χ →L[ℂ] SmoothPeriodicModulated.isotypicSubspace M γ χ :=
  let toLin : isotypicSubspace M χ →ₗ[ℂ] SmoothPeriodicModulated.isotypicSubspace M γ χ :=
    { toFun := fun φ ↦ ⟨periodizeCLM M (γ := γ) φ.1, fun k g ↦ by
        change (∑' n : ℤ, φ.1 (γ ^ n * ((k : G) * g))) =
          (χ (k : G) : ℂ) * ∑' n : ℤ, φ.1 (γ ^ n * g)
        have hterm : ∀ n : ℤ,
            φ.1 (γ ^ n * ((k : G) * g)) = (χ (k : G) : ℂ) * φ.1 (γ ^ n * g) := fun n ↦ by
          rw [mul_left_comm, φ.2 k (γ ^ n * g)]
        simp_rw [hterm]
        exact tsum_mul_left⟩
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext ((periodizeCLM M (γ := γ)).map_add φ₁.1 φ₂.1)
      map_smul' := fun c φ ↦ Subtype.ext ((periodizeCLM M (γ := γ)).map_smul c φ.1) }
  { toLinearMap := toLin
    cont := ((periodizeCLM M (γ := γ)).continuous.comp continuous_subtype_val).subtype_mk _ }

omit [SecondCountableTopology G] in
@[simp, grind =]
theorem coe_periodizeOnIsotypicCLM (M : ModulatedLCA G) {γ : G} [Fact (M.logNorm γ ≠ 0)]
    (χ : PontryaginDual G) (φ : isotypicSubspace M χ) :
    (periodizeOnIsotypicCLM M (γ := γ) χ φ : SmoothPeriodicModulated M γ) =
      periodizeCLM M (γ := γ) φ.1 := rfl

/-- **Canonical coordinate intertwining equivalence** on $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$:
`isotypicRealIntertwineEquiv M χ : isotypicSubspace M χ ≃L[ℂ] ExpSchwartzReal`
sending $\varphi \mapsto (u \mapsto e^{i \cdot \mathrm{twistRate} \cdot u}\,\varphi(\tau(e^u)))$
so that it strictly intertwines `periodizeOnIsotypicCLM` with `ExpSchwartzReal.periodizeCLM`
($L = |\log|\gamma|_G|$). -/
noncomputable def isotypicRealIntertwineEquiv (M : ModulatedLCA G) {γ : G}
    (χ : PontryaginDual G) :
    isotypicSubspace M χ ≃L[ℂ] ExpSchwartzReal :=
  (isotypicEquivReal M χ).trans
    (ExpSchwartzReal.twistEquiv (SmoothPeriodicModulated.twistRate M γ χ))

omit [SecondCountableTopology G] in
@[simp, grind =]
theorem isotypicRealIntertwineEquiv_apply (M : ModulatedLCA G) {γ : G}
    (χ : PontryaginDual G) (φ : isotypicSubspace M χ) (u : ℝ) :
    isotypicRealIntertwineEquiv M (γ := γ) χ φ u =
      Complex.exp (Complex.I * ((SmoothPeriodicModulated.twistRate M γ χ * u : ℝ) : ℂ)) *
        φ.1 (M.expSection u) := by
  change ExpSchwartzReal.twistEquiv (SmoothPeriodicModulated.twistRate M γ χ)
    (isotypicEquivReal M χ φ) u = _
  rw [ExpSchwartzReal.twistEquiv_apply, isotypicEquivReal_apply]

/-- Left translation difference `φ ↦ (g ↦ φ g - φ (γ * g))` restricted to
`isotypicSubspace M χ`, conjugate to `diffOpCLM (M.logNorm γ)` under
`isotypicRealIntertwineEquiv`. -/
noncomputable def diffOpOnIsotypicCLM (M : ModulatedLCA G) (γ : G) (χ : PontryaginDual G) :
    isotypicSubspace M χ →L[ℂ] isotypicSubspace M χ :=
  let toLin : isotypicSubspace M χ →ₗ[ℂ] isotypicSubspace M χ :=
    { toFun := fun φ ↦ ⟨diffOpCLM (M := M) γ φ.1, fun k g ↦ by
        change (φ.1 ((k : G) * g) - φ.1 (γ * ((k : G) * g))) =
          (χ (k : G) : ℂ) * (φ.1 g - φ.1 (γ * g))
        rw [mul_left_comm γ (k : G) g, φ.2 k g, φ.2 k (γ * g)]; ring⟩
      map_add' := fun φ₁ φ₂ ↦ Subtype.ext ((diffOpCLM (M := M) γ).map_add φ₁.1 φ₂.1)
      map_smul' := fun c φ ↦ Subtype.ext ((diffOpCLM (M := M) γ).map_smul c φ.1) }
  { toLinearMap := toLin
    cont := ((diffOpCLM (M := M) γ).continuous.comp continuous_subtype_val).subtype_mk _ }

omit [SecondCountableTopology G] in
@[simp, grind =]
theorem coe_diffOpOnIsotypicCLM (M : ModulatedLCA G) (γ : G) (χ : PontryaginDual G)
    (φ : isotypicSubspace M χ) :
    (diffOpOnIsotypicCLM M γ χ φ : ExpSchwartzModulated M) = diffOpCLM (M := M) γ φ.1 := rfl

omit [SecondCountableTopology G] in
theorem isotypicRealIntertwineEquiv_diffOpOnIsotypicCLM (M : ModulatedLCA G) {γ : G}
    (hγ : M.logNorm γ ≠ 0) (χ : PontryaginDual G) (φ : isotypicSubspace M χ) :
    isotypicRealIntertwineEquiv M (γ := γ) χ (diffOpOnIsotypicCLM M γ χ φ) =
      ExpSchwartzReal.diffOpCLM (M.logNorm γ)
        (isotypicRealIntertwineEquiv M (γ := γ) χ φ) := by
  refine DFunLike.ext _ _ fun u ↦ ?_
  rw [isotypicRealIntertwineEquiv_apply, coe_diffOpOnIsotypicCLM, diffOpCLM_apply,
    ExpSchwartzReal.diffOpCLM_apply, isotypicRealIntertwineEquiv_apply,
    isotypicRealIntertwineEquiv_apply]
  set twist : ℝ := SmoothPeriodicModulated.twistRate M γ χ
  have hgm : γ * M.expSection u =
      (M.projNormOne γ : G) * M.expSection (u + M.logNorm γ) := by
    conv_lhs => rw [M.eq_projNormOne_mul_expSection γ]
    rw [mul_assoc, ← M.expSection_add, add_comm (M.logNorm γ) u]
  rw [hgm, φ.2 (M.projNormOne γ) (M.expSection (u + M.logNorm γ))]
  have hcancel := SmoothPeriodicModulated.chi_normOnePart_mul_exp_neg_twist M hγ χ
  have hexp_split : Complex.exp (Complex.I * ((twist * u : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((twist * (u + M.logNorm γ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-(twist) * M.logNorm γ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc Complex.exp (Complex.I * ((twist * u : ℝ) : ℂ)) *
          (φ.1 (M.expSection u) -
            (χ (M.projNormOne γ : G) : ℂ) * φ.1 (M.expSection (u + M.logNorm γ)))
      = Complex.exp (Complex.I * ((twist * u : ℝ) : ℂ)) * φ.1 (M.expSection u) -
          (Complex.exp (Complex.I * ((twist * (u + M.logNorm γ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((-(twist) * M.logNorm γ : ℝ) : ℂ))) *
            ((χ (M.projNormOne γ : G) : ℂ) * φ.1 (M.expSection (u + M.logNorm γ))) := by
          rw [mul_sub, ← hexp_split]
    _ = Complex.exp (Complex.I * ((twist * u : ℝ) : ℂ)) * φ.1 (M.expSection u) -
          Complex.exp (Complex.I * ((twist * (u + M.logNorm γ) : ℝ) : ℂ)) *
            ((χ (M.projNormOne γ : G) : ℂ) *
              Complex.exp (Complex.I * ((-(twist) * M.logNorm γ : ℝ) : ℂ))) *
            φ.1 (M.expSection (u + M.logNorm γ)) := by ring
    _ = Complex.exp (Complex.I * ((twist * u : ℝ) : ℂ)) * φ.1 (M.expSection u) -
          Complex.exp (Complex.I * ((twist * (u + M.logNorm γ) : ℝ) : ℂ)) *
            φ.1 (M.expSection (u + M.logNorm γ)) := by
          rw [hcancel, mul_one]

omit [SecondCountableTopology G] in
/-- **Exact intertwining theorem**:
`isotypicEquivPeriodic M χ ∘ periodizeOnIsotypicCLM M χ =
  ExpSchwartzReal.periodizeCLM ∘ isotypicRealIntertwineEquiv M χ`.
Thus $\Psi_\gamma : H^0(\chi|_{G_1}, \mathcal{S}_E(G)) \to
\mathcal{S}_\chi(G/\gamma^{\mathbb{Z}})$ is topologically conjugate to
$\Phi_{|\log|\gamma|_G|} : \mathcal{S}_E(\mathbb{R}) \to
C^\infty(\mathbb{R}/|\log|\gamma|_G|\mathbb{Z})$. -/
theorem isotypicEquivPeriodic_comp_periodizeOnIsotypicCLM (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (φ : isotypicSubspace M χ) :
    SmoothPeriodicModulated.isotypicEquivPeriodic M χ (periodizeOnIsotypicCLM M (γ := γ) χ φ) =
      ExpSchwartzReal.periodizeCLM (L := |M.logNorm γ|)
        (isotypicRealIntertwineEquiv M (γ := γ) χ φ) := by
  refine DFunLike.ext _ _ fun u ↦ ?_
  rw [SmoothPeriodicModulated.isotypicEquivPeriodic_apply, coe_periodizeOnIsotypicCLM,
    periodizeCLM_apply, ExpSchwartzReal.periodizeCLM_apply]
  set twist : ℝ := SmoothPeriodicModulated.twistRate M γ χ
  have hterm : ∀ n : ℤ,
      Complex.exp (Complex.I * ((twist * u : ℝ) : ℂ)) * φ.1 (γ ^ n * M.expSection u) =
        (isotypicRealIntertwineEquiv M (γ := γ) χ φ) (u + (n : ℝ) * M.logNorm γ) := fun n ↦ by
    rw [isotypicRealIntertwineEquiv_apply]
    have hgm : γ ^ n * M.expSection u =
        (M.projNormOne (γ ^ n) : G) * M.expSection (u + (n : ℝ) * M.logNorm γ) := by
      have h1 : γ ^ n = (M.projNormOne (γ ^ n) : G) * M.expSection (M.logNorm (γ ^ n)) :=
        M.eq_projNormOne_mul_expSection _
      conv_lhs => rw [h1]
      rw [M.logNorm_zpow, mul_assoc, ← M.expSection_add, add_comm ((n : ℝ) * M.logNorm γ) u]
    rw [hgm, φ.2 (M.projNormOne (γ ^ n)) (M.expSection (u + (n : ℝ) * M.logNorm γ))]
    have hpow_cancel : (χ (M.projNormOne (γ ^ n) : G) : ℂ) *
        Complex.exp (Complex.I * ((-(twist) * ((n : ℝ) * M.logNorm γ) : ℝ) : ℂ)) = 1 := by
      have h1 : M.projNormOne (γ ^ n) = (M.projNormOne γ) ^ n := M.projNormOne_zpow γ n
      rw [h1, Subgroup.coe_zpow, map_zpow, Circle.coe_zpow]
      have hbase := SmoothPeriodicModulated.chi_normOnePart_mul_exp_neg_twist M hγ.out χ
      have hexp_zpow : Complex.exp (Complex.I * ((-(twist) * ((n : ℝ) * M.logNorm γ) : ℝ) : ℂ)) =
          (Complex.exp (Complex.I * ((-(twist) * M.logNorm γ : ℝ) : ℂ))) ^ n := by
        rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
      rw [hexp_zpow, ← mul_zpow, hbase, one_zpow]
    have hexp_split : Complex.exp (Complex.I * ((twist * u : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((twist * (u + (n : ℝ) * M.logNorm γ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((-(twist) * ((n : ℝ) * M.logNorm γ) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (Complex.I * ((twist * u : ℝ) : ℂ)) *
            ((χ (M.projNormOne (γ ^ n) : G) : ℂ) * φ.1 (M.expSection (u + (n : ℝ) * M.logNorm γ)))
        = Complex.exp (Complex.I * ((twist * (u + (n : ℝ) * M.logNorm γ) : ℝ) : ℂ)) *
            ((χ (M.projNormOne (γ ^ n) : G) : ℂ) *
              Complex.exp (Complex.I * ((-(twist) * ((n : ℝ) * M.logNorm γ) : ℝ) : ℂ))) *
            φ.1 (M.expSection (u + (n : ℝ) * M.logNorm γ)) := by rw [hexp_split]; ring
      _ = Complex.exp (Complex.I * ((twist * (u + (n : ℝ) * M.logNorm γ) : ℝ) : ℂ)) *
            φ.1 (M.expSection (u + (n : ℝ) * M.logNorm γ)) := by rw [hpow_cancel, mul_one]
  rw [← tsum_mul_left]
  simp_rw [hterm]
  rcases lt_or_gt_of_ne hγ.out with hneg | hpos
  · rw [← (Equiv.neg ℤ).tsum_eq
      (fun n : ℤ ↦ (isotypicRealIntertwineEquiv M (γ := γ) χ φ) (u + (n : ℝ) * M.logNorm γ))]
    congr 1; ext n
    change (isotypicRealIntertwineEquiv M (γ := γ) χ φ) (u + ((-n : ℤ) : ℝ) * M.logNorm γ) =
      (isotypicRealIntertwineEquiv M (γ := γ) χ φ) (u + (n : ℝ) * |M.logNorm γ|)
    rw [abs_of_neg hneg]; push_cast; congr 1; ring
  · congr 1; ext n; rw [abs_of_pos hpos]

omit [SecondCountableTopology G] in
/-- Surjectivity of `periodizeOnIsotypicCLM M χ`. -/
theorem periodizeOnIsotypicCLM_surjective (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    Function.Surjective (periodizeOnIsotypicCLM M (γ := γ) χ) := by
  intro y
  obtain ⟨f, hf⟩ := ExpSchwartzReal.periodizeCLM_surjective (L := |M.logNorm γ|)
    (SmoothPeriodicModulated.isotypicEquivPeriodic M χ y)
  refine ⟨(isotypicRealIntertwineEquiv M (γ := γ) χ).symm f, ?_⟩
  apply (SmoothPeriodicModulated.isotypicEquivPeriodic M χ).injective
  rw [isotypicEquivPeriodic_comp_periodizeOnIsotypicCLM,
    (isotypicRealIntertwineEquiv M (γ := γ) χ).apply_symm_apply, hf]

omit [SecondCountableTopology G] in
/-- Relative openness of `periodizeOnIsotypicCLM M χ` onto `isotypicSubspace M γ χ`. -/
theorem periodizeOnIsotypicCLM_isOpenMap (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    IsOpenMap (periodizeOnIsotypicCLM M (γ := γ) χ) := by
  have hcomp : ⇑(periodizeOnIsotypicCLM M (γ := γ) χ) =
      ⇑(SmoothPeriodicModulated.isotypicEquivPeriodic M χ).symm ∘
        ⇑(ExpSchwartzReal.periodizeCLM (L := |M.logNorm γ|)) ∘
        ⇑(isotypicRealIntertwineEquiv M (γ := γ) χ) := by
    ext φ g
    have heq : periodizeOnIsotypicCLM M (γ := γ) χ φ =
        (SmoothPeriodicModulated.isotypicEquivPeriodic M χ).symm
          (ExpSchwartzReal.periodizeCLM (L := |M.logNorm γ|)
            (isotypicRealIntertwineEquiv M (γ := γ) χ φ)) := by
      apply (SmoothPeriodicModulated.isotypicEquivPeriodic M χ).injective
      rw [isotypicEquivPeriodic_comp_periodizeOnIsotypicCLM,
        ContinuousLinearEquiv.apply_symm_apply]
    exact congr_arg (fun h : SmoothPeriodicModulated.isotypicSubspace M γ χ ↦ h.1 g) heq
  rw [hcomp]
  exact ((SmoothPeriodicModulated.isotypicEquivPeriodic M χ).symm.toHomeomorph.isOpenMap).comp
    ((ExpSchwartzReal.periodizeCLM_isOpenMap (L := |M.logNorm γ|)).comp
      (isotypicRealIntertwineEquiv M (γ := γ) χ).toHomeomorph.isOpenMap)

/-- **Range identification for $\Phi_{\gamma,\chi}$**:
`LinearMap.range (periodizeIsotypicCLM M χ).toLinearMap = isotypicSubspace M γ χ`. -/
theorem range_periodizeIsotypicCLM_eq [MeasurableSpace G] [BorelSpace G] (M : ModulatedLCA G)
    {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    LinearMap.range (periodizeIsotypicCLM M (γ := γ) χ).toLinearMap =
      SmoothPeriodicModulated.isotypicSubspace M γ χ := by
  ext f
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, periodizeIsotypicCLM_apply]
  constructor
  · rintro ⟨φ, hφ⟩
    rw [← hφ]
    exact SmoothPeriodicModulated.isotypicProjCLM_mem_isotypicSubspace M χ _ |> fun h ↦ by
      rwa [periodizeCLM_comp_isotypicProjCLM]
  · intro hf
    obtain ⟨ψ, hψ⟩ := periodizeOnIsotypicCLM_surjective M (γ := γ) χ ⟨f, hf⟩
    refine ⟨ψ.1, ?_⟩
    rw [isotypicProjCLM_eq_self_of_mem χ ψ.2]
    exact congr_arg Subtype.val hψ

theorem isClosed_range_periodizeIsotypicCLM [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCA G) {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    IsClosed (Set.range (periodizeIsotypicCLM M (γ := γ) χ)) := by
  have heq : Set.range (periodizeIsotypicCLM M (γ := γ) χ) =
      (SmoothPeriodicModulated.isotypicSubspace M γ χ : Set (SmoothPeriodicModulated M γ)) := by
    rw [← range_periodizeIsotypicCLM_eq (M := M) (γ := γ) χ]; rfl
  rw [heq]
  exact SmoothPeriodicModulated.isClosed_isotypicSubspace M χ

/-- **Relative openness of $\Phi_{\gamma,\chi}$** onto its range
`SmoothPeriodicModulated.isotypicSubspace M γ χ`. -/
theorem isOpenMap_rangeRestrict_periodizeIsotypicCLM [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCA G) {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    IsOpenMap (periodizeIsotypicCLM M (γ := γ) χ).toLinearMap.rangeRestrict := by
  let P : ExpSchwartzModulated M →L[ℂ] isotypicSubspace M χ :=
    { toLinearMap := (isotypicProjCLM M χ).toLinearMap.codRestrict
        (isotypicSubspace M χ) (isotypicProjCLM_mem_isotypicSubspace χ)
      cont := (isotypicProjCLM M χ).continuous.subtype_mk _ }
  let eR : LinearMap.range (isotypicProjCLM M χ).toLinearMap ≃ₜ isotypicSubspace M χ :=
    { toEquiv := (LinearEquiv.ofEq _ _ (range_isotypicProjCLM_eq_isotypicSubspace χ)).toEquiv
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have hP_eq : ⇑P = ⇑eR ∘ ⇑((isotypicProjCLM M χ).toLinearMap.rangeRestrict) := by
    ext x; rfl
  have hP_open : IsOpenMap (P : ExpSchwartzModulated M → isotypicSubspace M χ) := by
    rw [hP_eq]
    exact eR.isOpenMap.comp (isOpenMap_rangeRestrict_isotypicProjCLM χ)
  let eRng : SmoothPeriodicModulated.isotypicSubspace M γ χ ≃ₜ
      LinearMap.range (periodizeIsotypicCLM M (γ := γ) χ).toLinearMap :=
    { toEquiv := (LinearEquiv.ofEq _ _
        (range_periodizeIsotypicCLM_eq (M := M) (γ := γ) χ).symm).toEquiv
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have hfact : ⇑((periodizeIsotypicCLM M (γ := γ) χ).toLinearMap.rangeRestrict) =
      ⇑eRng ∘ ⇑(periodizeOnIsotypicCLM M (γ := γ) χ) ∘ ⇑P := by
    ext φ; rfl
  rw [hfact]
  exact eRng.isOpenMap.comp ((periodizeOnIsotypicCLM_isOpenMap M (γ := γ) χ).comp hP_open)

omit [SecondCountableTopology G] in
/-- **Exact kernel theorem on $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$**:
`ker(periodizeOnIsotypicCLM M χ) = range(diffOpOnIsotypicCLM M γ χ)`. -/
theorem ker_periodizeOnIsotypicCLM_eq_range_diffOp (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    LinearMap.ker (periodizeOnIsotypicCLM M (γ := γ) χ).toLinearMap =
      LinearMap.range (diffOpOnIsotypicCLM M γ χ).toLinearMap := by
  ext φ
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range]
  constructor
  · intro hφ
    have hker : ExpSchwartzReal.periodizeCLM (L := |M.logNorm γ|)
        (isotypicRealIntertwineEquiv M (γ := γ) χ φ) = 0 := by
      rw [← isotypicEquivPeriodic_comp_periodizeOnIsotypicCLM, hφ, map_zero]
    obtain ⟨g, hg⟩ := ExpSchwartzReal.exists_diffOpCLM_eq_of_periodizeCLM_eq_zero hker
    rcases lt_or_gt_of_ne hγ.out with hneg | hpos
    · set g' := ExpSchwartzReal.translateCLM (|M.logNorm γ|) (-g)
      have hg' : ExpSchwartzReal.diffOpCLM (M.logNorm γ) g' =
          isotypicRealIntertwineEquiv M (γ := γ) χ φ := by
        refine DFunLike.ext _ _ fun u ↦ ?_
        rw [ExpSchwartzReal.diffOpCLM_apply, ExpSchwartzReal.translateCLM_apply,
          ExpSchwartzReal.translateCLM_apply, abs_of_neg hneg]
        change (-g) (u + -M.logNorm γ) - (-g) (u + M.logNorm γ + -M.logNorm γ) =
          (isotypicRealIntertwineEquiv M (γ := γ) χ φ) u
        rw [ExpSchwartzReal.coe_neg, Pi.neg_apply, Pi.neg_apply]
        have h1 := DFunLike.congr_fun hg u
        rw [ExpSchwartzReal.diffOpCLM_apply, abs_of_neg hneg] at h1
        have heq1 : u + M.logNorm γ + -M.logNorm γ = u := by ring
        rw [heq1]
        have h2 : g u - g (u + -M.logNorm γ) = (isotypicRealIntertwineEquiv M (γ := γ) χ φ) u := h1
        rw [← h2]; ring
      refine ⟨(isotypicRealIntertwineEquiv M (γ := γ) χ).symm g', ?_⟩
      apply (isotypicRealIntertwineEquiv M (γ := γ) χ).injective
      rw [isotypicRealIntertwineEquiv_diffOpOnIsotypicCLM M hγ.out χ,
        (isotypicRealIntertwineEquiv M (γ := γ) χ).apply_symm_apply, hg']
    · have hg' : ExpSchwartzReal.diffOpCLM (M.logNorm γ) g =
          isotypicRealIntertwineEquiv M (γ := γ) χ φ := by
        refine DFunLike.ext _ _ fun u ↦ ?_
        have h1 := DFunLike.congr_fun hg u
        simpa [ExpSchwartzReal.diffOpCLM_apply, abs_of_pos hpos] using h1
      refine ⟨(isotypicRealIntertwineEquiv M (γ := γ) χ).symm g, ?_⟩
      apply (isotypicRealIntertwineEquiv M (γ := γ) χ).injective
      rw [isotypicRealIntertwineEquiv_diffOpOnIsotypicCLM M hγ.out χ,
        (isotypicRealIntertwineEquiv M (γ := γ) χ).apply_symm_apply, hg']
  · rintro ⟨ψ, rfl⟩
    apply (SmoothPeriodicModulated.isotypicEquivPeriodic M χ).injective
    rw [isotypicEquivPeriodic_comp_periodizeOnIsotypicCLM,
      isotypicRealIntertwineEquiv_diffOpOnIsotypicCLM M hγ.out χ, map_zero]
    exact ExpSchwartzReal.periodizeCLM_comp_diffOpCLM_signed hγ.out _

omit [SecondCountableTopology G] in
/-- Closedness of `range(diffOpOnIsotypicCLM M γ χ)` in `isotypicSubspace M χ`. -/
theorem closure_range_diffOpOnIsotypicCLM_eq (M : ModulatedLCA G) {γ : G}
    [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) :
    closure (LinearMap.range (diffOpOnIsotypicCLM M γ χ).toLinearMap : Set (isotypicSubspace M χ)) =
      (LinearMap.range (diffOpOnIsotypicCLM M γ χ).toLinearMap : Set (isotypicSubspace M χ)) := by
  rw [← ker_periodizeOnIsotypicCLM_eq_range_diffOp (M := M) (γ := γ) χ]
  have hclosed : IsClosed
      (LinearMap.ker (periodizeOnIsotypicCLM M (γ := γ) χ).toLinearMap :
        Set (isotypicSubspace M χ)) :=
    isClosed_singleton.preimage (periodizeOnIsotypicCLM M (γ := γ) χ).continuous
  exact hclosed.closure_eq

theorem ker_periodizeIsotypicCLM_eq [MeasurableSpace G] [BorelSpace G] (M : ModulatedLCA G)
    {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G) (φ : ExpSchwartzModulated M) :
    φ ∈ LinearMap.ker (periodizeIsotypicCLM M (γ := γ) χ).toLinearMap ↔
      (⟨isotypicProjCLM M χ φ, isotypicProjCLM_mem_isotypicSubspace χ φ⟩ :
        isotypicSubspace M χ) ∈
          LinearMap.range (diffOpOnIsotypicCLM M γ χ).toLinearMap := by
  rw [← ker_periodizeOnIsotypicCLM_eq_range_diffOp (M := M) (γ := γ) χ]
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, periodizeIsotypicCLM_apply,
    Subtype.ext_iff, coe_periodizeOnIsotypicCLM, ZeroMemClass.coe_zero]

end ExpSchwartzModulated

end TwistedIntertwining

/-! ### 3. Character Integration Functionals $e'_\xi$ and Adjoint Formula -/

section CharacterFunctionals

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

namespace ExpSchwartzModulated

variable {M : ModulatedLCA G} {γ : G}

omit [SecondCountableTopology G] in
/-- Integrability of `g ↦ φ g * (star (ξ g : ℂ))` against `M.haarMeasure` for every
`φ : ExpSchwartzModulated M` and unitary character `ξ : PontryaginDual G`. -/
theorem integrable_mul_conj_char [MeasurableSpace G] [BorelSpace G] (M : ModulatedLCA G)
    (φ : ExpSchwartzModulated M) (ξ : PontryaginDual G) :
    Integrable (fun g : G ↦ φ g * star (ξ g : ℂ)) M.haarMeasure := by
  rw [M.integrable_haarMeasure_iff]
  let μ₁ : Measure M.normOne := TauCeti.haarProb M.normOne
  let b : M.normOne × ℝ → ℝ := fun p ↦ expSeminorm M 1 0 φ * Real.exp (-|p.2|)
  have hb_int : Integrable b (μ₁.prod (volume : Measure ℝ)) := by
    refine Integrable.const_mul ?_ (expSeminorm M 1 0 φ)
    exact (PeriodicSchauder.Monogenic.integrable_exp_neg_abs.comp_snd (μ := μ₁)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hb_int.mono' ?_ (Filter.Eventually.of_forall fun ⟨k, u⟩ ↦ ?_)
  · exact ((φ.continuous.mul (continuous_star.comp (continuous_subtype_val.comp ξ.continuous))).comp
      M.prodRealEquiv.symm.continuous).aestronglyMeasurable
  · simp only [norm_mul, norm_star, Circle.norm_coe, mul_one]
    have hraw := norm_iteratedDeriv_le_exp_neg 1 0 φ k u
    simp only [Nat.cast_one, one_mul, iteratedDeriv_zero, slice_apply] at hraw
    exact hraw

/-- The **character integration functional**
$e'_\xi : \varphi \mapsto \int_G \varphi(g)\,\overline{\xi(g)}\,d\mu_G(g)$
on $\mathcal{S}_E(G)$, matching $\Phi_\gamma'(a_{\chi,m})$ up to the period scale
$|\log|\gamma|_G|$. -/
noncomputable def charFunctionalCLM [MeasurableSpace G] [BorelSpace G] (M : ModulatedLCA G)
    (ξ : PontryaginDual G) : StrongDual ℂ (ExpSchwartzModulated M) :=
  let toLin : ExpSchwartzModulated M →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ ∫ g : G, φ g * star (ξ g : ℂ) ∂M.haarMeasure
      map_add' := fun φ₁ φ₂ ↦ by
        simp only [coe_add, Pi.add_apply, add_mul]
        exact integral_add (integrable_mul_conj_char M φ₁ ξ) (integrable_mul_conj_char M φ₂ ξ)
      map_smul' := fun c φ ↦ by
        simp only [coe_smul, RingHom.id_apply, smul_eq_mul, mul_assoc]
        exact integral_const_mul c _ }
  { toLinearMap := toLin
    cont := withSeminorms.continuous_of_isBounded (norm_withSeminorms ℂ ℂ) toLin fun _ ↦ by
      set C : ℝ := ∫ u : ℝ, Real.exp (-|u|)
      have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ (Real.exp_pos _).le
      refine ⟨{1}, ⟨C, hC_nn⟩, fun φ ↦ ?_⟩
      simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton]
      change ‖∫ g : G, φ g * star (ξ g : ℂ) ∂M.haarMeasure‖ ≤ C * seminorm M 1 φ
      let μ₁ : Measure M.normOne := TauCeti.haarProb M.normOne
      have hprod_int : Integrable
          (fun p : M.normOne × ℝ ↦
            φ ((p.1 : G) * M.expSection p.2) * star (ξ ((p.1 : G) * M.expSection p.2) : ℂ))
          (μ₁.prod (volume : Measure ℝ)) :=
        (M.integrable_haarMeasure_iff _).mp (integrable_mul_conj_char M φ ξ)
      rw [M.integral_haarMeasure_eq hprod_int]
      have hbound_k : ∀ k : M.normOne,
          ‖∫ u : ℝ, φ ((k : G) * M.expSection u) * star (ξ ((k : G) * M.expSection u) : ℂ)‖ ≤
            C * expSeminorm M 1 0 φ := fun k ↦ by
        calc ‖∫ u : ℝ, φ ((k : G) * M.expSection u) * star (ξ ((k : G) * M.expSection u) : ℂ)‖
            ≤ ∫ u : ℝ,
                ‖φ ((k : G) * M.expSection u) * star (ξ ((k : G) * M.expSection u) : ℂ)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u : ℝ, expSeminorm M 1 0 φ * Real.exp (-|u|) := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (PeriodicSchauder.Monogenic.integrable_exp_neg_abs.const_mul (expSeminorm M 1 0 φ))
                (Filter.Eventually.of_forall fun u ↦ ?_)
              dsimp only
              rw [norm_mul, norm_star, Circle.norm_coe, mul_one]
              simpa [Nat.cast_one, one_mul, iteratedDeriv_zero, slice_apply] using
                norm_iteratedDeriv_le_exp_neg 1 0 φ k u
          _ = C * expSeminorm M 1 0 φ := by rw [integral_const_mul]; ring
      calc ‖∫ k : M.normOne,
              (∫ u : ℝ, φ ((k : G) * M.expSection u) * star (ξ ((k : G) * M.expSection u) : ℂ))
              ∂μ₁‖
          ≤ ∫ k : M.normOne,
              ‖∫ u : ℝ, φ ((k : G) * M.expSection u) * star (ξ ((k : G) * M.expSection u) : ℂ)‖
              ∂μ₁ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : M.normOne, C * expSeminorm M 1 0 φ ∂μ₁ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall hbound_k)
        _ = C * expSeminorm M 1 0 φ := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ C * seminorm M 1 φ :=
            mul_le_mul_of_nonneg_left (expSeminorm_le_seminorm le_rfl (Nat.zero_le 1) φ) hC_nn }

omit [SecondCountableTopology G] in
@[simp, grind =]
theorem charFunctionalCLM_apply [MeasurableSpace G] [BorelSpace G] (M : ModulatedLCA G)
    (ξ : PontryaginDual G) (φ : ExpSchwartzModulated M) :
    charFunctionalCLM M ξ φ = ∫ g : G, φ g * star (ξ g : ℂ) ∂M.haarMeasure := rfl

/-- **Invariance of `charFunctionalCLM M ξ` under `isotypicProjCLM M χ`** whenever
`∀ k : M.normOne, ξ k = χ k`. -/
theorem charFunctionalCLM_comp_isotypicProjCLM [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCA G) {χ ξ : PontryaginDual G}
    (hξ : ∀ k : M.normOne, ξ (k : G) = χ (k : G)) (φ : ExpSchwartzModulated M) :
    charFunctionalCLM M ξ (isotypicProjCLM M χ φ) = charFunctionalCLM M ξ φ := by
  let μ₁ : Measure M.normOne := TauCeti.haarProb M.normOne
  rw [charFunctionalCLM_apply, charFunctionalCLM_apply]
  have hprod_left := (M.integrable_haarMeasure_iff _).mp
    (integrable_mul_conj_char M (isotypicProjCLM M χ φ) ξ)
  have hprod_right := (M.integrable_haarMeasure_iff _).mp (integrable_mul_conj_char M φ ξ)
  rw [M.integral_haarMeasure_eq hprod_left, M.integral_haarMeasure_eq hprod_right]
  have hleft_eq : (∫ k : M.normOne, (∫ u : ℝ,
        (isotypicProjCLM M χ φ) ((k : G) * M.expSection u) *
          star (ξ ((k : G) * M.expSection u) : ℂ)) ∂μ₁) =
      ∫ u : ℝ, (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * φ ((h : G) * M.expSection u) ∂μ₁) *
        star (ξ (M.expSection u) : ℂ) := by
    have hpt : ∀ k : M.normOne, (∫ u : ℝ,
          (isotypicProjCLM M χ φ) ((k : G) * M.expSection u) *
            star (ξ ((k : G) * M.expSection u) : ℂ)) =
        ∫ u : ℝ,
          (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * φ ((h : G) * M.expSection u) ∂μ₁) *
            star (ξ (M.expSection u) : ℂ) := fun k ↦ by
      congr 1; ext u
      have hiso := isotypicProjCLM_mem_isotypicSubspace χ φ k (M.expSection u)
      rw [hiso, map_mul, Circle.coe_mul, hξ k, star_mul']
      have hunit : (χ (k : G) : ℂ) * star (χ (k : G) : ℂ) = 1 := by
        rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
          Circle.coe_one]
      calc ((χ (k : G) : ℂ) * (isotypicProjCLM M χ φ) (M.expSection u)) *
              (star (χ (k : G) : ℂ) * star (ξ (M.expSection u) : ℂ))
          = ((χ (k : G) : ℂ) * star (χ (k : G) : ℂ)) *
              ((isotypicProjCLM M χ φ) (M.expSection u) * star (ξ (M.expSection u) : ℂ)) := by ring
        _ = (isotypicProjCLM M χ φ) (M.expSection u) * star (ξ (M.expSection u) : ℂ) := by
            rw [hunit, one_mul]
    simp_rw [hpt]
    rw [integral_const, probReal_univ, one_smul]
  have hright_eq : (∫ k : M.normOne, (∫ u : ℝ,
        φ ((k : G) * M.expSection u) * star (ξ ((k : G) * M.expSection u) : ℂ)) ∂μ₁) =
      ∫ u : ℝ, (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * φ ((h : G) * M.expSection u) ∂μ₁) *
        star (ξ (M.expSection u) : ℂ) := by
    have hrew : (fun p : M.normOne × ℝ ↦
          φ ((p.1 : G) * M.expSection p.2) * star (ξ ((p.1 : G) * M.expSection p.2) : ℂ)) =
        fun p : M.normOne × ℝ ↦
          ((star (χ (p.1 : G) : ℂ)) * φ ((p.1 : G) * M.expSection p.2)) *
            star (ξ (M.expSection p.2) : ℂ) := by
      ext ⟨k, u⟩
      dsimp only
      have hmul : (ξ ((k : G) * M.expSection u) : ℂ) =
          (ξ (k : G) : ℂ) * (ξ (M.expSection u) : ℂ) := by
        rw [map_mul, Circle.coe_mul]
      rw [hmul, hξ k, star_mul']
      ring
    have hprod_int2 : Integrable
        (fun p : M.normOne × ℝ ↦
          ((star (χ (p.1 : G) : ℂ)) * φ ((p.1 : G) * M.expSection p.2)) *
            star (ξ (M.expSection p.2) : ℂ)) (μ₁.prod (volume : Measure ℝ)) := by
      rw [← hrew]; exact hprod_right
    calc (∫ k : M.normOne, (∫ u : ℝ,
            φ ((k : G) * M.expSection u) * star (ξ ((k : G) * M.expSection u) : ℂ)) ∂μ₁)
        = ∫ p : M.normOne × ℝ,
            φ ((p.1 : G) * M.expSection p.2) * star (ξ ((p.1 : G) * M.expSection p.2) : ℂ)
            ∂(μ₁.prod (volume : Measure ℝ)) := (integral_prod _ hprod_right).symm
      _ = ∫ p : M.normOne × ℝ,
            ((star (χ (p.1 : G) : ℂ)) * φ ((p.1 : G) * M.expSection p.2)) *
              star (ξ (M.expSection p.2) : ℂ) ∂(μ₁.prod (volume : Measure ℝ)) := by rw [hrew]
      _ = ∫ u : ℝ, ∫ h : M.normOne,
            ((star (χ (h : G) : ℂ)) * φ ((h : G) * M.expSection u)) *
              star (ξ (M.expSection u) : ℂ) ∂μ₁ := integral_prod_symm _ hprod_int2
      _ = ∫ u : ℝ, (∫ h : M.normOne, (star (χ (h : G) : ℂ)) * φ ((h : G) * M.expSection u) ∂μ₁) *
            star (ξ (M.expSection u) : ℂ) := by
          congr 1; ext u; exact integral_mul_const _ _
  exact hleft_eq.trans hright_eq.symm

/-- **Exact adjoint identity**: for
$\xi = \xi_{\chi, m} = \mathrm{fiberCharacter}\,\gamma\,\chi\,m$,
$e'_{\xi_{\chi, m}}(\varphi) = |\log|\gamma|_G| \cdot a_{\chi, m}(\Phi_\gamma \varphi)$
for every $\varphi \in \mathcal{S}_E(G)$ (equivalently
$\Phi_\gamma'(a_{\chi,m}) = |\log|\gamma|_G|^{-1} e'_{\xi_{\chi,m}}$). -/
theorem charFunctionalCLM_fiberCharacter_eq [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedLCA G) {γ : G} [hγ : Fact (M.logNorm γ ≠ 0)] (χ : PontryaginDual G)
    (m : ℤ) (φ : ExpSchwartzModulated M) :
    charFunctionalCLM M (M.fiberCharacter γ χ m) φ =
      ((|M.logNorm γ| : ℝ) : ℂ) *
        SmoothPeriodicModulated.fiberFourierCoeffCLM M χ m (periodizeCLM M (γ := γ) φ) := by
  set L : ℝ := |M.logNorm γ|
  have hL : 0 < L := abs_pos.mpr hγ.out
  let ψ : isotypicSubspace M χ :=
    ⟨isotypicProjCLM M χ φ, isotypicProjCLM_mem_isotypicSubspace χ φ⟩
  have h1 : charFunctionalCLM M (M.fiberCharacter γ χ m) φ =
      charFunctionalCLM M (M.fiberCharacter γ χ m) ψ.1 :=
    (charFunctionalCLM_comp_isotypicProjCLM M
      (M.fiberCharacter_mem_annihilatorFiber hγ.out χ m).2 φ).symm
  have h2 : SmoothPeriodicModulated.fiberFourierCoeffCLM M χ m (periodizeCLM M (γ := γ) φ) =
      SmoothPeriodicModulated.fiberFourierCoeffCLM M χ m
        (periodizeOnIsotypicCLM M (γ := γ) χ ψ).1 := by
    rw [SmoothPeriodicModulated.fiberFourierCoeffCLM_apply,
      SmoothPeriodicModulated.fiberFourierCoeffCLM_apply]
    congr 2
    rw [Subtype.ext_iff, coe_periodizeOnIsotypicCLM]
    change SmoothPeriodicModulated.isotypicProjCLM M χ (periodizeCLM M (γ := γ) φ) =
      SmoothPeriodicModulated.isotypicProjCLM M χ
        (periodizeCLM M (γ := γ) (isotypicProjCLM M χ φ))
    rw [← periodizeCLM_comp_isotypicProjCLM, periodizeCLM_comp_isotypicProjCLM,
      SmoothPeriodicModulated.isotypicProjCLM_idempotent]
  rw [h1, h2]
  rw [SmoothPeriodicModulated.fiberFourierCoeffCLM_of_mem M χ m
    (periodizeOnIsotypicCLM M (γ := γ) χ ψ).2,
    isotypicEquivPeriodic_comp_periodizeOnIsotypicCLM,
    ExpSchwartzReal.fourierCoeff_periodize, ExpSchwartzReal.laplaceTransform_def]
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hLne, one_mul]
  rw [charFunctionalCLM_apply]
  have hprod_int := (M.integrable_haarMeasure_iff _).mp
    (integrable_mul_conj_char M ψ.1 (M.fiberCharacter γ χ m))
  rw [M.integral_haarMeasure_eq hprod_int]
  have hchar_split : ∀ u : ℝ,
      star (M.fiberCharacter γ χ m (M.expSection u) : ℂ) =
        Complex.exp (Complex.I * ((SmoothPeriodicModulated.twistRate M γ χ * u : ℝ) : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I *
            (SmoothPeriodicModulated.signIndex M γ m : ℂ) / (L : ℂ)) * (u : ℂ)) := fun u ↦ by
    have hfib : (M.fiberCharacter γ χ m (M.expSection u) : ℂ) =
        Complex.exp (-Complex.I * ((SmoothPeriodicModulated.twistRate M γ χ * u : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            (SmoothPeriodicModulated.signIndex M γ m : ℂ) * (u : ℂ) / (L : ℂ)) := by
      rw [M.fiberCharacter_apply, SmoothPeriodicModulated.chi_expSection_eq, M.logNorm_expSection,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [SmoothPeriodicModulated.twistRate_def, SmoothPeriodicModulated.signIndex_def]
      dsimp only [L]
      rcases lt_or_gt_of_ne hγ.out with hneg | hpos
      · simp only [not_lt.mpr hneg.le, ↓reduceIte, abs_of_neg hneg]
        have hne : (M.logNorm γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.out
        push_cast; field_simp [hne]; ring
      · simp only [hpos, ↓reduceIte, abs_of_pos hpos]
        have hne : (M.logNorm γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.out
        push_cast; field_simp [hne]; ring
    rw [hfib, star_mul', Complex.star_def, ← Complex.exp_conj, ← Complex.exp_conj]
    have hc1 :
        starRingEnd ℂ (-Complex.I * ((SmoothPeriodicModulated.twistRate M γ χ * u : ℝ) : ℂ)) =
          Complex.I * ((SmoothPeriodicModulated.twistRate M γ χ * u : ℝ) : ℂ) := by
      simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hc2 : starRingEnd ℂ (2 * Real.pi * Complex.I *
          (SmoothPeriodicModulated.signIndex M γ m : ℂ) * (u : ℂ) / (L : ℂ)) =
        -(2 * Real.pi * Complex.I *
          (SmoothPeriodicModulated.signIndex M γ m : ℂ) / (L : ℂ)) * (u : ℂ) := by
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
      ring
    rw [hc1, hc2]
  have hpt : ∀ k : M.normOne, (∫ u : ℝ,
        ψ.1 ((k : G) * M.expSection u) *
          star (M.fiberCharacter γ χ m ((k : G) * M.expSection u) : ℂ)) =
      ∫ u : ℝ, (isotypicRealIntertwineEquiv M (γ := γ) χ ψ) u *
        Complex.exp (-(2 * Real.pi * Complex.I *
          (SmoothPeriodicModulated.signIndex M γ m : ℂ) / (L : ℂ)) * (u : ℂ)) := fun k ↦ by
    congr 1; ext u
    rw [ψ.2 k (M.expSection u), map_mul, Circle.coe_mul,
      (M.fiberCharacter_mem_annihilatorFiber hγ.out χ m).2 k, star_mul']
    have hunit : (χ (k : G) : ℂ) * star (χ (k : G) : ℂ) = 1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
        Circle.coe_one]
    rw [hchar_split u, isotypicRealIntertwineEquiv_apply]
    calc ((χ (k : G) : ℂ) * ψ.1 (M.expSection u)) *
            (star (χ (k : G) : ℂ) *
              (Complex.exp (Complex.I * ((SmoothPeriodicModulated.twistRate M γ χ * u : ℝ) : ℂ)) *
                Complex.exp (-(2 * Real.pi * Complex.I *
                  (SmoothPeriodicModulated.signIndex M γ m : ℂ) / (L : ℂ)) * (u : ℂ))))
        = ((χ (k : G) : ℂ) * star (χ (k : G) : ℂ)) *
            (Complex.exp (Complex.I * ((SmoothPeriodicModulated.twistRate M γ χ * u : ℝ) : ℂ)) *
              ψ.1 (M.expSection u) *
              Complex.exp (-(2 * Real.pi * Complex.I *
                (SmoothPeriodicModulated.signIndex M γ m : ℂ) / (L : ℂ)) * (u : ℂ))) := by ring
      _ = (Complex.exp (Complex.I * ((SmoothPeriodicModulated.twistRate M γ χ * u : ℝ) : ℂ)) *
              ψ.1 (M.expSection u)) *
            Complex.exp (-(2 * Real.pi * Complex.I *
              (SmoothPeriodicModulated.signIndex M γ m : ℂ) / (L : ℂ)) * (u : ℂ)) := by
          rw [hunit, one_mul]
  simp_rw [hpt]
  rw [integral_const, probReal_univ, one_smul]

end ExpSchwartzModulated

end CharacterFunctionals

end PeriodicSchauder.Monogenic
