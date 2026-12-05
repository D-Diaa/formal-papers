module

public import PaperLib.Geometry.Finsler.LorentzFinsler.LorentzMinkowski.Models
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange

import PaperLib.Geometry.Finsler.LorentzFinsler.LorentzMinkowski.Inequalities
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Conic Legendre Injectivity, Polar Indicatrix Minimization, and Lorentzian Minimax Duality

This module develops the cotangent dual geometry and variational Legendre duality of
Lorentz--Finsler conic Lagrangians on real normed spaces, finite-dimensional Banach spaces, and
infinite-dimensional Hilbert spaces:

- **Polar future covector cones, conic Legendre maps, and minimax co-metrics**:
  `LorentzFinsler.polarFutureCone` ($C^\circ_+ = \{p \in E^* \mid \forall v \in C,\; p(v) > 0\}$),
  `LorentzFinsler.conicLegendreMap` ($\ell_L(v) = DL_v$), canonical bridges to
  `LorentzFinsler.fundamentalTensor`, `TauCeti.linearLegendreMap`, and `TauCeti.legendreMap`, and
  `LorentzFinsler.lorentzMinimaxDual` ($H_{C, L}(p) = \inf_{v \in C} \frac{(p(v))^2}{4 L(v)}$).
- **Dimension-free global Legendre injectivity and polar indicatrix minimization**: inclusion
  $\ell_L(C) \subseteq C^\circ_+$, positive-cone stability of $\ell_L(C)$ with $0 \notin
  \ell_L(C)$, global injectivity of $\ell_L$ on $C$ in arbitrary normed spaces via reverse
  Cauchy--Schwarz ray rigidity, and strict minimization of $p = \ell_L(u)$ over
  `LorentzFinsler.futureIndicatrix` uniquely at $\hat{u} = F_L(u)^{-1} \bullet u$ with minimum
  value $F_L(u)$.
- **Lorentzian minimax saddle-point duality, biduality, and dual-cone diffeomorphism**: strict
  quadratic maximization along rays $t \mapsto q(t \bullet v) - L(t \bullet v)$ on $(0, \infty)$,
  strict minimization across transverse hyperplanes $\{v \in C \mid p(v) = p(u)\}$, exact minimax
  recovery $H_{C, L}(\ell_L(u)) = L(u) = \inf_{v \in C} \sup_{t > 0}(p(t v) - L(t v))$ and
  degree-$2$ homogeneity of $H_{C, L}$, agreement with `TauCeti.legendreHamiltonian`, the Banach
  local-inverse bidual derivative identity $D(H_{C, L})_p(q) = q(u)$, and finite-dimensional
  openness of $\ell_L(C)$ together with the global $C^1$ partial diffeomorphism
  `LorentzFinsler.conicLegendreOpenPartialHomeomorph`.
- **Hilbert-space Minkowski co-metric and separation witnesses**:
  `LorentzFinsler.minkowskiDualCone`, bijectivity of $\ell_{L_{\mathrm{Mink}}}$ from
  `TauCeti.futureCone` onto `LorentzFinsler.minkowskiDualCone` via Riesz duality with explicit
  co-metric $\frac{1}{2}(p(1, 0)^2 - \lVert p|_{E_0} \rVert^2)$, blow-up of the Tonelli convex
  conjugate on `TauCeti.futureCone` on nontrivial inner product spaces, and positive, negative,
  and lightlike boundary covector witnesses.

## Main declarations

- `LorentzFinsler.polarFutureCone`, `LorentzFinsler.conicLegendreMap`,
  `LorentzFinsler.lorentzMinimaxDual`, `LorentzFinsler.minkowskiDualCone`,
  `LorentzFinsler.conicLegendreOpenPartialHomeomorph`.
- `LorentzFinsler.conicLegendreMap_mem_polarFutureCone`, `LorentzFinsler.injOn_conicLegendreMap`,
  `LorentzFinsler.sInf_image_conicLegendreMap_futureIndicatrix`.
- `LorentzFinsler.sSup_image_ray_legendre`, `LorentzFinsler.sInf_image_hyperplane_legendre`,
  `LorentzFinsler.lorentzMinimaxDual_conicLegendreMap`, `LorentzFinsler.inf_sup_ray_legendre_eq`,
  `LorentzFinsler.lorentzMinimaxDual_eq_legendreHamiltonian`,
  `LorentzFinsler.hasFDerivAt_lorentzMinimaxDual_of_eventually`,
  `LorentzFinsler.isOpen_image_conicLegendreMap`,
  `LorentzFinsler.contDiffOn_conicLegendreOpenPartialHomeomorph_symm`,
  `LorentzFinsler.hasFDerivAt_lorentzMinimaxDual_conicLegendreMap`.
- `LorentzFinsler.bijOn_conicLegendreMap_minkowskiLagrangian`,
  `LorentzFinsler.lorentzMinimaxDual_minkowskiLagrangian`,
  `LorentzFinsler.not_bddAbove_image_conicLegendreMap_sub_minkowskiLagrangian`,
  `LorentzFinsler.exists_mem_polarFutureCone_diff_image_conicLegendreMap`.
-/
public section
open Filter Set
open scoped Topology ContDiff Manifold InnerProductSpace
namespace PaperLib.LorentzFinsler
/-! ### 1. Polar Future Covector Cone, Conic Legendre Map, and Lorentzian Minimax Co-Metric -/

section PolarAndMinimaxDefs
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

/-- The *polar future covector cone* `C°_+ = {p : E →L[ℝ] ℝ | ∀ v ∈ C, 0 < p v}` of `C`. -/
@[expose] def polarFutureCone (C : Set E) : Set (E →L[ℝ] ℝ) := {p : E →L[ℝ] ℝ | ∀ v ∈ C, 0 < p v}

/-- Definitional formula for `LorentzFinsler.polarFutureCone`. -/
theorem polarFutureCone_def (C : Set E) : polarFutureCone C = {p | ∀ v ∈ C, 0 < p v} := rfl

/-- A covector `p` belongs to `polarFutureCone C` iff `0 < p v` for every `v ∈ C`. -/
@[grind =] theorem mem_polarFutureCone_iff {C : Set E} {p : E →L[ℝ] ℝ} :
    p ∈ polarFutureCone C ↔ ∀ v ∈ C, 0 < p v := Iff.rfl

/-- The polar future covector cone of the empty set is `Set.univ`. -/
@[simp, grind =] theorem polarFutureCone_empty : polarFutureCone (∅ : Set E) = Set.univ := by
  ext p; simp [mem_polarFutureCone_iff]

/-- For every subset `C : Set E`, `polarFutureCone C` is a positive cone in `E →L[ℝ] ℝ`. -/
theorem isPosCone_polarFutureCone (C : Set E) : IsPosCone (polarFutureCone C) := by
  rw [isPosCone_iff]; intro p hp t ht v hv; rw [_root_.smul_apply, smul_eq_mul]
  exact mul_pos ht (hp v hv)

/-- For every subset `C : Set E`, `polarFutureCone C` is convex in `E →L[ℝ] ℝ`. -/
theorem convex_polarFutureCone (C : Set E) : Convex ℝ (polarFutureCone C) := by
  intro p hp q hq a b ha hb hab v hv
  rw [add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hq v hv
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hp v hv)) (mul_nonneg hb (hq v hv).le)

/-- Whenever `C` is nonempty, the zero covector does not belong to `polarFutureCone C`. -/
theorem zero_notMem_polarFutureCone {C : Set E} (hC : C.Nonempty) :
    (0 : E →L[ℝ] ℝ) ∉ polarFutureCone C := by
  obtain ⟨v, hv⟩ := hC; exact fun h0 ↦ (lt_irrefl (0 : ℝ)) (by simpa using h0 v hv)

/-- Inclusion of subsets reverses inclusion of polar future covector cones. -/
theorem polarFutureCone_antitone : Antitone (polarFutureCone (E := E)) :=
  fun _ _ hCD _ hp v hv ↦ hp v (hCD hv)

/-- The *Lorentzian minimax dual Hamiltonian* `H_{C, L}(p) = sInf ((fun v ↦ (p v) ^ 2 / (4 * L v))
'' C)`. -/
@[expose] noncomputable def lorentzMinimaxDual (C : Set E) (L : E → ℝ) (p : E →L[ℝ] ℝ) : ℝ :=
  sInf ((fun v : E ↦ (p v) ^ 2 / (4 * L v)) '' C)

/-- Definitional formula for `LorentzFinsler.lorentzMinimaxDual`. -/
theorem lorentzMinimaxDual_def (C : Set E) (L : E → ℝ) (p : E →L[ℝ] ℝ) :
    lorentzMinimaxDual C L p = sInf ((fun v : E ↦ (p v) ^ 2 / (4 * L v)) '' C) := rfl

/-- On the empty set `∅`, `lorentzMinimaxDual ∅ L p` evaluates to `0`. -/
@[simp, grind =] theorem lorentzMinimaxDual_empty (L : E → ℝ) (p : E →L[ℝ] ℝ) :
    lorentzMinimaxDual (∅ : Set E) L p = 0 := by
  rw [lorentzMinimaxDual_def, image_empty, Real.sInf_empty]

/-- At the zero covector `0`, `lorentzMinimaxDual C L 0` evaluates to `0` for any `C` and `L`. -/
@[simp, grind =] theorem lorentzMinimaxDual_zero (C : Set E) (L : E → ℝ) :
    lorentzMinimaxDual C L 0 = 0 := by
  rw [lorentzMinimaxDual_def]
  rcases C.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · rw [image_empty, Real.sInf_empty]
  · have himg : (fun w : E ↦ ((0 : E →L[ℝ] ℝ) w) ^ 2 / (4 * L w)) '' C = {0} := by
      ext y; simp only [mem_image, zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨v, hv, hy.symm⟩⟩
    rw [himg, csInf_singleton]

/-- Whenever `0 ≤ L v` on `C`, `((fun v ↦ (p v) ^ 2 / (4 * L v)) '' C)` is bounded below by `0`.
-/
theorem bddBelow_image_minimaxRatio {C : Set E} {L : E → ℝ} (hL : ∀ v ∈ C, 0 ≤ L v)
    (p : E →L[ℝ] ℝ) : BddBelow ((fun v : E ↦ (p v) ^ 2 / (4 * L v)) '' C) :=
  ⟨0, fun _ ⟨v, hv, h⟩ ↦ h ▸ div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (hL v hv))⟩

/-- Whenever `0 ≤ L v` for all `v ∈ C`, `lorentzMinimaxDual C L p` is nonnegative. -/
theorem lorentzMinimaxDual_nonneg {C : Set E} {L : E → ℝ} (hL : ∀ v ∈ C, 0 ≤ L v)
    (p : E →L[ℝ] ℝ) : 0 ≤ lorentzMinimaxDual C L p := by
  rw [lorentzMinimaxDual_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨v, hv, rfl⟩; exact div_nonneg (sq_nonneg (p v)) (mul_nonneg (by positivity) (hL v hv))

/-- If the minimax ratio image on `C` is bounded below, `lorentzMinimaxDual C L p` is at most `(p
v) ^ 2 / (4 * L v)` for every `v ∈ C`. -/
theorem lorentzMinimaxDual_le_of_bddBelow {C : Set E} {L : E → ℝ} {p : E →L[ℝ] ℝ}
    (hb : BddBelow ((fun w : E ↦ (p w) ^ 2 / (4 * L w)) '' C)) {v : E} (hv : v ∈ C) :
    lorentzMinimaxDual C L p ≤ (p v) ^ 2 / (4 * L v) := by
  rw [lorentzMinimaxDual_def]; exact csInf_le hb ⟨v, hv, rfl⟩

/-- Whenever `0 ≤ L w` on `C`, `lorentzMinimaxDual C L p ≤ (p v) ^ 2 / (4 * L v)` for `v ∈ C`. -/
theorem lorentzMinimaxDual_le {C : Set E} {L : E → ℝ} (hL : ∀ w ∈ C, 0 ≤ L w)
    (p : E →L[ℝ] ℝ) {v : E} (hv : v ∈ C) : lorentzMinimaxDual C L p ≤ (p v) ^ 2 / (4 * L v) :=
  lorentzMinimaxDual_le_of_bddBelow (bddBelow_image_minimaxRatio hL p) hv

end PolarAndMinimaxDefs
section ConicLegendreDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *conic Legendre map* (fiber derivative) `ℓ_L(v) = fderiv ℝ L v : E →L[ℝ] ℝ`. -/
@[expose] noncomputable def conicLegendreMap (L : E → ℝ) (v : E) : E →L[ℝ] ℝ := fderiv ℝ L v

/-- Definitional formula `conicLegendreMap L v = fderiv ℝ L v`. -/
theorem conicLegendreMap_def (L : E → ℝ) (v : E) : conicLegendreMap L v = fderiv ℝ L v := rfl

/-- Pointwise evaluation `conicLegendreMap L v w = fderiv ℝ L v w`. -/
@[simp, grind =] theorem conicLegendreMap_apply (L : E → ℝ) (v w : E) :
    conicLegendreMap L v w = fderiv ℝ L v w := rfl

/-- The Fréchet derivative of `conicLegendreMap L` at `v` is `fundamentalTensor L v`. -/
theorem fderiv_conicLegendreMap_eq_fundamentalTensor (L : E → ℝ) (v : E) :
    fderiv ℝ (conicLegendreMap L) v = fundamentalTensor L v := by
  rw [funext (conicLegendreMap_def L), fundamentalTensor_def]

/-- The momentum part of `TauCeti.linearLegendreMap` equals the fiberwise `conicLegendreMap`. -/
theorem linearLegendreMap_snd_eq_conicLegendreMap (ℒ : E × E → ℝ) (x : E × E) :
    (TauCeti.linearLegendreMap ℒ x).2 = conicLegendreMap (fun v ↦ ℒ (x.1, v)) x.2 := by
  rw [TauCeti.linearLegendreMap_snd, conicLegendreMap_def]

/-- For `(q, v) ↦ L v`, the momentum part of `TauCeti.linearLegendreMap` is `conicLegendreMap L`.
-/
theorem linearLegendreMap_constBase_snd_eq_conicLegendreMap (L : E → ℝ) (x : E × E) :
    (TauCeti.linearLegendreMap (fun z : E × E ↦ L z.2) x).2 = conicLegendreMap L x.2 := by
  rw [TauCeti.linearLegendreMap_snd, conicLegendreMap_def]

/-- For `(q, v) ↦ L v` on the tangent bundle of `E`, the fiber part of `TauCeti.legendreMap`
equals `conicLegendreMap L v.2`. -/
theorem legendreMap_constBase_snd_eq_conicLegendreMap (L : E → ℝ)
    (v : Bundle.TotalSpace E (TangentSpace 𝓘(ℝ, E))) : (TauCeti.legendreMap (I := 𝓘(ℝ, E)) (M := E)
        (fun z : Bundle.TotalSpace E (TangentSpace 𝓘(ℝ, E)) ↦ L z.2) v).2 =
      conicLegendreMap L v.2 := by rw [legendreMap_constBase_snd_eq_fderiv]; rfl

end ConicLegendreDefs
/-! ### 2. Dimension-Free Conic Legendre Injectivity and Polar Indicatrix Minimization -/

section ConicLegendreInjectivity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial Euler pairing for `conicLegendreMap`: `ℓ_L(u)(u) = 2 * L u` for `u ∈ C`. -/
theorem conicLegendreMap_apply_self {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) {u : E} (hu : u ∈ C) :
    conicLegendreMap L u u = 2 * L u :=
  (conicLegendreMap_apply L u u).trans (hL.fderiv_apply_self_eq hu)

/-- For any Lorentz--Finsler conic Lagrangian `L` on `C`, `conicLegendreMap L` is `C^1` on `C`. -/
theorem contDiffOn_conicLegendreMap {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) : ContDiffOn ℝ 1 (conicLegendreMap L) C := by
  rw [funext (conicLegendreMap_def L)]
  exact hL.contDiffOn.fderiv_of_isOpen hL.isOpen (m := 1) (by norm_num)

/-- **Polar Inclusion of the Conic Legendre Map.** For a Lorentz--Finsler conic Lagrangian `L` on
a convex open positive cone `C`, every `u ∈ C` maps into `polarFutureCone C`. -/
theorem conicLegendreMap_mem_polarFutureCone {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) {u : E} (hu : u ∈ C) :
    conicLegendreMap L u ∈ polarFutureCone C := by
  rw [mem_polarFutureCone_iff]; intro v hv; rw [conicLegendreMap_apply]
  exact (mul_pos (hL.finslerLength_pos hu) (hL.finslerLength_pos hv)).trans_le
    (hL.finslerLength_mul_le_fderiv hC hu hv)

/-- The Legendre image `conicLegendreMap L '' C` is contained in `polarFutureCone C`. -/
theorem image_conicLegendreMap_subset_polarFutureCone {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) :
    conicLegendreMap L '' C ⊆ polarFutureCone C :=
  fun _ ⟨_, hu, h⟩ ↦ h ▸ conicLegendreMap_mem_polarFutureCone hL hC hu

/-- Positive `1`-homogeneity of `conicLegendreMap L`: `ℓ_L(t • u) = t • ℓ_L(u)` on `C`. -/
theorem conicLegendreMap_smul {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) {u : E} (hu : u ∈ C) {t : ℝ} (ht : 0 < t) :
    conicLegendreMap L (t • u) = t • conicLegendreMap L u := by
  rw [conicLegendreMap_def, conicLegendreMap_def,
    hL.isPosHomogeneousOn.fderiv_smul hL.isOpen hL.isPosCone
      (hL.contDiffOn.differentiableOn two_ne_zero) hu ht,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

/-- The Legendre image `conicLegendreMap L '' C` is a positive cone in `E →L[ℝ] ℝ`. -/
theorem isPosCone_image_conicLegendreMap {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) : IsPosCone (conicLegendreMap L '' C) := by
  rw [isPosCone_iff]; rintro _ ⟨u, hu, rfl⟩ t ht
  exact ⟨t • u, hL.isPosCone hu ht, conicLegendreMap_smul hL hu ht⟩

/-- The zero covector never lies in `conicLegendreMap L '' C`. -/
theorem zero_notMem_image_conicLegendreMap {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) : (0 : E →L[ℝ] ℝ) ∉ conicLegendreMap L '' C := by
  rintro ⟨u, hu, h0⟩
  have hpos : 0 < conicLegendreMap L u u := by
    rw [conicLegendreMap_apply]; exact hL.fderiv_apply_self_pos hu
  rw [h0, zero_apply] at hpos; exact lt_irrefl 0 hpos

/-- **Dimension-Free Global Injectivity of the Conic Legendre Map.** On any real normed space `E`,
if `L` is a Lorentz--Finsler conic Lagrangian on a convex open positive cone `C`, then
`conicLegendreMap L` is globally injective on `C`. -/
theorem injOn_conicLegendreMap {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) :
    Set.InjOn (conicLegendreMap L) C := by
  intro u hu v hv hp
  have hpv : fderiv ℝ L u v = finslerLength L v ^ 2 :=
    (DFunLike.congr_fun hp v).trans
      ((conicLegendreMap_apply_self hL hv).trans (sq_finslerLength (hL.pos hv).le).symm)
  have hpu : fderiv ℝ L v u = finslerLength L u ^ 2 :=
    (DFunLike.congr_fun hp.symm u).trans
      ((conicLegendreMap_apply_self hL hu).trans (sq_finslerLength (hL.pos hu).le).symm)
  have hFu_pos := hL.finslerLength_pos hu; have hFv_pos := hL.finslerLength_pos hv
  have hle1 : finslerLength L u * finslerLength L v ≤ finslerLength L v ^ 2 :=
    hpv ▸ hL.finslerLength_mul_le_fderiv hC hu hv
  have hle2 : finslerLength L v * finslerLength L u ≤ finslerLength L u ^ 2 :=
    hpu ▸ hL.finslerLength_mul_le_fderiv hC hv hu
  have hF_eq : finslerLength L u = finslerLength L v := by nlinarith
  obtain ⟨c, hc, rfl⟩ := (hL.finslerLength_mul_eq_fderiv_iff hC hu hv).mp (by rw [hpv, hF_eq, sq])
  rw [hL.isPosHomogeneousOn_finslerLength hu hc, Real.rpow_one, smul_eq_mul] at hF_eq
  rw [show c = 1 by nlinarith, one_smul]

/-- For `u, v ∈ C` in a convex cone, `conicLegendreMap L u = conicLegendreMap L v ↔ u = v`. -/
theorem conicLegendreMap_eq_iff {C : Set E} {L : E → ℝ} (hL : IsLorentzFinslerConeLagrangian C L)
    (hC : Convex ℝ C) {u v : E} (hu : u ∈ C) (hv : v ∈ C) :
    conicLegendreMap L u = conicLegendreMap L v ↔ u = v :=
  ⟨fun h ↦ injOn_conicLegendreMap hL hC hu hv h, fun h ↦ h ▸ rfl⟩

/-- Evaluating `conicLegendreMap L u` at `(finslerLength L u)⁻¹ • u` yields `finslerLength L u`.
-/
theorem conicLegendreMap_apply_finslerLength_inv_smul {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) {u : E} (hu : u ∈ C) :
    conicLegendreMap L u ((finslerLength L u)⁻¹ • u) = finslerLength L u := by
  rw [map_smul, conicLegendreMap_apply_self hL hu, ← sq_finslerLength (hL.pos hu).le,
    smul_eq_mul, sq, inv_mul_cancel_left₀ (hL.finslerLength_pos hu).ne']

/-- **Polar Indicatrix Lower Bound.** For `u ∈ C` and `v ∈ futureIndicatrix C L`, `finslerLength L
u ≤ conicLegendreMap L u v`. -/
theorem finslerLength_le_conicLegendreMap_of_mem_futureIndicatrix {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) {u v : E}
    (hu : u ∈ C) (hv : v ∈ futureIndicatrix C L) : finslerLength L u ≤ conicLegendreMap L u v := by
  rcases mem_futureIndicatrix_iff.mp hv with ⟨hvC, hFv⟩
  have hcs := hL.finslerLength_mul_le_fderiv hC hu hvC
  rwa [hFv, mul_one, ← conicLegendreMap_apply] at hcs

/-- **Strict Uniqueness of Polar Indicatrix Minimization.** For `u ∈ C` and `v ∈ futureIndicatrix
C L`, `conicLegendreMap L u v = finslerLength L u` iff `v = (finslerLength L u)⁻¹ • u`. -/
theorem conicLegendreMap_eq_finslerLength_iff_of_mem_futureIndicatrix {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) {u v : E}
    (hu : u ∈ C) (hv : v ∈ futureIndicatrix C L) :
    conicLegendreMap L u v = finslerLength L u ↔ v = (finslerLength L u)⁻¹ • u := by
  rcases mem_futureIndicatrix_iff.mp hv with ⟨hvC, hFv⟩
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ conicLegendreMap_apply_finslerLength_inv_smul hL hu⟩
  obtain ⟨c, hc, rfl⟩ := (hL.finslerLength_mul_eq_fderiv_iff hC hu hvC).mp
    (by rw [hFv, mul_one, ← conicLegendreMap_apply, heq])
  rw [hL.isPosHomogeneousOn_finslerLength hu hc, Real.rpow_one, smul_eq_mul] at hFv
  rw [eq_inv_of_mul_eq_one_left hFv]

/-- For `u ∈ C`, `((conicLegendreMap L u) '' futureIndicatrix C L)` is bounded below by
`finslerLength L u`. -/
theorem bddBelow_image_conicLegendreMap_futureIndicatrix {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) {u : E} (hu : u ∈ C) :
    BddBelow ((conicLegendreMap L u) '' futureIndicatrix C L) :=
  ⟨finslerLength L u, fun _ ⟨_, hv, h⟩ ↦
    h ▸ finslerLength_le_conicLegendreMap_of_mem_futureIndicatrix hL hC hu hv⟩

/-- **Polar Indicatrix Infimum Formula.** For `u ∈ C`, minimizing `conicLegendreMap L u` over
`futureIndicatrix C L` recovers `finslerLength L u`. -/
theorem sInf_image_conicLegendreMap_futureIndicatrix {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) {u : E} (hu : u ∈ C) :
    sInf ((conicLegendreMap L u) '' futureIndicatrix C L) = finslerLength L u := by
  set uHat := (finslerLength L u)⁻¹ • u
  have huHat : uHat ∈ futureIndicatrix C L :=
    finslerLength_inv_smul_mem_futureIndicatrix hL.isPosCone hL.isPosHomogeneousOn hu (hL.pos hu)
  refine le_antisymm ?_ (le_csInf ⟨_, uHat, huHat, rfl⟩ ?_)
  · rw [← conicLegendreMap_apply_finslerLength_inv_smul hL hu]
    exact csInf_le (bddBelow_image_conicLegendreMap_futureIndicatrix hL hC hu) ⟨uHat, huHat, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact finslerLength_le_conicLegendreMap_of_mem_futureIndicatrix hL hC hu hv

end ConicLegendreInjectivity
/-! ### 3. Lorentzian Minimax Saddle-Point Duality, Biduality, and Dual-Cone Diffeomorphism -/

section RayMaximization
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

/-- Completing the square for `t ↦ q (t • v) - L (t • v)` on `(0, ∞)`. -/
theorem ray_legendre_eq_sub_sq {C : Set E} {L : E → ℝ} (hL_hom : IsPosHomogeneousOn 2 C L) {v : E}
    (hv : v ∈ C) (hLv : 0 < L v) (q : E →L[ℝ] ℝ) {t : ℝ} (ht : 0 < t) :
    q (t • v) - L (t • v) = (q v) ^ 2 / (4 * L v) - L v * (t - q v / (2 * L v)) ^ 2 := by
  rw [map_smul, smul_eq_mul, hL_hom hv ht, Real.rpow_two, smul_eq_mul]; field_simp [hLv.ne']; ring

/-- Upper bound `(q v) ^ 2 / (4 * L v)` along the open ray `0 < t`. -/
theorem ray_legendre_le {C : Set E} {L : E → ℝ} (hL_hom : IsPosHomogeneousOn 2 C L) {v : E}
    (hv : v ∈ C) (hLv : 0 < L v) (q : E →L[ℝ] ℝ) {t : ℝ} (ht : 0 < t) :
    q (t • v) - L (t • v) ≤ (q v) ^ 2 / (4 * L v) := by
  rw [ray_legendre_eq_sub_sq hL_hom hv hLv q ht]
  linarith [mul_nonneg hLv.le (sq_nonneg (t - q v / (2 * L v)))]

/-- Along `(0, ∞)`, `q (t • v) - L (t • v) = (q v) ^ 2 / (4 * L v)` iff `t = q v / (2 * L v)`. -/
theorem ray_legendre_eq_iff {C : Set E} {L : E → ℝ} (hL_hom : IsPosHomogeneousOn 2 C L) {v : E}
    (hv : v ∈ C) (hLv : 0 < L v) (q : E →L[ℝ] ℝ) {t : ℝ} (ht : 0 < t) :
    q (t • v) - L (t • v) = (q v) ^ 2 / (4 * L v) ↔ t = q v / (2 * L v) := by
  rw [ray_legendre_eq_sub_sq hL_hom hv hLv q ht]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_self]; ring⟩
  have hmul : L v * (t - q v / (2 * L v)) ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hLv.ne'))

/-- `((fun t : ℝ ↦ q (t • v) - L (t • v)) '' Ioi 0)` is bounded above when `v ∈ C` and `0 < L v`.
-/
theorem bddAbove_image_ray_legendre {C : Set E} {L : E → ℝ} (hL_hom : IsPosHomogeneousOn 2 C L)
    {v : E} (hv : v ∈ C) (hLv : 0 < L v) (q : E →L[ℝ] ℝ) :
    BddAbove ((fun t : ℝ ↦ q (t • v) - L (t • v)) '' Ioi 0) :=
  ⟨(q v) ^ 2 / (4 * L v), by rintro _ ⟨t, ht, rfl⟩; exact ray_legendre_le hL_hom hv hLv q ht⟩

/-- **Ray Maximization Formula.** When `v ∈ C`, `0 < L v`, and `0 < q v`, maximizing `t ↦ q (t •
v) - L (t • v)` over `t ∈ Ioi 0` yields `(q v) ^ 2 / (4 * L v)`. -/
theorem sSup_image_ray_legendre {C : Set E} {L : E → ℝ} (hL_hom : IsPosHomogeneousOn 2 C L) {v : E}
    (hv : v ∈ C) (hLv : 0 < L v) {q : E →L[ℝ] ℝ} (hqv : 0 < q v) :
    sSup ((fun t : ℝ ↦ q (t • v) - L (t • v)) '' Ioi 0) = (q v) ^ 2 / (4 * L v) := by
  set tStar := q v / (2 * L v)
  have htStar : tStar ∈ Ioi (0 : ℝ) := div_pos hqv (mul_pos two_pos hLv)
  refine le_antisymm (csSup_le ⟨_, tStar, htStar, rfl⟩ ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩; exact ray_legendre_le hL_hom hv hLv q ht
  · rw [← (ray_legendre_eq_iff hL_hom hv hLv q htStar).mpr rfl]
    exact le_csSup (bddAbove_image_ray_legendre hL_hom hv hLv q) ⟨tStar, htStar, rfl⟩

/-- Specialization of `sSup_image_ray_legendre` to covectors `q ∈ polarFutureCone C`. -/
theorem sSup_image_ray_legendre_of_mem_polarFutureCone {C : Set E} {L : E → ℝ}
    (hL_hom : IsPosHomogeneousOn 2 C L) {v : E} (hv : v ∈ C) (hLv : 0 < L v)
    {q : E →L[ℝ] ℝ} (hq : q ∈ polarFutureCone C) :
    sSup ((fun t : ℝ ↦ q (t • v) - L (t • v)) '' Ioi 0) = (q v) ^ 2 / (4 * L v) :=
  sSup_image_ray_legendre hL_hom hv hLv (mem_polarFutureCone_iff.mp hq v hv)

end RayMaximization
section MinimaxDualityAndBiduality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Euler energy identity for `conicLegendreMap`: `ℓ_L(u)(u) - L u = L u` for `u ∈ C`. -/
theorem conicLegendreMap_apply_self_sub {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) {u : E} (hu : u ∈ C) :
    conicLegendreMap L u u - L u = L u := by rw [conicLegendreMap_apply_self hL hu]; ring

/-- Every `u ∈ C` belongs to `{v ∈ C | conicLegendreMap L u v = conicLegendreMap L u u}`. -/
theorem self_mem_conicLegendreHyperplane {C : Set E} (L : E → ℝ) {u : E} (hu : u ∈ C) :
    u ∈ {v ∈ C | conicLegendreMap L u v = conicLegendreMap L u u} := ⟨hu, rfl⟩

/-- **Transverse Hyperplane Lower Bound.** On `{v ∈ C | ℓ_L(u)(v) = ℓ_L(u)(u)}`, the Legendre
difference `v ↦ ℓ_L(u)(v) - L v` is bounded below by `L u`. -/
theorem le_conicLegendreMap_sub_of_apply_eq {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) {u v : E}
    (hu : u ∈ C) (hv : v ∈ C) (hpv : conicLegendreMap L u v = conicLegendreMap L u u) :
    L u ≤ conicLegendreMap L u v - L v := by
  have hFu_pos := hL.finslerLength_pos hu
  have hcs : finslerLength L u * finslerLength L v ≤ finslerLength L u ^ 2 :=
    (hL.finslerLength_mul_le_fderiv hC hu hv).trans_eq
      (hpv.trans ((conicLegendreMap_apply_self hL hu).trans (sq_finslerLength (hL.pos hu).le).symm))
  have hsq : finslerLength L v ^ 2 ≤ finslerLength L u ^ 2 :=
    pow_le_pow_left₀ (finslerLength_nonneg L v) (by nlinarith) 2
  rw [sq_finslerLength (hL.pos hv).le, sq_finslerLength (hL.pos hu).le] at hsq
  rw [hpv, conicLegendreMap_apply_self hL hu]; linarith

/-- **Strict Uniqueness of Transverse Hyperplane Minimization.** For `u, v ∈ C` satisfying
`conicLegendreMap L u v = conicLegendreMap L u u`, `conicLegendreMap L u v - L v = L u ↔ v = u`.
-/
theorem conicLegendreMap_sub_eq_iff_of_apply_eq {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) {u v : E}
    (hu : u ∈ C) (hv : v ∈ C) (hpv : conicLegendreMap L u v = conicLegendreMap L u u) :
    conicLegendreMap L u v - L v = L u ↔ v = u := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; exact conicLegendreMap_apply_self_sub hL hu⟩
  have hLv_eq : L v = L u := by rw [hpv, conicLegendreMap_apply_self hL hu] at heq; linarith
  have hF_eq : finslerLength L v = finslerLength L u := by
    rw [finslerLength_apply, finslerLength_apply, hLv_eq]
  obtain ⟨c, _, rfl⟩ := (hL.finslerLength_mul_eq_fderiv_iff hC hu hv).mp
    (by rw [hF_eq, ← sq, sq_finslerLength (hL.pos hu).le, ← conicLegendreMap_apply_self hL hu,
      ← hpv, conicLegendreMap_apply])
  rw [map_smul, conicLegendreMap_apply_self hL hu, smul_eq_mul] at hpv
  rw [show c = 1 by nlinarith [hL.pos hu], one_smul]

/-- Boundedness below of `v ↦ conicLegendreMap L u v - L v` on `{v ∈ C | conicLegendreMap L u v =
conicLegendreMap L u u}`. -/
theorem bddBelow_image_hyperplane_legendre {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) {u : E} (hu : u ∈ C) :
    BddBelow ((fun v : E ↦ conicLegendreMap L u v - L v) ''
      {v ∈ C | conicLegendreMap L u v = conicLegendreMap L u u}) :=
  ⟨L u, by rintro _ ⟨v, ⟨hv, hpv⟩, rfl⟩; exact le_conicLegendreMap_sub_of_apply_eq hL hC hu hv hpv⟩

/-- **Transverse Hyperplane Infimum Formula.** On `{v ∈ C | ℓ_L(u)(v) = ℓ_L(u)(u)}`, minimizing `v
↦ ℓ_L(u)(v) - L v` recovers `L u`. -/
theorem sInf_image_hyperplane_legendre {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) {u : E} (hu : u ∈ C) :
    sInf ((fun v : E ↦ conicLegendreMap L u v - L v) ''
      {v ∈ C | conicLegendreMap L u v = conicLegendreMap L u u}) = L u := by
  have hu_mem := self_mem_conicLegendreHyperplane L hu
  refine le_antisymm ?_ (le_csInf ⟨_, u, hu_mem, rfl⟩ ?_)
  · rw [← conicLegendreMap_apply_self_sub hL hu]
    exact csInf_le (bddBelow_image_hyperplane_legendre hL hC hu) ⟨u, hu_mem, rfl⟩
  · rintro _ ⟨v, ⟨hv, hpv⟩, rfl⟩; exact le_conicLegendreMap_sub_of_apply_eq hL hC hu hv hpv

/-- **Minimax Ratio Lower Bound.** For `u, v ∈ C` in a convex open positive cone, `L u ≤
(conicLegendreMap L u v) ^ 2 / (4 * L v)`. -/
theorem le_minimaxRatio_conicLegendreMap {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) {u v : E}
    (hu : u ∈ C) (hv : v ∈ C) : L u ≤ (conicLegendreMap L u v) ^ 2 / (4 * L v) := by
  have hsq : (finslerLength L u * finslerLength L v) ^ 2 ≤ (conicLegendreMap L u v) ^ 2 := by
    rw [conicLegendreMap_apply]
    exact pow_le_pow_left₀ (mul_nonneg (finslerLength_nonneg L u) (finslerLength_nonneg L v))
      (hL.finslerLength_mul_le_fderiv hC hu hv) 2
  rw [mul_pow, sq_finslerLength (hL.pos hu).le, sq_finslerLength (hL.pos hv).le] at hsq
  rw [le_div_iff₀ (mul_pos (by positivity) (hL.pos hv))]; linarith

/-- **Minimax Ratio Ray Rigidity.** For `u, v ∈ C` in a convex open positive cone,
`(conicLegendreMap L u v) ^ 2 / (4 * L v) = L u` holds iff `v = c • u` for some `0 < c`. -/
theorem minimaxRatio_conicLegendreMap_eq_iff {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) {u v : E}
    (hu : u ∈ C) (hv : v ∈ C) :
    (conicLegendreMap L u v) ^ 2 / (4 * L v) = L u ↔ ∃ c : ℝ, 0 < c ∧ v = c • u := by
  rw [← hL.finslerLength_mul_eq_fderiv_iff hC hu hv,
    div_eq_iff (mul_pos (by positivity) (hL.pos hv)).ne']
  have hprod_pos := mul_pos (hL.finslerLength_pos hu) (hL.finslerLength_pos hv)
  have hpv_pos := hprod_pos.trans_le (hL.finslerLength_mul_le_fderiv hC hu hv)
  have hrhs : L u * (4 * L v) = (finslerLength L u * finslerLength L v) ^ 2 := by
    rw [mul_pow, sq_finslerLength (hL.pos hu).le, sq_finslerLength (hL.pos hv).le]; ring
  rw [hrhs, conicLegendreMap_apply]; exact ⟨fun _ ↦ by nlinarith, fun heq ↦ by rw [heq]⟩

/-- **Exact Lorentzian Minimax Recovery.** At `p = conicLegendreMap L u` (`u ∈ C`), the minimax
co-metric `lorentzMinimaxDual C L` recovers `L u`. -/
theorem lorentzMinimaxDual_conicLegendreMap {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) {u : E} (hu : u ∈ C) :
    lorentzMinimaxDual C L (conicLegendreMap L u) = L u := by
  rw [lorentzMinimaxDual_def]
  refine le_antisymm ?_ (le_csInf ⟨_, u, hu, rfl⟩ ?_)
  · rw [← (minimaxRatio_conicLegendreMap_eq_iff hL hC hu hu).mpr ⟨1, one_pos, (one_smul ℝ u).symm⟩]
    exact csInf_le (bddBelow_image_minimaxRatio (fun _ hv ↦ (hL.pos hv).le) _) ⟨u, hu, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩; exact le_minimaxRatio_conicLegendreMap hL hC hu hv

/-- **Variational Inf-Sup Saddle-Point Formula.** For `u ∈ C`, taking the infimum over `v ∈ C` of
`sup_{t > 0} (ℓ_L(u)(t • v) - L(t • v))` equals `L u`. -/
theorem inf_sup_ray_legendre_eq {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) {u : E} (hu : u ∈ C) :
    sInf ((fun v : E ↦
      sSup ((fun t : ℝ ↦ conicLegendreMap L u (t • v) - L (t • v)) '' Ioi 0)) '' C) = L u := by
  have hp := conicLegendreMap_mem_polarFutureCone hL hC hu
  have himg := image_congr (s := C) fun v hv ↦
    sSup_image_ray_legendre_of_mem_polarFutureCone hL.isPosHomogeneousOn hv (hL.pos hv) hp
  rw [himg, ← lorentzMinimaxDual_def, lorentzMinimaxDual_conicLegendreMap hL hC hu]

/-- Degree-`2` homogeneity scaling of `lorentzMinimaxDual C L` for every `s : ℝ`. -/
theorem lorentzMinimaxDual_smul (C : Set E) (L : E → ℝ) (q : E →L[ℝ] ℝ) (s : ℝ) :
    lorentzMinimaxDual C L (s • q) = s ^ 2 * lorentzMinimaxDual C L q := by
  open scoped Pointwise in
  rw [lorentzMinimaxDual_def, lorentzMinimaxDual_def]
  have himg : (fun v : E ↦ ((s • q) v) ^ 2 / (4 * L v)) '' C =
      (s ^ 2) • ((fun v : E ↦ (q v) ^ 2 / (4 * L v)) '' C) := by
    ext y; simp only [mem_image, _root_.smul_apply, smul_eq_mul, Set.mem_smul_set]
    exact ⟨fun ⟨v, hv, hy⟩ ↦ ⟨(q v) ^ 2 / (4 * L v), ⟨v, hv, rfl⟩, by rw [← hy]; ring⟩,
      fun ⟨_, ⟨v, hv, rfl⟩, hy⟩ ↦ ⟨v, hv, by rw [← hy]; ring⟩⟩
  rw [himg, Real.sInf_smul_of_nonneg (sq_nonneg s), smul_eq_mul]

/-- `lorentzMinimaxDual C L` is positively `2`-homogeneous on `Set.univ`. -/
theorem isPosHomogeneousOn_lorentzMinimaxDual (C : Set E) (L : E → ℝ) :
    IsPosHomogeneousOn 2 Set.univ (lorentzMinimaxDual C L) := by
  rw [isPosHomogeneousOn_iff]; intro q _ s _
  rw [lorentzMinimaxDual_smul C L q s, Real.rpow_two, smul_eq_mul]

/-- **Bridge to `TauCeti.legendreHamiltonian`.** If `ℒ (q, ·)` is a Lorentz--Finsler conic
Lagrangian on a convex cone `C` and `w (q, p) ∈ C` solves `∂_v ℒ(q, w(q, p)) = p`, then
`lorentzMinimaxDual C (fun v ↦ ℒ (q, v)) p` agrees with `TauCeti.legendreHamiltonian ℒ w (q, p)`.
-/
theorem lorentzMinimaxDual_eq_legendreHamiltonian {C : Set E} {ℒ : E × E → ℝ}
    {w : E × StrongDual ℝ E → E} {q : E} {p : StrongDual ℝ E}
    (hL : IsLorentzFinslerConeLagrangian C (fun v ↦ ℒ (q, v))) (hC : Convex ℝ C)
    (hw : w (q, p) ∈ C) (hp : fderiv ℝ (fun v ↦ ℒ (q, v)) (w (q, p)) = p) :
    lorentzMinimaxDual C (fun v ↦ ℒ (q, v)) p = TauCeti.legendreHamiltonian ℒ w (q, p) := by
  have hp' : conicLegendreMap (fun v ↦ ℒ (q, v)) (w (q, p)) = p := by rw [conicLegendreMap_def, hp]
  have hdual : lorentzMinimaxDual C (fun v ↦ ℒ (q, v)) p = ℒ (q, w (q, p)) := by
    nth_rw 1 [← hp']; exact lorentzMinimaxDual_conicLegendreMap hL hC hw
  have hpair : p (w (q, p)) = 2 * ℒ (q, w (q, p)) := by
    nth_rw 1 [← hp']; exact conicLegendreMap_apply_self hL hw
  rw [hdual, TauCeti.legendreHamiltonian_apply, hpair]; ring

/-- **Banach Local-Inverse Bidual Derivative Identity.** On any real normed space `E`, if `w` is
Fréchet differentiable at `p` with `w p = u` and locally right-inverts `conicLegendreMap L` into
`C` near `p`, then `lorentzMinimaxDual C L` has Fréchet derivative `q ↦ q u` at `p`. -/
theorem hasFDerivAt_lorentzMinimaxDual_of_eventually {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C)
    {w : (E →L[ℝ] ℝ) → E} {p : E →L[ℝ] ℝ} {u : E}
    (hw_diff : DifferentiableAt ℝ w p) (hw_eq : w p = u)
    (hinv : ∀ᶠ p' in 𝓝 p, w p' ∈ C ∧ conicLegendreMap L (w p') = p') :
    HasFDerivAt (lorentzMinimaxDual C L) (ContinuousLinearMap.apply ℝ ℝ u) p := by
  obtain ⟨hwp_mem, hwp_inv⟩ := hinv.self_of_nhds
  have heq : lorentzMinimaxDual C L =ᶠ[𝓝 p] fun p' : E →L[ℝ] ℝ ↦ p' (w p') - L (w p') := by
    filter_upwards [hinv] with p' ⟨hp'_mem, hp'_inv⟩
    have hdual : lorentzMinimaxDual C L p' = L (w p') := by
      nth_rw 1 [← hp'_inv]; exact lorentzMinimaxDual_conicLegendreMap hL hC hp'_mem
    have hpair : p' (w p') = 2 * L (w p') := by
      nth_rw 1 [← hp'_inv]; exact conicLegendreMap_apply_self hL hp'_mem
    linarith
  have h1 := (hasFDerivAt_id p).clm_apply hw_diff.hasFDerivAt
  have hdL : HasFDerivAt L p (w p) := by
    simpa only [← conicLegendreMap_def, hwp_inv] using (hL.differentiableAt hwp_mem).hasFDerivAt
  refine ((h1.sub (hdL.comp p hw_diff.hasFDerivAt)).congr_fderiv ?_).congr_of_eventuallyEq heq
  ext q; simp [hw_eq]

/-- Pointwise bidual derivative evaluation `D(H_{C, L})_p(q) = q u` from a differentiable local
right inverse `w` near `p`. -/
theorem fderiv_lorentzMinimaxDual_apply_of_eventually {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C)
    {w : (E →L[ℝ] ℝ) → E} {p : E →L[ℝ] ℝ} {u : E}
    (hw_diff : DifferentiableAt ℝ w p) (hw_eq : w p = u)
    (hinv : ∀ᶠ p' in 𝓝 p, w p' ∈ C ∧ conicLegendreMap L (w p') = p') (q : E →L[ℝ] ℝ) :
    fderiv ℝ (lorentzMinimaxDual C L) p q = q u := by
  rw [(hasFDerivAt_lorentzMinimaxDual_of_eventually hL hC hw_diff hw_eq hinv).fderiv,
    ContinuousLinearMap.apply_apply]

/-- Open-neighborhood formulation of the Banach local-inverse bidual derivative identity. -/
theorem hasFDerivAt_lorentzMinimaxDual_of_isOpen {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C)
    {U : Set (E →L[ℝ] ℝ)} (hU : IsOpen U) {w : (E →L[ℝ] ℝ) → E} {u : E}
    (hpU : conicLegendreMap L u ∈ U) (hw_diff : DifferentiableAt ℝ w (conicLegendreMap L u))
    (hw_eq : w (conicLegendreMap L u) = u) (hwC : MapsTo w U C)
    (hinv : ∀ p' ∈ U, conicLegendreMap L (w p') = p') :
    HasFDerivAt (lorentzMinimaxDual C L) (ContinuousLinearMap.apply ℝ ℝ u)
      (conicLegendreMap L u) := by
  refine hasFDerivAt_lorentzMinimaxDual_of_eventually hL hC hw_diff hw_eq ?_
  filter_upwards [hU.mem_nhds hpU] with p' hp' using ⟨hwC hp', hinv p' hp'⟩

end MinimaxDualityAndBiduality
section FiniteDimensionalDualCone
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimensions, `conicLegendreMap L` maps open subsets `U ⊆ C` to open sets. -/
theorem isOpen_image_conicLegendreMap_of_subset {C U : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hU_open : IsOpen U) (hUC : U ⊆ C) :
    IsOpen (conicLegendreMap L '' U) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hmaps : MapsTo (conicLegendreMap L) (interior U) (interior (conicLegendreMap L '' U)) := by
    refine (mapsTo_image (conicLegendreMap L) U).interior_of_contDiffOn
      ((contDiffOn_conicLegendreMap hL).mono hUC) le_rfl fun x hx ↦ ?_
    rw [fderiv_conicLegendreMap_eq_fundamentalTensor]
    exact hL.isInvertible_fundamentalTensor (hUC (interior_subset hx))
  rw [hU_open.interior_eq] at hmaps
  exact interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset hmaps.image_subset)

/-- **Openness of the Dual Lorentz--Finsler Cone.** When `E` is finite-dimensional, the Legendre
dual cone `conicLegendreMap L '' C` is open in `E →L[ℝ] ℝ`. -/
theorem isOpen_image_conicLegendreMap {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) : IsOpen (conicLegendreMap L '' C) :=
  isOpen_image_conicLegendreMap_of_subset hL hL.isOpen Subset.rfl

/-- In finite dimensions, restricting `conicLegendreMap L` to `C` yields an open map. -/
theorem isOpenMap_domRestrict_conicLegendreMap {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) : IsOpenMap (C.domRestrict (conicLegendreMap L)) := by
  intro V hV
  have himg : (C.domRestrict (conicLegendreMap L)) '' V =
      conicLegendreMap L '' (Subtype.val '' V) := by ext p; simp [Set.domRestrict]
  rw [himg]
  exact isOpen_image_conicLegendreMap_of_subset hL (hL.isOpen.isOpenMap_subtype_val V hV)
    (Subtype.coe_image_subset C V)

/-- **Global Conic Legendre `C^1` Open Partial Homeomorphism.** On a finite-dimensional real
normed space `E`, `conicLegendreMap L` restricts to an `OpenPartialHomeomorph E (E →L[ℝ] ℝ)` with
source `C` and open target `conicLegendreMap L '' C`. -/
@[expose] noncomputable def conicLegendreOpenPartialHomeomorph {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) :
    OpenPartialHomeomorph E (E →L[ℝ] ℝ) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((injOn_conicLegendreMap hL hC).toPartialEquiv (conicLegendreMap L) C)
    (contDiffOn_conicLegendreMap hL).continuousOn
    (isOpenMap_domRestrict_conicLegendreMap hL) hL.isOpen

/-- Definitional formula for `LorentzFinsler.conicLegendreOpenPartialHomeomorph`. -/
theorem conicLegendreOpenPartialHomeomorph_def {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) :
    conicLegendreOpenPartialHomeomorph hL hC = OpenPartialHomeomorph.ofContinuousOpenRestrict
      ((injOn_conicLegendreMap hL hC).toPartialEquiv (conicLegendreMap L) C)
      (contDiffOn_conicLegendreMap hL).continuousOn
      (isOpenMap_domRestrict_conicLegendreMap hL) hL.isOpen := rfl

/-- Applying `conicLegendreOpenPartialHomeomorph hL hC` to `v` gives `conicLegendreMap L v`. -/
@[simp, grind =] theorem conicLegendreOpenPartialHomeomorph_apply {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) (v : E) :
    conicLegendreOpenPartialHomeomorph hL hC v = conicLegendreMap L v := rfl

/-- The source of `conicLegendreOpenPartialHomeomorph hL hC` is `C`. -/
@[simp, grind =] theorem conicLegendreOpenPartialHomeomorph_source {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) :
    (conicLegendreOpenPartialHomeomorph hL hC).source = C := rfl

/-- The target of `conicLegendreOpenPartialHomeomorph hL hC` is `conicLegendreMap L '' C`. -/
@[simp, grind =] theorem conicLegendreOpenPartialHomeomorph_target {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) :
    (conicLegendreOpenPartialHomeomorph hL hC).target = conicLegendreMap L '' C := rfl

/-- Forward `C^1` regularity of `conicLegendreOpenPartialHomeomorph` on `C`. -/
theorem contDiffOn_conicLegendreOpenPartialHomeomorph {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) :
    ContDiffOn ℝ 1 (conicLegendreOpenPartialHomeomorph hL hC) C := contDiffOn_conicLegendreMap hL

/-- **Inverse `C^1` Diffeomorphism Regularity on the Dual Cone.** On a finite-dimensional real
normed space `E`, `(conicLegendreOpenPartialHomeomorph hL hC).symm` is `C^1` on `conicLegendreMap
L '' C`. -/
theorem contDiffOn_conicLegendreOpenPartialHomeomorph_symm {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) :
    ContDiffOn ℝ 1 (conicLegendreOpenPartialHomeomorph hL hC).symm (conicLegendreMap L '' C) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine (conicLegendreOpenPartialHomeomorph hL hC).contDiffOn_symm_of_isInvertible_fderiv
    (contDiffOn_conicLegendreMap hL) fun x hx ↦ ?_
  have hcoe : (conicLegendreOpenPartialHomeomorph hL hC : E → E →L[ℝ] ℝ) = conicLegendreMap L := rfl
  rw [hcoe, fderiv_conicLegendreMap_eq_fundamentalTensor]
  exact hL.isInvertible_fundamentalTensor hx

/-- **Finite-Dimensional Bidual Derivative Theorem.** On a finite-dimensional real normed space
`E`, for every `u ∈ C`, `lorentzMinimaxDual C L` is Fréchet differentiable at `conicLegendreMap L
u` with derivative `ContinuousLinearMap.apply ℝ ℝ u`. -/
theorem hasFDerivAt_lorentzMinimaxDual_conicLegendreMap {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) {u : E} (hu : u ∈ C) :
    HasFDerivAt (lorentzMinimaxDual C L) (ContinuousLinearMap.apply ℝ ℝ u)
      (conicLegendreMap L u) := by
  set ψ := conicLegendreOpenPartialHomeomorph hL hC
  have hp_mem : conicLegendreMap L u ∈ ψ.target := ⟨u, hu, rfl⟩
  have hsymm_diff : DifferentiableAt ℝ ψ.symm (conicLegendreMap L u) :=
    (((contDiffOn_conicLegendreOpenPartialHomeomorph_symm hL hC).differentiableOn one_ne_zero) _
      hp_mem).differentiableAt (ψ.open_target.mem_nhds hp_mem)
  exact hasFDerivAt_lorentzMinimaxDual_of_isOpen hL hC ψ.open_target hp_mem hsymm_diff
    (ψ.left_inv hu) (fun _ hp' ↦ ψ.map_target hp') fun _ hp' ↦ ψ.right_inv hp'

/-- Pointwise bidual derivative formula `fderiv ℝ (lorentzMinimaxDual C L) (ℓ_L u) q = q u`. -/
theorem fderiv_lorentzMinimaxDual_conicLegendreMap_apply {C : Set E} {L : E → ℝ}
    (hL : IsLorentzFinslerConeLagrangian C L) (hC : Convex ℝ C) {u : E} (hu : u ∈ C)
    (q : E →L[ℝ] ℝ) : fderiv ℝ (lorentzMinimaxDual C L) (conicLegendreMap L u) q = q u := by
  rw [(hasFDerivAt_lorentzMinimaxDual_conicLegendreMap hL hC hu).fderiv,
    ContinuousLinearMap.apply_apply]

end FiniteDimensionalDualCone
/-! ### 4. Explicit Minkowski Co-Metric on a Hilbert Space -/

section MinkowskiDualNormed

/-- The *Minkowski dual future covector cone* `{p : (ℝ × E₀) →L[ℝ] ℝ | ‖p.comp
(ContinuousLinearMap.inr ℝ ℝ E₀)‖ < p (1, 0)}`. -/
@[expose] def minkowskiDualCone (E₀ : Type*) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] :
    Set ((ℝ × E₀) →L[ℝ] ℝ) := {p | ‖p.comp (ContinuousLinearMap.inr ℝ ℝ E₀)‖ < p (1, 0)}

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]

/-- Definitional formula for `LorentzFinsler.minkowskiDualCone E₀`. -/
theorem minkowskiDualCone_def :
    minkowskiDualCone E₀ = {p | ‖p.comp (ContinuousLinearMap.inr ℝ ℝ E₀)‖ < p (1, 0)} := rfl

/-- A covector `p` lies in `minkowskiDualCone E₀` iff `‖p.comp (.inr ℝ ℝ E₀)‖ < p (1, 0)`. -/
@[simp, grind =] theorem mem_minkowskiDualCone_iff {p : (ℝ × E₀) →L[ℝ] ℝ} :
    p ∈ minkowskiDualCone E₀ ↔ ‖p.comp (ContinuousLinearMap.inr ℝ ℝ E₀)‖ < p (1, 0) := Iff.rfl

/-- `minkowskiDualCone E₀` is an open subset of `(ℝ × E₀) →L[ℝ] ℝ`. -/
theorem isOpen_minkowskiDualCone : IsOpen (minkowskiDualCone E₀) :=
  isOpen_lt (continuous_norm.comp ((ContinuousLinearMap.compL ℝ E₀ (ℝ × E₀) ℝ).flip
    (ContinuousLinearMap.inr ℝ ℝ E₀)).continuous)
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E₀))).continuous

/-- `minkowskiDualCone E₀` is a positive cone in `(ℝ × E₀) →L[ℝ] ℝ`. -/
theorem isPosCone_minkowskiDualCone : IsPosCone (minkowskiDualCone E₀) := by
  rw [isPosCone_iff]; intro p hp t ht; rw [mem_minkowskiDualCone_iff] at hp ⊢
  rw [ContinuousLinearMap.smul_comp, norm_smul, Real.norm_of_nonneg ht.le, _root_.smul_apply,
    smul_eq_mul]; exact mul_lt_mul_of_pos_left hp ht

/-- `minkowskiDualCone E₀` is convex in `(ℝ × E₀) →L[ℝ] ℝ`. -/
theorem convex_minkowskiDualCone : Convex ℝ (minkowskiDualCone E₀) := by
  intro p hp q hq a b ha hb hab; rw [mem_minkowskiDualCone_iff] at hp hq ⊢
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp,
    add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  have htri : ‖a • p.comp (ContinuousLinearMap.inr ℝ ℝ E₀) +
      b • q.comp (ContinuousLinearMap.inr ℝ ℝ E₀)‖ ≤
      a * ‖p.comp (ContinuousLinearMap.inr ℝ ℝ E₀)‖ +
        b * ‖q.comp (ContinuousLinearMap.inr ℝ ℝ E₀)‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using htri.trans_lt (by simpa using hq)
  · exact htri.trans_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp ha_pos)
      (mul_le_mul_of_nonneg_left hq.le hb))

/-- `minkowskiDualCone E₀` is contained in `polarFutureCone (TauCeti.futureCone E₀)`. -/
theorem minkowskiDualCone_subset_polarFutureCone :
    minkowskiDualCone E₀ ⊆ polarFutureCone (TauCeti.futureCone E₀) := by
  intro p hp; rw [mem_minkowskiDualCone_iff] at hp; rw [mem_polarFutureCone_iff]
  intro v hv; rw [TauCeti.mem_futureCone] at hv
  have hv_decomp : v = v.1 • ((1 : ℝ), (0 : E₀)) + (0, v.2) := by ext <;> simp
  have hp_eval : p v = v.1 * p (1, 0) + p.comp (ContinuousLinearMap.inr ℝ ℝ E₀) v.2 := by
    nth_rw 1 [hv_decomp]; rw [map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
  have hnorm_le := (p.comp (ContinuousLinearMap.inr ℝ ℝ E₀)).le_opNorm v.2
  have hprod_lt := mul_lt_mul'' hp hv (norm_nonneg _) (norm_nonneg _)
  rw [hp_eval]; linarith [(abs_le.mp hnorm_le).1]

end MinkowskiDualNormed
section MinkowskiDualInner
variable {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]

/-- Explicit evaluation `ℓ_{L_Mink}(v)(w) = v.1 * w.1 - ⟪v.2, w.2⟫_ℝ` on `ℝ × E₀`. -/
theorem conicLegendreMap_minkowskiLagrangian_apply (v w : ℝ × E₀) :
    conicLegendreMap (minkowskiLagrangian (E₀ := E₀)) v w = v.1 * w.1 - ⟪v.2, w.2⟫_ℝ := by
  rw [conicLegendreMap_apply, fderiv_minkowskiLagrangian_apply]

private lemma conicLegendreMap_minkowskiLagrangian_comp_inr (v : ℝ × E₀) :
    (conicLegendreMap (minkowskiLagrangian (E₀ := E₀)) v).comp (ContinuousLinearMap.inr ℝ ℝ E₀) =
      -innerSL ℝ v.2 := by ext; simp

/-- `conicLegendreMap minkowskiLagrangian v` belongs to `minkowskiDualCone E₀` iff `v ∈
TauCeti.futureCone E₀`. -/
theorem conicLegendreMap_minkowskiLagrangian_mem_minkowskiDualCone_iff (v : ℝ × E₀) :
    conicLegendreMap (minkowskiLagrangian (E₀ := E₀)) v ∈ minkowskiDualCone E₀ ↔
      v ∈ TauCeti.futureCone E₀ := by
  rw [mem_minkowskiDualCone_iff, TauCeti.mem_futureCone,
    conicLegendreMap_minkowskiLagrangian_comp_inr, norm_neg, innerSL_apply_norm,
    conicLegendreMap_minkowskiLagrangian_apply, mul_one, inner_zero_right, sub_zero]

/-- **Hilbert-Space Minkowski Legendre Bijection.** On a real Hilbert space `E₀`,
`conicLegendreMap minkowskiLagrangian` maps `TauCeti.futureCone E₀` bijectively onto
`minkowskiDualCone E₀`. -/
theorem bijOn_conicLegendreMap_minkowskiLagrangian [CompleteSpace E₀] :
    Set.BijOn (conicLegendreMap (minkowskiLagrangian (E₀ := E₀)))
      (TauCeti.futureCone E₀) (minkowskiDualCone E₀) := by
  refine ⟨fun v hv ↦ (conicLegendreMap_minkowskiLagrangian_mem_minkowskiDualCone_iff v).mpr hv,
    injOn_conicLegendreMap isLorentzFinslerConeLagrangian_minkowskiLagrangian
      TauCeti.convex_futureCone, fun p hp ↦ ?_⟩
  rw [mem_minkowskiDualCone_iff] at hp
  set q : E₀ →L[ℝ] ℝ := p.comp (ContinuousLinearMap.inr ℝ ℝ E₀)
  set z : E₀ := (InnerProductSpace.toDual ℝ E₀).symm q
  have hz_inner : ∀ y : E₀, ⟪z, y⟫_ℝ = p (0, y) := fun y ↦ by
    have h := DFunLike.congr_fun (InnerProductSpace.innerSL_toDual_symm q) y
    rwa [innerSL_apply_apply] at h
  refine ⟨(p (1, 0), -z), ?_, ?_⟩
  · rw [TauCeti.mem_futureCone, norm_neg,
      LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E₀).symm q]; exact hp
  · apply ContinuousLinearMap.ext; rintro ⟨s, y⟩
    have hsplit : ((s : ℝ), y) = s • ((1 : ℝ), (0 : E₀)) + (0, y) := by ext <;> simp
    rw [conicLegendreMap_minkowskiLagrangian_apply, inner_neg_left, sub_neg_eq_add, hz_inner y]
    nth_rw 2 [hsplit]; rw [map_add, map_smul, smul_eq_mul, mul_comm]

/-- Image of `TauCeti.futureCone E₀` under `conicLegendreMap minkowskiLagrangian`. -/
theorem image_conicLegendreMap_minkowskiLagrangian [CompleteSpace E₀] :
    conicLegendreMap (minkowskiLagrangian (E₀ := E₀)) '' TauCeti.futureCone E₀ =
      minkowskiDualCone E₀ := bijOn_conicLegendreMap_minkowskiLagrangian.image_eq

/-- **Explicit Hilbert-Space Minkowski Minimax Co-Metric.** On a real Hilbert space `E₀`, for
every `p ∈ minkowskiDualCone E₀`, `lorentzMinimaxDual` evaluates to `2⁻¹ * (p (1, 0) ^ 2 - ‖p.comp
(ContinuousLinearMap.inr ℝ ℝ E₀)‖ ^ 2)`. -/
theorem lorentzMinimaxDual_minkowskiLagrangian [CompleteSpace E₀] {p : (ℝ × E₀) →L[ℝ] ℝ}
    (hp : p ∈ minkowskiDualCone E₀) :
    lorentzMinimaxDual (TauCeti.futureCone E₀) (minkowskiLagrangian (E₀ := E₀)) p =
      2⁻¹ * (p (1, 0) ^ 2 - ‖p.comp (ContinuousLinearMap.inr ℝ ℝ E₀)‖ ^ 2) := by
  obtain ⟨v, hv, rfl⟩ := bijOn_conicLegendreMap_minkowskiLagrangian.surjOn hp
  rw [lorentzMinimaxDual_conicLegendreMap isLorentzFinslerConeLagrangian_minkowskiLagrangian
      TauCeti.convex_futureCone hv,
    conicLegendreMap_minkowskiLagrangian_comp_inr, norm_neg, innerSL_apply_norm,
    conicLegendreMap_minkowskiLagrangian_apply, mul_one, inner_zero_right, sub_zero,
    minkowskiLagrangian_apply, TauCeti.minkowskiNormSq_def]

end MinkowskiDualInner
/-! ### 5. Tonelli Convex-Conjugate Blow-Up and Polar Cone Separation Witnesses -/

section Witnesses
variable {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]

private lemma hyperboloid_ray_mem_futureCone {e : E₀} (he : ‖e‖ = 1) {R : ℝ} (hR : 0 ≤ R) :
    (Real.sqrt (R ^ 2 + 1), R • e) ∈ TauCeti.futureCone E₀ := by
  rw [TauCeti.mem_futureCone, norm_smul, Real.norm_of_nonneg hR, he, mul_one]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

private lemma minkowskiLagrangian_hyperboloid_ray {e : E₀} (he : ‖e‖ = 1) (R : ℝ) :
    minkowskiLagrangian (Real.sqrt (R ^ 2 + 1), R • e) = 2⁻¹ := by
  rw [minkowskiLagrangian_apply, TauCeti.minkowskiNormSq_def,
    Real.sq_sqrt (by positivity), norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]; ring

/-- At `p = conicLegendreMap minkowskiLagrangian (1, 0)`, `lorentzMinimaxDual` equals `2⁻¹`. -/
theorem lorentzMinimaxDual_minkowskiLagrangian_one_zero :
    lorentzMinimaxDual (TauCeti.futureCone E₀) (minkowskiLagrangian (E₀ := E₀))
      (conicLegendreMap (minkowskiLagrangian (E₀ := E₀)) (1, 0)) = 2⁻¹ := by
  rw [lorentzMinimaxDual_conicLegendreMap isLorentzFinslerConeLagrangian_minkowskiLagrangian
      TauCeti.convex_futureCone one_zero_mem_futureCone,
    minkowskiLagrangian_apply, TauCeti.minkowskiNormSq_def, norm_zero]; norm_num

/-- **Blow-Up of the Tonelli Convex Conjugate in Lorentzian Signature.** On any nontrivial real
inner product space `E₀`, for `p = conicLegendreMap minkowskiLagrangian (1, 0)` and every `M : ℝ`,
there exists `v ∈ TauCeti.futureCone E₀` with `M < p v - minkowskiLagrangian v`. -/
theorem exists_gt_conicLegendreMap_sub_minkowskiLagrangian [Nontrivial E₀] (M : ℝ) :
    ∃ v ∈ TauCeti.futureCone E₀,
      M < conicLegendreMap (minkowskiLagrangian (E₀ := E₀)) (1, 0) v - minkowskiLagrangian v := by
  obtain ⟨e, he⟩ := exists_norm_eq E₀ zero_le_one
  let R : ℝ := max 1 (M + 1)
  have hR_nonneg : 0 ≤ R := zero_le_one.trans (le_max_left 1 (M + 1))
  have hR_gt : M + 1 ≤ R := le_max_right 1 (M + 1)
  refine ⟨(Real.sqrt (R ^ 2 + 1), R • e), hyperboloid_ray_mem_futureCone he hR_nonneg, ?_⟩
  rw [conicLegendreMap_minkowskiLagrangian_apply, one_mul, inner_zero_left, sub_zero,
    minkowskiLagrangian_hyperboloid_ray he R]
  linarith [(Real.le_sqrt hR_nonneg (by positivity)).mpr (by linarith : R ^ 2 ≤ R ^ 2 + 1)]

/-- On any nontrivial real inner product space `E₀`, the Tonelli difference image `((fun v ↦
ℓ_{L_Mink}(1, 0)(v) - L_Mink(v)) '' TauCeti.futureCone E₀)` is unbounded above. -/
theorem not_bddAbove_image_conicLegendreMap_sub_minkowskiLagrangian [Nontrivial E₀] :
    ¬ BddAbove ((fun v : ℝ × E₀ ↦
      conicLegendreMap (minkowskiLagrangian (E₀ := E₀)) (1, 0) v - minkowskiLagrangian v) ''
      TauCeti.futureCone E₀) := by
  rintro ⟨M, hM⟩
  obtain ⟨v, hv, hgt⟩ := exists_gt_conicLegendreMap_sub_minkowskiLagrangian (E₀ := E₀) M
  exact hgt.not_ge (hM ⟨v, hv, rfl⟩)

/-- Positive polar-cone witness: `ContinuousLinearMap.fst ℝ ℝ E₀` lies in `polarFutureCone
(TauCeti.futureCone E₀)`. -/
theorem fst_mem_polarFutureCone_futureCone :
    ContinuousLinearMap.fst ℝ ℝ E₀ ∈ polarFutureCone (TauCeti.futureCone E₀) := by
  rw [mem_polarFutureCone_iff]; intro v hv
  exact (norm_nonneg v.2).trans_lt (TauCeti.mem_futureCone.mp hv)

/-- Non-vacuity witness for `polarFutureCone (TauCeti.futureCone E₀)`. -/
theorem exists_mem_polarFutureCone_futureCone :
    ∃ p : (ℝ × E₀) →L[ℝ] ℝ, p ∈ polarFutureCone (TauCeti.futureCone E₀) :=
  ⟨ContinuousLinearMap.fst ℝ ℝ E₀, fst_mem_polarFutureCone_futureCone⟩

/-- **Negative Spacelike Polar-Cone Witness.** On any nontrivial real inner product space `E₀`,
there exists a nonzero covector outside `polarFutureCone (TauCeti.futureCone E₀)`. -/
theorem exists_ne_zero_notMem_polarFutureCone_futureCone [Nontrivial E₀] :
    ∃ p : (ℝ × E₀) →L[ℝ] ℝ, p ≠ 0 ∧ p ∉ polarFutureCone (TauCeti.futureCone E₀) := by
  obtain ⟨e, he⟩ := exists_norm_eq E₀ zero_le_one
  let pNeg : (ℝ × E₀) →L[ℝ] ℝ := (innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ ℝ E₀)
  refine ⟨pNeg, fun h0 ↦ ?_, fun hmem ↦ ?_⟩
  · have hval0 : pNeg (0, e) = 0 := by rw [h0, zero_apply]
    have hval1 : pNeg (0, e) = 1 := by simp [pNeg, he]
    linarith
  · have hpos := mem_polarFutureCone_iff.mp hmem (1, 0) one_zero_mem_futureCone
    simp [pNeg] at hpos

/-- **Lightlike Boundary Separation Witness.** On any nontrivial real inner product space `E₀`,
there exists a lightlike covector `p₀ ∈ polarFutureCone (TauCeti.futureCone E₀)` outside
`conicLegendreMap minkowskiLagrangian '' TauCeti.futureCone E₀` satisfying `lorentzMinimaxDual
(TauCeti.futureCone E₀) minkowskiLagrangian p₀ = 0`. -/
theorem exists_mem_polarFutureCone_diff_image_conicLegendreMap [Nontrivial E₀] :
    ∃ p₀ : (ℝ × E₀) →L[ℝ] ℝ,
      p₀ ∈ polarFutureCone (TauCeti.futureCone E₀) ∧
      p₀ ∉ conicLegendreMap (minkowskiLagrangian (E₀ := E₀)) '' TauCeti.futureCone E₀ ∧
      lorentzMinimaxDual (TauCeti.futureCone E₀) (minkowskiLagrangian (E₀ := E₀)) p₀ = 0 := by
  obtain ⟨e, he⟩ := exists_norm_eq E₀ zero_le_one
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  let p₀ : (ℝ × E₀) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ E₀ - (innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ ℝ E₀)
  have hp₀_polar : p₀ ∈ polarFutureCone (TauCeti.futureCone E₀) := by
    rw [mem_polarFutureCone_iff]; intro v hv; rw [TauCeti.mem_futureCone] at hv
    have hcs : ⟪e, v.2⟫_ℝ ≤ ‖v.2‖ := by simpa [he] using real_inner_le_norm e v.2
    change 0 < v.1 - ⟪e, v.2⟫_ℝ; linarith
  have hp₀_not_img :
      p₀ ∉ conicLegendreMap (minkowskiLagrangian (E₀ := E₀)) '' TauCeti.futureCone E₀ := by
    rintro ⟨v, hv, hvp⟩
    have hv1 : v.1 = 1 := by simpa [p₀] using DFunLike.congr_fun hvp (1, 0)
    have hve : ⟪v.2, e⟫_ℝ = 1 := by
      have h2 := DFunLike.congr_fun hvp (0, e)
      simp only [conicLegendreMap_minkowskiLagrangian_apply, mul_zero, zero_sub, p₀, sub_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        innerSL_apply_apply, hee, neg_inj] at h2
      exact h2
    have hnorm_ge : 1 ≤ ‖v.2‖ := by
      have hcs := real_inner_le_norm v.2 e; rwa [hve, he, mul_one] at hcs
    linarith [hv1 ▸ TauCeti.mem_futureCone.mp hv]
  have hp₀_dual :
      lorentzMinimaxDual (TauCeti.futureCone E₀) (minkowskiLagrangian (E₀ := E₀)) p₀ = 0 := by
    have hL_nonneg : ∀ v ∈ TauCeti.futureCone E₀, 0 ≤ minkowskiLagrangian v := fun v hv ↦
      (isLorentzFinslerConeLagrangian_minkowskiLagrangian.pos hv).le
    apply le_antisymm _ (lorentzMinimaxDual_nonneg hL_nonneg p₀)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let R : ℝ := max 1 ε⁻¹
    have hR1 : 1 ≤ R := le_max_left 1 ε⁻¹; have hRε : ε⁻¹ ≤ R := le_max_right 1 ε⁻¹
    have hR_pos : 0 < R := one_pos.trans_le hR1
    let vR : ℝ × E₀ := (Real.sqrt (R ^ 2 + 1), R • e)
    have hvR : vR ∈ TauCeti.futureCone E₀ := hyperboloid_ray_mem_futureCone he hR_pos.le
    have hp₀_vR : p₀ vR = Real.sqrt (R ^ 2 + 1) - R := by simp [p₀, vR, he]
    have hprod_eq : (Real.sqrt (R ^ 2 + 1) - R) * (Real.sqrt (R ^ 2 + 1) + R) = 1 := by
      linear_combination Real.sq_sqrt (show 0 ≤ R ^ 2 + 1 by positivity)
    have hdiff_nonneg : 0 ≤ Real.sqrt (R ^ 2 + 1) - R := by
      linarith [(Real.le_sqrt hR_pos.le (by positivity)).mpr (by linarith : R ^ 2 ≤ R ^ 2 + 1)]
    have hmul_le : (Real.sqrt (R ^ 2 + 1) - R) * (2 * R) ≤ 1 := by nlinarith
    have hdiff_le_inv : Real.sqrt (R ^ 2 + 1) - R ≤ (2 * R)⁻¹ := by
      have hmul_inv : (Real.sqrt (R ^ 2 + 1) - R) * (2 * R) ≤ (2 * R)⁻¹ * (2 * R) := by
        rw [inv_mul_cancel₀ (by positivity)]; exact hmul_le
      exact le_of_mul_le_mul_right hmul_inv (by positivity)
    have hdiff_le_one : Real.sqrt (R ^ 2 + 1) - R ≤ 1 :=
      hdiff_le_inv.trans ((inv_le_one₀ (by positivity)).mpr (by linarith))
    have hdiff_le_eps : Real.sqrt (R ^ 2 + 1) - R ≤ ε :=
      hdiff_le_inv.trans ((inv_le_comm₀ hε (by positivity)).mp (by linarith : ε⁻¹ ≤ 2 * R))
    have hratio_le : (p₀ vR) ^ 2 / (4 * minkowskiLagrangian vR) ≤ ε := by
      rw [hp₀_vR, minkowskiLagrangian_hyperboloid_ray he R]; nlinarith [hdiff_le_one]
    exact (lorentzMinimaxDual_le hL_nonneg p₀ hvR).trans hratio_le
  exact ⟨p₀, hp₀_polar, hp₀_not_img, hp₀_dual⟩

end Witnesses
end PaperLib.LorentzFinsler
