module

public import PaperLib.Geometry.SymplecticFloer.HoferCocycle.Defs
public import PaperLib.Geometry.SymplecticFloer.HoferCocycle.Distance
public import PaperLib.Geometry.SymplecticFloer.HoferCocycle.SymplecticAction
public import PaperLib.Geometry.SymplecticFloer.SpectralInvariant.Basic

import Mathlib.LinearAlgebra.Quotient.Bilinear
import TauCeti.RingTheory.NovikovModule.Leibniz

/-!
# Continuation Maps, Novikov Action, and Pair-of-Pants Spectral Products

This module develops functorial and algebraic operations on Novikov homology spectral invariants:
continuation monotonicity and Hofer oscillation Lipschitz bounds, Novikov scalar order shifts on
finite disjoint unions of $H$-torsors, pair-of-pants homology products with spectral subadditivity
and idempotent unit nonnegativity, and supported kernel products under the Leibniz identity.

## Main declarations

- `TauCeti.NovikovModule.spectralInvariant_homologyMap_le`,
  `TauCeti.NovikovModule.spectralInvariant_le_homologyMap_add_of_left_inv`,
  `TauCeti.NovikovModule.homologyMap_comp_apply_eq_of_chain_homotopy`,
  `TauCeti.NovikovModule.neg_negHoferVar_le_sub_and_le_posHoferVar`,
  `TauCeti.NovikovModule.abs_sub_spectralInvariant_le_hoferOscillation`:
  continuation monotonicity and Hofer oscillation Lipschitz bounds.
- `TauCeti.NovikovModule.novikovSMulLinearMap`,
  `TauCeti.NovikovModule.spectralInvariant_novikovSMul_le`:
  Novikov scalar multiplication and order shift bounds on $H$-torsors.
- `TauCeti.NovikovModule.homologyProduct`,
  `TauCeti.NovikovModule.spectralInvariant_homologyProduct_le`,
  `TauCeti.NovikovModule.spectralInvariant_nonneg_of_homologyProduct_self`,
  `TauCeti.NovikovModule.kernelHomologyProduct`,
  `TauCeti.NovikovModule.spectralInvariant_kernelProduct_le`:
  pair-of-pants homology products, subadditivity, idempotent nonnegativity, and kernel products.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti.NovikovModule

open TauCeti.Floer

section ContinuationAndHoferLipschitz

variable {R S₁ S₂ : Type*} [Ring R] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}
  {d₁ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₁}
  {d₂ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₂}

/-- **Continuation monotonicity of spectral invariants:** for a chain map $\Phi$ shifting action by
at most $C_1$, $\rho(d_2, F_2; \Phi_*(\alpha)) \le \rho(d_1, F_1; \alpha) +
(C_1 : \overline{\mathbb{R}})$. -/
theorem spectralInvariant_homologyMap_le (hd₁ : d₁ ∘ₗ d₁ = 0) (hd₂ : d₂ ∘ₗ d₂ = 0)
    (Φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂) (hcomm : Φ ∘ₗ d₁ = d₂ ∘ₗ Φ)
    {C₁ : ℝ} (hΦ : ShiftsActionBy Φ C₁) (α : d₁.homology hd₁) :
    spectralInvariant d₂ hd₂ (LinearMap.homologyMap Φ hd₁ hd₂ hcomm α) ≤
      spectralInvariant d₁ hd₁ α + (C₁ : EReal) := by
  rw [← EReal.le_of_forall_lt_iff_le]
  intro M hM
  rw [← EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot C₁)) (.inl (EReal.coe_ne_top C₁)),
    ← EReal.coe_sub] at hM
  obtain ⟨z, rfl, hz⟩ := exists_homologyπ_eq_and_actionLevel_lt hM
  rw [LinearMap.homologyπ_apply, LinearMap.homologyMap_mk, ← LinearMap.homologyπ_apply]
  refine (spectralInvariant_le_actionLevel hd₂ _).trans ?_
  refine (shiftsActionBy_iff_actionLevel_le.mp hΦ z.val).trans ?_
  exact (add_le_add hz.le le_rfl).trans_eq (by norm_cast; ring)

/-- **Reverse continuation bound** when $\Psi_*(\Phi_*(\alpha)) = \alpha$ and $\Psi$ shifts action
by at most $C_2$: $\rho(d_1, F_1; \alpha) \le \rho(d_2, F_2; \Phi_*(\alpha)) +
(C_2 : \overline{\mathbb{R}})$. -/
theorem spectralInvariant_le_homologyMap_add_of_left_inv
    (hd₁ : d₁ ∘ₗ d₁ = 0) (hd₂ : d₂ ∘ₗ d₂ = 0)
    (Φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂) (hcomm : Φ ∘ₗ d₁ = d₂ ∘ₗ Φ)
    (Ψ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₁) (hcomm' : Ψ ∘ₗ d₂ = d₁ ∘ₗ Ψ)
    {C₂ : ℝ} (hΨ : ShiftsActionBy Ψ C₂) {α : d₁.homology hd₁}
    (hinv : LinearMap.homologyMap Ψ hd₂ hd₁ hcomm' (LinearMap.homologyMap Φ hd₁ hd₂ hcomm α) = α) :
    spectralInvariant d₁ hd₁ α ≤
      spectralInvariant d₂ hd₂ (LinearMap.homologyMap Φ hd₁ hd₂ hcomm α) + (C₂ : EReal) := by
  simpa only [hinv] using
    spectralInvariant_homologyMap_le hd₂ hd₁ Ψ hcomm' hΨ
      (LinearMap.homologyMap Φ hd₁ hd₂ hcomm α)

/-- Chain-homotopy left-inverse identity $\Psi_*(\Phi_*(\alpha)) = \alpha$ from
$\Psi \circ \Phi - \mathrm{id} = d_1 \circ K + K \circ d_1$. -/
theorem homologyMap_comp_apply_eq_of_chain_homotopy
    (hd₁ : d₁ ∘ₗ d₁ = 0) (hd₂ : d₂ ∘ₗ d₂ = 0)
    (Φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂) (hcomm : Φ ∘ₗ d₁ = d₂ ∘ₗ Φ)
    (Ψ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₁) (hcomm' : Ψ ∘ₗ d₂ = d₁ ∘ₗ Ψ)
    (K : NovikovModule R F₁ →ₗ[R] NovikovModule R F₁)
    (hhom : Ψ ∘ₗ Φ - LinearMap.id = d₁ ∘ₗ K + K ∘ₗ d₁) (α : d₁.homology hd₁) :
    LinearMap.homologyMap Ψ hd₂ hd₁ hcomm' (LinearMap.homologyMap Φ hd₁ hd₂ hcomm α) = α := by
  obtain ⟨z, rfl⟩ := d₁.homologyπ_surjective hd₁ α
  rw [LinearMap.homologyπ_apply, LinearMap.homologyMap_mk, LinearMap.homologyMap_mk,
    Submodule.Quotient.eq, d₁.mem_boundariesInKer]
  refine ⟨K z.val, ?_⟩
  have hz : Ψ (Φ z.val) - z.val = d₁ (K z.val) + K (d₁ z.val) := congr($hhom z.val)
  rw [LinearMap.mem_ker.mp z.2, map_zero, add_zero] at hz
  exact hz.symm

/-- **Asymmetric Hofer variation sandwich** $-\mathcal{E}^-(H_0 - H_1) \le r_2 - r_1 \le
\mathcal{E}^+(H_0 - H_1)$ for finite spectral invariants along continuation maps. -/
theorem neg_negHoferVar_le_sub_and_le_posHoferVar {X : Type*}
    (hd₁ : d₁ ∘ₗ d₁ = 0) (hd₂ : d₂ ∘ₗ d₂ = 0)
    (Φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂) (hcomm : Φ ∘ₗ d₁ = d₂ ∘ₗ Φ)
    (Ψ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₁) (hcomm' : Ψ ∘ₗ d₂ = d₁ ∘ₗ Ψ)
    {H₀ H₁ : ℝ → X → ℝ}
    (hΦ : ShiftsActionBy Φ (posHoferVar fun t x ↦ H₀ t x - H₁ t x))
    (hΨ : ShiftsActionBy Ψ (negHoferVar fun t x ↦ H₀ t x - H₁ t x))
    {α : d₁.homology hd₁}
    (hinv : LinearMap.homologyMap Ψ hd₂ hd₁ hcomm' (LinearMap.homologyMap Φ hd₁ hd₂ hcomm α) = α)
    {r₁ r₂ : ℝ} (hr₁ : spectralInvariant d₁ hd₁ α = (r₁ : EReal))
    (hr₂ : spectralInvariant d₂ hd₂ (LinearMap.homologyMap Φ hd₁ hd₂ hcomm α) = (r₂ : EReal)) :
    -negHoferVar (fun t x ↦ H₀ t x - H₁ t x) ≤ r₂ - r₁ ∧
      r₂ - r₁ ≤ posHoferVar (fun t x ↦ H₀ t x - H₁ t x) := by
  have h12 := spectralInvariant_homologyMap_le hd₁ hd₂ Φ hcomm hΦ α
  have h21 := spectralInvariant_le_homologyMap_add_of_left_inv hd₁ hd₂ Φ hcomm Ψ hcomm' hΨ hinv
  rw [hr₁, hr₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at h12 h21
  exact ⟨by linarith, by linarith⟩

/-- **Hofer oscillation Lipschitz continuity:** when $\inf_X(H_{0, t} - H_{1, t}) \le 0 \le
\sup_X(H_{0, t} - H_{1, t})$ on $[0, 1]$ with interval-integrable slice extrema,
$|r_2 - r_1| \le \lVert H_0 - H_1 \rVert_{\mathrm{H}}$. -/
theorem abs_sub_spectralInvariant_le_hoferOscillation {X : Type*}
    (hd₁ : d₁ ∘ₗ d₁ = 0) (hd₂ : d₂ ∘ₗ d₂ = 0)
    (Φ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂) (hcomm : Φ ∘ₗ d₁ = d₂ ∘ₗ Φ)
    (Ψ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₁) (hcomm' : Ψ ∘ₗ d₂ = d₁ ∘ₗ Ψ)
    {H₀ H₁ : ℝ → X → ℝ}
    (hΦ : ShiftsActionBy Φ (posHoferVar fun t x ↦ H₀ t x - H₁ t x))
    (hΨ : ShiftsActionBy Ψ (negHoferVar fun t x ↦ H₀ t x - H₁ t x))
    (hsup_int : IntervalIntegrable (fun t ↦ sSup (range fun x ↦ H₀ t x - H₁ t x)) volume 0 1)
    (hinf_int : IntervalIntegrable (fun t ↦ sInf (range fun x ↦ H₀ t x - H₁ t x)) volume 0 1)
    (hnorm : ∀ t ∈ Icc (0 : ℝ) 1,
      sInf (range fun x ↦ H₀ t x - H₁ t x) ≤ 0 ∧ 0 ≤ sSup (range fun x ↦ H₀ t x - H₁ t x))
    {α : d₁.homology hd₁}
    (hinv : LinearMap.homologyMap Ψ hd₂ hd₁ hcomm' (LinearMap.homologyMap Φ hd₁ hd₂ hcomm α) = α)
    {r₁ r₂ : ℝ} (hr₁ : spectralInvariant d₁ hd₁ α = (r₁ : EReal))
    (hr₂ : spectralInvariant d₂ hd₂ (LinearMap.homologyMap Φ hd₁ hd₂ hcomm α) = (r₂ : EReal)) :
    |r₂ - r₁| ≤ hoferOscillation (fun t x ↦ H₀ t x - H₁ t x) := by
  obtain ⟨hlow, hhigh⟩ :=
    neg_negHoferVar_le_sub_and_le_posHoferVar hd₁ hd₂ Φ hcomm Ψ hcomm' hΦ hΨ hinv hr₁ hr₂
  have hpos_nn : 0 ≤ posHoferVar (fun t x ↦ H₀ t x - H₁ t x) := by
    rw [posHoferVar_def]
    exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ (hnorm t ht).2
  have hneg_nn : 0 ≤ negHoferVar (fun t x ↦ H₀ t x - H₁ t x) := by
    rw [negHoferVar_def]
    exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ neg_nonneg.mpr (hnorm t ht).1
  rw [hoferOscillation_eq_posHoferVar_add_negHoferVar hsup_int hinf_int, abs_le]
  exact ⟨by linarith, by linarith⟩

end ContinuationAndHoferLipschitz

section TorsorNovikovAction

variable {R H ι : Type*} [CommRing R] [AddGroup H] [Finite ι] {P : ι → Type*}
  [∀ i, AddTorsor H (P i)] {N : H →+ ℝ} {F : (Σ i, P i) → ℝ}

/-- Novikov scalar multiplication by $\mu \in \mathrm{Nov}_R(H, N)$ on `NovikovModule R F` as an
$R$-linear endomorphism on a finite disjoint union of $H$-torsors. -/
def novikovSMulLinearMap (hF : ∀ i h (p : P i), F ⟨i, h +ᵥ p⟩ = F ⟨i, p⟩ - N h)
    (μ : NovikovSeries R H N) : NovikovModule R F →ₗ[R] NovikovModule R F :=
  let := module (R := R) hF
  { toFun := fun a ↦ μ • a
    map_add' := smul_add μ
    map_smul' := fun _ _ ↦ by
      apply (coordinates hF fun i ↦ Classical.arbitrary (P i)).injective
      ext i; simp [coordinates_smul] }

/-- Evaluation of `novikovSMulLinearMap hF μ` on a Novikov module element equals `μ • a`. -/
@[simp]
theorem novikovSMulLinearMap_apply (hF : ∀ i h (p : P i), F ⟨i, h +ᵥ p⟩ = F ⟨i, p⟩ - N h)
    (μ : NovikovSeries R H N) (a : NovikovModule R F) :
    let := module (R := R) hF
    novikovSMulLinearMap hF μ a = μ • a := by rfl

/-- On a finite disjoint union of $H$-torsors with equivariant potential
$F(i, h + p) = F(i, p) - N(h)$, if $d$ commutes with `novikovSMulLinearMap hF μ`, then
$\rho(d, F; \mu_* \alpha) \le \rho(d, F; \alpha) - (\mathrm{ord}_N(\mu) : \overline{\mathbb{R}})$.
-/
theorem spectralInvariant_novikovSMul_le
    (hF : ∀ i h (p : P i), F ⟨i, h +ᵥ p⟩ = F ⟨i, p⟩ - N h)
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} (hd : d ∘ₗ d = 0)
    (μ : NovikovSeries R H N)
    (hcomm : novikovSMulLinearMap hF μ ∘ₗ d = d ∘ₗ novikovSMulLinearMap hF μ)
    (α : d.homology hd) :
    spectralInvariant d hd (LinearMap.homologyMap (novikovSMulLinearMap hF μ) hd hd hcomm α) ≤
      spectralInvariant d hd α - (μ.order : EReal) := by
  have hshift : ShiftsActionBy (novikovSMulLinearMap hF μ) (-μ.order) := by
    rw [shiftsActionBy_iff_actionLevel_le]; intro a
    let := module (R := R) hF
    rw [novikovSMulLinearMap_apply, EReal.coe_neg, ← sub_eq_add_neg]
    exact actionLevel_novikovSMul_le hF μ a
  simpa only [EReal.coe_neg, sub_eq_add_neg] using
    spectralInvariant_homologyMap_le hd hd (novikovSMulLinearMap hF μ) hcomm hshift α

end TorsorNovikovAction

section PairOfPantsProduct

variable {R S₁ S₂ S₀ : Type*} [CommRing R] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ}
  {d₁ : NovikovModule R F₁ →ₗ[R] NovikovModule R F₁}
  {d₂ : NovikovModule R F₂ →ₗ[R] NovikovModule R F₂}
  {d₀ : NovikovModule R F₀ →ₗ[R] NovikovModule R F₀}
  (hd₁ : d₁ ∘ₗ d₁ = 0) (hd₂ : d₂ ∘ₗ d₂ = 0) (hd₀ : d₀ ∘ₗ d₀ = 0)
  (B : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂ →ₗ[R] NovikovModule R F₀)
  (hcyc : ∀ {a b}, d₁ a = 0 → d₂ b = 0 → d₀ (B a b) = 0)
  (hbnd₁ : ∀ {a b}, a ∈ LinearMap.range d₁ → d₂ b = 0 → B a b ∈ LinearMap.range d₀)
  (hbnd₂ : ∀ {a b}, d₁ a = 0 → b ∈ LinearMap.range d₂ → B a b ∈ LinearMap.range d₀)

/-- **Homology pair-of-pants product** $H(d_1) \times H(d_2) \to H(d_0)$ descended from an
$R$-bilinear map sending cycle pairs to cycles and cycle-boundary pairs to boundaries. -/
def homologyProduct : d₁.homology hd₁ →ₗ[R] d₂.homology hd₂ →ₗ[R] d₀.homology hd₀ :=
  LinearMap.liftQ₂ d₁.boundariesInKer d₂.boundariesInKer
    ((LinearMap.mk₂ R (fun (a : LinearMap.ker d₁) (b : LinearMap.ker d₂) ↦
        (⟨B a b, LinearMap.mem_ker.mpr
          (hcyc (LinearMap.mem_ker.mp a.2) (LinearMap.mem_ker.mp b.2))⟩ : LinearMap.ker d₀))
      (fun _ _ _ ↦ Subtype.ext (B.map_add₂ _ _ _))
      (fun _ _ _ ↦ Subtype.ext (B.map_smul₂ _ _ _))
      (fun _ _ _ ↦ Subtype.ext ((B _).map_add _ _))
      (fun _ _ _ ↦ Subtype.ext ((B _).map_smul _ _))).compr₂ d₀.boundariesInKer.mkQ)
    (fun _ ha ↦ LinearMap.ext fun b ↦ (Submodule.Quotient.mk_eq_zero _).mpr
      (hbnd₁ (d₁.mem_boundariesInKer.mp ha) (LinearMap.mem_ker.mp b.2)))
    (fun _ hb ↦ LinearMap.ext fun a ↦ (Submodule.Quotient.mk_eq_zero _).mpr
      (hbnd₂ (LinearMap.mem_ker.mp a.2) (d₂.mem_boundariesInKer.mp hb)))

/-- Evaluation of `homologyProduct` on quotient classes of cycles. -/
@[simp, grind =]
theorem homologyProduct_mk (a : LinearMap.ker d₁) (b : LinearMap.ker d₂) :
    homologyProduct hd₁ hd₂ hd₀ B hcyc hbnd₁ hbnd₂
        (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ⟨B a b, LinearMap.mem_ker.mpr
        (hcyc (LinearMap.mem_ker.mp a.2) (LinearMap.mem_ker.mp b.2))⟩ := by
  rfl

/-- Evaluation of `homologyProduct` on homology classes `homologyπ` of cycles. -/
theorem homologyProduct_homologyπ (a : LinearMap.ker d₁) (b : LinearMap.ker d₂) :
    homologyProduct hd₁ hd₂ hd₀ B hcyc hbnd₁ hbnd₂
        (d₁.homologyπ hd₁ a) (d₂.homologyπ hd₂ b) =
      d₀.homologyπ hd₀ ⟨B a b, LinearMap.mem_ker.mpr
        (hcyc (LinearMap.mem_ker.mp a.2) (LinearMap.mem_ker.mp b.2))⟩ := by
  simp only [LinearMap.homologyπ_apply, homologyProduct_mk]

private lemma spectralInvariant_homologyProduct_eq_bot_of_left
    {C : ℝ} (hB : ∀ a b, actionLevel (B a b) ≤ actionLevel a + actionLevel b + (C : EReal))
    {α : d₁.homology hd₁} (hα : spectralInvariant d₁ hd₁ α = ⊥) (β : d₂.homology hd₂) :
    spectralInvariant d₀ hd₀ (homologyProduct hd₁ hd₂ hd₀ B hcyc hbnd₁ hbnd₂ α β) = ⊥ := by
  rw [← le_bot_iff, ← EReal.le_of_forall_lt_iff_le]
  intro M _
  obtain ⟨w, rfl⟩ := d₂.homologyπ_surjective hd₂ β
  by_cases hw : (w : NovikovModule R F₂) = 0
  · have hw0 : w = 0 := Subtype.ext hw
    rw [hw0, map_zero, map_zero, spectralInvariant_zero]; exact bot_le
  · obtain ⟨s₂, -, hlev₂⟩ := exists_mem_support_actionLevel_eq hw
    obtain ⟨z, rfl, hz⟩ := exists_homologyπ_eq_and_actionLevel_lt
      (hα ▸ EReal.bot_lt_coe (M - F₂ s₂ - C))
    rw [homologyProduct_homologyπ]
    refine (spectralInvariant_le_actionLevel hd₀ _).trans ((hB z.val w.val).trans ?_)
    rw [hlev₂]
    exact (add_le_add (add_le_add hz.le le_rfl) le_rfl).trans (by norm_cast; linarith)

/-- **Subadditivity of spectral invariants under pair-of-pants homology products:**
$\rho(d_0, F_0; \alpha \star_* \beta) \le \rho(d_1, F_1; \alpha) + \rho(d_2, F_2; \beta) +
(C : \overline{\mathbb{R}})$. -/
theorem spectralInvariant_homologyProduct_le
    {C : ℝ} (hB : ∀ a b, actionLevel (B a b) ≤ actionLevel a + actionLevel b + (C : EReal))
    (α : d₁.homology hd₁) (β : d₂.homology hd₂) :
    spectralInvariant d₀ hd₀ (homologyProduct hd₁ hd₂ hd₀ B hcyc hbnd₁ hbnd₂ α β) ≤
      spectralInvariant d₁ hd₁ α + spectralInvariant d₂ hd₂ β + (C : EReal) := by
  by_cases hα : spectralInvariant d₁ hd₁ α = ⊥
  · rw [spectralInvariant_homologyProduct_eq_bot_of_left hd₁ hd₂ hd₀ B hcyc hbnd₁ hbnd₂ hB hα β]
    exact bot_le
  · by_cases hβ : spectralInvariant d₂ hd₂ β = ⊥
    · have hcyc' : ∀ {b a}, d₂ b = 0 → d₁ a = 0 → d₀ (B.flip b a) = 0 := fun hb ha ↦ hcyc ha hb
      have hbnd₁' : ∀ {b a}, b ∈ LinearMap.range d₂ → d₁ a = 0 →
          B.flip b a ∈ LinearMap.range d₀ := fun hb ha ↦ hbnd₂ ha hb
      have hbnd₂' : ∀ {b a}, d₂ b = 0 → a ∈ LinearMap.range d₁ →
          B.flip b a ∈ LinearMap.range d₀ := fun hb ha ↦ hbnd₁ ha hb
      have hflip : homologyProduct hd₁ hd₂ hd₀ B hcyc hbnd₁ hbnd₂ α β =
          homologyProduct hd₂ hd₁ hd₀ B.flip hcyc' hbnd₁' hbnd₂' β α := by
        obtain ⟨z, rfl⟩ := d₁.homologyπ_surjective hd₁ α
        obtain ⟨w, rfl⟩ := d₂.homologyπ_surjective hd₂ β
        rw [homologyProduct_homologyπ, homologyProduct_homologyπ]
        rfl
      rw [hflip, spectralInvariant_homologyProduct_eq_bot_of_left hd₂ hd₁ hd₀ B.flip hcyc' hbnd₁'
        hbnd₂' (fun b a ↦ by
          simpa only [LinearMap.flip_apply, add_comm (actionLevel a)] using hB a b) hβ α]
      exact bot_le
    · lift spectralInvariant d₁ hd₁ α to ℝ using ⟨spectralInvariant_ne_top d₁ hd₁ α, hα⟩ with r₁ hr₁
      lift spectralInvariant d₂ hd₂ β to ℝ using ⟨spectralInvariant_ne_top d₂ hd₂ β, hβ⟩ with r₂ hr₂
      rw [← EReal.le_of_forall_lt_iff_le]
      intro M hM
      norm_cast at hM
      set ε := (M - (r₁ + r₂ + C)) / 2
      have hlt₁ : spectralInvariant d₁ hd₁ α < ((r₁ + ε : ℝ) : EReal) := by
        rw [← hr₁, EReal.coe_lt_coe_iff]; linarith [show 0 < ε by simp [ε]; linarith]
      have hlt₂ : spectralInvariant d₂ hd₂ β < ((r₂ + ε : ℝ) : EReal) := by
        rw [← hr₂, EReal.coe_lt_coe_iff]; linarith [show 0 < ε by simp [ε]; linarith]
      obtain ⟨z, rfl, hz⟩ := exists_homologyπ_eq_and_actionLevel_lt hlt₁
      obtain ⟨w, rfl, hw⟩ := exists_homologyπ_eq_and_actionLevel_lt hlt₂
      rw [homologyProduct_homologyπ]
      refine (spectralInvariant_le_actionLevel hd₀ _).trans ((hB z.val w.val).trans ?_)
      refine (add_le_add (add_le_add hz.le hw.le) le_rfl).trans ?_
      norm_cast
      linarith [show r₁ + ε + (r₂ + ε) + C = M by simp [ε]; ring]

end PairOfPantsProduct

section IdempotentAndKernelProduct

variable {R : Type*} [CommRing R]

/-- **Idempotent unit nonnegativity:** if $e = e \star_* e \in H(d)$ for a zero-shift product and
$-\infty < \rho(d, F; e)$, then $0 \le \rho(d, F; e)$. -/
theorem spectralInvariant_nonneg_of_homologyProduct_self {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} (hd : d ∘ₗ d = 0)
    (B : NovikovModule R F →ₗ[R] NovikovModule R F →ₗ[R] NovikovModule R F)
    (hcyc : ∀ {a b}, d a = 0 → d b = 0 → d (B a b) = 0)
    (hbnd₁ : ∀ {a b}, a ∈ LinearMap.range d → d b = 0 → B a b ∈ LinearMap.range d)
    (hbnd₂ : ∀ {a b}, d a = 0 → b ∈ LinearMap.range d → B a b ∈ LinearMap.range d)
    (hB : ∀ a b, actionLevel (B a b) ≤ actionLevel a + actionLevel b)
    {e : d.homology hd} (he : homologyProduct hd hd hd B hcyc hbnd₁ hbnd₂ e e = e)
    (hbot : ⊥ < spectralInvariant d hd e) : (0 : EReal) ≤ spectralInvariant d hd e := by
  have hprod := spectralInvariant_homologyProduct_le hd hd hd B hcyc hbnd₁ hbnd₂
    (C := 0) (fun a b ↦ by simpa using hB a b) e e
  rw [he, EReal.coe_zero, add_zero] at hprod
  lift spectralInvariant d hd e to ℝ using ⟨spectralInvariant_ne_top d hd e, hbot.ne'⟩ with r
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hprod
  exact EReal.coe_nonneg.mpr (by linarith)

section KernelLeibniz

variable {S₁ S₂ S₀ : Type*} {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ}
  {C C₁ C₂ C₀ : ℝ} {n : S₁ → S₂ → S₀ → R}
  (hn : ∀ p₁ p₂ p₀, n p₁ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + C)
  (hfin : ∀ p₁ p₂, n p₁ p₂ ∈ NovikovModule R F₀)
  {δ₁ : S₁ → S₁ → R} (hδ₁ : ∀ p q, δ₁ p q ≠ 0 → F₁ q ≤ F₁ p + C₁)
  (hδ₁fin : ∀ p, δ₁ p ∈ NovikovModule R F₁)
  {δ₂ : S₂ → S₂ → R} (hδ₂ : ∀ p q, δ₂ p q ≠ 0 → F₂ q ≤ F₂ p + C₂)
  (hδ₂fin : ∀ p, δ₂ p ∈ NovikovModule R F₂)
  {δ₀ : S₀ → S₀ → R} (hδ₀ : ∀ p q, δ₀ p q ≠ 0 → F₀ q ≤ F₀ p + C₀)
  (hδ₀fin : ∀ p, δ₀ p ∈ NovikovModule R F₀)
  (hL : ∀ p₁ p₂ p₀, kernelComp (n p₁) δ₀ p₂ p₀ =
    kernelComp δ₁ (fun p ↦ n p p₂) p₁ p₀ + kernelComp δ₂ (n p₁) p₂ p₀)

include hL

private lemma kernelMap_kernelProduct_eq_add_ungraded
    (a : NovikovModule R F₁) (b : NovikovModule R F₂) :
    kernelMap hδ₀ hδ₀fin (kernelProduct hn hfin a b) =
      kernelProduct hn hfin (kernelMap hδ₁ hδ₁fin a) b +
        kernelProduct hn hfin a (kernelMap hδ₂ hδ₂fin b) := by
  simpa using kernelMap_kernelProduct_eq_add hn hfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₀ hδ₀fin
    (d₁ := fun _ : S₁ ↦ (0 : ℤ)) (fun p₁ p₂ p₀ ↦ by simpa using hL p₁ p₂ p₀)
    (mem_gradeBy_iff.mpr fun _ _ ↦ rfl) b

/-- Under the composite-kernel Leibniz identity, `kernelProduct` sends pairs of cycles to cycles. -/
theorem kernelMap_kernelProduct_eq_zero_of_eq_zero {a : NovikovModule R F₁} {b : NovikovModule R F₂}
    (ha : kernelMap hδ₁ hδ₁fin a = 0) (hb : kernelMap hδ₂ hδ₂fin b = 0) :
    kernelMap hδ₀ hδ₀fin (kernelProduct hn hfin a b) = 0 := by
  rw [kernelMap_kernelProduct_eq_add_ungraded hn hfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₀ hδ₀fin hL,
    ha, hb, map_zero, LinearMap.zero_apply, map_zero, add_zero]

private lemma kernelProduct_bnd_left {a : NovikovModule R F₁} {b : NovikovModule R F₂}
    (ha : a ∈ LinearMap.range (kernelMap hδ₁ hδ₁fin)) (hb : kernelMap hδ₂ hδ₂fin b = 0) :
    kernelProduct hn hfin a b ∈ LinearMap.range (kernelMap hδ₀ hδ₀fin) := by
  obtain ⟨x, rfl⟩ := ha
  refine ⟨kernelProduct hn hfin x b, ?_⟩
  rw [kernelMap_kernelProduct_eq_add_ungraded hn hfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₀ hδ₀fin hL,
    hb, map_zero, add_zero]

private lemma kernelProduct_bnd_right {a : NovikovModule R F₁} {b : NovikovModule R F₂}
    (ha : kernelMap hδ₁ hδ₁fin a = 0) (hb : b ∈ LinearMap.range (kernelMap hδ₂ hδ₂fin)) :
    kernelProduct hn hfin a b ∈ LinearMap.range (kernelMap hδ₀ hδ₀fin) := by
  obtain ⟨y, rfl⟩ := hb
  refine ⟨kernelProduct hn hfin a y, ?_⟩
  rw [kernelMap_kernelProduct_eq_add_ungraded hn hfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₀ hδ₀fin hL,
    ha, map_zero, LinearMap.zero_apply, zero_add]

/-- Homology product induced via `kernelMap_kernelProduct_eq_add` by a supported product kernel $n$
satisfying the Leibniz identity $n \circ \delta_0 = \delta_1 \circ n + \delta_2 \circ n$. -/
def kernelHomologyProduct
    (hd₁ : kernelMap hδ₁ hδ₁fin ∘ₗ kernelMap hδ₁ hδ₁fin = 0)
    (hd₂ : kernelMap hδ₂ hδ₂fin ∘ₗ kernelMap hδ₂ hδ₂fin = 0)
    (hd₀ : kernelMap hδ₀ hδ₀fin ∘ₗ kernelMap hδ₀ hδ₀fin = 0) :
    (kernelMap hδ₁ hδ₁fin).homology hd₁ →ₗ[R]
      (kernelMap hδ₂ hδ₂fin).homology hd₂ →ₗ[R] (kernelMap hδ₀ hδ₀fin).homology hd₀ :=
  homologyProduct hd₁ hd₂ hd₀ (kernelProduct hn hfin)
    (kernelMap_kernelProduct_eq_zero_of_eq_zero hn hfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₀ hδ₀fin hL)
    (kernelProduct_bnd_left hn hfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₀ hδ₀fin hL)
    (kernelProduct_bnd_right hn hfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₀ hδ₀fin hL)

/-- Evaluation of `kernelHomologyProduct` on quotient classes of cycles. -/
@[simp, grind =]
theorem kernelHomologyProduct_mk
    (hd₁ : kernelMap hδ₁ hδ₁fin ∘ₗ kernelMap hδ₁ hδ₁fin = 0)
    (hd₂ : kernelMap hδ₂ hδ₂fin ∘ₗ kernelMap hδ₂ hδ₂fin = 0)
    (hd₀ : kernelMap hδ₀ hδ₀fin ∘ₗ kernelMap hδ₀ hδ₀fin = 0)
    (a : LinearMap.ker (kernelMap hδ₁ hδ₁fin)) (b : LinearMap.ker (kernelMap hδ₂ hδ₂fin)) :
    kernelHomologyProduct hn hfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₀ hδ₀fin hL hd₁ hd₂ hd₀
        (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ⟨kernelProduct hn hfin a b, LinearMap.mem_ker.mpr
        (kernelMap_kernelProduct_eq_zero_of_eq_zero hn hfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₀ hδ₀fin hL
          (LinearMap.mem_ker.mp a.2) (LinearMap.mem_ker.mp b.2))⟩ := by
  rfl

/-- **Supported kernel pair-of-pants spectral subadditivity** via `kernelMap_kernelProduct_eq_add`
and `actionLevel_kernelProduct_le`. -/
theorem spectralInvariant_kernelProduct_le
    (hd₁ : kernelMap hδ₁ hδ₁fin ∘ₗ kernelMap hδ₁ hδ₁fin = 0)
    (hd₂ : kernelMap hδ₂ hδ₂fin ∘ₗ kernelMap hδ₂ hδ₂fin = 0)
    (hd₀ : kernelMap hδ₀ hδ₀fin ∘ₗ kernelMap hδ₀ hδ₀fin = 0)
    (α : (kernelMap hδ₁ hδ₁fin).homology hd₁) (β : (kernelMap hδ₂ hδ₂fin).homology hd₂) :
    spectralInvariant (kernelMap hδ₀ hδ₀fin) hd₀
        (kernelHomologyProduct hn hfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₀ hδ₀fin hL hd₁ hd₂ hd₀ α β) ≤
      spectralInvariant (kernelMap hδ₁ hδ₁fin) hd₁ α +
        spectralInvariant (kernelMap hδ₂ hδ₂fin) hd₂ β + (C : EReal) :=
  spectralInvariant_homologyProduct_le hd₁ hd₂ hd₀ (kernelProduct hn hfin)
    (kernelMap_kernelProduct_eq_zero_of_eq_zero hn hfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₀ hδ₀fin hL)
    (kernelProduct_bnd_left hn hfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₀ hδ₀fin hL)
    (kernelProduct_bnd_right hn hfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₀ hδ₀fin hL)
    (actionLevel_kernelProduct_le hn hfin) α β

end KernelLeibniz

end IdempotentAndKernelProduct

end TauCeti.NovikovModule
