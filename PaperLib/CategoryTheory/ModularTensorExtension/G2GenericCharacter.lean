module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2WeylNum
public import PaperLib.CategoryTheory.ModularTensorExtension.G2PowRibbon
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Ribbon Twists, Weyl Dimension, and Weyl Character Formula for $U_v(\mathfrak{g}_2)$

Building on `G2WeylNum`, `G2GenericPieri`, and `G2PowRibbon`, this module proves the exact generic
Kac--Peterson invariants of the canonical irreducible submodules `g2IrredSubmod μ` over
$\mathbb{C}(X) = \mathrm{RatFunc}\,\mathbb{C}$ and their specializations at the root of unity
$v_0 = e^{\pi i / (3(k + 4))}$:

- **Generic Ribbon Twist Eigenvalue**: `twist_comp_proj_of_isHWIrred`, showing that the ribbon
  twist acts on any generic highest-weight irreducible `IsHWIrred n μ U` by `X ^ g2TwistExp μ`.
- **Weyl Dimension Formula**: `g2WeylDim_eq`, proving
  `g2WeylDim μ * g2WeylNum (1, 1) (1, 1) = g2WeylNum (μ + ρ) (1, 1)` by strong induction on
  `g2LenNat μ` via unweighted and double-braid-weighted Pieri recurrences.
- **Weight Multiplicities and Weyl Character / Hopf Link Formula**: `g2HopfLink_eq`, proving
  `g2HopfLink γ η * g2WeylNum (1, 1) (1, 1) = g2WeylNum (γ + ρ) (η + ρ)` using Weyl-invariant
  weight multiplicities via `lusWeylT_comm_of_lusModHom`, `IsProj.trace`, `hopfLinkPow_symm`,
  and positive-definite quadratic nondegeneracy `g2WeylNumPoly_quad_eq_zero_imp`.
- **Root-of-Unity Specializations**: `evalAt_g2WeylDim_alcove`, `evalAt_g2WeylDim_wall`, and
  `evalAt_g2HopfLink_alcove`, matching `g2QDim k`, `0` on the affine wall `a₁ + 2 a₂ = k + 1`,
  and the normalized Kac--Peterson matrix `g2SMatrix k`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section GenericCharacter

open scoped LaurentPolynomial
open TauCeti G2PowCat G2PowSubmod

private lemma g2LenNat_eq (u : ℕ × ℕ) : g2LenNat u = u.1 + 2 * u.2 := rfl

private lemma g2PieriWeights_eq (μ : ℕ × ℕ) :
    g2PieriWeights μ =
      {(μ.1 + 1, μ.2)} ∪
        (if 1 ≤ μ.1 then {(μ.1 - 1, μ.2 + 1), (μ.1, μ.2), (μ.1 - 1, μ.2)} else ∅) ∪
        (if 2 ≤ μ.1 then {(μ.1 - 2, μ.2 + 1)} else ∅) ∪
        (if 1 ≤ μ.2 then {(μ.1 + 2, μ.2 - 1), (μ.1 + 1, μ.2 - 1)} else ∅) := rfl

private lemma powLeftTrace_eq {F : Type*} [Field F] (v : Fˣ) {n : ℕ}
    (f : Module.End F (g2FundPowIdx n → F)) :
    powLeftTrace v f =
      ∑ a : g2FundPowIdx n,
        (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt a)) * f (Pi.single a 1) a := rfl

/-! ### 1. Generic Ribbon Twist Eigenvalue and Quantum Trace Properties -/

/-- Convenience alias for the ribbon twist endomorphism on `P_n` inside `G2PowCat`. -/
noncomputable def twistPowHom {F : Type} [Field F] {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) (n : ℕ) : G2LusModHom v n n :=
  (balancedOfBraidedPivotal (G2PowCat v hv hv2)).twist.hom.app ⟨n⟩

lemma twistPowHom_natural {F : Type} [Field F] {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) {m n : ℕ}
    (f : G2LusModHom v m n) :
    (twistPowHom hv hv2 n).comp f = f.comp (twistPowHom hv hv2 m) := by
  let f' : (⟨m⟩ : G2PowCat v hv hv2) ⟶ ⟨n⟩ := f
  have h := (balancedOfBraidedPivotal (G2PowCat v hv hv2)).twist.hom.naturality f'
  simp only [Functor.id_map] at h
  exact h

/-- On any generic highest-weight irreducible `IsHWIrred n μ U`, the ribbon twist acts by
`v ^ g2TwistExp (μ.1, μ.2)`. -/
theorem twist_comp_proj_of_isHWIrred {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n}
    (hU : IsHWIrred n μ U) :
    (twistPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero n).comp U.proj =
      (g2RatParam : RatFunc ℂ) ^ g2TwistExp ((μ.1 : ℤ), (μ.2 : ℤ)) • U.proj := by
  let θ := twistPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero n
  have hmap : ∀ u ∈ U.toSubmodule, θ.toFun u ∈ U.toSubmodule := by
    intro u hu
    have hcomm := congrArg (fun L ↦ L.toFun u)
      (twistPowHom_natural g2RatParam_valid g2RatParam_sq_add_one_ne_zero U.proj)
    simp only [G2LusModHom.comp_toFun, LinearMap.comp_apply] at hcomm
    rw [U.proj_apply_mem hu] at hcomm
    dsimp only [θ]
    rw [hcomm]
    exact U.proj_mem (θ.toFun u)
  obtain ⟨c, hc⟩ := schur_scalar_of_eq hU θ hmap
  obtain ⟨_, x, hxU, hx0, hxSing⟩ := hU
  have htx : θ.toFun x = (g2RatParam : RatFunc ℂ) ^ g2TwistExp ((μ.1 : ℤ), (μ.2 : ℤ)) • x :=
    twist_singular (hv := g2RatParam_valid) (hv2 := g2RatParam_sq_add_one_ne_zero) n
      (isPowSing_iff_isSingularVec.mp hxSing)
  have hceq : c = (g2RatParam : RatFunc ℂ) ^ g2TwistExp ((μ.1 : ℤ), (μ.2 : ℤ)) :=
    smul_left_injective (RatFunc ℂ) hx0 ((hc x hxU).symm.trans htx)
  apply G2LusModHom.ext
  refine LinearMap.ext fun y ↦ ?_
  change θ.toFun (U.proj.toFun y) = _
  rw [hc (U.proj.toFun y) (U.proj_mem y), hceq]
  rfl

lemma powLeftTrace_id_zero {F : Type*} [Field F] (v : Fˣ) :
    powLeftTrace v (G2LusModHom.id v 0).toFun = 1 := by
  rw [powLeftTrace_eq]
  have hp : ∀ a : g2FundPowIdx 0,
      (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt a)) *
        (G2LusModHom.id v 0).toFun (Pi.single a 1) a = 1 := fun a ↦ by
    have hwt : g2PowWt a = (0, 0) := rfl
    have h1 : (G2LusModHom.id v 0).toFun (Pi.single a 1) a = 1 := by
      rw [G2LusModHom.id_toFun, LinearMap.id_apply, Pi.single_eq_same]
    rw [hwt, h1, g2WeightForm3_eq]; norm_num
  rw [Finset.sum_congr rfl fun a _ ↦ hp a]
  change ∑ _ : PUnit, (1 : F) = 1
  simp

lemma powLeftTrace_id_one {F : Type*} [Field F] (v : Fˣ) :
    powLeftTrace v (G2LusModHom.id v 1).toFun = g2Char1 (v : F) (0, 0) := by
  rw [powLeftTrace_eq, g2Char1_eq_sum_fundWt]
  refine Fintype.sum_equiv (Equiv.punitProd (Fin 7)) _ _ fun p ↦ ?_
  have hwt : g2PowWt (n := 1) p = g2FundWt p.2 := zero_add (g2FundWt p.2)
  have h1 : (G2LusModHom.id v 1).toFun (Pi.single p 1) p = 1 := Pi.single_eq_same p 1
  rw [hwt, h1, mul_one]
  rfl

lemma powLeftTrace_tensor {F : Type*} [Field F] (v : Fˣ) {m n : ℕ}
    (f : G2LusModHom v m m) (g : G2LusModHom v n n) :
    powLeftTrace v (f.tensor g).toFun =
      powLeftTrace v f.toFun * powLeftTrace v g.toFun := by
  rw [powLeftTrace_eq, powLeftTrace_eq, powLeftTrace_eq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hrhs := (Fintype.sum_prod_type (fun q : g2FundPowIdx m × g2FundPowIdx n ↦
      ((v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt q.1)) * f.toFun (Pi.single q.1 1) q.1) *
      ((v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt q.2)) * g.toFun (Pi.single q.2 1) q.2))).symm
  rw [hrhs]
  refine Fintype.sum_equiv (g2SplitEquiv m n) _ _ fun p ↦ ?_
  rw [G2LusModHom.g2PowWt_splitEquiv p]
  have hfg : (f.tensor g).toFun (Pi.single p 1) p =
      f.toFun (Pi.single (g2SplitEquiv m n p).1 1) (g2SplitEquiv m n p).1 *
        g.toFun (Pi.single (g2SplitEquiv m n p).2 1) (g2SplitEquiv m n p).2 := by
    change (permLin (g2SplitEquiv m n).symm ∘ₗ kronMap f.toFun g.toFun ∘ₗ
        permLin (g2SplitEquiv m n)) (Pi.single p 1) p = _
    simp only [LinearMap.comp_apply, permLin_single, permLin_apply, Equiv.symm_symm]
    generalize g2SplitEquiv m n p = q
    rcases q with ⟨a, b⟩
    exact kronMap_single f.toFun g.toFun a b (a, b)
  have hexp : 2 * g2WeightForm3 (1, 1) (g2PowWt (g2SplitEquiv m n p).1 +
      g2PowWt (g2SplitEquiv m n p).2) =
      2 * g2WeightForm3 (1, 1) (g2PowWt (g2SplitEquiv m n p).1) +
        2 * g2WeightForm3 (1, 1) (g2PowWt (g2SplitEquiv m n p).2) := by
    simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
  rw [hfg, hexp, zpow_add₀ v.ne_zero]; ring

lemma powLeftTrace_add {F : Type*} [Field F] (v : Fˣ) {n : ℕ}
    (f g : Module.End F (g2FundPowIdx n → F)) :
    powLeftTrace v (f + g) = powLeftTrace v f + powLeftTrace v g := by
  simp only [powLeftTrace_eq, LinearMap.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma powLeftTrace_smul {F : Type*} [Field F] (v : Fˣ) {n : ℕ}
    (c : F) (f : Module.End F (g2FundPowIdx n → F)) :
    powLeftTrace v (c • f) = c * powLeftTrace v f := by
  simp only [powLeftTrace_eq, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

lemma powLeftTrace_sum {F : Type*} [Field F] (v : Fˣ) {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → G2LusModHom v n n) :
    powLeftTrace v (∑ i ∈ s, f i).toFun = ∑ i ∈ s, powLeftTrace v (f i).toFun := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [powLeftTrace_eq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hto : (f a + ∑ i ∈ s, f i).toFun = (f a).toFun + (∑ i ∈ s, f i).toFun := rfl
    rw [hto, powLeftTrace_add, ih]

lemma powLeftTrace_eq_of_isHWIrred {n₁ n₂ : ℕ} {μ : ℕ × ℕ}
    {U₁ : G2PowSubmod n₁} {U₂ : G2PowSubmod n₂}
    (hU₁ : IsHWIrred n₁ μ U₁) (hU₂ : IsHWIrred n₂ μ U₂) :
    powLeftTrace g2RatParam U₁.proj.toFun = powLeftTrace g2RatParam U₂.proj.toFun := by
  obtain ⟨f, g, _, _, hgf, hfg⟩ := isHWIrred_iso hU₁ hU₂
  rw [← hgf, powLeftTrace_comp_comm, hfg]

/-- Lift `partialTraceDoubleBraidPow p n` over `RatFunc ℂ` to a `G2LusModHom`. -/
noncomputable def partialTraceDoubleBraidPowHom {m : ℕ}
    (p : G2LusModHom g2RatParam m m) (n : ℕ) : G2LusModHom g2RatParam n n :=
  G2LusModHom.ofRatModHom <|
    leftPartialTraceDoubleBraidHom g2RatParam_valid (g2RatMod m) (g2RatMod n)
      (evPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero m)
      (((G2ModHom.id (g2RatMod m)).tensor
        (p.toG2ModHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero)).comp
        (coevPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero m))

lemma partialTraceDoubleBraidPowHom_toFun {m : ℕ}
    (p : G2LusModHom g2RatParam m m) (n : ℕ) :
    (partialTraceDoubleBraidPowHom p n).toFun =
      partialTraceDoubleBraidPow (hv := g2RatParam_valid)
        (hv2 := g2RatParam_sq_add_one_ne_zero) p n := by
  rw [partialTraceDoubleBraidPowHom, G2LusModHom.ofRatModHom_toFun,
    leftPartialTraceDoubleBraidHom_toFun]
  change leftPartialTraceDoubleBraid _ _ _ _ = leftPartialTraceDoubleBraid _ _ _ _
  congr 1
  · refine LinearMap.ext fun x ↦ ?_
    change (evPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero m).toFun x () =
      evPowLin g2RatParam m x ()
    rw [evPowHom_toFun]
    rfl
  · change (kronMap LinearMap.id p.toFun)
        ((coevPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero m).toFun (Pi.single () 1)) = _
    rw [coevPowHom_toFun]
    rfl

lemma partialTraceDoubleBraidPowHom_natural {m n₁ n₂ : ℕ}
    (p : G2LusModHom g2RatParam m m) (f : G2LusModHom g2RatParam n₁ n₂) :
    f.comp (partialTraceDoubleBraidPowHom p n₁) =
      (partialTraceDoubleBraidPowHom p n₂).comp f := by
  apply G2LusModHom.ext
  rw [G2LusModHom.comp_toFun, G2LusModHom.comp_toFun,
    partialTraceDoubleBraidPowHom, partialTraceDoubleBraidPowHom,
    G2LusModHom.ofRatModHom_toFun, G2LusModHom.ofRatModHom_toFun]
  exact leftPartialTraceDoubleBraidHom_natural g2RatParam_valid _ _
    (f.toG2ModHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero)

/-- Weighted character scalar `χ_p(η)` of a generic endomorphism `p : G2LusModHom g2RatParam m m`
evaluated at a weight `η : ℤ × ℤ`. -/
noncomputable def g2HomChar {m : ℕ} (p : G2LusModHom g2RatParam m m) (η : ℤ × ℤ) : RatFunc ℂ :=
  ∑ a : g2FundPowIdx m, p.toFun (Pi.single a 1) a *
    (g2RatParam : RatFunc ℂ) ^ (2 * g2WeightForm3 (η + (1, 1)) (g2PowWt a))

lemma hopfLinkPow_eq_homChar_mul_trace {m n : ℕ} {η : ℕ × ℕ} {V : G2PowSubmod n}
    (hV : IsHWIrred n η V) (p : G2LusModHom g2RatParam m m) :
    hopfLinkPow (hv := g2RatParam_valid) (hv2 := g2RatParam_sq_add_one_ne_zero) p V.proj =
      g2HomChar p ((η.1 : ℤ), (η.2 : ℤ)) * powLeftTrace g2RatParam V.proj.toFun := by
  let pt := partialTraceDoubleBraidPowHom p n
  have hmap : ∀ v ∈ V.toSubmodule, pt.toFun v ∈ V.toSubmodule := by
    intro v hv
    have hnat := congrArg (fun L ↦ L.toFun v) (partialTraceDoubleBraidPowHom_natural p V.proj)
    simp only [G2LusModHom.comp_toFun, LinearMap.comp_apply] at hnat
    rw [V.proj_apply_mem hv] at hnat
    dsimp only [pt]
    rw [← hnat]
    exact V.proj_mem (pt.toFun v)
  obtain ⟨c, hc⟩ := schur_scalar_of_eq hV pt hmap
  obtain ⟨_, x, hxV, hx0, hxSing⟩ := hV
  have hptx : pt.toFun x = g2HomChar p ((η.1 : ℤ), (η.2 : ℤ)) • x := by
    rw [partialTraceDoubleBraidPowHom_toFun]
    exact partialTraceDoubleBraidPow_singular (hv := g2RatParam_valid)
      (hv2 := g2RatParam_sq_add_one_ne_zero) p (isPowSing_iff_isSingularVec.mp hxSing)
  have hceq : c = g2HomChar p ((η.1 : ℤ), (η.2 : ℤ)) :=
    smul_left_injective (RatFunc ℂ) hx0 ((hc x hxV).symm.trans hptx)
  have hcomp : partialTraceDoubleBraidPow (hv := g2RatParam_valid)
      (hv2 := g2RatParam_sq_add_one_ne_zero) p n ∘ₗ V.proj.toFun =
      g2HomChar p ((η.1 : ℤ), (η.2 : ℤ)) • V.proj.toFun := by
    refine LinearMap.ext fun y ↦ ?_
    rw [LinearMap.comp_apply, ← partialTraceDoubleBraidPowHom_toFun,
      hc (V.proj.toFun y) (V.proj_mem y), hceq]
    rfl
  rw [hopfLinkPow_eq_powLeftTrace_partialTrace, hcomp, powLeftTrace_smul]

lemma hopfLinkPow_id_one_right {n : ℕ} {μ : ℕ × ℕ} {U : G2PowSubmod n}
    (hU : IsHWIrred n μ U) :
    hopfLinkPow (hv := g2RatParam_valid) (hv2 := g2RatParam_sq_add_one_ne_zero)
        (G2LusModHom.id g2RatParam 1) U.proj =
      g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) *
        powLeftTrace g2RatParam U.proj.toFun := by
  rw [hopfLinkPow_eq_homChar_mul_trace hU]
  congr 1
  simp only [g2HomChar, g2Char1_eq_sum_fundWt]
  refine Fintype.sum_equiv (Equiv.punitProd (Fin 7)) _ _ fun p ↦ ?_
  have hwt : g2PowWt (n := 1) p = g2FundWt p.2 := zero_add (g2FundWt p.2)
  have h1 : (G2LusModHom.id g2RatParam 1).toFun (Pi.single p 1) p = 1 := Pi.single_eq_same p 1
  rw [hwt, h1, one_mul]
  rfl

/-! ### 2. Generic Weyl Dimension Formula -/

/-- Generic quantum dimension `d_q(μ)` of the canonical irreducible `g2IrredSubmod μ`. -/
noncomputable def g2WeylDim (μ : ℕ × ℕ) : RatFunc ℂ :=
  powLeftTrace g2RatParam (g2IrredSubmod μ).proj.toFun

private lemma g2IrredSubmod_zero_proj :
    (g2IrredSubmod (0, 0)).proj = G2LusModHom.id g2RatParam 0 := by
  have hU : IsHWIrred 0 (0, 0) (g2IrredSubmod (0, 0)) := g2IrredSubmod_isHWIrred (0, 0)
  have htop : (g2IrredSubmod (0, 0)).toSubmodule =
      (⊤ : Submodule _ (g2FundPowIdx 0 → RatFunc ℂ)) := by
    refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
    obtain ⟨_, y, hyU, hy0, _⟩ := hU
    have hyu : y PUnit.unit ≠ 0 := by
      intro h0; apply hy0; funext t; cases t; exact h0
    have hxeq : x = (x PUnit.unit / y PUnit.unit) • y := by
      funext t; cases t
      change x PUnit.unit = (x PUnit.unit / y PUnit.unit) * y PUnit.unit
      exact (div_mul_cancel₀ _ hyu).symm
    rw [hxeq]
    exact (g2IrredSubmod (0, 0)).toSubmodule.smul_mem _ hyU
  apply G2LusModHom.ext
  refine LinearMap.ext fun x ↦ ?_
  change (g2IrredSubmod (0, 0)).proj.toFun x = x
  exact (g2IrredSubmod (0, 0)).proj_apply_mem (by rw [htop]; trivial)

@[simp] lemma g2WeylDim_zero : g2WeylDim (0, 0) = 1 := by
  rw [g2WeylDim, g2IrredSubmod_zero_proj]
  exact powLeftTrace_id_zero g2RatParam

private lemma twistPowHom_one_rat :
    twistPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero 1 =
      (g2RatParam : RatFunc ℂ) ^ (12 : ℤ) • G2LusModHom.id g2RatParam 1 := by
  let U0 : G2PowSubmod 0 := g2IrredSubmod (0, 0)
  have hU0 : IsHWIrred 0 (0, 0) U0 := g2IrredSubmod_isHWIrred (0, 0)
  have hp0 : g2PieriWeights (0, 0) = {(1, 0)} := by
    rw [g2PieriWeights_eq]; decide
  have hV1 : IsHWIrred 1 (1, 0) ((submodTensorV U0).isotypic (1, 0)) :=
    submodTensorV_isotypic_irred_of_mem hU0 (by rw [hp0]; simp)
  have hproj := submodTensorV_proj_eq_sum_pieri hU0
  have hU0_proj : U0.proj = G2LusModHom.id g2RatParam 0 := g2IrredSubmod_zero_proj
  rw [hp0, Finset.sum_singleton, hU0_proj,
    G2LusModHom.tensor_id_id g2RatParam 0 1] at hproj
  have htw := twist_comp_proj_of_isHWIrred hV1
  rw [← hproj, G2LusModHom.comp_id] at htw
  change twistPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero 1 =
      (g2RatParam : RatFunc ℂ) ^ g2TwistExp (1, 0) • G2LusModHom.id g2RatParam 1 at htw
  rwa [g2TwistExp_fund] at htw

lemma sum_pieri_g2WeylDim (μ : ℕ × ℕ) :
    ∑ ν ∈ g2PieriWeights μ, g2WeylDim ν =
      g2Char1 (g2RatParam : RatFunc ℂ) (0, 0) * g2WeylDim μ := by
  let U := g2IrredSubmod μ
  have hU : IsHWIrred (g2LenNat μ) μ U := g2IrredSubmod_isHWIrred μ
  have hsum := congrArg (fun L : G2LusModHom g2RatParam _ _ ↦ powLeftTrace g2RatParam L.toFun)
    (submodTensorV_proj_eq_sum_pieri hU)
  rw [powLeftTrace_tensor, powLeftTrace_id_one, powLeftTrace_sum] at hsum
  have hterm : ∀ ν ∈ g2PieriWeights μ,
      powLeftTrace g2RatParam ((submodTensorV U).isotypic ν).proj.toFun = g2WeylDim ν :=
    fun ν hν ↦ powLeftTrace_eq_of_isHWIrred
      (submodTensorV_isotypic_irred_of_mem hU hν) (g2IrredSubmod_isHWIrred ν)
  rw [Finset.sum_congr rfl hterm] at hsum
  rw [← hsum, mul_comm]; rfl

private lemma comp_sum_left {F : Type*} [Field F] {v : Fˣ} {m n k : ℕ} {ι : Type*}
    (g : G2LusModHom v n k) (s : Finset ι) (f : ι → G2LusModHom v m n) :
    g.comp (∑ i ∈ s, f i) = ∑ i ∈ s, g.comp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply G2LusModHom.ext; refine LinearMap.ext fun x ↦ ?_
    simp [G2LusModHom.comp_toFun]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : g.comp (f a + ∑ i ∈ s, f i) = g.comp (f a) + g.comp (∑ i ∈ s, f i) := by
      apply G2LusModHom.ext; refine LinearMap.ext fun x ↦ ?_
      change g.toFun ((f a).toFun x + (∑ i ∈ s, f i).toFun x) = _
      rw [map_add]; rfl
    rw [hadd, ih]

lemma sum_pieri_twist_g2WeylDim (μ : ℕ × ℕ) :
    ∑ ν ∈ g2PieriWeights μ,
      (g2RatParam : RatFunc ℂ) ^
        (g2TwistExp ((ν.1 : ℤ), (ν.2 : ℤ)) - g2TwistExp ((μ.1 : ℤ), (μ.2 : ℤ)) - 12) *
        g2WeylDim ν =
      g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) * g2WeylDim μ := by
  let C := G2PowCat g2RatParam g2RatParam_valid g2RatParam_sq_add_one_ne_zero
  let U := g2IrredSubmod μ
  let m := g2LenNat μ
  have hU : IsHWIrred m μ U := g2IrredSubmod_isHWIrred μ
  let θm := twistPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero m
  let θ1 := twistPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero 1
  let θm1 := twistPowHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero (m + 1)
  have hbal : θm1 =
      (braidLusHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero 1 m).comp
        ((braidLusHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero m 1).comp
          (θm.tensor θ1)) := by
    let _ : BalancedCategory C := balancedOfBraidedPivotal C
    have h := BalancedCategory.twist_tensor (⟨m⟩ : C) (⟨1⟩ : C)
    exact h.trans (G2LusModHom.comp_assoc _ _ _)
  have hten : (θm.tensor θ1).comp (U.proj.tensor (G2LusModHom.id g2RatParam 1)) =
      (g2RatParam : RatFunc ℂ) ^ (g2TwistExp ((μ.1 : ℤ), (μ.2 : ℤ)) + 12) •
        (U.proj.tensor (G2LusModHom.id g2RatParam 1)) := by
    have htcomp : (θm.tensor θ1).comp (U.proj.tensor (G2LusModHom.id g2RatParam 1)) =
        (θm.comp U.proj).tensor (θ1.comp (G2LusModHom.id g2RatParam 1)) :=
      G2LusModHom.tensor_comp_tensor U.proj (G2LusModHom.id g2RatParam 1) θm θ1
    rw [htcomp]
    dsimp only [θm, θ1]
    rw [twist_comp_proj_of_isHWIrred hU, G2LusModHom.comp_id, twistPowHom_one_rat]
    apply G2LusModHom.ext; refine LinearMap.ext fun x ↦ ?_
    change permLin (g2SplitEquiv m 1).symm
        (kronMap ((g2RatParam : RatFunc ℂ) ^ g2TwistExp ((μ.1 : ℤ), (μ.2 : ℤ)) • U.proj.toFun)
          ((g2RatParam : RatFunc ℂ) ^ (12 : ℤ) • (G2LusModHom.id g2RatParam 1).toFun)
          (permLin (g2SplitEquiv m 1) x)) =
      ((g2RatParam : RatFunc ℂ) ^ (g2TwistExp ((μ.1 : ℤ), (μ.2 : ℤ)) + 12)) •
        permLin (g2SplitEquiv m 1).symm
          (kronMap U.proj.toFun (G2LusModHom.id g2RatParam 1).toFun
            (permLin (g2SplitEquiv m 1) x))
    rw [kronMap_smul_left, kronMap_smul_right, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, map_smul, smul_smul, ← zpow_add₀ g2RatParam.ne_zero]
  have hRHS_hom : θm1.comp (U.proj.tensor (G2LusModHom.id g2RatParam 1)) =
      (g2RatParam : RatFunc ℂ) ^ (g2TwistExp ((μ.1 : ℤ), (μ.2 : ℤ)) + 12) •
        ((braidLusHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero 1 m).comp
          ((braidLusHom g2RatParam_valid g2RatParam_sq_add_one_ne_zero m 1).comp
            (U.proj.tensor (G2LusModHom.id g2RatParam 1)))) := by
    rw [hbal, G2LusModHom.comp_assoc, G2LusModHom.comp_assoc, hten]
    apply G2LusModHom.ext; refine LinearMap.ext fun x ↦ ?_
    simp [G2LusModHom.comp_toFun, G2LusModHom.smul_toFun, map_smul]
  have hLHS_hom : θm1.comp (U.proj.tensor (G2LusModHom.id g2RatParam 1)) =
      ∑ ν ∈ g2PieriWeights μ,
        (g2RatParam : RatFunc ℂ) ^ g2TwistExp ((ν.1 : ℤ), (ν.2 : ℤ)) •
          ((submodTensorV U).isotypic ν).proj := by
    rw [submodTensorV_proj_eq_sum_pieri hU, comp_sum_left]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hV : IsHWIrred (m + 1) ν ((submodTensorV U).isotypic ν) :=
      submodTensorV_isotypic_irred_of_mem hU hν
    have htw := twist_comp_proj_of_isHWIrred hV
    exact htw.symm.symm
  have htr := congrArg (fun L : G2LusModHom g2RatParam (m + 1) (m + 1) ↦
      powLeftTrace g2RatParam L.toFun) (hLHS_hom.symm.trans hRHS_hom)
  rw [powLeftTrace_sum] at htr
  have hL : ∀ ν ∈ g2PieriWeights μ,
      powLeftTrace g2RatParam
        ((g2RatParam : RatFunc ℂ) ^ g2TwistExp ((ν.1 : ℤ), (ν.2 : ℤ)) •
          ((submodTensorV U).isotypic ν).proj).toFun =
      (g2RatParam : RatFunc ℂ) ^ g2TwistExp ((ν.1 : ℤ), (ν.2 : ℤ)) * g2WeylDim ν := by
    intro ν hν
    rw [G2LusModHom.smul_toFun, powLeftTrace_smul]
    congr 1
    exact powLeftTrace_eq_of_isHWIrred
      (submodTensorV_isotypic_irred_of_mem hU hν) (g2IrredSubmod_isHWIrred ν)
  rw [Finset.sum_congr rfl hL] at htr
  rw [G2LusModHom.smul_toFun, powLeftTrace_smul] at htr
  change ∑ ν ∈ g2PieriWeights μ, _ =
      (g2RatParam : RatFunc ℂ) ^ (g2TwistExp ((μ.1 : ℤ), (μ.2 : ℤ)) + 12) *
        hopfLinkPow (hv := g2RatParam_valid) (hv2 := g2RatParam_sq_add_one_ne_zero)
          U.proj (G2LusModHom.id g2RatParam 1) at htr
  rw [hopfLinkPow_symm, hopfLinkPow_id_one_right hU] at htr
  have hmul := congrArg
    ((g2RatParam : RatFunc ℂ) ^ (-(g2TwistExp ((μ.1 : ℤ), (μ.2 : ℤ)) + 12)) * ·) htr
  rw [Finset.mul_sum, ← mul_assoc, ← zpow_add₀ g2RatParam.ne_zero, neg_add_cancel,
    zpow_zero, one_mul] at hmul
  change _ = g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ)) * g2WeylDim μ at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← mul_assoc, ← zpow_add₀ g2RatParam.ne_zero]
  congr 2; ring

private lemma pieri_len_le_of_ne_zero {μ ν : ℕ × ℕ} (hμ0 : μ.1 = 0)
    (hν : ν ∈ g2PieriWeights μ) (hne : ν ≠ (1, μ.2)) :
    g2LenNat ν ≤ g2LenNat μ := by
  rw [g2PieriWeights_eq] at hν
  simp only [hμ0, show ¬ (1 ≤ 0) by decide, show ¬ (2 ≤ 0) by decide, ↓reduceIte,
    Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hν
  rcases hν with rfl | h2
  · exact (hne rfl).elim
  · split_ifs at h2 with hb
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl <;> (simp only [g2LenNat_eq]; omega)
    · exact (Finset.notMem_empty _ h2).elim

private lemma pieri_len_le_of_ne_pos {μ ν : ℕ × ℕ} (hμ1 : 1 ≤ μ.1)
    (hν : ν ∈ g2PieriWeights μ)
    (hne1 : ν ≠ (μ.1 + 1, μ.2)) (hne2 : ν ≠ (μ.1 - 1, μ.2 + 1)) :
    g2LenNat ν ≤ g2LenNat μ := by
  rw [g2PieriWeights_eq] at hν
  simp only [hμ1, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hν
  rcases hν with ((rfl | (rfl | rfl | rfl)) | h2) | h3
  · exact (hne1 rfl).elim
  · exact (hne2 rfl).elim
  · exact le_rfl
  · simp only [g2LenNat_eq]; omega
  · split_ifs at h2 with h2a
    · simp only [Finset.mem_singleton] at h2; subst h2; simp only [g2LenNat_eq]; omega
    · exact (Finset.notMem_empty _ h2).elim
  · split_ifs at h3 with h2b
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl <;> (simp only [g2LenNat_eq]; omega)
    · exact (Finset.notMem_empty _ h3).elim

private lemma g2TwistExp_pieri_diff_ne (a b : ℕ) (ha : 1 ≤ a) :
    g2TwistExp ((((a - 1 : ℕ) : ℤ), ((b + 1 : ℕ) : ℤ))) ≠
      g2TwistExp ((((a + 1 : ℕ) : ℤ), (b : ℤ))) := by
  have hs : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
  intro h
  simp only [g2TwistExp_def, g2WeightForm3_eq, hs, Nat.cast_add, Nat.cast_one,
    Prod.fst_add, Prod.snd_add] at h
  linarith

/-- **Generic Weyl Dimension Formula**: for every dominant weight `μ : ℕ × ℕ`,
`g2WeylDim μ * g2WeylNum (1, 1) (1, 1) = g2WeylNum (μ + ρ) (1, 1)`. -/
theorem g2WeylDim_eq (μ : ℕ × ℕ) :
    g2WeylDim μ * g2WeylNum (1, 1) (1, 1) =
      g2WeylNum ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1) (1, 1) := by
  let e : ℕ × ℕ → RatFunc ℂ := fun ν ↦
    g2WeylDim ν * g2WeylNum (1, 1) (1, 1) -
      g2WeylNum ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1) (1, 1)
  have he_unw (η : ℕ × ℕ) :
      ∑ ν ∈ g2PieriWeights η, e ν = g2Char1 (g2RatParam : RatFunc ℂ) (0, 0) * e η := by
    simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_pieri_g2WeylDim,
      sum_pieri_g2WeylNum]
    ring
  have he_wt (η : ℕ × ℕ) :
      ∑ ν ∈ g2PieriWeights η,
        (g2RatParam : RatFunc ℂ) ^
          (g2TwistExp ((ν.1 : ℤ), (ν.2 : ℤ)) - g2TwistExp ((η.1 : ℤ), (η.2 : ℤ)) - 12) * e ν =
        g2Char1 (g2RatParam : RatFunc ℂ) ((η.1 : ℤ), (η.2 : ℤ)) * e η := by
    have hmul : ∀ ν : ℕ × ℕ,
        (g2RatParam : RatFunc ℂ) ^
          (g2TwistExp ((ν.1 : ℤ), (ν.2 : ℤ)) - g2TwistExp ((η.1 : ℤ), (η.2 : ℤ)) - 12) * e ν =
        ((g2RatParam : RatFunc ℂ) ^
          (g2TwistExp ((ν.1 : ℤ), (ν.2 : ℤ)) - g2TwistExp ((η.1 : ℤ), (η.2 : ℤ)) - 12) *
            g2WeylDim ν) * g2WeylNum (1, 1) (1, 1) -
          (g2RatParam : RatFunc ℂ) ^
            (g2TwistExp ((ν.1 : ℤ), (ν.2 : ℤ)) - g2TwistExp ((η.1 : ℤ), (η.2 : ℤ)) - 12) *
              g2WeylNum ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1) (1, 1) := fun ν ↦ by
      dsimp only [e]; ring
    simp_rw [hmul]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_pieri_twist_g2WeylDim,
      sum_pieri_twist_g2WeylNum]
    dsimp only [e]; ring
  have hmain : ∀ L : ℕ, ∀ ν : ℕ × ℕ, g2LenNat ν ≤ L → e ν = 0 := by
    intro L
    induction L with
    | zero =>
      intro ν hν
      have h0 : ν = (0, 0) := by
        simp only [g2LenNat_eq] at hν
        exact Prod.ext (by omega) (by omega)
      subst h0
      simp [e]
    | succ L ih =>
      have hpair : ∀ (a b : ℕ), 1 ≤ a → a + 2 * b = L →
          e (a + 1, b) = 0 ∧ e (a - 1, b + 1) = 0 := by
        intro a b ha hlen
        let η : ℕ × ℕ := (a, b)
        have hηL : g2LenNat η ≤ L := by rw [g2LenNat_eq]; dsimp only [η]; omega
        have heη : e η = 0 := ih η hηL
        let ν₁ : ℕ × ℕ := (a + 1, b)
        let ν₂ : ℕ × ℕ := (a - 1, b + 1)
        have h1mem : ν₁ ∈ g2PieriWeights η := by rw [g2PieriWeights_eq]; simp [ν₁, η]
        have h2mem : ν₂ ∈ g2PieriWeights η := by rw [g2PieriWeights_eq]; simp [ν₂, η, ha]
        have h12 : ν₁ ≠ ν₂ := by
          intro h; have h1 := congrArg _root_.Prod.fst h; dsimp [ν₁, ν₂] at h1; omega
        have hsum1 : e ν₁ + e ν₂ = 0 := by
          have hu := he_unw η
          rw [heη, mul_zero] at hu
          have hsub : ∑ ν ∈ g2PieriWeights η, e ν = e ν₁ + e ν₂ := by
            rw [← Finset.add_sum_erase _ _ h1mem]
            have h2er : ν₂ ∈ (g2PieriWeights η).erase ν₁ :=
              Finset.mem_erase.mpr ⟨h12.symm, h2mem⟩
            rw [← Finset.add_sum_erase _ _ h2er]
            have hrest : ∑ ν ∈ ((g2PieriWeights η).erase ν₁).erase ν₂, e ν = 0 := by
              refine Finset.sum_eq_zero fun ν hν ↦ ?_
              have hne2 : ν ≠ ν₂ := (Finset.mem_erase.mp hν).1
              have hmem1 := (Finset.mem_erase.mp hν).2
              have hne1 : ν ≠ ν₁ := (Finset.mem_erase.mp hmem1).1
              have hmem := (Finset.mem_erase.mp hmem1).2
              have hle := pieri_len_le_of_ne_pos ha hmem hne1 hne2
              exact ih ν (le_trans hle hηL)
            rw [hrest, add_zero]
          rw [← hsub, hu]
        let c₁ : RatFunc ℂ := (g2RatParam : RatFunc ℂ) ^
          (g2TwistExp ((ν₁.1 : ℤ), (ν₁.2 : ℤ)) - g2TwistExp ((η.1 : ℤ), (η.2 : ℤ)) - 12)
        let c₂ : RatFunc ℂ := (g2RatParam : RatFunc ℂ) ^
          (g2TwistExp ((ν₂.1 : ℤ), (ν₂.2 : ℤ)) - g2TwistExp ((η.1 : ℤ), (η.2 : ℤ)) - 12)
        have hsum2 : c₁ * e ν₁ + c₂ * e ν₂ = 0 := by
          have hw := he_wt η
          rw [heη, mul_zero] at hw
          have hsub : ∑ ν ∈ g2PieriWeights η,
              (g2RatParam : RatFunc ℂ) ^
                (g2TwistExp ((ν.1 : ℤ), (ν.2 : ℤ)) - g2TwistExp ((η.1 : ℤ), (η.2 : ℤ)) - 12) *
                  e ν =
              c₁ * e ν₁ + c₂ * e ν₂ := by
            rw [← Finset.add_sum_erase _ _ h1mem]
            have h2er : ν₂ ∈ (g2PieriWeights η).erase ν₁ :=
              Finset.mem_erase.mpr ⟨h12.symm, h2mem⟩
            rw [← Finset.add_sum_erase _ _ h2er]
            have hrest : ∑ ν ∈ ((g2PieriWeights η).erase ν₁).erase ν₂,
                (g2RatParam : RatFunc ℂ) ^
                  (g2TwistExp ((ν.1 : ℤ), (ν.2 : ℤ)) - g2TwistExp ((η.1 : ℤ), (η.2 : ℤ)) - 12) *
                    e ν = 0 := by
              refine Finset.sum_eq_zero fun ν hν ↦ ?_
              have hne2 : ν ≠ ν₂ := (Finset.mem_erase.mp hν).1
              have hmem1 := (Finset.mem_erase.mp hν).2
              have hne1 : ν ≠ ν₁ := (Finset.mem_erase.mp hmem1).1
              have hmem := (Finset.mem_erase.mp hmem1).2
              have hle := pieri_len_le_of_ne_pos ha hmem hne1 hne2
              rw [ih ν (le_trans hle hηL), mul_zero]
            rw [hrest, add_zero]
          rw [← hsub, hw]
        have hcdiff : c₂ - c₁ ≠ 0 := by
          intro h0
          have heq : c₂ = c₁ := sub_eq_zero.mp h0
          have hdiv : (g2RatParam : RatFunc ℂ) ^
              (g2TwistExp ((ν₂.1 : ℤ), (ν₂.2 : ℤ)) - g2TwistExp ((ν₁.1 : ℤ), (ν₁.2 : ℤ))) = 1 := by
            have hd := congrArg (· * c₁⁻¹) heq
            rw [mul_inv_cancel₀ (zpow_ne_zero _ g2RatParam.ne_zero)] at hd
            dsimp only [c₁, c₂] at hd
            rw [← zpow_neg, ← zpow_add₀ g2RatParam.ne_zero] at hd
            convert hd using 2; ring
          exact g2RatParam_zpow_ne_one
            (sub_ne_zero.mpr (g2TwistExp_pieri_diff_ne a b ha)) hdiv
        have he2 : e ν₂ = 0 := by
          have hprod : (c₂ - c₁) * e ν₂ = 0 := by linear_combination hsum2 - c₁ * hsum1
          exact (mul_eq_zero.mp hprod).resolve_left hcdiff
        have he1 : e ν₁ = 0 := by linear_combination hsum1 - he2
        exact ⟨he1, he2⟩
      intro ν hν
      by_cases hle : g2LenNat ν ≤ L
      · exact ih ν hle
      · have heq : g2LenNat ν = L + 1 := by omega
        rcases ν with ⟨c, d⟩
        simp only [g2LenNat_eq] at heq
        by_cases hc0 : c = 0
        · subst hc0
          have hd1 : 1 ≤ d := by omega
          have h := (hpair 1 (d - 1) le_rfl (by omega)).2
          have hsub : (1 - 1, d - 1 + 1) = (0, d) := Prod.ext rfl (by omega)
          rw [hsub] at h; exact h
        · by_cases hc1 : c = 1
          · subst hc1
            let η : ℕ × ℕ := (0, d)
            have hηL : g2LenNat η ≤ L := by rw [g2LenNat_eq]; dsimp only [η]; omega
            have heη : e η = 0 := ih η hηL
            have hmem : (1, d) ∈ g2PieriWeights η := by rw [g2PieriWeights_eq]; simp [η]
            have hu := he_unw η
            rw [heη, mul_zero, ← Finset.add_sum_erase _ _ hmem] at hu
            have hrest : ∑ ν' ∈ (g2PieriWeights η).erase (1, d), e ν' = 0 := by
              refine Finset.sum_eq_zero fun ν' hν' ↦ ?_
              have hle' := pieri_len_le_of_ne_zero rfl
                (Finset.mem_erase.mp hν').2 (Finset.mem_erase.mp hν').1
              exact ih ν' (le_trans hle' hηL)
            rw [hrest, add_zero] at hu
            exact hu
          · have hc2 : 2 ≤ c := by omega
            have h := (hpair (c - 1) d (by omega) (by omega)).1
            have hsub : (c - 1 + 1, d) = (c, d) := Prod.ext (by omega) rfl
            rw [hsub] at h; exact h
  exact sub_eq_zero.mp (hmain (g2LenNat μ) μ le_rfl)

/-! ### 3. Weight Multiplicities and Weyl Invariance via `lusWeylT` -/

/-- Dimension of the `ν`-weight space of the canonical irreducible `g2IrredSubmod γ`. -/
noncomputable def g2IrredWtMult (γ : ℕ × ℕ) (ν : ℤ × ℤ) : ℕ :=
  Module.finrank (RatFunc ℂ)
    (LinearMap.range (g2WtProj (g2LenNat γ) ν ∘ₗ (g2IrredSubmod γ).proj.toFun))

private lemma g2WtProj_idemp {F : Type*} [Field F] (n : ℕ) (ν : ℤ × ℤ) :
    g2WtProj (F := F) n ν ∘ₗ g2WtProj n ν = g2WtProj n ν := by
  refine LinearMap.ext fun x ↦ funext fun p ↦ ?_
  simp only [LinearMap.comp_apply, g2WtProj_apply]
  split_ifs <;> rfl

private lemma g2WtProj_comp_proj_idemp (γ : ℕ × ℕ) (ν : ℤ × ℤ) :
    IsIdempotentElem (g2WtProj (g2LenNat γ) ν ∘ₗ (g2IrredSubmod γ).proj.toFun) := by
  change (g2WtProj (g2LenNat γ) ν ∘ₗ (g2IrredSubmod γ).proj.toFun) ∘ₗ
      (g2WtProj (g2LenNat γ) ν ∘ₗ (g2IrredSubmod γ).proj.toFun) =
    g2WtProj (g2LenNat γ) ν ∘ₗ (g2IrredSubmod γ).proj.toFun
  have hcomm : (g2IrredSubmod γ).proj.toFun ∘ₗ g2WtProj (g2LenNat γ) ν =
      g2WtProj (g2LenNat γ) ν ∘ₗ (g2IrredSubmod γ).proj.toFun :=
    (g2IrredSubmod γ).proj.map_wtProj ν
  have hid : (g2IrredSubmod γ).proj.toFun ∘ₗ (g2IrredSubmod γ).proj.toFun =
      (g2IrredSubmod γ).proj.toFun :=
    congrArg G2LusModHom.toFun (g2IrredSubmod γ).proj_comp_proj
  refine LinearMap.ext fun x ↦ ?_
  have h1 := LinearMap.congr_fun hcomm ((g2IrredSubmod γ).proj.toFun x)
  have h2 := LinearMap.congr_fun (g2WtProj_idemp (g2LenNat γ) ν)
    ((g2IrredSubmod γ).proj.toFun ((g2IrredSubmod γ).proj.toFun x))
  have h3 := LinearMap.congr_fun hid x
  simp only [LinearMap.comp_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

private lemma linearMap_trace_eq_sum_single {F : Type*} [Field F] {n : ℕ}
    (L : Module.End F (g2FundPowIdx n → F)) :
    LinearMap.trace F (g2FundPowIdx n → F) L =
      ∑ a : g2FundPowIdx n, L (Pi.single a 1) a := by
  rw [LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (g2FundPowIdx n)) L]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [LinearMap.toMatrix_apply, Pi.basisFun_apply]
  change (Pi.basisFun F (g2FundPowIdx n)).repr (L (Pi.single a 1)) a = _
  rfl

lemma sum_proj_diag_wt_eq_wtMult (γ : ℕ × ℕ) (ν : ℤ × ℤ) :
    (∑ a : g2FundPowIdx (g2LenNat γ),
      if g2PowWt a = ν then (g2IrredSubmod γ).proj.toFun (Pi.single a 1) a else 0) =
    (g2IrredWtMult γ ν : RatFunc ℂ) := by
  let e := g2WtProj (g2LenNat γ) ν ∘ₗ (g2IrredSubmod γ).proj.toFun
  have htr : LinearMap.trace (RatFunc ℂ) (g2FundPowIdx (g2LenNat γ) → RatFunc ℂ) e =
      (g2IrredWtMult γ ν : RatFunc ℂ) :=
    (LinearMap.IsIdempotentElem.isProj_range _ (g2WtProj_comp_proj_idemp γ ν)).trace
  rw [linearMap_trace_eq_sum_single] at htr
  rw [← htr]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [e, LinearMap.comp_apply, g2WtProj_apply]

private lemma g2SimpleRefl_invol (i : Fin 2) (μ : ℤ × ℤ) :
    g2SimpleRefl i (g2SimpleRefl i μ) = μ := by
  fin_cases i <;> refine Prod.ext ?_ ?_ <;>
    simp [g2SimpleRefl_zero, g2SimpleRefl_one]

private lemma g2WtProj_comp_lusWeylT {F : Type*} [Field F] (v : Fˣ) (n : ℕ)
    (i : Fin 2) (ν : ℤ × ℤ) :
    g2WtProj n (g2SimpleRefl i ν) ∘ₗ lusWeylT v n i =
      lusWeylT v n i ∘ₗ g2WtProj n ν := by
  refine linMap_ext_single (ι := g2FundPowIdx n) (κ := g2FundPowIdx n) fun p q ↦ ?_
  simp only [LinearMap.comp_apply, g2WtProj_apply]
  have hp : g2WtProj (F := F) n ν (Pi.single p 1) =
      if g2PowWt p = ν then Pi.single p 1 else 0 := by
    funext r
    simp only [g2WtProj_apply]
    by_cases hr : r = p
    · subst hr; split_ifs <;> simp
    · simp [Pi.single_eq_of_ne hr]
      split_ifs <;> simp [Pi.single_eq_of_ne hr]
  rw [hp]
  by_cases ht : lusWeylT v n i (Pi.single p 1) q = 0
  · split_ifs <;> simp [ht]
  · have hwt : g2PowWt q = g2SimpleRefl i (g2PowWt p) := lusWeylT_wt v n i p q ht
    have hiff : g2PowWt q = g2SimpleRefl i ν ↔ g2PowWt p = ν := by
      rw [hwt]
      constructor
      · intro h
        have := congrArg (g2SimpleRefl i) h
        simpa [g2SimpleRefl_invol] using this
      · intro h; rw [h]
    by_cases h : g2PowWt p = ν
    · simp [h, hiff.mpr h]
    · have h' : g2PowWt q ≠ g2SimpleRefl i ν := fun hc ↦ h (hiff.mp hc)
      simp [h, h']

lemma g2IrredWtMult_simpleRefl (γ : ℕ × ℕ) (i : Fin 2) (ν : ℤ × ℤ) :
    g2IrredWtMult γ (g2SimpleRefl i ν) = g2IrredWtMult γ ν := by
  let m := g2LenNat γ
  let p := (g2IrredSubmod γ).proj
  let T := lusWeylT g2RatParam m i
  let Tinv := lusWeylTInv g2RatParam m i
  have hT_inv : T ∘ₗ Tinv = LinearMap.id := lusWeylT_comp_lusWeylTInv g2RatParam m i
  have hinv_T : Tinv ∘ₗ T = LinearMap.id := lusWeylTInv_comp_lusWeylT g2RatParam m i
  have hcomm : T ∘ₗ p.toFun = p.toFun ∘ₗ T := lusWeylT_comm_of_lusModHom p i
  have hconj : g2WtProj m (g2SimpleRefl i ν) ∘ₗ p.toFun =
      T ∘ₗ (g2WtProj m ν ∘ₗ p.toFun) ∘ₗ Tinv := by
    calc g2WtProj m (g2SimpleRefl i ν) ∘ₗ p.toFun
        = (g2WtProj m (g2SimpleRefl i ν) ∘ₗ p.toFun) ∘ₗ (T ∘ₗ Tinv) := by
            rw [hT_inv, LinearMap.comp_id]
      _ = (g2WtProj m (g2SimpleRefl i ν) ∘ₗ (p.toFun ∘ₗ T)) ∘ₗ Tinv := by
            simp only [LinearMap.comp_assoc]
      _ = (g2WtProj m (g2SimpleRefl i ν) ∘ₗ (T ∘ₗ p.toFun)) ∘ₗ Tinv := by rw [← hcomm]
      _ = ((g2WtProj m (g2SimpleRefl i ν) ∘ₗ T) ∘ₗ p.toFun) ∘ₗ Tinv := by
            simp only [LinearMap.comp_assoc]
      _ = ((T ∘ₗ g2WtProj m ν) ∘ₗ p.toFun) ∘ₗ Tinv := by rw [g2WtProj_comp_lusWeylT]
      _ = T ∘ₗ (g2WtProj m ν ∘ₗ p.toFun) ∘ₗ Tinv := by simp only [LinearMap.comp_assoc]
  have htr : LinearMap.trace (RatFunc ℂ) (g2FundPowIdx m → RatFunc ℂ)
        (g2WtProj m (g2SimpleRefl i ν) ∘ₗ p.toFun) =
      LinearMap.trace (RatFunc ℂ) (g2FundPowIdx m → RatFunc ℂ)
        (g2WtProj m ν ∘ₗ p.toFun) := by
    rw [hconj]
    have hm1 := LinearMap.trace_mul_comm (R := RatFunc ℂ) (M := g2FundPowIdx m → RatFunc ℂ)
      T ((g2WtProj m ν ∘ₗ p.toFun) * Tinv)
    change LinearMap.trace (RatFunc ℂ) _ (T * ((g2WtProj m ν ∘ₗ p.toFun) * Tinv)) = _
    rw [hm1, mul_assoc]
    have hmul : Tinv * T = 1 := hinv_T
    rw [hmul, mul_one]
  rw [(LinearMap.IsIdempotentElem.isProj_range _
      (g2WtProj_comp_proj_idemp γ (g2SimpleRefl i ν))).trace,
    (LinearMap.IsIdempotentElem.isProj_range _ (g2WtProj_comp_proj_idemp γ ν)).trace] at htr
  exact Nat.cast_injective htr

lemma g2IrredWtMult_weylOrbit (γ : ℕ × ℕ) (w : Fin 12) (ν : ℤ × ℤ) :
    g2IrredWtMult γ (g2WeylOrbit w ν) = g2IrredWtMult γ ν :=
  g2WeylOrbit_inv_invariant (g2IrredWtMult γ)
    (g2IrredWtMult_simpleRefl γ 0) (g2IrredWtMult_simpleRefl γ 1) w ν

lemma g2IrredWtMult_self (γ : ℕ × ℕ) :
    g2IrredWtMult γ ((γ.1 : ℤ), (γ.2 : ℤ)) = 1 := by
  let U := g2IrredSubmod γ
  let m := g2LenNat γ
  have hU : IsHWIrred m γ U := g2IrredSubmod_isHWIrred γ
  obtain ⟨_, x, hxU, hx0, hxSing⟩ := g2IrredSubmod_isHWIrred γ
  have hrange : LinearMap.range (g2WtProj m ((γ.1 : ℤ), (γ.2 : ℤ)) ∘ₗ U.proj.toFun) =
      Submodule.span (RatFunc ℂ) {x} := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨z, rfl⟩
      have hcomm : g2WtProj m ((γ.1 : ℤ), (γ.2 : ℤ)) (U.proj.toFun z) =
          U.proj.toFun (g2WtProj m ((γ.1 : ℤ), (γ.2 : ℤ)) z) :=
        congrArg (fun L ↦ L z) (U.proj.map_wtProj ((γ.1 : ℤ), (γ.2 : ℤ))).symm
      have hyU : (g2WtProj m ((γ.1 : ℤ), (γ.2 : ℤ)) ∘ₗ U.proj.toFun) z ∈ U.toSubmodule := by
        rw [LinearMap.comp_apply, hcomm]; exact U.proj_mem _
      have hyw : ∀ p, (g2WtProj m ((γ.1 : ℤ), (γ.2 : ℤ)) ∘ₗ U.proj.toFun) z p ≠ 0 →
          g2PowWt p = ((γ.1 : ℤ), (γ.2 : ℤ)) := by
        intro p hp
        simp only [LinearMap.comp_apply, g2WtProj_apply] at hp
        by_contra hne; simp [hne] at hp
      obtain ⟨c, hc⟩ := isHWIrred_hw_unique hU hxU hx0 hxSing hyU hyw
      rw [hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨x, ?_⟩
      rw [LinearMap.comp_apply, U.proj_apply_mem hxU]
      funext p
      simp only [g2WtProj_apply]
      by_cases hxp : x p = 0
      · simp [hxp]
      · simp [hxSing.1 p hxp]
  rw [g2IrredWtMult, hrange, finrank_span_singleton hx0]

lemma g2IrredWtMult_height_le {γ : ℕ × ℕ} {ν : ℤ × ℤ}
    (hne : g2IrredWtMult γ ν ≠ 0) :
    g2Height ν ≤ g2Height ((γ.1 : ℤ), (γ.2 : ℤ)) ∧
      (g2Height ν = g2Height ((γ.1 : ℤ), (γ.2 : ℤ)) → ν = ((γ.1 : ℤ), (γ.2 : ℤ))) := by
  let U := g2IrredSubmod γ
  let m := g2LenNat γ
  have hU : IsHWIrred m γ U := g2IrredSubmod_isHWIrred γ
  have hnbot : LinearMap.range (g2WtProj m ν ∘ₗ U.proj.toFun) ≠ ⊥ := by
    intro hbot; apply hne; rw [g2IrredWtMult, hbot, finrank_bot]
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnbot
  obtain ⟨z, rfl⟩ := hy
  have hcomm : g2WtProj m ν (U.proj.toFun z) = U.proj.toFun (g2WtProj m ν z) :=
    congrArg (fun L ↦ L z) (U.proj.map_wtProj ν).symm
  have hyU : (g2WtProj m ν ∘ₗ U.proj.toFun) z ∈ U.toSubmodule := by
    rw [LinearMap.comp_apply, hcomm]; exact U.proj_mem _
  have hex : ∃ p, (g2WtProj m ν ∘ₗ U.proj.toFun) z p ≠ 0 := by
    by_contra hall; push Not at hall; exact hy0 (funext hall)
  obtain ⟨p, hp⟩ := hex
  have hwt : g2PowWt p = ν := by
    simp only [LinearMap.comp_apply, g2WtProj_apply] at hp
    by_contra h; simp [h] at hp
  have hbd := isHWIrred_wt_le hU hyU p hp
  rw [hwt] at hbd
  exact ⟨hbd.1, hbd.2.1⟩

lemma g2IrredWtMult_eq_zero_of_not_mem_wts (γ : ℕ × ℕ) {ν : ℤ × ℤ}
    (h : ∀ a : g2FundPowIdx (g2LenNat γ), g2PowWt a ≠ ν) :
    g2IrredWtMult γ ν = 0 := by
  have hzero : g2WtProj (F := RatFunc ℂ) (g2LenNat γ) ν ∘ₗ (g2IrredSubmod γ).proj.toFun = 0 := by
    refine LinearMap.ext fun x ↦ funext fun a ↦ ?_
    simp [g2WtProj_apply, h a]
  rw [g2IrredWtMult, hzero, LinearMap.range_zero, finrank_bot]

/-! ### 4. Generic Weyl Character and Hopf Link Formula -/

/-- `W(G₂)`-closed finite set of weights supporting `g2IrredSubmod γ`. -/
def g2OrbitSupport (γ : ℕ × ℕ) : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (Fin 12)).biUnion fun σ ↦
    (Finset.univ : Finset (g2FundPowIdx (g2LenNat γ))).image fun a ↦
      g2WeylOrbit σ (g2PowWt a)

private lemma mem_g2OrbitSupport_of_ne_zero {γ : ℕ × ℕ} {ν : ℤ × ℤ}
    (h : g2IrredWtMult γ ν ≠ 0) : ν ∈ g2OrbitSupport γ := by
  by_contra hnot
  apply h
  refine g2IrredWtMult_eq_zero_of_not_mem_wts γ fun a ha ↦ hnot ?_
  rw [g2OrbitSupport, Finset.mem_biUnion]
  refine ⟨0, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩⟩
  rw [g2WeylOrbit_zero, ha]

private lemma g2OrbitSupport_weylOrbit (γ : ℕ × ℕ) (w : Fin 12) {ν : ℤ × ℤ}
    (h : ν ∈ g2OrbitSupport γ) : g2WeylOrbit w ν ∈ g2OrbitSupport γ := by
  rw [g2OrbitSupport, Finset.mem_biUnion] at h ⊢
  obtain ⟨σ, _, ha⟩ := h
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
  refine ⟨g2WeylMul w σ, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩⟩
  rw [g2WeylOrbit_mul]

/-- Formal character of `g2IrredSubmod γ` evaluated along `w : ℤ × ℤ` as an integral Laurent
polynomial in `ℤ[T; T⁻¹]`. -/
noncomputable def g2CharPoly (γ : ℕ × ℕ) (w : ℤ × ℤ) : ℤ[T;T⁻¹] :=
  ∑ ν ∈ g2OrbitSupport γ,
    LaurentPolynomial.C (g2IrredWtMult γ ν : ℤ) *
      LaurentPolynomial.T (2 * g2WeightForm3 w ν)

lemma g2HomChar_irred_eq_laurentEval (γ : ℕ × ℕ) (η : ℤ × ℤ) :
    g2HomChar (g2IrredSubmod γ).proj η =
      TauCeti.laurentEval (R := ℤ) g2RatParam (g2CharPoly γ (η + (1, 1))) := by
  rw [g2CharPoly, map_sum]
  have hterm : ∀ ν ∈ g2OrbitSupport γ,
      TauCeti.laurentEval (R := ℤ) g2RatParam
        (LaurentPolynomial.C (g2IrredWtMult γ ν : ℤ) *
          LaurentPolynomial.T (2 * g2WeightForm3 (η + (1, 1)) ν)) =
      (g2IrredWtMult γ ν : RatFunc ℂ) *
        (g2RatParam : RatFunc ℂ) ^ (2 * g2WeightForm3 (η + (1, 1)) ν) := fun ν _ ↦ by
    rw [map_mul, TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val]
    congr 1
    rw [show LaurentPolynomial.C (g2IrredWtMult γ ν : ℤ) =
        ((g2IrredWtMult γ ν : ℤ) : ℤ[T;T⁻¹]) from eq_intCast _ _,
      map_intCast, Int.cast_natCast]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [← sum_proj_diag_wt_eq_wtMult γ]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold g2HomChar
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hmem : g2PowWt a ∈ g2OrbitSupport γ := by
    rw [g2OrbitSupport, Finset.mem_biUnion]
    exact ⟨0, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
  rw [Finset.sum_eq_single (g2PowWt a)]
  · simp only [↓reduceIte]
  · intro ν _ hne
    simp only [hne.symm, ↓reduceIte, zero_mul]
  · intro hm; exact (hm hmem).elim

/-- Explicit alternating multiplicity coefficient `a_γ(μ) ∈ ℤ` in the Weyl character expansion. -/
noncomputable def g2AltCoeff (γ μ : ℕ × ℕ) : ℤ :=
  ∑ σ : Fin 12, g2WeylSign σ *
    (g2IrredWtMult γ (g2WeylOrbit σ ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1) - (1, 1)) : ℤ)

private lemma g2AltCoeff_eq_sum_shifted (γ μ : ℕ × ℕ) :
    g2AltCoeff γ μ =
      ∑ σ : Fin 12, g2WeylSign σ *
        (g2IrredWtMult γ (((μ.1 : ℤ), (μ.2 : ℤ)) + (1, 1) -
          g2WeylOrbit (g2WeylInvEquiv σ) (1, 1)) : ℤ) := by
  unfold g2AltCoeff
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 2
  have h := g2IrredWtMult_weylOrbit γ (g2WeylInvEquiv σ)
    (g2WeylOrbit σ ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1) - (1, 1))
  rw [g2WeylOrbit_sub, g2WeylOrbit_inv_self] at h
  exact h.symm

lemma g2AltCoeff_self (γ : ℕ × ℕ) : g2AltCoeff γ γ = 1 := by
  rw [g2AltCoeff_eq_sum_shifted, Finset.sum_eq_single (0 : Fin 12)]
  · rw [g2WeylInvEquiv_zero, g2WeylOrbit_zero, add_sub_cancel_right, g2IrredWtMult_self]
    have hs : g2WeylSign 0 = 1 := by rw [g2WeylSign_def]; decide
    rw [hs]; decide
  · intro σ _ hσ
    have hinv_ne : g2WeylInvEquiv σ ≠ 0 := by
      intro h0
      have := congrArg g2WeylInvEquiv h0
      rw [g2WeylInvEquiv_invol, g2WeylInvEquiv_zero] at this
      exact hσ this
    have hlt : g2Height (g2WeylOrbit (g2WeylInvEquiv σ) (1, 1)) < g2Height (1, 1) :=
      g2WeightForm3_weylOrbit_lt (by decide) (by decide) (by decide) (by decide) hinv_ne
    have hgt : g2Height ((γ.1 : ℤ), (γ.2 : ℤ)) <
        g2Height (((γ.1 : ℤ), (γ.2 : ℤ)) + (1, 1) -
          g2WeylOrbit (g2WeylInvEquiv σ) (1, 1)) := by
      simp only [g2Height_eq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hlt ⊢
      linarith
    have hm0 : g2IrredWtMult γ (((γ.1 : ℤ), (γ.2 : ℤ)) + (1, 1) -
        g2WeylOrbit (g2WeylInvEquiv σ) (1, 1)) = 0 := by
      by_contra hne
      have hle := (g2IrredWtMult_height_le hne).1
      omega
    rw [hm0, Nat.cast_zero, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma g2AltCoeff_eq_zero_of_height_ge {γ μ : ℕ × ℕ}
    (hge : g2Height ((γ.1 : ℤ), (γ.2 : ℤ)) ≤ g2Height ((μ.1 : ℤ), (μ.2 : ℤ)))
    (hne : μ ≠ γ) : g2AltCoeff γ μ = 0 := by
  rw [g2AltCoeff_eq_sum_shifted]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  by_cases hσ : σ = 0
  · subst hσ
    rw [g2WeylInvEquiv_zero, g2WeylOrbit_zero, add_sub_cancel_right]
    have hm0 : g2IrredWtMult γ ((μ.1 : ℤ), (μ.2 : ℤ)) = 0 := by
      by_contra hnz
      obtain ⟨hle, heq⟩ := g2IrredWtMult_height_le hnz
      have hp := heq (le_antisymm hle hge)
      apply hne
      exact Prod.ext (Int.ofNat.inj (congrArg _root_.Prod.fst hp))
        (Int.ofNat.inj (congrArg _root_.Prod.snd hp))
    rw [hm0, Nat.cast_zero, mul_zero]
  · have hinv_ne : g2WeylInvEquiv σ ≠ 0 := by
      intro h0
      have := congrArg g2WeylInvEquiv h0
      rw [g2WeylInvEquiv_invol, g2WeylInvEquiv_zero] at this
      exact hσ this
    have hlt : g2Height (g2WeylOrbit (g2WeylInvEquiv σ) (1, 1)) < g2Height (1, 1) :=
      g2WeightForm3_weylOrbit_lt (by decide) (by decide) (by decide) (by decide) hinv_ne
    have hgt : g2Height ((γ.1 : ℤ), (γ.2 : ℤ)) <
        g2Height (((μ.1 : ℤ), (μ.2 : ℤ)) + (1, 1) -
          g2WeylOrbit (g2WeylInvEquiv σ) (1, 1)) := by
      simp only [g2Height_eq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hlt hge ⊢
      linarith
    have hm0 : g2IrredWtMult γ (((μ.1 : ℤ), (μ.2 : ℤ)) + (1, 1) -
        g2WeylOrbit (g2WeylInvEquiv σ) (1, 1)) = 0 := by
      by_contra hnz
      have hle := (g2IrredWtMult_height_le hnz).1
      omega
    rw [hm0, Nat.cast_zero, mul_zero]

/-- Bounding box of dominant weights with height at most `g2Height γ`. -/
def g2DomBox (γ : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  Finset.range ((g2Height ((γ.1 : ℤ), (γ.2 : ℤ))).toNat + 1) ×ˢ
    Finset.range ((g2Height ((γ.1 : ℤ), (γ.2 : ℤ))).toNat + 1)

private lemma mem_g2DomBox_of_height_le {γ μ : ℕ × ℕ}
    (h : g2Height ((μ.1 : ℤ), (μ.2 : ℤ)) ≤ g2Height ((γ.1 : ℤ), (γ.2 : ℤ))) :
    μ ∈ g2DomBox γ := by
  simp only [g2DomBox, Finset.mem_product, Finset.mem_range]
  simp only [g2Height_eq] at h ⊢
  constructor <;> omega

lemma g2CharPoly_mul_weylDenom (γ : ℕ × ℕ) (w : ℤ × ℤ) :
    g2CharPoly γ w * g2WeylNumPoly (1, 1) w =
      ∑ μ ∈ g2DomBox γ,
        LaurentPolynomial.C (g2AltCoeff γ μ) *
          g2WeylNumPoly ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1) w := by
  have h1 : g2CharPoly γ w * g2WeylNumPoly (1, 1) w =
      ∑ ν ∈ g2OrbitSupport γ,
        LaurentPolynomial.C (g2IrredWtMult γ ν : ℤ) * g2WeylNumPoly (ν + (1, 1)) w := by
    rw [g2CharPoly, g2WeylNumPoly_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hτ (τ : Fin 12) :
        (∑ ν ∈ g2OrbitSupport γ,
          LaurentPolynomial.C (g2IrredWtMult γ ν : ℤ) *
            LaurentPolynomial.T (2 * g2WeightForm3 w ν) *
            (LaurentPolynomial.C (g2WeylSign τ) *
              LaurentPolynomial.T (2 * g2WeightForm3 (g2WeylOrbit τ (1, 1)) w))) =
        ∑ ν' ∈ g2OrbitSupport γ,
          LaurentPolynomial.C (g2IrredWtMult γ ν' : ℤ) *
            (LaurentPolynomial.C (g2WeylSign τ) *
              LaurentPolynomial.T (2 * g2WeightForm3 (g2WeylOrbit τ (ν' + (1, 1))) w)) := by
      refine Finset.sum_bij (fun ν _ ↦ g2WeylOrbit (g2WeylInvEquiv τ) ν) ?_ ?_ ?_ ?_
      · intro ν hν; exact g2OrbitSupport_weylOrbit γ (g2WeylInvEquiv τ) hν
      · intro ν₁ _ ν₂ _ heq
        have := congrArg (g2WeylOrbit τ) heq
        simpa [g2WeylOrbit_self_inv] using this
      · intro ν' hν'
        exact ⟨g2WeylOrbit τ ν', g2OrbitSupport_weylOrbit γ τ hν', g2WeylOrbit_inv_self τ ν'⟩
      · intro ν _
        rw [g2IrredWtMult_weylOrbit, g2WeylOrbit_add, g2WeylOrbit_self_inv]
        have hexp : 2 * g2WeightForm3 w ν + 2 * g2WeightForm3 (g2WeylOrbit τ (1, 1)) w =
            2 * g2WeightForm3 (ν + g2WeylOrbit τ (1, 1)) w := by
          rw [g2WeightForm3_symm w ν]
          simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
        calc LaurentPolynomial.C (g2IrredWtMult γ ν : ℤ) *
              LaurentPolynomial.T (2 * g2WeightForm3 w ν) *
              (LaurentPolynomial.C (g2WeylSign τ) *
                LaurentPolynomial.T (2 * g2WeightForm3 (g2WeylOrbit τ (1, 1)) w))
            = LaurentPolynomial.C (g2IrredWtMult γ ν : ℤ) *
              (LaurentPolynomial.C (g2WeylSign τ) *
                (LaurentPolynomial.T (2 * g2WeightForm3 w ν) *
                  LaurentPolynomial.T (2 * g2WeightForm3 (g2WeylOrbit τ (1, 1)) w))) := by ring
          _ = LaurentPolynomial.C (g2IrredWtMult γ ν : ℤ) *
              (LaurentPolynomial.C (g2WeylSign τ) *
                LaurentPolynomial.T (2 * g2WeightForm3 (ν + g2WeylOrbit τ (1, 1)) w)) := by
              rw [← LaurentPolynomial.T_add, hexp]
    simp_rw [hτ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [g2WeylNumPoly_def, Finset.mul_sum]
  rw [h1]
  let idxSet : Finset (Fin 12 × (ℕ × ℕ)) := Finset.univ ×ˢ g2DomBox γ
  let emb : Fin 12 × (ℕ × ℕ) → ℤ × ℤ := fun p ↦
    g2WeylOrbit p.1 ((p.2.1 : ℤ) + 1, (p.2.2 : ℤ) + 1) - (1, 1)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨σ₁, μ₁⟩ ⟨σ₂, μ₂⟩ h
    have h' : g2WeylOrbit σ₁ ((μ₁.1 : ℤ) + 1, (μ₁.2 : ℤ) + 1) =
        g2WeylOrbit σ₂ ((μ₂.1 : ℤ) + 1, (μ₂.2 : ℤ) + 1) := by
      have := congrArg (· + (1, 1)) h
      simpa [emb, sub_add_cancel] using this
    obtain ⟨hσ, hμ⟩ := g2WeylOrbit_strictDom_inj h'
    exact Prod.ext hσ hμ
  let U : Finset (ℤ × ℤ) := g2OrbitSupport γ ∪ idxSet.image emb
  have hLHS : (∑ ν ∈ g2OrbitSupport γ,
      LaurentPolynomial.C (g2IrredWtMult γ ν : ℤ) * g2WeylNumPoly (ν + (1, 1)) w) =
      ∑ ν ∈ U, LaurentPolynomial.C (g2IrredWtMult γ ν : ℤ) * g2WeylNumPoly (ν + (1, 1)) w := by
    refine Finset.sum_subset Finset.subset_union_left fun ν _ hnot ↦ ?_
    have hm0 : g2IrredWtMult γ ν = 0 := by
      by_contra hne; exact hnot (mem_g2OrbitSupport_of_ne_zero hne)
    simp [hm0]
  have hRHS : (∑ μ ∈ g2DomBox γ,
      LaurentPolynomial.C (g2AltCoeff γ μ) *
        g2WeylNumPoly ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1) w) =
      ∑ ν ∈ idxSet.image emb,
        LaurentPolynomial.C (g2IrredWtMult γ ν : ℤ) * g2WeylNumPoly (ν + (1, 1)) w := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hemb_inj h), Finset.sum_product_right]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [g2AltCoeff, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    dsimp only [emb]
    rw [sub_add_cancel, g2WeylNumPoly_weylOrbit_left, map_mul]
    ring
  rw [hLHS, hRHS]
  symm
  refine Finset.sum_subset Finset.subset_union_right fun ν hνU hnot ↦ ?_
  by_cases hm0 : g2IrredWtMult γ ν = 0
  · simp [hm0]
  · obtain ⟨τ, hτ1, hτ2⟩ := g2WeylOrbit_dominant (ν + (1, 1))
    by_cases hz1 : (g2WeylOrbit τ (ν + (1, 1))).1 = 0
    · have h0 := g2WeylNumPoly_eq_zero_of_fst_zero (w := w) hz1
      rw [g2WeylNumPoly_weylOrbit_left] at h0
      have hsign := congrArg (LaurentPolynomial.C (g2WeylSign τ) * ·) h0
      rw [← mul_assoc, ← map_mul, g2WeylSign_sq_int, map_one, one_mul, mul_zero] at hsign
      rw [hsign, mul_zero]
    · by_cases hz2 : (g2WeylOrbit τ (ν + (1, 1))).2 = 0
      · have h0 := g2WeylNumPoly_eq_zero_of_snd_zero (w := w) hz2
        rw [g2WeylNumPoly_weylOrbit_left] at h0
        have hsign := congrArg (LaurentPolynomial.C (g2WeylSign τ) * ·) h0
        rw [← mul_assoc, ← map_mul, g2WeylSign_sq_int, map_one, one_mul, mul_zero] at hsign
        rw [hsign, mul_zero]
      · exfalso
        apply hnot
        let u := g2WeylOrbit τ (ν + (1, 1))
        have hu1 : 0 < u.1 := lt_of_le_of_ne hτ1 (Ne.symm hz1)
        have hu2 : 0 < u.2 := lt_of_le_of_ne hτ2 (Ne.symm hz2)
        let μ : ℕ × ℕ := ((u.1 - 1).toNat, (u.2 - 1).toNat)
        have hμ_eq : ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1) = u := by
          refine Prod.ext ?_ ?_ <;> (dsimp [μ]; omega)
        have hν_eq : emb (g2WeylInvEquiv τ, μ) = ν := by
          dsimp only [emb]
          rw [hμ_eq]
          change g2WeylOrbit (g2WeylInvEquiv τ) (g2WeylOrbit τ (ν + (1, 1))) - (1, 1) = ν
          rw [g2WeylOrbit_inv_self, add_sub_cancel_right]
        have hμ_box : μ ∈ g2DomBox γ := by
          refine mem_g2DomBox_of_height_le ?_
          have hm' : g2IrredWtMult γ (g2WeylOrbit τ ν) ≠ 0 := by
            rw [g2IrredWtMult_weylOrbit]; exact hm0
          have hle := (g2IrredWtMult_height_le hm').1
          have hτ_le : g2Height (g2WeylOrbit τ (1, 1)) ≤ g2Height (1, 1) := by
            by_cases h0 : τ = 0
            · subst h0; exact le_rfl
            · exact le_of_lt (g2WeightForm3_weylOrbit_lt
                (by decide) (by decide) (by decide) (by decide) h0)
          have hadd : g2Height u =
              g2Height (g2WeylOrbit τ ν) + g2Height (g2WeylOrbit τ (1, 1)) := by
            change g2Height (g2WeylOrbit τ (ν + (1, 1))) = _
            rw [g2WeylOrbit_add]
            simp only [g2Height_eq, Prod.fst_add, Prod.snd_add]; ring
          have hu_eq : g2Height u = g2Height ((μ.1 : ℤ), (μ.2 : ℤ)) + g2Height (1, 1) := by
            rw [← hμ_eq]; simp only [g2Height_eq]; ring
          linarith
        exact Finset.mem_image.mpr
          ⟨(g2WeylInvEquiv τ, μ), Finset.mem_product.mpr ⟨Finset.mem_univ _, hμ_box⟩, hν_eq⟩

/-- Generic Hopf link scalar `S_q(γ, η)` between canonical irreducibles `g2IrredSubmod γ` and
`g2IrredSubmod η`. -/
noncomputable def g2HopfLink (γ η : ℕ × ℕ) : RatFunc ℂ :=
  hopfLinkPow (hv := g2RatParam_valid) (hv2 := g2RatParam_sq_add_one_ne_zero)
    (g2IrredSubmod γ).proj (g2IrredSubmod η).proj

lemma g2HopfLink_symm (γ η : ℕ × ℕ) : g2HopfLink γ η = g2HopfLink η γ :=
  hopfLinkPow_symm (g2IrredSubmod γ).proj (g2IrredSubmod η).proj

/-- **Generic Weyl Character Formula** (in Laurent polynomial form):
`g2CharPoly γ w * g2WeylNumPoly (1, 1) w = g2WeylNumPoly (γ + ρ) w`. -/
theorem g2CharPoly_mul_weylDenom_eq (γ : ℕ × ℕ) (w : ℤ × ℤ) :
    g2CharPoly γ w * g2WeylNumPoly (1, 1) w =
      g2WeylNumPoly ((γ.1 : ℤ) + 1, (γ.2 : ℤ) + 1) w := by
  have hind : ∀ H : ℕ, ∀ μ : ℕ × ℕ, (g2Height ((μ.1 : ℤ), (μ.2 : ℤ))).toNat ≤ H →
      ∀ v : ℤ × ℤ, g2CharPoly μ v * g2WeylNumPoly (1, 1) v =
        g2WeylNumPoly ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1) v := by
    intro H
    induction H with
    | zero =>
      intro μ hμ v
      have h0 : μ = (0, 0) := by
        simp only [g2Height_eq] at hμ
        exact Prod.ext (by omega) (by omega)
      subst h0
      rw [g2CharPoly_mul_weylDenom]
      have hbox : g2DomBox (0, 0) = {(0, 0)} := by
        simp only [g2DomBox, g2Height_eq]; decide
      rw [hbox, Finset.sum_singleton, g2AltCoeff_self, map_one, one_mul]
    | succ H ih =>
      intro μ hμ v
      by_cases hle : (g2Height ((μ.1 : ℤ), (μ.2 : ℤ))).toNat ≤ H
      · exact ih μ hle v
      · have hμ_ht : (g2Height ((μ.1 : ℤ), (μ.2 : ℤ))).toNat = H + 1 := by omega
        let B : Finset (ℕ × ℕ) := (g2DomBox μ).filter fun ν ↦
          g2Height ((ν.1 : ℤ), (ν.2 : ℤ)) < g2Height ((μ.1 : ℤ), (μ.2 : ℤ))
        have hsplit (u : ℤ × ℤ) :
            g2CharPoly μ u * g2WeylNumPoly (1, 1) u =
              g2WeylNumPoly ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1) u +
                ∑ ν ∈ B, LaurentPolynomial.C (g2AltCoeff μ ν) *
                  g2WeylNumPoly ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1) u := by
          rw [g2CharPoly_mul_weylDenom]
          have hmem : μ ∈ g2DomBox μ := mem_g2DomBox_of_height_le le_rfl
          rw [← Finset.add_sum_erase _ _ hmem, g2AltCoeff_self, map_one, one_mul]
          congr 1
          symm
          have hsub : B ⊆ (g2DomBox μ).erase μ := by
            intro ν hν
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hν
            refine Finset.mem_erase.mpr ⟨?_, h1⟩
            rintro rfl; exact lt_irrefl _ h2
          refine Finset.sum_subset hsub fun ν hνE hνB ↦ ?_
          have hne : ν ≠ μ := (Finset.mem_erase.mp hνE).1
          have hbox : ν ∈ g2DomBox μ := (Finset.mem_erase.mp hνE).2
          have hge : g2Height ((μ.1 : ℤ), (μ.2 : ℤ)) ≤ g2Height ((ν.1 : ℤ), (ν.2 : ℤ)) := by
            by_contra hlt; push Not at hlt
            exact hνB (Finset.mem_filter.mpr ⟨hbox, hlt⟩)
          rw [g2AltCoeff_eq_zero_of_height_ge hge hne, map_zero, zero_mul]
        have hrow : ∀ η ∈ B,
            ∑ ν ∈ B, LaurentPolynomial.C (g2AltCoeff μ ν) *
              g2WeylNumPoly ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1)
                ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1) = 0 := by
          intro η hη
          have hlt : g2Height ((η.1 : ℤ), (η.2 : ℤ)) < g2Height ((μ.1 : ℤ), (μ.2 : ℤ)) :=
            (Finset.mem_filter.mp hη).2
          have hη_le : (g2Height ((η.1 : ℤ), (η.2 : ℤ))).toNat ≤ H := by
            have h0 : 0 ≤ g2Height ((η.1 : ℤ), (η.2 : ℤ)) := by
              rw [g2Height_eq]; positivity
            omega
          have hsym := g2HopfLink_symm μ η
          have hL : g2HopfLink μ η * g2WeylNum (1, 1) (1, 1) =
              TauCeti.laurentEval (R := ℤ) g2RatParam
                (g2CharPoly μ ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1) *
                  g2WeylNumPoly (1, 1) ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1)) := by
            rw [g2HopfLink, hopfLinkPow_eq_homChar_mul_trace (g2IrredSubmod_isHWIrred η),
              mul_assoc]
            change g2HomChar (g2IrredSubmod μ).proj ((η.1 : ℤ), (η.2 : ℤ)) *
                (g2WeylDim η * g2WeylNum (1, 1) (1, 1)) = _
            rw [g2WeylDim_eq, g2HomChar_irred_eq_laurentEval, g2WeylNum_symm]
            rw [map_mul]; rfl
          have hR : g2HopfLink η μ * g2WeylNum (1, 1) (1, 1) =
              TauCeti.laurentEval (R := ℤ) g2RatParam
                (g2WeylNumPoly ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)
                  ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1)) := by
            rw [g2HopfLink, hopfLinkPow_eq_homChar_mul_trace (g2IrredSubmod_isHWIrred μ),
              mul_assoc]
            change g2HomChar (g2IrredSubmod η).proj ((μ.1 : ℤ), (μ.2 : ℤ)) *
                (g2WeylDim μ * g2WeylNum (1, 1) (1, 1)) = _
            rw [g2WeylDim_eq, g2HomChar_irred_eq_laurentEval, g2WeylNum_symm]
            have hmul : TauCeti.laurentEval (R := ℤ) g2RatParam
                  (g2CharPoly η ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)) *
                TauCeti.laurentEval (R := ℤ) g2RatParam
                  (g2WeylNumPoly (1, 1) ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)) =
                TauCeti.laurentEval (R := ℤ) g2RatParam
                  (g2CharPoly η ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1) *
                    g2WeylNumPoly (1, 1) ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)) := (map_mul _ _ _).symm
            change TauCeti.laurentEval (R := ℤ) g2RatParam
                (g2CharPoly η ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)) *
                TauCeti.laurentEval (R := ℤ) g2RatParam
                  (g2WeylNumPoly (1, 1) ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)) = _
            rw [hmul, ih η hη_le ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1), g2WeylNumPoly_symm]
          have hLR : TauCeti.laurentEval (R := ℤ) g2RatParam
                (g2CharPoly μ ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1) *
                  g2WeylNumPoly (1, 1) ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1)) =
              TauCeti.laurentEval (R := ℤ) g2RatParam
                (g2WeylNumPoly ((μ.1 : ℤ) + 1, (μ.2 : ℤ) + 1)
                  ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1)) := by
            rw [← hL, ← hR, hsym]
          have hpoly := laurentEval_g2RatParam_injective hLR
          rw [hsplit ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1)] at hpoly
          exact add_left_cancel (hpoly.trans (add_zero _).symm)
        have hquad : ∑ η ∈ B, ∑ ν ∈ B,
            LaurentPolynomial.C (g2AltCoeff μ η * g2AltCoeff μ ν) *
              g2WeylNumPoly ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1)
                ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1) = 0 := by
          refine Finset.sum_eq_zero fun η hη ↦ ?_
          have hrew : (∑ ν ∈ B, LaurentPolynomial.C (g2AltCoeff μ η * g2AltCoeff μ ν) *
                g2WeylNumPoly ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1)
                  ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1)) =
              LaurentPolynomial.C (g2AltCoeff μ η) *
                ∑ ν ∈ B, LaurentPolynomial.C (g2AltCoeff μ ν) *
                  g2WeylNumPoly ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1)
                    ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ν _ ↦ ?_
            rw [map_mul, g2WeylNumPoly_symm]; ring
          rw [hrew, hrow η hη, mul_zero]
        have hall0 := g2WeylNumPoly_quad_eq_zero_imp B (g2AltCoeff μ) hquad
        rw [hsplit v]
        have hrest : ∑ ν ∈ B, LaurentPolynomial.C (g2AltCoeff μ ν) *
            g2WeylNumPoly ((ν.1 : ℤ) + 1, (ν.2 : ℤ) + 1) v = 0 := by
          refine Finset.sum_eq_zero fun ν hν ↦ ?_
          rw [hall0 ν hν, map_zero, zero_mul]
        rw [hrest, add_zero]
  exact hind (g2Height ((γ.1 : ℤ), (γ.2 : ℤ))).toNat γ le_rfl w

/-- **Generic Hopf Link / S-Matrix Formula**: for all dominant weights `γ, η : ℕ × ℕ`,
`g2HopfLink γ η * g2WeylNum (1, 1) (1, 1) = g2WeylNum (γ + ρ) (η + ρ)`. -/
theorem g2HopfLink_eq (γ η : ℕ × ℕ) :
    g2HopfLink γ η * g2WeylNum (1, 1) (1, 1) =
      g2WeylNum ((γ.1 : ℤ) + 1, (γ.2 : ℤ) + 1) ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1) := by
  rw [g2HopfLink, hopfLinkPow_eq_homChar_mul_trace (g2IrredSubmod_isHWIrred η), mul_assoc]
  change g2HomChar (g2IrredSubmod γ).proj ((η.1 : ℤ), (η.2 : ℤ)) *
      (g2WeylDim η * g2WeylNum (1, 1) (1, 1)) = _
  rw [g2WeylDim_eq, g2HomChar_irred_eq_laurentEval, g2WeylNum_symm]
  change TauCeti.laurentEval (R := ℤ) g2RatParam
      (g2CharPoly γ ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1)) *
    TauCeti.laurentEval (R := ℤ) g2RatParam
      (g2WeylNumPoly (1, 1) ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1)) = _
  rw [← map_mul, g2CharPoly_mul_weylDenom_eq]
  rfl

/-! ### 5. Root-of-Unity Specializations at `g2RootOfUnity k` -/

lemma evalAt_g2WeylNum_rootOfUnity (k : ℕ) (u w : ℤ × ℤ) :
    evalAt (g2RootOfUnity k)
        ⟨g2WeylNum u w,
          laurentSubring_le_ratFuncAt (g2RootOfUnity_ne_zero k) (g2WeylNum_mem_laurent u w)⟩ =
      g2WeylSum k u w := by
  rw [evalAt_eq_laurentSpec (g2RootOfUnity_ne_zero k)
    ⟨g2WeylNum u w, g2WeylNum_mem_laurent u w⟩]
  exact laurentSpec_g2WeylNum_rootOfUnity k u w

lemma g2WeylDim_mem_ratFuncAt (k : ℕ) (γ : ℕ × ℕ) :
    g2WeylDim γ ∈ ratFuncAt (g2RootOfUnity k) := by
  have hden_mem : g2WeylNum (1, 1) (1, 1) ∈ ratFuncAt (g2RootOfUnity k) :=
    laurentSubring_le_ratFuncAt (g2RootOfUnity_ne_zero k) (g2WeylNum_mem_laurent (1, 1) (1, 1))
  have hnum_mem : g2WeylNum ((γ.1 : ℤ) + 1, (γ.2 : ℤ) + 1) (1, 1) ∈
      ratFuncAt (g2RootOfUnity k) :=
    laurentSubring_le_ratFuncAt (g2RootOfUnity_ne_zero k)
      (g2WeylNum_mem_laurent ((γ.1 : ℤ) + 1, (γ.2 : ℤ) + 1) (1, 1))
  have hden_ne : evalAt (g2RootOfUnity k) ⟨g2WeylNum (1, 1) (1, 1), hden_mem⟩ ≠ 0 := by
    rw [evalAt_g2WeylNum_rootOfUnity]; exact g2WeylSum_rho_rho_ne_zero k
  have heq : g2WeylDim γ =
      g2WeylNum ((γ.1 : ℤ) + 1, (γ.2 : ℤ) + 1) (1, 1) * (g2WeylNum (1, 1) (1, 1))⁻¹ := by
    rw [← g2WeylDim_eq, mul_inv_cancel_right₀ g2WeylNum_rho_rho_ne_zero]
  rw [heq]
  exact (ratFuncAt (g2RootOfUnity k)).mul_mem hnum_mem (mem_ratFuncAt_inv hden_mem hden_ne)

lemma evalAt_g2WeylDim_eq (k : ℕ) (γ : ℕ × ℕ) :
    evalAt (g2RootOfUnity k) ⟨g2WeylDim γ, g2WeylDim_mem_ratFuncAt k γ⟩ =
      g2WeylSum k ((γ.1 : ℤ) + 1, (γ.2 : ℤ) + 1) (1, 1) / g2WeylSum k (1, 1) (1, 1) := by
  have hden_mem : g2WeylNum (1, 1) (1, 1) ∈ ratFuncAt (g2RootOfUnity k) :=
    laurentSubring_le_ratFuncAt (g2RootOfUnity_ne_zero k) (g2WeylNum_mem_laurent (1, 1) (1, 1))
  have hnum_mem : g2WeylNum ((γ.1 : ℤ) + 1, (γ.2 : ℤ) + 1) (1, 1) ∈
      ratFuncAt (g2RootOfUnity k) :=
    laurentSubring_le_ratFuncAt (g2RootOfUnity_ne_zero k)
      (g2WeylNum_mem_laurent ((γ.1 : ℤ) + 1, (γ.2 : ℤ) + 1) (1, 1))
  have hmul : (⟨g2WeylDim γ, g2WeylDim_mem_ratFuncAt k γ⟩ : ratFuncAt (g2RootOfUnity k)) *
      ⟨g2WeylNum (1, 1) (1, 1), hden_mem⟩ =
      ⟨g2WeylNum ((γ.1 : ℤ) + 1, (γ.2 : ℤ) + 1) (1, 1), hnum_mem⟩ :=
    Subtype.ext (g2WeylDim_eq γ)
  have hev := congrArg (evalAt (g2RootOfUnity k)) hmul
  rw [map_mul, evalAt_g2WeylNum_rootOfUnity, evalAt_g2WeylNum_rootOfUnity] at hev
  exact eq_div_of_mul_eq (g2WeylSum_rho_rho_ne_zero k) hev

/-- At `v₀ = g2RootOfUnity k`, `g2WeylDim` specializes to the positive Kac--Peterson quantum
dimension `g2QDim k p` on `g2Alcove k`. -/
theorem evalAt_g2WeylDim_alcove (k : ℕ) (p : g2Alcove k) :
    evalAt (g2RootOfUnity k) ⟨g2WeylDim p.1, g2WeylDim_mem_ratFuncAt k p.1⟩ =
      (g2QDim k p : ℂ) := by
  rw [evalAt_g2WeylDim_eq, ← g2SMatrix_zero_eq_qDim, g2SMatrix_def,
    g2SMatrixKP_eq_mul_weylSum, g2SMatrixKP_eq_mul_weylSum, g2WeylSum_symm]
  have hfac : -(1 : ℂ) / ((Real.sqrt 3 * ((k : ℝ) + 4)) : ℂ) ≠ 0 := by
    apply div_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
    · norm_cast; positivity
  change _ = _ / (_ * g2WeylSum k (1, 1) (1, 1))
  rw [mul_div_mul_left _ _ hfac]
  rfl

/-- At `v₀ = g2RootOfUnity k`, `g2WeylDim` vanishes on the affine wall `a₁ + 2 a₂ = k + 1`. -/
theorem evalAt_g2WeylDim_wall (k : ℕ) (γ : ℕ × ℕ) (hwall : g2LenNat γ = k + 1) :
    evalAt (g2RootOfUnity k) ⟨g2WeylDim γ, g2WeylDim_mem_ratFuncAt k γ⟩ = 0 := by
  rw [evalAt_g2WeylDim_eq, g2WeylSum_symm,
    g2WeylSum_rho_wall_zero k γ.1 γ.2 hwall, zero_div]

lemma g2HopfLink_mem_ratFuncAt (k : ℕ) (γ η : ℕ × ℕ) :
    g2HopfLink γ η ∈ ratFuncAt (g2RootOfUnity k) := by
  have hden_mem : g2WeylNum (1, 1) (1, 1) ∈ ratFuncAt (g2RootOfUnity k) :=
    laurentSubring_le_ratFuncAt (g2RootOfUnity_ne_zero k) (g2WeylNum_mem_laurent (1, 1) (1, 1))
  have hnum_mem : g2WeylNum ((γ.1 : ℤ) + 1, (γ.2 : ℤ) + 1) ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1) ∈
      ratFuncAt (g2RootOfUnity k) :=
    laurentSubring_le_ratFuncAt (g2RootOfUnity_ne_zero k)
      (g2WeylNum_mem_laurent ((γ.1 : ℤ) + 1, (γ.2 : ℤ) + 1) ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1))
  have hden_ne : evalAt (g2RootOfUnity k) ⟨g2WeylNum (1, 1) (1, 1), hden_mem⟩ ≠ 0 := by
    rw [evalAt_g2WeylNum_rootOfUnity]; exact g2WeylSum_rho_rho_ne_zero k
  have heq : g2HopfLink γ η =
      g2WeylNum ((γ.1 : ℤ) + 1, (γ.2 : ℤ) + 1) ((η.1 : ℤ) + 1, (η.2 : ℤ) + 1) *
        (g2WeylNum (1, 1) (1, 1))⁻¹ := by
    rw [← g2HopfLink_eq, mul_inv_cancel_right₀ g2WeylNum_rho_rho_ne_zero]
  rw [heq]
  exact (ratFuncAt (g2RootOfUnity k)).mul_mem hnum_mem (mem_ratFuncAt_inv hden_mem hden_ne)

/-- At `v₀ = g2RootOfUnity k`, `g2HopfLink` specializes to the normalized Kac--Peterson
`S`-matrix `g2SMatrix k p q` on `g2Alcove k`. -/
theorem evalAt_g2HopfLink_alcove (k : ℕ) (p q : g2Alcove k) :
    evalAt (g2RootOfUnity k) ⟨g2HopfLink p.1 q.1, g2HopfLink_mem_ratFuncAt k p.1 q.1⟩ =
      g2SMatrix k p q := by
  have hden_mem : g2WeylNum (1, 1) (1, 1) ∈ ratFuncAt (g2RootOfUnity k) :=
    laurentSubring_le_ratFuncAt (g2RootOfUnity_ne_zero k) (g2WeylNum_mem_laurent (1, 1) (1, 1))
  have hnum_mem : g2WeylNum ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1)
      ((q.1.1 : ℤ) + 1, (q.1.2 : ℤ) + 1) ∈ ratFuncAt (g2RootOfUnity k) :=
    laurentSubring_le_ratFuncAt (g2RootOfUnity_ne_zero k)
      (g2WeylNum_mem_laurent ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1)
        ((q.1.1 : ℤ) + 1, (q.1.2 : ℤ) + 1))
  have hmul : (⟨g2HopfLink p.1 q.1, g2HopfLink_mem_ratFuncAt k p.1 q.1⟩ :
        ratFuncAt (g2RootOfUnity k)) *
      ⟨g2WeylNum (1, 1) (1, 1), hden_mem⟩ =
      ⟨g2WeylNum ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1)
        ((q.1.1 : ℤ) + 1, (q.1.2 : ℤ) + 1), hnum_mem⟩ :=
    Subtype.ext (g2HopfLink_eq p.1 q.1)
  have hev := congrArg (evalAt (g2RootOfUnity k)) hmul
  rw [map_mul, evalAt_g2WeylNum_rootOfUnity, evalAt_g2WeylNum_rootOfUnity] at hev
  rw [eq_div_of_mul_eq (g2WeylSum_rho_rho_ne_zero k) hev,
    g2SMatrix_def, g2SMatrixKP_eq_mul_weylSum, g2SMatrixKP_eq_mul_weylSum]
  have hfac : -(1 : ℂ) / ((Real.sqrt 3 * ((k : ℝ) + 4)) : ℂ) ≠ 0 := by
    apply div_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
    · norm_cast; positivity
  change _ = _ / (_ * g2WeylSum k (1, 1) (1, 1))
  rw [mul_div_mul_left _ _ hfac]

end GenericCharacter

end G2Quantum

end CategoryTheory
