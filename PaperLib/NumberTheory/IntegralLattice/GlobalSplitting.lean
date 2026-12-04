module

public import PaperLib.NumberTheory.IntegralLattice.HyperbolicSplitting
public import TauCeti.LinearAlgebra.IntegralLattice.Examples
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.Signature

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.BilinearForm.Even.Basic
import TauCeti.LinearAlgebra.BilinearForm.Modular
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Operations
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isometry
import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
import TauCeti.NumberTheory.IntegralLattice.Localization.Ideals
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Global Hyperbolic Splitting Criteria and Rank-Bound Sharpness

This file formalizes global integral hyperbolic-plane splitting (`SplitsHyperbolic`,
`SplitsHyperbolicTwo`), Nikulin's global hyperbolic-plane splitting criterion
`NikulinHyperbolicSplitting` (`ℓ_p(A_N) + 3 ≤ rk_ℤ(N)` for indefinite even nondegenerate lattices),
the unconditional local `U_p` splitting at the `+ 3` rank threshold, the iterated global `U ⊥ U`
deduction for even lattices of signature `(2, 0, n)` (`n ≥ 10`, `ℓ_p(A_M) ≤ 6`), and the concrete
ternary counterexample `N = ⟨6⟩ ⊥ [[-2, -1], [-1, -4]]` demonstrating that the `+ 3` rank excess
cannot be weakened to `+ 2`.

## Main declarations

- `TauCeti.IntegralLattice.SplitsHyperbolic`, `TauCeti.IntegralLattice.splitsHyperbolic_def`,
  `TauCeti.IntegralLattice.SplitsHyperbolic.of_isometry`,
  `TauCeti.IntegralLattice.SplitsHyperbolic.iff_of_isometry`,
  `TauCeti.IntegralLattice.SplitsHyperbolic.splitsLocalHyperbolic_one`,
  `TauCeti.IntegralLattice.splitsHyperbolic_hyperbolicPlane`,
  `TauCeti.IntegralLattice.not_splitsHyperbolic_rankOne`
- `TauCeti.IntegralLattice.SplitsHyperbolicTwo`,
  `TauCeti.IntegralLattice.splitsHyperbolicTwo_def`,
  `TauCeti.IntegralLattice.SplitsHyperbolicTwo.of_isometry`,
  `TauCeti.IntegralLattice.SplitsHyperbolicTwo.iff_of_isometry`,
  `TauCeti.IntegralLattice.SplitsHyperbolicTwo.splitsHyperbolic`,
  `TauCeti.IntegralLattice.splitsHyperbolicTwo_hyperbolicPlane_orthogonalSum`,
  `TauCeti.IntegralLattice.not_splitsHyperbolicTwo_hyperbolicPlane`
- `TauCeti.IntegralLattice.splitsLocalHyperbolic_one_of_discriminantPLength_add_three_le`
- `TauCeti.IntegralLattice.NikulinHyperbolicSplitting`,
  `TauCeti.IntegralLattice.nikulinHyperbolicSplitting_def`,
  `TauCeti.IntegralLattice.NikulinHyperbolicSplitting.splitsHyperbolicTwo_of_discriminantPLength_le`
- `TauCeti.IntegralLattice.anisotropicTernaryLattice`,
  `TauCeti.IntegralLattice.isEven_anisotropicTernaryLattice`,
  `TauCeti.IntegralLattice.signature_anisotropicTernaryLattice`,
  `TauCeti.IntegralLattice.discriminantPLength_add_two_le_finrank_anisotropicTernaryLattice`,
  `TauCeti.IntegralLattice.anisotropic_anisotropicTernaryLattice`,
  `TauCeti.IntegralLattice.not_splitsHyperbolic_anisotropicTernaryLattice`
-/

public section

open Module
open LinearMap (BilinForm)

namespace TauCeti.IntegralLattice

universe u v

/-! ## 1. Global single and double hyperbolic-plane splittings -/

section GlobalHyperbolicPredicates

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {W : Type v} [AddCommGroup W] [Module ℚ W]

private noncomputable def restrictMapIsometry {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) (H : Submodule ℤ L) :
    Isometry (L.restrict H) (M.restrict (H.map (e.carrierEquiv : L →ₗ[ℤ] M))) := by
  let eH : H ≃ₗ[ℤ] H.map (e.carrierEquiv : L →ₗ[ℤ] M) := e.carrierEquiv.submoduleMap H
  let eC : L.restrict H ≃ₗ[ℤ] M.restrict (H.map (e.carrierEquiv : L →ₗ[ℤ] M)) :=
    ((L.restrictCarrierEquiv H).symm.trans eH).trans
      (M.restrictCarrierEquiv (H.map (e.carrierEquiv : L →ₗ[ℤ] M)))
  refine Isometry.ofCarrierEquiv eC fun x y ↦ ?_
  have hx := L.integralForm_restrictCarrierEquiv H ((L.restrictCarrierEquiv H).symm x)
    ((L.restrictCarrierEquiv H).symm y)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hx
  have hy := M.integralForm_restrictCarrierEquiv (H.map (e.carrierEquiv : L →ₗ[ℤ] M))
    (eH ((L.restrictCarrierEquiv H).symm x)) (eH ((L.restrictCarrierEquiv H).symm y))
  have hval : M.integralForm ((eH ((L.restrictCarrierEquiv H).symm x) : _))
      ((eH ((L.restrictCarrierEquiv H).symm y) : _)) =
      L.integralForm ((L.restrictCarrierEquiv H).symm x) ((L.restrictCarrierEquiv H).symm y) := by
    change M.integralForm (e.carrierEquiv ((L.restrictCarrierEquiv H).symm x))
      (e.carrierEquiv ((L.restrictCarrierEquiv H).symm y)) = _
    exact e.carrierEquiv_map_integralForm _ _
  exact hy.trans (hval.trans hx.symm)

private theorem isCompl_map_equiv {L : IntegralLattice V} {M : IntegralLattice W}
    (φ : L ≃ₗ[ℤ] M) {H S : Submodule ℤ L} (hcompl : IsCompl H S) :
    IsCompl (H.map (φ : L →ₗ[ℤ] M)) (S.map (φ : L →ₗ[ℤ] M)) := by
  constructor
  · rw [disjoint_iff]
    apply le_antisymm _ bot_le
    rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₁₂⟩⟩
    have heq : x₁ = x₂ := φ.injective hx₁₂.symm
    have hx0 : x₁ = 0 := by simpa using hcompl.disjoint.le_bot ⟨hx₁, heq ▸ hx₂⟩
    simp [hx0]
  · rw [codisjoint_iff]
    apply le_antisymm le_top
    intro y _
    have hy : φ.symm y ∈ H ⊔ S := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨h, hh, s, hs, hhs⟩ := Submodule.mem_sup.mp hy
    have : y = φ h + φ s := by rw [← map_add, hhs, φ.apply_symm_apply]
    rw [this]
    exact Submodule.add_mem_sup ⟨h, hh, rfl⟩ ⟨s, hs, rfl⟩

/-- Bilinear expansion of `M.integralForm (a + b) (c + d)` when the cross terms vanish. -/
private theorem integralForm_add_add_of_orth (M : IntegralLattice V)
    {a b c d : M} (had : M.integralForm a d = 0) (hbc : M.integralForm b c = 0) :
    M.integralForm (a + b) (c + d) = M.integralForm a c + M.integralForm b d := by
  have h1 : M.integralForm (a + b) (c + d) =
      M.integralForm (a + b) c + M.integralForm (a + b) d := map_add _ c d
  have h2 : M.integralForm (a + b) c = M.integralForm a c + M.integralForm b c := by
    rw [map_add, LinearMap.add_apply]
  have h3 : M.integralForm (a + b) d = M.integralForm a d + M.integralForm b d := by
    rw [map_add, LinearMap.add_apply]
  rw [h1, h2, h3, had, hbc, add_zero, zero_add]

/-- Orthogonal splitting isometry for `M.restrict H ⊥ M.restrict S ≅ M`. -/
private noncomputable def orthogonalSumRestrictIsometry (M : IntegralLattice V)
    (H S : Submodule ℤ M) (hcompl : IsCompl H S)
    (horth : ∀ x ∈ H, ∀ y ∈ S, M.integralForm x y = 0) :
    Isometry ((M.restrict H).orthogonalSum (M.restrict S)) M := by
  let eH := M.restrictCarrierEquiv H
  let eS := M.restrictCarrierEquiv S
  let e : (M.restrict H).orthogonalSum (M.restrict S) ≃ₗ[ℤ] M :=
    (orthogonalSumCarrierEquiv (M.restrict H) (M.restrict S)).trans
      ((eH.symm.prodCongr eS.symm).trans (H.prodEquivOfIsCompl S hcompl))
  refine Isometry.ofCarrierEquiv e fun x y ↦ ?_
  let xH : H := eH.symm (orthogonalSumFst _ _ x)
  let xS : S := eS.symm (orthogonalSumSnd _ _ x)
  let yH : H := eH.symm (orthogonalSumFst _ _ y)
  let yS : S := eS.symm (orthogonalSumSnd _ _ y)
  have hex : e x = (xH : M) + (xS : M) := by
    simp only [e, xH, xS, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      Submodule.coe_prodEquivOfIsCompl', orthogonalSumFst_apply, orthogonalSumSnd_apply]
  have hey : e y = (yH : M) + (yS : M) := by
    simp only [e, yH, yS, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      Submodule.coe_prodEquivOfIsCompl', orthogonalSumFst_apply, orthogonalSumSnd_apply]
  have hxHyS : M.integralForm xH yS = 0 := horth xH.1 xH.2 yS.1 yS.2
  have hxSyH : M.integralForm xS yH = 0 := by
    rw [M.isSymm_integralForm.eq]; exact horth yH.1 yH.2 xS.1 xS.2
  rw [hex, hey, M.integralForm_add_add_of_orth hxHyS hxSyH, integralForm_orthogonalSum]
  have hH : M.integralForm xH yH =
      (M.restrict H).integralForm (orthogonalSumFst _ _ x) (orthogonalSumFst _ _ y) := by
    have h := M.integralForm_restrictCarrierEquiv H xH yH
    simpa only [xH, yH, eH, LinearEquiv.apply_symm_apply] using h.symm
  have hS : M.integralForm xS yS =
      (M.restrict S).integralForm (orthogonalSumSnd _ _ x) (orthogonalSumSnd _ _ y) := by
    have h := M.integralForm_restrictCarrierEquiv S xS yS
    simpa only [xS, yS, eS, LinearEquiv.apply_symm_apply] using h.symm
  exact congrArg₂ (· + ·) hH hS

/-- An integral lattice `L` **splits a hyperbolic plane `U`** over `ℤ` if its carrier admits an
orthogonal direct-sum decomposition `H ⊥ S` whose first summand `L|_H` is isometric to
`hyperbolicPlane`. -/
def SplitsHyperbolic (L : IntegralLattice V) : Prop :=
  ∃ (H S : Submodule ℤ L),
    IsCompl H S ∧
    (∀ x ∈ H, ∀ y ∈ S, L.integralForm x y = 0) ∧
    Nonempty (Isometry (L.restrict H) hyperbolicPlane)

/-- Definitional expansion of `SplitsHyperbolic`. -/
theorem splitsHyperbolic_def (L : IntegralLattice V) :
    L.SplitsHyperbolic ↔
      ∃ (H S : Submodule ℤ L),
        IsCompl H S ∧
        (∀ x ∈ H, ∀ y ∈ S, L.integralForm x y = 0) ∧
        Nonempty (Isometry (L.restrict H) hyperbolicPlane) :=
  Iff.rfl

/-- Global `U` splitting is transported along any integral-lattice isometry. -/
theorem SplitsHyperbolic.of_isometry {L : IntegralLattice V} {M : IntegralLattice W}
    (hL : L.SplitsHyperbolic) (e : Isometry L M) : M.SplitsHyperbolic := by
  obtain ⟨H, S, hcompl, horth, ⟨iso⟩⟩ := hL
  refine ⟨H.map (e.carrierEquiv : L →ₗ[ℤ] M), S.map (e.carrierEquiv : L →ₗ[ℤ] M),
    isCompl_map_equiv e.carrierEquiv hcompl, ?_, ⟨(restrictMapIsometry e H).symm.trans iso⟩⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change M.integralForm (e.carrierEquiv x) (e.carrierEquiv y) = 0
  rw [e.carrierEquiv_map_integralForm]
  exact horth x hx y hy

/-- Global `U` splitting is invariant under integral-lattice isometry. -/
theorem SplitsHyperbolic.iff_of_isometry {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) : L.SplitsHyperbolic ↔ M.SplitsHyperbolic :=
  ⟨fun h ↦ h.of_isometry e, fun h ↦ h.of_isometry e.symm⟩

/-- Every lattice splitting `U` over `ℤ` splits `U_p` locally at every prime `p`. -/
theorem SplitsHyperbolic.splitsLocalHyperbolic_one {L : IntegralLattice V}
    (hL : L.SplitsHyperbolic) (p : ℕ) [Fact p.Prime] : L.SplitsLocalHyperbolic p 1 := by
  obtain ⟨H, S, hcompl, horth, ⟨isoH⟩⟩ := hL
  let iso : Isometry (hyperbolicPlane.orthogonalSum (L.restrict S)) L :=
    (isoH.symm.orthogonalSum (Isometry.refl (L.restrict S))).trans
      (orthogonalSumRestrictIsometry L H S hcompl horth)
  obtain ⟨H_loc, S_loc, hcompl_loc, horth_loc, ⟨e_loc⟩⟩ :=
    (hyperbolicPlane.splitsLocalHyperbolic_def p 1).mp (hyperbolicPlane_splitsLocalHyperbolic_one p)
  let eSum := hyperbolicPlane.localOrthogonalSumIsometry (L.restrict S) p
  let f : (hyperbolicPlane.LocalCarrier p × (L.restrict S).LocalCarrier p) ≃ₗ[ℤ_[p]]
      L.LocalCarrier p :=
    eSum.symm.toLinearEquiv.trans (iso.localCarrierIsometry p).toLinearEquiv
  have hf_app (a b : hyperbolicPlane.LocalCarrier p × (L.restrict S).LocalCarrier p) :
      L.localIntegralForm p (f a) (f b) =
        hyperbolicPlane.localIntegralForm p a.1 b.1 +
          (L.restrict S).localIntegralForm p a.2 b.2 := by
    change L.localIntegralForm p (iso.localCarrierIsometry p (eSum.symm a))
      (iso.localCarrierIsometry p (eSum.symm b)) = _
    rw [(iso.localCarrierIsometry p).map_app, eSum.symm.map_app, LinearMap.BilinForm.prod_apply]
  let H' : Submodule ℤ_[p] (L.LocalCarrier p) :=
    (H_loc.prod ⊥).map f.toLinearMap
  let S' : Submodule ℤ_[p] (L.LocalCarrier p) :=
    (S_loc.prod ⊤).map f.toLinearMap
  have hcompl_prod : IsCompl (H_loc.prod (⊥ : Submodule ℤ_[p] ((L.restrict S).LocalCarrier p)))
      (S_loc.prod ⊤) := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro ⟨x, y⟩ ⟨⟨hxH, hy0⟩, ⟨hxS, _⟩⟩
      have hx : x = 0 := (Submodule.mem_bot ℤ_[p]).mp (hcompl_loc.inf_eq_bot ▸ ⟨hxH, hxS⟩)
      have hy : y = 0 := (Submodule.mem_bot ℤ_[p]).mp hy0
      subst hx; subst hy; rfl
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨x, y⟩ _
      have hx : x ∈ H_loc ⊔ S_loc := by rw [hcompl_loc.sup_eq_top]; trivial
      obtain ⟨h, hh, s, hs, rfl⟩ := Submodule.mem_sup.mp hx
      have heq : (h + s, y) = (h, (0 : (L.restrict S).LocalCarrier p)) + (s, y) := by simp
      rw [heq]
      exact Submodule.add_mem_sup ⟨hh, Submodule.zero_mem _⟩ ⟨hs, trivial⟩
  have hcompl' : IsCompl H' S' := by
    constructor
    · rw [disjoint_iff, ← Submodule.map_inf _ f.injective, hcompl_prod.inf_eq_bot,
        Submodule.map_bot]
    · rw [codisjoint_iff, eq_top_iff, ← Submodule.map_sup, hcompl_prod.sup_eq_top]
      intro z _
      exact Submodule.mem_map.mpr ⟨f.symm z, trivial, f.apply_symm_apply z⟩
  have horth' : ∀ x ∈ H', ∀ y ∈ S', L.localIntegralForm p x y = 0 := by
    rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩ _ ⟨⟨y₁, y₂⟩, ⟨hy₁, _⟩, rfl⟩
    have hx₂0 : x₂ = 0 := (Submodule.mem_bot ℤ_[p]).mp hx₂
    subst hx₂0
    change L.localIntegralForm p (f (x₁, 0)) (f (y₁, y₂)) = 0
    rw [hf_app, horth_loc x₁ hx₁ y₁ hy₁]
    simp
  let gH : H_loc →ₗ[ℤ_[p]] H' :=
    { toFun := fun x ↦
        ⟨f (x.1, 0), Submodule.mem_map.mpr ⟨(x.1, 0), ⟨x.2, Submodule.zero_mem _⟩, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change f (x.1 + y.1, 0 + 0) = f (x.1, 0) + f (y.1, 0); rw [← map_add]; rfl)
      map_smul' := fun r x ↦ Subtype.ext (by
        change f (r • x.1, 0) = r • f (x.1, 0); rw [← map_smul]; simp) }
  have hgH_bij : Function.Bijective gH := by
    refine ⟨fun x y h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · have h1 := f.injective (congrArg Subtype.val h)
      exact Subtype.ext (congrArg Prod.fst h1)
    · obtain ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩ := Submodule.mem_map.mp hz
      have hx₂0 : x₂ = 0 := (Submodule.mem_bot ℤ_[p]).mp hx₂
      subst hx₂0
      exact ⟨⟨x₁, hx₁⟩, rfl⟩
  let isoH_loc : ((L.localIntegralForm p).restrict H').IsometryEquiv
      ((hyperbolicPlane.localIntegralForm p).restrict H_loc) :=
    { toLinearEquiv := (LinearEquiv.ofBijective gH hgH_bij).symm
      map_app' := fun a b ↦ by
        obtain ⟨x, rfl⟩ := (LinearEquiv.ofBijective gH hgH_bij).surjective a
        obtain ⟨y, rfl⟩ := (LinearEquiv.ofBijective gH hgH_bij).surjective b
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply]
        change hyperbolicPlane.localIntegralForm p x.1 y.1 =
          L.localIntegralForm p (f (x.1, 0)) (f (y.1, 0))
        rw [hf_app]
        simp }
  exact (L.splitsLocalHyperbolic_def p 1).mpr ⟨H', S', hcompl', horth', ⟨isoH_loc.trans e_loc⟩⟩

/-- **Positive witness**: `hyperbolicPlane` splits `U` over `ℤ`. -/
@[simp]
theorem splitsHyperbolic_hyperbolicPlane : hyperbolicPlane.SplitsHyperbolic := by
  refine ⟨⊤, ⊥, isCompl_top_bot, fun _ _ y hy ↦ by
    have hy0 : y = 0 := by simpa using hy
    rw [hy0, map_zero], ?_⟩
  let eTop : hyperbolicPlane ≃ₗ[ℤ] hyperbolicPlane.restrict ⊤ :=
    Submodule.topEquiv.symm.trans (hyperbolicPlane.restrictCarrierEquiv ⊤)
  refine ⟨(Isometry.ofCarrierEquiv eTop fun x y ↦ ?_).symm⟩
  exact hyperbolicPlane.integralForm_restrictCarrierEquiv ⊤ (Submodule.topEquiv.symm x)
    (Submodule.topEquiv.symm y)

/-- **Negative witness**: `rankOne a` never splits `U` over `ℤ`. -/
@[simp]
theorem not_splitsHyperbolic_rankOne (a : ℤ) : ¬ (rankOne a).SplitsHyperbolic := by
  rintro ⟨H, _, _, _, ⟨iso⟩⟩
  have hU : Module.finrank ℤ hyperbolicPlane = 2 := by
    rw [hyperbolicPlane.finrank_carrier, Module.finrank_pi_fintype]; simp
  have hH : Module.finrank ℤ H = 2 := by
    rw [((rankOne a).restrictCarrierEquiv H).finrank_eq, iso.finrank_carrier_eq, hU]
  have hle : Module.finrank ℤ H ≤ Module.finrank ℤ (rankOne a) := Submodule.finrank_le H
  rw [finrank_rankOne] at hle
  omega

/-- An integral lattice `L` **splits `U ⊥ U`** over `ℤ` if its carrier admits an orthogonal
direct-sum decomposition `H ⊥ S` whose first summand `L|_H` is isometric to
`hyperbolicPlane.orthogonalSum hyperbolicPlane`. -/
def SplitsHyperbolicTwo (L : IntegralLattice V) : Prop :=
  ∃ (H S : Submodule ℤ L),
    IsCompl H S ∧
    (∀ x ∈ H, ∀ y ∈ S, L.integralForm x y = 0) ∧
    Nonempty (Isometry (L.restrict H) (hyperbolicPlane.orthogonalSum hyperbolicPlane))

/-- Definitional expansion of `SplitsHyperbolicTwo`. -/
theorem splitsHyperbolicTwo_def (L : IntegralLattice V) :
    L.SplitsHyperbolicTwo ↔
      ∃ (H S : Submodule ℤ L),
        IsCompl H S ∧
        (∀ x ∈ H, ∀ y ∈ S, L.integralForm x y = 0) ∧
        Nonempty (Isometry (L.restrict H) (hyperbolicPlane.orthogonalSum hyperbolicPlane)) :=
  Iff.rfl

/-- Global `U ⊥ U` splitting is transported along any integral-lattice isometry. -/
theorem SplitsHyperbolicTwo.of_isometry {L : IntegralLattice V} {M : IntegralLattice W}
    (hL : L.SplitsHyperbolicTwo) (e : Isometry L M) : M.SplitsHyperbolicTwo := by
  obtain ⟨H, S, hcompl, horth, ⟨iso⟩⟩ := hL
  refine ⟨H.map (e.carrierEquiv : L →ₗ[ℤ] M), S.map (e.carrierEquiv : L →ₗ[ℤ] M),
    isCompl_map_equiv e.carrierEquiv hcompl, ?_, ⟨(restrictMapIsometry e H).symm.trans iso⟩⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change M.integralForm (e.carrierEquiv x) (e.carrierEquiv y) = 0
  rw [e.carrierEquiv_map_integralForm]
  exact horth x hx y hy

/-- Global `U ⊥ U` splitting is invariant under integral-lattice isometry. -/
theorem SplitsHyperbolicTwo.iff_of_isometry {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) : L.SplitsHyperbolicTwo ↔ M.SplitsHyperbolicTwo :=
  ⟨fun h ↦ h.of_isometry e, fun h ↦ h.of_isometry e.symm⟩

/-- **Positive witness**: `U ⊥ U` splits `U ⊥ U`. -/
@[simp]
theorem splitsHyperbolicTwo_hyperbolicPlane_orthogonalSum :
    (hyperbolicPlane.orthogonalSum hyperbolicPlane).SplitsHyperbolicTwo := by
  let U2 := hyperbolicPlane.orthogonalSum hyperbolicPlane
  refine ⟨⊤, ⊥, isCompl_top_bot, fun _ _ y hy ↦ by
    have hy0 : y = 0 := by simpa using hy
    rw [hy0, map_zero], ?_⟩
  let eTop : U2 ≃ₗ[ℤ] U2.restrict ⊤ :=
    Submodule.topEquiv.symm.trans (U2.restrictCarrierEquiv ⊤)
  refine ⟨(Isometry.ofCarrierEquiv eTop fun x y ↦ ?_).symm⟩
  exact U2.integralForm_restrictCarrierEquiv ⊤ (Submodule.topEquiv.symm x)
    (Submodule.topEquiv.symm y)

/-- **Negative witness**: the rank-`2` hyperbolic plane `U` does not split `U ⊥ U`. -/
@[simp]
theorem not_splitsHyperbolicTwo_hyperbolicPlane :
    ¬ hyperbolicPlane.SplitsHyperbolicTwo := by
  rintro ⟨H, _, _, _, ⟨iso⟩⟩
  have hU : Module.finrank ℤ hyperbolicPlane = 2 := by
    rw [hyperbolicPlane.finrank_carrier, Module.finrank_pi_fintype]
    simp
  have hH : Module.finrank ℤ H = 4 := by
    rw [(hyperbolicPlane.restrictCarrierEquiv H).finrank_eq, iso.finrank_carrier_eq,
      finrank_orthogonalSum, hU]
  have hle : Module.finrank ℤ H ≤ Module.finrank ℤ hyperbolicPlane := Submodule.finrank_le H
  omega

private theorem splitsHyperbolic_orthogonalSum_left_aux (P : IntegralLattice V)
    (M : IntegralLattice W) (isoP : Isometry P hyperbolicPlane) :
    (P.orthogonalSum M).SplitsHyperbolic := by
  let ψ := (orthogonalSumCarrierEquiv P M).symm
  let H₁ : Submodule ℤ (P.orthogonalSum M) :=
    ((⊤ : Submodule ℤ P).prod (⊥ : Submodule ℤ M)).map ψ.toLinearMap
  let S₁ : Submodule ℤ (P.orthogonalSum M) :=
    ((⊥ : Submodule ℤ P).prod (⊤ : Submodule ℤ M)).map ψ.toLinearMap
  have hcompl₀ :
      IsCompl ((⊤ : Submodule ℤ P).prod (⊥ : Submodule ℤ M))
        ((⊥ : Submodule ℤ P).prod (⊤ : Submodule ℤ M)) := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro ⟨x, y⟩ ⟨⟨_, hy0⟩, ⟨hx0, _⟩⟩
      exact Prod.ext ((Submodule.mem_bot ℤ).mp hx0) ((Submodule.mem_bot ℤ).mp hy0)
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨x, y⟩ _
      have heq : (x, y) = (x, (0 : M)) + (0, y) := by simp
      rw [heq]
      exact Submodule.add_mem_sup ⟨trivial, Submodule.zero_mem _⟩ ⟨Submodule.zero_mem _, trivial⟩
  have hcompl₁ : IsCompl H₁ S₁ := by
    constructor
    · rw [disjoint_iff, ← Submodule.map_inf _ ψ.injective, hcompl₀.inf_eq_bot, Submodule.map_bot]
    · rw [codisjoint_iff, eq_top_iff, ← Submodule.map_sup, hcompl₀.sup_eq_top]
      intro z _
      exact Submodule.mem_map.mpr ⟨ψ.symm z, trivial, ψ.apply_symm_apply z⟩
  have horth₁ : ∀ x ∈ H₁, ∀ y ∈ S₁, (P.orthogonalSum M).integralForm x y = 0 := by
    rintro _ ⟨⟨x₁, x₂⟩, ⟨_, hx₂⟩, rfl⟩ _ ⟨⟨y₁, y₂⟩, ⟨hy₁, _⟩, rfl⟩
    have hx₂0 : x₂ = 0 := (Submodule.mem_bot ℤ).mp hx₂
    have hy₁0 : y₁ = 0 := (Submodule.mem_bot ℤ).mp hy₁
    subst hx₂0; subst hy₁0
    change (P.orthogonalSum M).integralForm (ψ (x₁, 0)) (ψ (0, y₂)) = 0
    simp [ψ, integralForm_orthogonalSum, orthogonalSumFst_apply, orthogonalSumSnd_apply]
  let gP : P →ₗ[ℤ] H₁ :=
    (ψ.toLinearMap.comp (LinearMap.inl ℤ P M)).codRestrict H₁ fun u ↦
      Submodule.mem_map.mpr ⟨(u, 0), ⟨trivial, Submodule.zero_mem _⟩, rfl⟩
  have hgP_bij : Function.Bijective gP := by
    refine ⟨fun u v h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · exact congrArg Prod.fst (ψ.injective (congrArg Subtype.val h))
    · obtain ⟨⟨u, w⟩, ⟨_, hw⟩, rfl⟩ := Submodule.mem_map.mp hz
      have hw0 : w = 0 := (Submodule.mem_bot ℤ).mp hw
      subst hw0
      exact ⟨u, rfl⟩
  let eG : P ≃ₗ[ℤ] H₁ := LinearEquiv.ofBijective gP hgP_bij
  let eR : ↥H₁ ≃ₗ[ℤ] (P.orthogonalSum M).restrict H₁ :=
    (P.orthogonalSum M).restrictCarrierEquiv H₁
  let isoH₁ : Isometry ((P.orthogonalSum M).restrict H₁) P :=
    (Isometry.ofCarrierEquiv (eG.trans eR) fun u v ↦ by
      have hform := (P.orthogonalSum M).integralForm_restrictCarrierEquiv H₁ (eG u) (eG v)
      have hval : (P.orthogonalSum M).integralForm (eG u : P.orthogonalSum M)
          (eG v : P.orthogonalSum M) = P.integralForm u v := by
        change (P.orthogonalSum M).integralForm (ψ (u, 0)) (ψ (v, 0)) = P.integralForm u v
        simp [ψ, integralForm_orthogonalSum, orthogonalSumFst_apply, orthogonalSumSnd_apply]
      exact hform.trans hval).symm
  exact ⟨H₁, S₁, hcompl₁, horth₁, ⟨isoH₁.trans isoP⟩⟩

private theorem splitsHyperbolic_orthogonalSum_left (M : IntegralLattice W) :
    (hyperbolicPlane.orthogonalSum M).SplitsHyperbolic :=
  splitsHyperbolic_orthogonalSum_left_aux hyperbolicPlane M (Isometry.refl hyperbolicPlane)

/-- Every lattice splitting `U ⊥ U` over `ℤ` in particular splits a single copy of `U` over `ℤ`. -/
theorem SplitsHyperbolicTwo.splitsHyperbolic {L : IntegralLattice V}
    (hL : L.SplitsHyperbolicTwo) : L.SplitsHyperbolic := by
  obtain ⟨H, S, hcompl, horth, ⟨isoH⟩⟩ := hL
  let iso :
      Isometry ((hyperbolicPlane.orthogonalSum hyperbolicPlane).orthogonalSum (L.restrict S)) L :=
    (isoH.symm.orthogonalSum (Isometry.refl (L.restrict S))).trans
      (orthogonalSumRestrictIsometry L H S hcompl horth)
  let U := hyperbolicPlane
  let eAssoc : ((U.orthogonalSum U).orthogonalSum (L.restrict S)) ≃ₗ[ℤ]
      U.orthogonalSum (U.orthogonalSum (L.restrict S)) :=
    ((orthogonalSumCarrierEquiv _ _).trans
      (((orthogonalSumCarrierEquiv _ _).prodCongr (LinearEquiv.refl ℤ _)).trans
        ((LinearEquiv.prodAssoc ℤ U U (L.restrict S)).trans
          ((LinearEquiv.refl ℤ U).prodCongr (orthogonalSumCarrierEquiv _ _).symm)))).trans
      (orthogonalSumCarrierEquiv _ _).symm
  let isoAssoc : Isometry ((U.orthogonalSum U).orthogonalSum (L.restrict S))
      (U.orthogonalSum (U.orthogonalSum (L.restrict S))) :=
    Isometry.ofCarrierEquiv eAssoc fun x y ↦ by
      simp only [eAssoc, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.refl_apply, LinearEquiv.prodAssoc_apply, LinearEquiv.apply_symm_apply,
        integralForm_orthogonalSum, orthogonalSumFst_apply, orthogonalSumSnd_apply]
      exact (add_assoc _ _ _).symm
  exact (splitsHyperbolic_orthogonalSum_left (U.orthogonalSum (L.restrict S))).of_isometry
    (isoAssoc.symm.trans iso)

end GlobalHyperbolicPredicates

/-! ## 2. Unconditional local `U_p` splitting at `+ 3` and Nikulin's global criterion -/

section NikulinGlobalCriterion

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- **Unconditional local `U_p` splitting at rank excess `≥ 3`.**
For any even nondegenerate lattice `N` and any prime `p`, if
`N.discriminantPLength p + 3 ≤ Module.finrank ℤ N`, then `N.SplitsLocalHyperbolic p 1`. -/
theorem splitsLocalHyperbolic_one_of_discriminantPLength_add_three_le
    (N : IntegralLattice V) [N.IsNondegenerate] (hN : N.IsEven) (p : ℕ) [Fact p.Prime]
    (hrk : N.discriminantPLength p + 3 ≤ Module.finrank ℤ N) :
    N.SplitsLocalHyperbolic p 1 := by
  by_cases hp : p = 2
  · subst hp
    obtain ⟨J, hJ⟩ := N.exists_isJordanSplitting_localIntegralForm 2 N.form_nondegenerate
    have hfin := N.finrank_jordanZero_add_discriminantPLength 2 hJ
    have : Module.Free ℤ_[2] (J 0) := hJ.free 0
    have : Module.Finite ℤ_[2] (J 0) := hJ.finite 0
    have hperf0 : ((N.localIntegralForm 2).restrict (J 0)).IsPerfPair :=
      LinearMap.BilinForm.isModular_one_iff.mp (by simpa using hJ.isModular 0)
    obtain ⟨m, hm⟩ : Even (Module.finrank ℤ_[2] (J 0)) :=
      ((N.isSymm_localIntegralForm 2).restrict (J 0)).even_finrank_of_isPerfPair _ fun x hu ↦
        PadicInt.not_isUnit_two
          (isUnit_of_dvd_unit (hN.two_dvd_localIntegralForm_apply_self (x : N.LocalCarrier 2)) hu)
    exact N.splitsLocalHyperbolic_two_of_le hN 1 (by omega)
  · exact N.splitsLocalHyperbolic_of_odd p hp 1 (by omega)

/-- **Nikulin's global hyperbolic-plane splitting criterion**: every indefinite (`1 ≤ sigPos`,
`1 ≤ sigNeg`) even nondegenerate integral lattice `N` satisfying `ℓ_p(A_N) + 3 ≤ rk_ℤ(N)` at all
primes `p` splits off an orthogonal copy of the integral hyperbolic plane `U`. -/
def NikulinHyperbolicSplitting : Prop :=
  ∀ {W : Type u} [AddCommGroup W] [Module ℚ W] (N : IntegralLattice W)
    (_ : N.IsEven) [N.IsNondegenerate],
    1 ≤ N.sigPos → 1 ≤ N.sigNeg →
    (∀ (p : ℕ) [Fact p.Prime], N.discriminantPLength p + 3 ≤ Module.finrank ℤ N) →
    N.SplitsHyperbolic

/-- Definitional unfolding of `NikulinHyperbolicSplitting`. -/
theorem nikulinHyperbolicSplitting_def :
    NikulinHyperbolicSplitting.{u} ↔
      ∀ {W : Type u} [AddCommGroup W] [Module ℚ W] (N : IntegralLattice W)
        (_ : N.IsEven) [N.IsNondegenerate],
        1 ≤ N.sigPos → 1 ≤ N.sigNeg →
        (∀ (p : ℕ) [Fact p.Prime], N.discriminantPLength p + 3 ≤ Module.finrank ℤ N) →
        N.SplitsHyperbolic :=
  Iff.rfl

private theorem sigComponents_of_signature_eq {W : Type*} [AddCommGroup W] [Module ℚ W]
    {L : IntegralLattice W} {a b c : ℕ} (h : L.signature = (a, b, c)) :
    L.sigPos = a ∧ L.sigNull = b ∧ L.sigNeg = c :=
  ⟨congrArg Prod.fst h, congrArg (fun p ↦ p.2.1) h, congrArg (fun p ↦ p.2.2) h⟩

private theorem isNondegenerate_hyperbolicPlane : hyperbolicPlane.IsNondegenerate :=
  ⟨hyperbolicPlane.determinant_ne_zero_iff.mp (by simp)⟩

private theorem isUnimodular_hyperbolicPlane : hyperbolicPlane.IsUnimodular :=
  hyperbolicPlane.isUnimodular_iff_discriminant_eq_one.mpr hyperbolicPlane_discriminant

private theorem discriminantPLength_eq_of_isometry {W : Type*} [AddCommGroup W] [Module ℚ W]
    {L : IntegralLattice V} {M : IntegralLattice W} [L.IsNondegenerate] [M.IsNondegenerate]
    (e : Isometry L M) (p : ℕ) [Fact p.Prime] :
    L.discriminantPLength p = M.discriminantPLength p := by
  have hp : p.Prime := Fact.out
  let φ : L.discriminantPTorsion p ≃ M.discriminantPTorsion p :=
    { toFun := fun x ↦ ⟨e.discriminantGroupEquiv x.1, by
        rw [M.mem_discriminantPTorsion_iff, ← map_nsmul,
          (L.mem_discriminantPTorsion_iff p x.1).mp x.2, map_zero]⟩
      invFun := fun y ↦ ⟨e.discriminantGroupEquiv.symm y.1, by
        rw [L.mem_discriminantPTorsion_iff, ← map_nsmul,
          (M.mem_discriminantPTorsion_iff p y.1).mp y.2, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (e.discriminantGroupEquiv.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.discriminantGroupEquiv.apply_symm_apply y.1) }
  have hpow : p ^ L.discriminantPLength p = p ^ M.discriminantPLength p := by
    rw [← L.card_discriminantPTorsion_eq_pow p, ← M.card_discriminantPTorsion_eq_pow p]
    exact Nat.card_congr φ
  exact Nat.pow_right_injective hp.two_le hpow

private theorem discriminantPLength_orthogonalSum_of_isUnimodular {W : Type*} [AddCommGroup W]
    [Module ℚ W] (L : IntegralLattice V) (M : IntegralLattice W) [L.IsNondegenerate]
    [M.IsNondegenerate] (hL : L.IsUnimodular) (p : ℕ) [Fact p.Prime] :
    (L.orthogonalSum M).discriminantPLength p = M.discriminantPLength p := by
  have hp : p.Prime := Fact.out
  have hsub : Subsingleton L.DiscriminantGroup :=
    (L.isUnimodular_iff_subsingleton_discriminantGroup).mp hL
  let eProd : (L.DiscriminantGroup × M.DiscriminantGroup) ≃ₗ[ℤ] M.DiscriminantGroup :=
    { toFun := Prod.snd
      invFun := fun y ↦ (0, y)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext (Subsingleton.elim 0 x) rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eG : (L.orthogonalSum M).DiscriminantGroup ≃ₗ[ℤ] M.DiscriminantGroup :=
    (L.discriminantGroupOrthogonalSumEquiv M).trans eProd
  have heG_nsmul (k : ℕ) (z : (L.orthogonalSum M).DiscriminantGroup) :
      eG (k • z) = k • eG z := by
    rw [← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ, eG.map_smul]
  have heG_symm_nsmul (k : ℕ) (z : M.DiscriminantGroup) :
      eG.symm (k • z) = k • eG.symm z := by
    rw [← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ, eG.symm.map_smul]
  let φ : (L.orthogonalSum M).discriminantPTorsion p ≃ M.discriminantPTorsion p :=
    { toFun := fun x ↦ ⟨eG x.1, by
        rw [M.mem_discriminantPTorsion_iff, ← heG_nsmul,
          ((L.orthogonalSum M).mem_discriminantPTorsion_iff p x.1).mp x.2, eG.map_zero]⟩
      invFun := fun y ↦ ⟨eG.symm y.1, by
        rw [(L.orthogonalSum M).mem_discriminantPTorsion_iff, ← heG_symm_nsmul,
          (M.mem_discriminantPTorsion_iff p y.1).mp y.2, eG.symm.map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (eG.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eG.apply_symm_apply y.1) }
  have hpow : p ^ (L.orthogonalSum M).discriminantPLength p = p ^ M.discriminantPLength p := by
    rw [← (L.orthogonalSum M).card_discriminantPTorsion_eq_pow p,
      ← M.card_discriminantPTorsion_eq_pow p]
    exact Nat.card_congr φ
  exact Nat.pow_right_injective hp.two_le hpow

/-- Orthogonal direct sum of two orthogonal submodules inside `M` is isometric to the restriction
to their supremum. -/
private noncomputable def orthogonalSumSupRestrictIsometry (M : IntegralLattice V)
    (H₁ H₂ : Submodule ℤ M) (hinf : H₁ ⊓ H₂ = ⊥)
    (horth : ∀ x ∈ H₁, ∀ y ∈ H₂, M.integralForm x y = 0) :
    Isometry ((M.restrict H₁).orthogonalSum (M.restrict H₂)) (M.restrict (H₁ ⊔ H₂)) := by
  let addMap : (H₁ × H₂) →ₗ[ℤ] ↥(H₁ ⊔ H₂) :=
    { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp; abel)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hadd_bij : Function.Bijective addMap := by
    refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have heq : (a₁ : M) + (b₁ : M) = (a₂ : M) + (b₂ : M) := congrArg Subtype.val h
      have hval : (a₁ : M) - (a₂ : M) = (b₂ : M) - (b₁ : M) := by
        rw [sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq, add_comm (b₂ : M), ← heq,
          add_comm]
      have hmem : (a₁ : M) - (a₂ : M) ∈ H₁ ⊓ H₂ :=
        ⟨H₁.sub_mem a₁.2 a₂.2, hval ▸ H₂.sub_mem b₂.2 b₁.2⟩
      rw [hinf] at hmem
      have hzero : (a₁ : M) - (a₂ : M) = 0 := (Submodule.mem_bot ℤ).mp hmem
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp hzero))
        (Subtype.ext (sub_eq_zero.mp (hval.symm.trans hzero)).symm)
    · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  let e1 := M.restrictCarrierEquiv H₁
  let e2 := M.restrictCarrierEquiv H₂
  let e12 := M.restrictCarrierEquiv (H₁ ⊔ H₂)
  let φ : (M.restrict H₁).orthogonalSum (M.restrict H₂) ≃ₗ[ℤ] M.restrict (H₁ ⊔ H₂) :=
    (orthogonalSumCarrierEquiv _ _).trans
      ((e1.symm.prodCongr e2.symm).trans ((LinearEquiv.ofBijective addMap hadd_bij).trans e12))
  refine Isometry.ofCarrierEquiv φ fun a b ↦ ?_
  let a₁ : H₁ := e1.symm (orthogonalSumFst _ _ a)
  let a₂ : H₂ := e2.symm (orthogonalSumSnd _ _ a)
  let b₁ : H₁ := e1.symm (orthogonalSumFst _ _ b)
  let b₂ : H₂ := e2.symm (orthogonalSumSnd _ _ b)
  let pa : ↥(H₁ ⊔ H₂) := ⟨(a₁ : M) + (a₂ : M), Submodule.add_mem_sup a₁.2 a₂.2⟩
  let pb : ↥(H₁ ⊔ H₂) := ⟨(b₁ : M) + (b₂ : M), Submodule.add_mem_sup b₁.2 b₂.2⟩
  have hφa : φ a = e12 pa := by
    simp only [φ, a₁, a₂, pa, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.ofBijective_apply, addMap, LinearMap.coe_mk, AddHom.coe_mk,
      orthogonalSumFst_apply, orthogonalSumSnd_apply]
  have hφb : φ b = e12 pb := by
    simp only [φ, b₁, b₂, pb, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.ofBijective_apply, addMap, LinearMap.coe_mk, AddHom.coe_mk,
      orthogonalSumFst_apply, orthogonalSumSnd_apply]
  have ha₁b₂ : M.integralForm a₁ b₂ = 0 := horth a₁.1 a₁.2 b₂.1 b₂.2
  have ha₂b₁ : M.integralForm a₂ b₁ = 0 := by
    rw [M.isSymm_integralForm.eq]; exact horth b₁.1 b₁.2 a₂.1 a₂.2
  rw [hφa, hφb, M.integralForm_restrictCarrierEquiv (H₁ ⊔ H₂) pa pb]
  change M.integralForm ((a₁ : M) + (a₂ : M)) ((b₁ : M) + (b₂ : M)) = _
  rw [M.integralForm_add_add_of_orth ha₁b₂ ha₂b₁, integralForm_orthogonalSum]
  have hH₁ : M.integralForm a₁ b₁ =
      (M.restrict H₁).integralForm (orthogonalSumFst _ _ a) (orthogonalSumFst _ _ b) := by
    have h := M.integralForm_restrictCarrierEquiv H₁ a₁ b₁
    simpa only [a₁, b₁, e1, LinearEquiv.apply_symm_apply] using h.symm
  have hH₂ : M.integralForm a₂ b₂ =
      (M.restrict H₂).integralForm (orthogonalSumSnd _ _ a) (orthogonalSumSnd _ _ b) := by
    have h := M.integralForm_restrictCarrierEquiv H₂ a₂ b₂
    simpa only [a₂, b₂, e2, LinearEquiv.apply_symm_apply] using h.symm
  exact congrArg₂ (· + ·) hH₁ hH₂

/-- Form-preserving linear equivalence between submodules induces an isometry of restricted
lattices. -/
private noncomputable def restrictIsometryOfLinearEquiv {W : Type*}
    [AddCommGroup W] [Module ℚ W]
    (L : IntegralLattice V) (N : IntegralLattice W)
    (S : Submodule ℤ L) (T : Submodule ℤ N)
    (ψ : S ≃ₗ[ℤ] T)
    (hψ : ∀ x y : S, N.integralForm (ψ x) (ψ y) = L.integralForm x y) :
    Isometry (L.restrict S) (N.restrict T) := by
  let eS := L.restrictCarrierEquiv S
  let eT := N.restrictCarrierEquiv T
  let φ : L.restrict S ≃ₗ[ℤ] N.restrict T := eS.symm.trans (ψ.trans eT)
  refine Isometry.ofCarrierEquiv φ fun a b ↦ ?_
  have hφa : φ a = eT (ψ (eS.symm a)) := rfl
  have hφb : φ b = eT (ψ (eS.symm b)) := rfl
  rw [hφa, hφb, N.integralForm_restrictCarrierEquiv T, hψ]
  have ha := L.integralForm_restrictCarrierEquiv S (eS.symm a) (eS.symm b)
  rw [eS.apply_symm_apply, eS.apply_symm_apply] at ha
  exact ha.symm

/-- **Iterated global `U ⊥ U` splitting.** Under `NikulinHyperbolicSplitting`, any even
nondegenerate lattice `M` of signature `(2, 0, n)` with `ℓ + 3 ≤ n` and
`∀ p, M.discriminantPLength p ≤ ℓ` splits off `U ⊥ U` over `ℤ`: both `M` (of rank `n + 2 ≥ ℓ + 5`)
and its first orthogonal complement `S₁` (of signature `(1, 0, n - 1)` and rank `n ≥ ℓ + 3`) satisfy
the `+ 3` rank-excess bound. -/
theorem NikulinHyperbolicSplitting.splitsHyperbolicTwo_of_discriminantPLength_le
    (hNik : NikulinHyperbolicSplitting.{u}) (M : IntegralLattice V) [M.IsNondegenerate]
    (hM : M.IsEven) {ℓ n : ℕ} (hn : ℓ + 3 ≤ n) (hsig : M.signature = (2, 0, n))
    (hlen : ∀ (p : ℕ) [Fact p.Prime], M.discriminantPLength p ≤ ℓ) :
    M.SplitsHyperbolicTwo := by
  have hU_nd : hyperbolicPlane.IsNondegenerate := isNondegenerate_hyperbolicPlane
  have hsigM := sigComponents_of_signature_eq hsig
  have hrkM : Module.finrank ℤ M = n + 2 := by
    rw [M.finrank_carrier, ← M.signature_sum_eq_finrank, hsigM.1, hsigM.2.1, hsigM.2.2]
    omega
  obtain ⟨H₁, S₁, hcompl₁, horth₁, ⟨e₁⟩⟩ :=
    hNik M hM (by omega) (by omega) fun p _ ↦ by have := hlen p; omega
  let iso₁ : Isometry ((M.restrict H₁).orthogonalSum (M.restrict S₁)) M :=
    orthogonalSumRestrictIsometry M H₁ S₁ hcompl₁ horth₁
  have hS₁_even : (M.restrict S₁).IsEven :=
    (M.isEven_restrict_iff S₁).mpr fun s ↦
      (M.even_integralNorm_iff s.1).mpr (hM.exists_norm_eq_two_mul s.1)
  have hH₁S₁_nd : ((M.restrict H₁).orthogonalSum (M.restrict S₁)).form.Nondegenerate :=
    iso₁.form_nondegenerate_iff.mpr M.form_nondegenerate
  have hH₁_nd : (M.restrict H₁).IsNondegenerate :=
    ⟨((M.restrict H₁).nondegenerate_orthogonalSum_iff (M.restrict S₁)).mp hH₁S₁_nd |>.1⟩
  have hS₁_nd : (M.restrict S₁).IsNondegenerate :=
    ⟨((M.restrict H₁).nondegenerate_orthogonalSum_iff (M.restrict S₁)).mp hH₁S₁_nd |>.2⟩
  have hH₁_uni : (M.restrict H₁).IsUnimodular :=
    e₁.isUnimodular_iff.mpr isUnimodular_hyperbolicPlane
  have hsigH₁' := sigComponents_of_signature_eq
    ((signature_eq_of_equivalent ⟨e₁.toIsometryEquiv⟩).trans hyperbolicPlane_signature)
  have hsigSum₁ : ((M.restrict H₁).orthogonalSum (M.restrict S₁)).signature = M.signature :=
    signature_eq_of_equivalent ⟨iso₁.toIsometryEquiv⟩
  rw [signature_orthogonalSum, hsig, hsigH₁'.1, hsigH₁'.2.1, hsigH₁'.2.2] at hsigSum₁
  have hsigS₁ : (M.restrict S₁).sigPos = 1 ∧ (M.restrict S₁).sigNull = 0 ∧
      (M.restrict S₁).sigNeg = n - 1 := by
    simp only [Prod.mk.injEq] at hsigSum₁
    omega
  have hrkS₁ : Module.finrank ℤ (M.restrict S₁) = n := by
    rw [(M.restrict S₁).finrank_carrier, ← (M.restrict S₁).signature_sum_eq_finrank,
      hsigS₁.1, hsigS₁.2.1, hsigS₁.2.2]
    omega
  have hlenS₁ (p : ℕ) [Fact p.Prime] : (M.restrict S₁).discriminantPLength p ≤ ℓ := by
    rw [← discriminantPLength_orthogonalSum_of_isUnimodular (M.restrict H₁) (M.restrict S₁)
      hH₁_uni p, discriminantPLength_eq_of_isometry iso₁ p]
    exact hlen p
  obtain ⟨H₂', S₂', hcompl₂', horth₂', ⟨e₂'⟩⟩ :=
    hNik (M.restrict S₁) hS₁_even (by omega) (by omega) fun p _ ↦ by
      have := hlenS₁ p; omega
  let eS₁ := M.restrictCarrierEquiv S₁
  let emb : M.restrict S₁ →ₗ[ℤ] M := S₁.subtype.comp eS₁.symm.toLinearMap
  have hemb_inj : Function.Injective emb := S₁.injective_subtype.comp eS₁.symm.injective
  have hemb_form (a b : M.restrict S₁) :
      M.integralForm (emb a) (emb b) = (M.restrict S₁).integralForm a b := by
    have h := M.integralForm_restrictCarrierEquiv S₁ (eS₁.symm a) (eS₁.symm b)
    rw [eS₁.apply_symm_apply, eS₁.apply_symm_apply] at h
    exact h.symm
  let H₂ : Submodule ℤ M := H₂'.map emb
  let K : Submodule ℤ M := S₂'.map emb
  have hH₂_le : H₂ ≤ S₁ := by
    rintro _ ⟨a, _, rfl⟩; exact (eS₁.symm a).2
  have hK_le : K ≤ S₁ := by
    rintro _ ⟨a, _, rfl⟩; exact (eS₁.symm a).2
  have hH₂K_sup : H₂ ⊔ K = S₁ := by
    rw [← Submodule.map_sup, hcompl₂'.sup_eq_top]
    ext x
    simp only [Submodule.mem_map, Submodule.mem_top, true_and, emb, LinearMap.comp_apply,
      Submodule.subtype_apply, LinearEquiv.coe_coe]
    exact ⟨by rintro ⟨a, rfl⟩; exact (eS₁.symm a).2,
      fun hx ↦ ⟨eS₁ ⟨x, hx⟩, by simp [eS₁]⟩⟩
  have hH₂K_inf : H₂ ⊓ K = ⊥ := by
    rw [← Submodule.map_inf _ hemb_inj, hcompl₂'.inf_eq_bot, Submodule.map_bot]
  have hH₁H₂_inf : H₁ ⊓ H₂ = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left H₁ hH₂_le).trans hcompl₁.inf_eq_bot.le)
  have hcompl_final : IsCompl (H₁ ⊔ H₂) K := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro x ⟨hx12, hxK⟩
      obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := Submodule.mem_sup.mp hx12
      have hh₁S₁ : h₁ ∈ S₁ := by
        have hsum : h₁ + h₂ ∈ S₁ := hK_le hxK
        have hsub := S₁.sub_mem hsum (hH₂_le hh₂)
        simpa using hsub
      have hh₁0 : h₁ = 0 := (Submodule.mem_bot ℤ).mp (hcompl₁.inf_eq_bot ▸ ⟨hh₁, hh₁S₁⟩)
      subst hh₁0
      rw [zero_add] at hxK ⊢
      exact hH₂K_inf ▸ ⟨hh₂, hxK⟩
    · rw [codisjoint_iff, sup_assoc, hH₂K_sup, hcompl₁.sup_eq_top]
  have horth_H₂K : ∀ x ∈ H₂, ∀ y ∈ K, M.integralForm x y = 0 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hemb_form]; exact horth₂' a ha b hb
  have horth_final : ∀ x ∈ H₁ ⊔ H₂, ∀ y ∈ K, M.integralForm x y = 0 := by
    intro x hx y hy
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, LinearMap.add_apply, horth₁ h₁ hh₁ y (hK_le hy), horth_H₂K h₂ hh₂ y hy, add_zero]
  let eH₂ : Isometry (M.restrict H₂) ((M.restrict S₁).restrict H₂') :=
    restrictIsometryOfLinearEquiv M (M.restrict S₁) H₂ H₂'
      (Submodule.equivMapOfInjective emb hemb_inj H₂').symm fun x y ↦ by
        have hx : emb ((Submodule.equivMapOfInjective emb hemb_inj H₂').symm x).1 = x.1 :=
          congrArg Subtype.val ((Submodule.equivMapOfInjective emb hemb_inj H₂').apply_symm_apply x)
        have hy : emb ((Submodule.equivMapOfInjective emb hemb_inj H₂').symm y).1 = y.1 :=
          congrArg Subtype.val ((Submodule.equivMapOfInjective emb hemb_inj H₂').apply_symm_apply y)
        rw [← hemb_form, hx, hy]
  let eSum := orthogonalSumSupRestrictIsometry M H₁ H₂ hH₁H₂_inf
    (fun x hx y hy ↦ horth₁ x hx y (hH₂_le hy))
  exact ⟨H₁ ⊔ H₂, K, hcompl_final, horth_final,
    ⟨eSum.symm.trans (e₁.orthogonalSum (eH₂.trans e₂'))⟩⟩

end NikulinGlobalCriterion

/-! ## 3. Sharpness of the `+ 3` bound: explicit anisotropic ternary lattice at `+ 2` -/

section SharpnessCounterexample

private def negSevenBinMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -2 else -1) else (if j = 0 then -1 else -4)

private theorem negSevenBinMatrix_isSymm : negSevenBinMatrix.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

private noncomputable def negSevenBinLattice : IntegralLattice (Fin 2 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 2)) negSevenBinMatrix negSevenBinMatrix_isSymm

private theorem isEven_negSevenBinLattice : negSevenBinLattice.IsEven := by
  rw [negSevenBinLattice, isEven_ofGramMatrix_iff]
  intro i
  fin_cases i
  · exact ⟨-1, by simp [negSevenBinMatrix]⟩
  · exact ⟨-2, by simp [negSevenBinMatrix]⟩

private theorem determinant_negSevenBinLattice : negSevenBinLattice.determinant = 7 := by
  rw [negSevenBinLattice, determinant_ofGramMatrix, Matrix.det_fin_two]
  simp [negSevenBinMatrix]

private instance isNondegenerate_negSevenBinLattice : negSevenBinLattice.IsNondegenerate :=
  ⟨negSevenBinLattice.determinant_ne_zero_iff.mp (by rw [determinant_negSevenBinLattice]; decide)⟩

private theorem finrank_negSevenBinLattice : Module.finrank ℤ negSevenBinLattice = 2 := by
  rw [negSevenBinLattice.finrank_carrier, Module.finrank_pi_fintype]; simp

private theorem form_negSevenBinLattice_self (x : Fin 2 → ℚ) :
    negSevenBinLattice.form x x = -2 * x 0 ^ 2 - 2 * x 0 * x 1 - 4 * x 1 ^ 2 := by
  let _ : DecidableEq (Fin 2) := Classical.decEq _
  rw [negSevenBinLattice, ofGramMatrix_form, Matrix.toBilin_apply]
  simp [Fin.sum_univ_two, negSevenBinMatrix]
  ring

private theorem isNegDef_negSevenBinLattice : negSevenBinLattice.IsNegDef := by
  rw [negSevenBinLattice.isNegDef_iff]
  intro x hx
  rw [form_negSevenBinLattice_self]
  have hid : -2 * x 0 ^ 2 - 2 * x 0 * x 1 - 4 * x 1 ^ 2 =
      -2 * (x 0 + x 1 / 2) ^ 2 - (7 / 2 : ℚ) * x 1 ^ 2 := by ring
  rw [hid]
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    rw [h1]
    nlinarith [sq_pos_of_ne_zero h0]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1 / 2)]

private theorem signature_negSevenBinLattice : negSevenBinLattice.signature = (0, 0, 2) := by
  have hvan := negSevenBinLattice.isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero.mp
    isNegDef_negSevenBinLattice
  have hsum := negSevenBinLattice.signature_sum_eq_finrank
  rw [Module.finrank_pi_fintype] at hsum
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum
  have hneg : negSevenBinLattice.sigNeg = 2 := by omega
  exact Prod.ext hvan.1 (Prod.ext hvan.2 hneg)

/-- The ternary even indefinite lattice `N = ⟨6⟩ ⊥ [[-2, -1], [-1, -4]]` of signature `(1, 0, 2)`
and squarefree discriminant `42`. -/
noncomputable def anisotropicTernaryLattice : IntegralLattice (ℚ × (Fin 2 → ℚ)) :=
  (rankOne 6).orthogonalSum negSevenBinLattice

/-- `anisotropicTernaryLattice` is even. -/
theorem isEven_anisotropicTernaryLattice : anisotropicTernaryLattice.IsEven := by
  unfold anisotropicTernaryLattice
  rw [isEven_orthogonalSum_iff]
  exact ⟨(isEven_rankOne_iff 6).mpr ⟨3, by norm_num⟩, isEven_negSevenBinLattice⟩

/-- `anisotropicTernaryLattice` is nondegenerate. -/
instance isNondegenerate_anisotropicTernaryLattice : anisotropicTernaryLattice.IsNondegenerate := by
  have : NeZero (6 : ℤ) := ⟨by decide⟩
  unfold anisotropicTernaryLattice
  infer_instance

/-- `anisotropicTernaryLattice` has signature `(1, 0, 2)` (so `1 ≤ sigPos` and `1 ≤ sigNeg`). -/
@[simp]
theorem signature_anisotropicTernaryLattice :
    anisotropicTernaryLattice.signature = (1, 0, 2) := by
  have hR := sigComponents_of_signature_eq (rankOne_signature_of_pos (by norm_num : (0 : ℤ) < 6))
  have hB := sigComponents_of_signature_eq signature_negSevenBinLattice
  have hpos : anisotropicTernaryLattice.sigPos = 1 := by
    simp [anisotropicTernaryLattice, sigPos_orthogonalSum, hR.1, hB.1]
  have hnull : anisotropicTernaryLattice.sigNull = 0 := by
    simp [anisotropicTernaryLattice, sigNull_orthogonalSum, hR.2.1, hB.2.1]
  have hneg : anisotropicTernaryLattice.sigNeg = 2 := by
    simp [anisotropicTernaryLattice, sigNeg_orthogonalSum, hR.2.2, hB.2.2]
  exact Prod.ext hpos (Prod.ext hnull hneg)

/-- `anisotropicTernaryLattice` has rank `3`. -/
@[simp]
theorem finrank_anisotropicTernaryLattice : Module.finrank ℤ anisotropicTernaryLattice = 3 := by
  have hsum := anisotropicTernaryLattice.signature_sum_eq_finrank
  have hsig := sigComponents_of_signature_eq signature_anisotropicTernaryLattice
  rw [anisotropicTernaryLattice.finrank_carrier, ← hsum, hsig.1, hsig.2.1, hsig.2.2]

/-- `anisotropicTernaryLattice` has squarefree discriminant `42 = 2 * 3 * 7`, so
`ℓ_p(A_N) ≤ 1` and `ℓ_p(A_N) + 2 ≤ 3 = rk_ℤ(N)` at every prime `p`. -/
theorem discriminantPLength_add_two_le_finrank_anisotropicTernaryLattice
    (p : ℕ) [Fact p.Prime] :
    anisotropicTernaryLattice.discriminantPLength p + 2 ≤
      Module.finrank ℤ anisotropicTernaryLattice := by
  have hp : p.Prime := Fact.out
  rw [finrank_anisotropicTernaryLattice]
  have hdisc : anisotropicTernaryLattice.discriminant = 42 := by
    unfold anisotropicTernaryLattice
    rw [discriminant_orthogonalSum, rankOne_discriminant, discriminant_def,
      determinant_negSevenBinLattice]
    rfl
  have hpow : p ^ anisotropicTernaryLattice.discriminantPLength p ∣ 42 := by
    rw [← anisotropicTernaryLattice.card_discriminantPTorsion_eq_pow p, ← hdisc,
      ← anisotropicTernaryLattice.natCard_discriminantGroup]
    exact ⟨(anisotropicTernaryLattice.discriminantPTorsion p).index,
      (anisotropicTernaryLattice.discriminantPTorsion p).index_mul_card.symm.trans (mul_comm _ _)⟩
  have hlen : anisotropicTernaryLattice.discriminantPLength p ≤ 1 := by
    by_contra hgt
    have hp2 : p ^ 2 ∣ 42 := dvd_trans (pow_dvd_pow p (by omega)) hpow
    have hle7 : p ≤ 7 := by
      have hp_le : p ^ 2 ≤ 42 := Nat.le_of_dvd (by decide) hp2
      nlinarith
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      have hge2 := hp.two_le
      interval_cases p <;> simp_all (config := { decide := true })
    rcases hp_cases with rfl | rfl | rfl | rfl <;> norm_num at hp2
  omega

private theorem three_dvd_pair_of_mod_three {x y : ℤ}
    (h : (3 : ℤ) ∣ x ^ 2 + x * y + 2 * y ^ 2) : (3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ y := by
  have hmod : (x % 3) ^ 2 + (x % 3) * (y % 3) + 2 * (y % 3) ^ 2 ≡ 0 [ZMOD 3] := by
    have hx : x ≡ x % 3 [ZMOD 3] := (Int.mod_modEq x 3).symm
    have hy : y ≡ y % 3 [ZMOD 3] := (Int.mod_modEq y 3).symm
    have hcong : x ^ 2 + x * y + 2 * y ^ 2 ≡
        (x % 3) ^ 2 + (x % 3) * (y % 3) + 2 * (y % 3) ^ 2 [ZMOD 3] :=
      ((hx.pow 2).add (hx.mul hy)).add ((Int.ModEq.refl 2).mul (hy.pow 2))
    exact hcong.symm.trans (Int.modEq_zero_iff_dvd.mpr h)
  have hx0 : 0 ≤ x % 3 := Int.emod_nonneg x (by decide)
  have hx3 : x % 3 < 3 := Int.emod_lt_of_pos x (by decide)
  have hy0 : 0 ≤ y % 3 := Int.emod_nonneg y (by decide)
  have hy3 : y % 3 < 3 := Int.emod_lt_of_pos y (by decide)
  set a := x % 3
  set b := y % 3
  have hab : a = 0 ∧ b = 0 := by
    interval_cases a <;> interval_cases b <;> revert hmod <;> decide
  exact ⟨Int.dvd_of_emod_eq_zero hab.1, Int.dvd_of_emod_eq_zero hab.2⟩

private theorem int_ternary_eq_zero {x y z : ℤ}
    (h : 3 * z ^ 2 - x ^ 2 - x * y - 2 * y ^ 2 = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  suffices ∀ n : ℕ, ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs = n →
      3 * z ^ 2 - x ^ 2 - x * y - 2 * y ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0 from
    this _ x y z rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y z hn hxyz
    by_cases h0 : n = 0
    · subst h0
      exact ⟨Int.natAbs_eq_zero.mp (by omega), Int.natAbs_eq_zero.mp (by omega),
        Int.natAbs_eq_zero.mp (by omega)⟩
    · have hdvd : (3 : ℤ) ∣ x ^ 2 + x * y + 2 * y ^ 2 := ⟨z ^ 2, by linarith⟩
      obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := three_dvd_pair_of_mod_three hdvd
      have hz2 : 3 * z ^ 2 = 9 * (x' ^ 2 + x' * y' + 2 * y' ^ 2) := by
        linear_combination hxyz
      have h3z : (3 : ℤ) ∣ z ^ 2 := ⟨x' ^ 2 + x' * y' + 2 * y' ^ 2, by linarith⟩
      obtain ⟨z', rfl⟩ : (3 : ℤ) ∣ z := Int.Prime.dvd_pow' Nat.prime_three h3z
      have hsmall : 3 * z' ^ 2 - x' ^ 2 - x' * y' - 2 * y' ^ 2 = 0 := by
        have hz2' : 27 * z' ^ 2 = 9 * (x' ^ 2 + x' * y' + 2 * y' ^ 2) := by
          linear_combination hz2
        linarith
      have habs_lt : x'.natAbs + y'.natAbs + z'.natAbs < n := by
        rw [← hn, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
        change x'.natAbs + y'.natAbs + z'.natAbs < 3 * x'.natAbs + 3 * y'.natAbs + 3 * z'.natAbs
        omega
      obtain ⟨rfl, rfl, rfl⟩ := ih _ habs_lt x' y' z' rfl hsmall
      simp

/-- **Rational anisotropy of `anisotropicTernaryLattice`**: every nonzero vector in
`ℚ × (Fin 2 → ℚ)` has nonzero norm under `anisotropicTernaryLattice.norm`. -/
theorem anisotropic_anisotropicTernaryLattice : anisotropicTernaryLattice.norm.Anisotropic := by
  intro v hv0
  unfold anisotropicTernaryLattice at hv0
  rw [norm_apply, orthogonalSum_form, LinearMap.BilinForm.prod_apply, rankOne_form_apply,
    form_negSevenBinLattice_self] at hv0
  let d : ℕ := v.1.den * (v.2 0).den * (v.2 1).den
  have hd_pos : 0 < d := mul_pos (mul_pos v.1.pos (v.2 0).pos) (v.2 1).pos
  have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let z : ℤ := v.1.num * (((v.2 0).den * (v.2 1).den : ℕ) : ℤ)
  let x : ℤ := (v.2 0).num * ((v.1.den * (v.2 1).den : ℕ) : ℤ)
  let y : ℤ := (v.2 1).num * ((v.1.den * (v.2 0).den : ℕ) : ℤ)
  have hv1 : (d : ℚ) * v.1 = (z : ℚ) := by
    simp only [d, z, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    have h := Rat.mul_den_eq_num v.1
    calc ((v.1.den : ℚ) * (v.2 0).den * (v.2 1).den) * v.1
        = (v.1 * v.1.den) * ((v.2 0).den * (v.2 1).den) := by ring
      _ = v.1.num * ((v.2 0).den * (v.2 1).den) := by rw [h]
  have hv20 : (d : ℚ) * v.2 0 = (x : ℚ) := by
    simp only [d, x, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    have h := Rat.mul_den_eq_num (v.2 0)
    calc ((v.1.den : ℚ) * (v.2 0).den * (v.2 1).den) * v.2 0
        = (v.2 0 * (v.2 0).den) * (v.1.den * (v.2 1).den) := by ring
      _ = (v.2 0).num * (v.1.den * (v.2 1).den) := by rw [h]
  have hv21 : (d : ℚ) * v.2 1 = (y : ℚ) := by
    simp only [d, y, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    have h := Rat.mul_den_eq_num (v.2 1)
    calc ((v.1.den : ℚ) * (v.2 0).den * (v.2 1).den) * v.2 1
        = (v.2 1 * (v.2 1).den) * (v.1.den * (v.2 0).den) := by ring
      _ = (v.2 1).num * (v.1.den * (v.2 0).den) := by rw [h]
  have hscaled : (2 : ℚ) * ((3 : ℚ) * (z : ℚ) ^ 2 - (x : ℚ) ^ 2 - (x : ℚ) * (y : ℚ) -
      2 * (y : ℚ) ^ 2) = 0 := by
    rw [← hv1, ← hv20, ← hv21]
    have h0 : (d : ℚ) ^ 2 * (((6 : ℤ) : ℚ) * v.1 * v.1 +
        (-2 * v.2 0 ^ 2 - 2 * v.2 0 * v.2 1 - 4 * v.2 1 ^ 2)) = 0 := by
      rw [hv0, mul_zero]
    push_cast at h0
    linear_combination h0
  have hint_q : ((3 * z ^ 2 - x ^ 2 - x * y - 2 * y ^ 2 : ℤ) : ℚ) = 0 := by
    push_cast; linarith
  obtain ⟨hx0, hy0, hz0⟩ := int_ternary_eq_zero (Int.cast_eq_zero.mp hint_q)
  have hv1_0 : v.1 = 0 := mul_left_cancel₀ hd_q (by rw [hv1, hz0]; simp)
  have hv20_0 : v.2 0 = 0 := mul_left_cancel₀ hd_q (by rw [hv20, hx0]; simp)
  have hv21_0 : v.2 1 = 0 := mul_left_cancel₀ hd_q (by rw [hv21, hy0]; simp)
  exact Prod.ext hv1_0 (funext fun i ↦ by fin_cases i <;> assumption)

/-- **Sharpness of `+ 3` in Nikulin's global splitting criterion**: `anisotropicTernaryLattice` is
even, nondegenerate, indefinite (`signature = (1, 0, 2)`), and satisfies
`discriminantPLength p + 2 ≤ finrank` for every prime `p`, yet it does **not** split `U` over `ℤ`
(nor even locally at `p = 3`). -/
theorem not_splitsHyperbolic_anisotropicTernaryLattice :
    ¬ anisotropicTernaryLattice.SplitsHyperbolic := by
  rintro ⟨H, _, _, _, ⟨iso⟩⟩
  let e1 : hyperbolicPlane := ⟨![1, 0], by
    rw [mem_hyperbolicPlane_carrier_iff, Fin.forall_fin_two]
    exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩⟩
  let eH := anisotropicTernaryLattice.restrictCarrierEquiv H
  let u : H := eH.symm (iso.carrierEquiv.symm e1)
  have hu_norm : anisotropicTernaryLattice.norm (u.1 : ℚ × (Fin 2 → ℚ)) = 0 := by
    rw [norm_apply, ← anisotropicTernaryLattice.integralForm_cast u.1 u.1,
      ← anisotropicTernaryLattice.integralForm_restrictCarrierEquiv H u u,
      ← iso.carrierEquiv_map_integralForm]
    simp only [u, eH, LinearEquiv.apply_symm_apply]
    have h := hyperbolicPlane.integralForm_cast e1 e1
    have hform : hyperbolicPlane.form (e1 : Fin 2 → ℚ) (e1 : Fin 2 → ℚ) = 0 := by
      simp [e1, hyperbolicPlane_form_apply]
    have hint : hyperbolicPlane.integralForm e1 e1 = 0 := by exact_mod_cast h.trans hform
    exact_mod_cast hint
  have hu_zero : (u.1 : ℚ × (Fin 2 → ℚ)) = 0 :=
    anisotropic_anisotropicTernaryLattice _ hu_norm
  have hu_sub : u = 0 := Subtype.ext (Subtype.ext hu_zero)
  have hvec : (iso.carrierEquiv.symm e1 : anisotropicTernaryLattice.restrict H) = 0 := by
    simpa [u, eH] using congrArg eH hu_sub
  have h10 : e1 = 0 := iso.carrierEquiv.symm.injective (by rw [hvec, map_zero])
  have h1 : (1 : ℚ) = 0 := congrFun (congrArg Subtype.val h10) 0
  exact one_ne_zero h1

end SharpnessCounterexample

end TauCeti.IntegralLattice
