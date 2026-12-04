module

public import Mathlib.Algebra.Lie.OfAssociative
public import PaperLib.Geometry.Complex.ChernConnection
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Hypercomplex
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Hyperkahler
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.MomentMap
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Hamiltonian.Bracket
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
public import TauCeti.Geometry.Symplectic.Manifold.Descent

import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.Distribution.Kernel
import TauCeti.Geometry.Manifold.Distribution.Submersion
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Submersion

/-!
# Hyperkähler Quotient Descent, Kostant–Souriau Prequantization, and Polarizations

Hitchin–Karlhede–Lindström–Roček hyperkähler reduction (linear quaternionic tri-isotropic
reduction and manifold hyperkähler quotient descent along Riemannian submersions) together with
Kostant–Souriau prequantum connections, the Dirac commutator representation, real and Kähler
polarizations, and cotangent-bundle Schrödinger quantization under standard Lean axioms.

## Main definitions

- `PaperLib.Symplectic.IsTriIsotropic`, `quaternionicSpan`, `hyperkahlerHorizontal`,
  `hyperkahlerHorizontalStructure`: linear quaternionic tri-isotropic reduction.
- `PaperLib.Symplectic.IsPrequantumConnection`, `prequantumOperatorAlong`, `prequantumOperator`,
  `trivialPrequantumConnection`: Kostant–Souriau prequantum connections and operators.
- `PaperLib.Symplectic.IsRealPolarization`, `IsPolarizedSection`, `IsKahlerPolarization`,
  `IsHolomorphicallyPolarizedSection`, `cotangentVerticalPolarization`: real/Kähler polarizations.

## Main results

- `PaperLib.Symplectic.IsTriIsotropic.finrank_hyperkahlerHorizontal_add_four_mul`:
  `dim W_red + 4 dim V = dim W`.
- `PaperLib.SmoothHypercomplexStructure.IsHyperkahlerMomentMap.range_mfderiv_eq_ker_of_jointLevel`,
  `PaperLib.SmoothHypercomplexStructure.IsHyperkahler.existsUnique_hyperkahler_quotient`,
  `PaperLib.SmoothHypercomplexStructure.IsHyperkahler.finrank_hyperkahler_quotient`,
  `PaperLib.Symplectic.hyperkahler_quotient_flatQuatTwo`: hyperkähler quotient descent & `ℍ² // ℝ`.
- `PaperLib.Symplectic.IsPrequantumConnection.commutator_prequantumOperator`: Dirac commutator.
- `PaperLib.Symplectic.prequantumOperator_comp_cotangentProj_of_isPolarizedSection`,
  `prequantumOperator_cotangentPositionR`, `prequantumOperator_cotangentMomentumR`,
  `commutator_cotangentPositionR_cotangentMomentumR`: 1D Schrödinger quantization on `T^* ℝ`.

## References

- N. J. Hitchin, A. Karlhede, U. Lindström, M. Roček, *Hyperkähler metrics and supersymmetry*,
  Comm. Math. Phys. 108 (1987), 535–589.
- B. Kostant, *Quantization and unitary representations*, LNM 170 (1970);
  N. M. J. Woodhouse, *Geometric Quantization*, 2nd ed., Oxford Univ. Press, 1992.
-/

public section
noncomputable section
open Bundle CovariantDerivative FiberBundle Function Manifold Module Set TauCeti VectorField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

namespace PaperLib.Symplectic

/-! ### 1. Linear quaternionic / hyperhermitian tri-isotropic reduction -/

section LinearReduction
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
/-- A subspace `V ≤ W` is **tri-isotropic** if `Ω_I`, `Ω_J`, and `Ω_K` vanish on `V`. -/
def IsTriIsotropic (H : LinearHypercomplexStructure W) (V : Submodule ℝ W) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V,
    H.fundamentalFormI u v = 0 ∧ H.fundamentalFormJ u v = 0 ∧ H.fundamentalFormK u v = 0
/-- Unfolding equivalence for `PaperLib.Symplectic.IsTriIsotropic`. -/
@[grind =] theorem isTriIsotropic_iff {H : LinearHypercomplexStructure W}
    {V : Submodule ℝ W} : IsTriIsotropic H V ↔ ∀ u ∈ V, ∀ v ∈ V,
      H.fundamentalFormI u v = 0 ∧ H.fundamentalFormJ u v = 0 ∧ H.fundamentalFormK u v = 0 :=
  Iff.rfl
/-- `V` is tri-isotropic iff `V` is isotropic for every twistor symplectic form `ω_a`. -/
theorem isTriIsotropic_iff_forall_twistorSymplecticForm {H : LinearHypercomplexStructure W}
    (hH : H.IsHyperhermitian) {V : Submodule ℝ W} : IsTriIsotropic H V ↔
      ∀ a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (hH.twistorSymplecticForm a).IsIsotropic V := by
  refine ⟨fun hV a ↦ SymplecticForm.isIsotropic_iff.mpr fun u hu v hv ↦ ?_, fun ha u hu v hv ↦ ?_⟩
  · obtain ⟨hI, hJ, hK⟩ := hV u hu v hv
    rw [hH.twistorSymplecticForm_apply, ← H.fundamentalForm_apply,
      LinearMap.congr_fun (LinearMap.congr_fun (H.fundamentalForm_eq_linearCombination a.1) u) v]
    simp [hI, hJ, hK]
  · have hev (i : Fin 3) := by
      have h := (SymplecticForm.isIsotropic_iff.mp (ha ⟨EuclideanSpace.single i 1, by simp⟩))
        u hu v hv
      rw [hH.twistorSymplecticForm_apply, ← H.fundamentalForm_apply, LinearMap.congr_fun
        (LinearMap.congr_fun (H.fundamentalForm_eq_linearCombination _) u) v] at h; exact h
    exact ⟨by simpa using hev 0, by simpa using hev 1, by simpa using hev 2⟩
/-- The quaternionic span `V ⊔ I₀ V ⊔ J₀ V ⊔ K₀ V` of `V ≤ W`. -/
@[expose] def quaternionicSpan (H : LinearHypercomplexStructure W) (V : Submodule ℝ W) :
    Submodule ℝ W :=
  V ⊔ V.map H.structI.toLinearMap ⊔ V.map H.structJ.toLinearMap ⊔ V.map H.structK.toLinearMap
/-- Definitional formula for `PaperLib.Symplectic.quaternionicSpan`. -/
theorem quaternionicSpan_def (H : LinearHypercomplexStructure W) (V : Submodule ℝ W) :
    quaternionicSpan H V = V ⊔ V.map H.structI.toLinearMap ⊔
      V.map H.structJ.toLinearMap ⊔ V.map H.structK.toLinearMap := rfl
/-- The hyperkähler horizontal subspace `ℋ = (V ⊔ I₀ V ⊔ J₀ V ⊔ K₀ V)ᗮ`. -/
@[expose] def hyperkahlerHorizontal (H : LinearHypercomplexStructure W) (V : Submodule ℝ W) :
    Submodule ℝ W := (quaternionicSpan H V)ᗮ
/-- Definitional formula for `PaperLib.Symplectic.hyperkahlerHorizontal`. -/
theorem hyperkahlerHorizontal_def (H : LinearHypercomplexStructure W) (V : Submodule ℝ W) :
    hyperkahlerHorizontal H V = (quaternionicSpan H V)ᗮ := rfl
private theorem orthogonal_bilin_eq_map (B : LinearMap.BilinForm ℝ W) (J₀ : W →ₗ[ℝ] W)
    (hBJ : ∀ v w, B v w = ⟪J₀ v, w⟫) (V : Submodule ℝ W) : B.orthogonal V = (V.map J₀)ᗮ := by
  ext w; rw [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_orthogonal]
  refine ⟨fun hw _ hu ↦ ?_, fun hw v hv ↦ (hBJ v w).symm ▸ hw (J₀ v) (Submodule.mem_map_of_mem hv)⟩
  rcases Submodule.mem_map.mp hu with ⟨v, hv, rfl⟩; exact hBJ v w ▸ hw v hv
/-- The `Ω_I`-orthogonal of `V` equals `(I₀ V)ᗮ`. -/
theorem orthogonal_fundamentalFormI_eq (H : LinearHypercomplexStructure W) (V : Submodule ℝ W) :
    H.fundamentalFormI.orthogonal V = (V.map H.structI.toLinearMap)ᗮ :=
  orthogonal_bilin_eq_map _ _ H.fundamentalFormI_apply V
/-- The `Ω_J`-orthogonal of `V` equals `(J₀ V)ᗮ`. -/
theorem orthogonal_fundamentalFormJ_eq (H : LinearHypercomplexStructure W) (V : Submodule ℝ W) :
    H.fundamentalFormJ.orthogonal V = (V.map H.structJ.toLinearMap)ᗮ :=
  orthogonal_bilin_eq_map _ _ H.fundamentalFormJ_apply V
/-- The `Ω_K`-orthogonal of `V` equals `(K₀ V)ᗮ`. -/
theorem orthogonal_fundamentalFormK_eq (H : LinearHypercomplexStructure W) (V : Submodule ℝ W) :
    H.fundamentalFormK.orthogonal V = (V.map H.structK.toLinearMap)ᗮ :=
  orthogonal_bilin_eq_map _ _ H.fundamentalFormK_apply V
/-- **Horizontal complement identity**: `ℋ = Vᗮ ⊓ V^{Ω_I} ⊓ V^{Ω_J} ⊓ V^{Ω_K}`. -/
theorem hyperkahlerHorizontal_eq_inf_orthogonal (H : LinearHypercomplexStructure W)
    (V : Submodule ℝ W) : hyperkahlerHorizontal H V = Vᗮ ⊓ H.fundamentalFormI.orthogonal V ⊓
      H.fundamentalFormJ.orthogonal V ⊓ H.fundamentalFormK.orthogonal V := by
  have hsup (A B : Submodule ℝ W) : (A ⊔ B)ᗮ = Aᗮ ⊓ Bᗮ := by
    ext w; simp only [Submodule.mem_orthogonal, Submodule.mem_inf]
    refine ⟨fun hw ↦ ⟨fun a ha ↦ hw a (Submodule.mem_sup_left ha),
      fun b hb ↦ hw b (Submodule.mem_sup_right hb)⟩, fun ⟨hA, hB⟩ _ hu ↦ ?_⟩
    rcases Submodule.mem_sup.mp hu with ⟨a, ha, b, hb, rfl⟩
    rw [inner_add_left, hA a ha, hB b hb, add_zero]
  rw [hyperkahlerHorizontal_def, quaternionicSpan_def, hsup, hsup, hsup,
    orthogonal_fundamentalFormI_eq, orthogonal_fundamentalFormJ_eq, orthogonal_fundamentalFormK_eq]
/-- For tri-isotropic `V`, `V, I₀ V, J₀ V, K₀ V` are pairwise orthogonal. -/
theorem IsTriIsotropic.pairwise_isOrtho {H : LinearHypercomplexStructure W}
    (hH : H.IsHyperhermitian) {V : Submodule ℝ W} (hV : IsTriIsotropic H V) :
    Pairwise fun i j : Fin 4 ↦ (![V, V.map H.structI.toLinearMap, V.map H.structJ.toLinearMap,
      V.map H.structK.toLinearMap] i) ⟂ (![V, V.map H.structI.toLinearMap,
      V.map H.structJ.toLinearMap, V.map H.structK.toLinearMap] j) := by
  have h0 {J₀ : AlmostComplexStructure W} (hJ : ∀ u ∈ V, ∀ v ∈ V, ⟪J₀ u, v⟫ = 0) :
      V ⟂ V.map J₀.toLinearMap := Submodule.isOrtho_iff_inner_eq.mpr fun u hu _ hw ↦ by
    rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; rw [real_inner_comm]; exact hJ v hv u hu
  have hp2 {J₁ J₂ : AlmostComplexStructure W} (h : ∀ u ∈ V, ∀ v ∈ V, ⟪J₁ u, J₂ v⟫ = 0) :
      V.map J₁.toLinearMap ⟂ V.map J₂.toLinearMap :=
    Submodule.isOrtho_iff_inner_eq.mpr fun _ hx _ hy ↦ by
      rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases Submodule.mem_map.mp hy with ⟨v, hv, rfl⟩; exact h u hu v hv
  have hVI := h0 fun u hu v hv ↦ by simpa [H.fundamentalFormI_apply] using (hV u hu v hv).1
  have hVJ := h0 fun u hu v hv ↦ by simpa [H.fundamentalFormJ_apply] using (hV u hu v hv).2.1
  have hVK := h0 fun u hu v hv ↦ by simpa [H.fundamentalFormK_apply] using (hV u hu v hv).2.2
  have hIJ := hp2 fun u hu v hv ↦ by
    rw [hH.inner_structI_left, H.structI_apply_structJ, real_inner_comm]
    simpa [H.fundamentalFormK_apply] using (hV v hv u hu).2.2
  have hIK := hp2 fun u hu v hv ↦ by
    rw [hH.inner_structI_left, H.structI_apply_structK, inner_neg_right, neg_neg, real_inner_comm]
    simpa [H.fundamentalFormJ_apply] using (hV v hv u hu).2.1
  have hJK := hp2 fun u hu v hv ↦ by
    rw [hH.inner_structJ_left, H.structJ_apply_structK, real_inner_comm]
    simpa [H.fundamentalFormI_apply] using (hV v hv u hu).1
  intro i j hij; fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
    first | exact hVI | exact hVJ | exact hVK | exact hIJ | exact hIK | exact hJK
          | exact hVI.symm | exact hVJ.symm | exact hVK.symm | exact hIJ.symm
          | exact hIK.symm | exact hJK.symm
/-- `I₀ V, J₀ V, K₀ V` have dimension `finrank ℝ V` and `quaternionicSpan H V` has dimension
`4 * finrank ℝ V` when `V` is tri-isotropic. -/
theorem IsTriIsotropic.finrank_quaternionicSpan [FiniteDimensional ℝ W]
    {H : LinearHypercomplexStructure W} (hH : H.IsHyperhermitian) {V : Submodule ℝ W}
    (hV : IsTriIsotropic H V) : finrank ℝ (V.map H.structI.toLinearMap) = finrank ℝ V ∧
      finrank ℝ (V.map H.structJ.toLinearMap) = finrank ℝ V ∧
      finrank ℝ (V.map H.structK.toLinearMap) = finrank ℝ V ∧
      finrank ℝ (quaternionicSpan H V) = 4 * finrank ℝ V := by
  have hd (J₀ : AlmostComplexStructure W) : finrank ℝ (V.map J₀.toLinearMap) = finrank ℝ V :=
    (V.equivMapOfInjective J₀.toLinearMap fun _ _ h ↦ by simpa using congrArg J₀ h).finrank_eq.symm
  have hfr {A B : Submodule ℝ W} (hAB : A ⟂ B) : finrank ℝ ↥(A ⊔ B) = finrank ℝ A + finrank ℝ B :=
    by have h := Submodule.finrank_sup_add_finrank_inf_eq A B
       rwa [disjoint_iff.mp hAB.disjoint, finrank_bot, add_zero] at h
  have hsup {A B C : Submodule ℝ W} (hA : A ⟂ C) (hB : B ⟂ C) : (A ⊔ B) ⟂ C :=
    Submodule.isOrtho_iff_inner_eq.mpr fun _ hx y hy ↦ by
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      rw [inner_add_left, Submodule.isOrtho_iff_inner_eq.mp hA a ha y hy,
        Submodule.isOrtho_iff_inner_eq.mp hB b hb y hy, add_zero]
  have hp := hV.pairwise_isOrtho hH
  have h01 : V ⟂ V.map H.structI.toLinearMap := hp (by decide : (0 : Fin 4) ≠ 1)
  have h02 : V ⟂ V.map H.structJ.toLinearMap := hp (by decide : (0 : Fin 4) ≠ 2)
  have h12 : V.map H.structI.toLinearMap ⟂ V.map H.structJ.toLinearMap :=
    hp (by decide : (1 : Fin 4) ≠ 2)
  have h03 : V ⟂ V.map H.structK.toLinearMap := hp (by decide : (0 : Fin 4) ≠ 3)
  have h13 : V.map H.structI.toLinearMap ⟂ V.map H.structK.toLinearMap :=
    hp (by decide : (1 : Fin 4) ≠ 3)
  have h23 : V.map H.structJ.toLinearMap ⟂ V.map H.structK.toLinearMap :=
    hp (by decide : (2 : Fin 4) ≠ 3)
  refine ⟨hd H.structI, hd H.structJ, hd H.structK, ?_⟩
  rw [quaternionicSpan_def, hfr (hsup (hsup h03 h13) h23), hfr (hsup h02 h12), hfr h01,
    hd H.structI, hd H.structJ, hd H.structK]; ring
/-- The hyperkähler horizontal subspace `ℋ` is invariant under `I₀`. -/
theorem mem_hyperkahlerHorizontal_structI {H : LinearHypercomplexStructure W}
    (hH : H.IsHyperhermitian) {V : Submodule ℝ W} {w : W}
    (hw : w ∈ hyperkahlerHorizontal H V) : H.structI w ∈ hyperkahlerHorizontal H V := by
  rw [hyperkahlerHorizontal_def, Submodule.mem_orthogonal] at hw ⊢; intro u hu
  rw [real_inner_comm, hH.inner_structI_left, real_inner_comm, neg_eq_zero]
  refine hw (H.structI u) ((?_ : (quaternionicSpan H V).map H.structI.toLinearMap ≤ _)
    (Submodule.mem_map_of_mem hu))
  rw [quaternionicSpan_def, Submodule.map_sup, Submodule.map_sup, Submodule.map_sup]
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩; exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem hv)))
  all_goals rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  · exact H.structI.apply_apply v ▸
      neg_mem (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hv)))
  · exact H.structI_apply_structJ v ▸ Submodule.mem_sup_right (Submodule.mem_map_of_mem hv)
  · exact H.structI_apply_structK v ▸
      neg_mem (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_map_of_mem hv)))
/-- The hyperkähler horizontal subspace `ℋ` is invariant under `J₀`. -/
theorem mem_hyperkahlerHorizontal_structJ {H : LinearHypercomplexStructure W}
    (hH : H.IsHyperhermitian) {V : Submodule ℝ W} {w : W}
    (hw : w ∈ hyperkahlerHorizontal H V) : H.structJ w ∈ hyperkahlerHorizontal H V := by
  rw [hyperkahlerHorizontal_def, Submodule.mem_orthogonal] at hw ⊢; intro u hu
  rw [real_inner_comm, hH.inner_structJ_left, real_inner_comm, neg_eq_zero]
  refine hw (H.structJ u) ((?_ : (quaternionicSpan H V).map H.structJ.toLinearMap ≤ _)
    (Submodule.mem_map_of_mem hu))
  rw [quaternionicSpan_def, Submodule.map_sup, Submodule.map_sup, Submodule.map_sup]
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_map_of_mem hv))
  all_goals rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  · exact H.structJ_apply_structI v ▸
      neg_mem (Submodule.mem_sup_right (Submodule.mem_map_of_mem hv))
  · exact H.structJ.apply_apply v ▸
      neg_mem (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hv)))
  · exact H.structJ_apply_structK v ▸ Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem hv)))
/-- The hyperkähler horizontal subspace `ℋ` is invariant under `K₀`. -/
theorem mem_hyperkahlerHorizontal_structK {H : LinearHypercomplexStructure W}
    (hH : H.IsHyperhermitian) {V : Submodule ℝ W} {w : W}
    (hw : w ∈ hyperkahlerHorizontal H V) : H.structK w ∈ hyperkahlerHorizontal H V :=
  H.structI_apply_structJ w ▸
    mem_hyperkahlerHorizontal_structI hH (mem_hyperkahlerHorizontal_structJ hH hw)
/-- The restricted `LinearHypercomplexStructure` induced on `hyperkahlerHorizontal H V`. -/
def hyperkahlerHorizontalStructure (H : LinearHypercomplexStructure W)
    (hH : H.IsHyperhermitian) (V : Submodule ℝ W) :
    LinearHypercomplexStructure (hyperkahlerHorizontal H V) where
  structI := ⟨H.structI.toLinearMap.restrict (fun _ ↦ mem_hyperkahlerHorizontal_structI hH),
    LinearMap.ext fun w ↦ Subtype.ext (H.structI.apply_apply w.1)⟩
  structJ := ⟨H.structJ.toLinearMap.restrict (fun _ ↦ mem_hyperkahlerHorizontal_structJ hH),
    LinearMap.ext fun w ↦ Subtype.ext (H.structJ.apply_apply w.1)⟩
  structK := ⟨H.structK.toLinearMap.restrict (fun _ ↦ mem_hyperkahlerHorizontal_structK hH),
    LinearMap.ext fun w ↦ Subtype.ext (H.structK.apply_apply w.1)⟩
  comp_structI_structJ := LinearMap.ext fun w ↦ Subtype.ext (H.structI_apply_structJ w.1)
/-- The restricted linear hypercomplex structure on `hyperkahlerHorizontal H V` is
hyperhermitian. -/
theorem isHyperhermitian_hyperkahlerHorizontalStructure (H : LinearHypercomplexStructure W)
    (hH : H.IsHyperhermitian) (V : Submodule ℝ W) :
    (hyperkahlerHorizontalStructure H hH V).IsHyperhermitian :=
  LinearHypercomplexStructure.isHyperhermitian_of_structI_structJ
    (fun u v ↦ hH.inner_structI u.1 v.1) (fun u v ↦ hH.inner_structJ u.1 v.1)
/-- **Linear quaternionic reduction dimension formula**: `finrank ℝ ℋ + 4 * finrank ℝ V =
finrank ℝ W`. -/
theorem IsTriIsotropic.finrank_hyperkahlerHorizontal_add_four_mul [FiniteDimensional ℝ W]
    {H : LinearHypercomplexStructure W} (hH : H.IsHyperhermitian) {V : Submodule ℝ W}
    (hV : IsTriIsotropic H V) :
    finrank ℝ (hyperkahlerHorizontal H V) + 4 * finrank ℝ V = finrank ℝ W := by
  rw [hyperkahlerHorizontal_def, ← (hV.finrank_quaternionicSpan hH).2.2.2, add_comm]
  exact Submodule.finrank_add_finrank_orthogonal (quaternionicSpan H V)

end LinearReduction
end PaperLib.Symplectic

/-! ### 2. Manifold Hitchin–Karlhede–Lindström–Roček hyperkähler quotient descent -/

namespace PaperLib.SmoothHypercomplexStructure
section QuotientDescent
open TauCeti.SmoothHypercomplexStructure

variable {E H_mod M E_Z H_Z Z E_Q H_Q Q 𝔤 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
private theorem fundamentalForm_eq_bilinFormAt {H : SmoothHypercomplexStructure I M}
    (hH : H.IsHyperhermitian) (x : M) :
    (H.atPoint x).fundamentalFormI = H.structI.fundamentalTwoForm.bilinFormAt x ∧
      (H.atPoint x).fundamentalFormJ = H.structJ.fundamentalTwoForm.bilinFormAt x ∧
      (H.atPoint x).fundamentalFormK = H.structK.fundamentalTwoForm.bilinFormAt x := by
  obtain ⟨hI, hJ, hK⟩ := isHyperhermitian_iff.mp hH
  refine ⟨LinearMap.ext₂ fun u v ↦ ?_, LinearMap.ext₂ fun u v ↦ ?_, LinearMap.ext₂ fun u v ↦ ?_⟩
  · rw [LinearHypercomplexStructure.fundamentalFormI_apply, atPoint_structI,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply, SmoothForm.bilinFormAt_apply,
      hI.fundamentalTwoForm_eval₂_eq]
  · rw [LinearHypercomplexStructure.fundamentalFormJ_apply, atPoint_structJ,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply, SmoothForm.bilinFormAt_apply,
      hJ.fundamentalTwoForm_eval₂_eq]
  · rw [LinearHypercomplexStructure.fundamentalFormK_apply, atPoint_structK,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply, SmoothForm.bilinFormAt_apply,
      hK.fundamentalTwoForm_eval₂_eq]
variable [NormedAddCommGroup E_Z] [NormedSpace ℝ E_Z] [TopologicalSpace H_Z]
  {I_Z : ModelWithCorners ℝ E_Z H_Z} [TopologicalSpace Z] [ChartedSpace H_Z Z]
  [NormedAddCommGroup E_Q] [NormedSpace ℝ E_Q] [TopologicalSpace H_Q]
  {I_Q : ModelWithCorners ℝ E_Q H_Q} [TopologicalSpace Q] [ChartedSpace H_Q Q]
  [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
private abbrev jointKer {H : SmoothHypercomplexStructure I M} {a : InfinitesimalAction 𝔤 I M}
    {μI μJ μK : M → Module.Dual ℝ 𝔤} (hμ : H.IsHyperkahlerMomentMap a μI μJ μK) (x : M) :=
  LinearMap.ker (hμ.2.1.differential x) ⊓ LinearMap.ker (hμ.2.2.1.differential x) ⊓
    LinearMap.ker (hμ.2.2.2.differential x)
/-- On a constant joint level `(νI, νJ, νK)` containing `ker dμI ⊓ ker dμJ ⊓ ker dμK` in
`range dι`, `range dι` equals `ker dμI ⊓ ker dμJ ⊓ ker dμK`. -/
theorem IsHyperkahlerMomentMap.range_mfderiv_eq_ker_of_jointLevel
    {H : SmoothHypercomplexStructure I M} {a : InfinitesimalAction 𝔤 I M}
    {μI μJ μK : M → Module.Dual ℝ 𝔤} (hμ : H.IsHyperkahlerMomentMap a μI μJ μK)
    (νI νJ νK : Module.Dual ℝ 𝔤) {ι : Z → M} (hι : ContMDiff I_Z I ∞ ι)
    (hlevel : ∀ z : Z, μI (ι z) = νI ∧ μJ (ι z) = νJ ∧ μK (ι z) = νK)
    (hker_le : ∀ z : Z, LinearMap.ker (hμ.2.1.differential (ι z)) ⊓
      LinearMap.ker (hμ.2.2.1.differential (ι z)) ⊓ LinearMap.ker (hμ.2.2.2.differential (ι z)) ≤
        LinearMap.range (mfderiv I_Z I ι z).toLinearMap) (z : Z) :
    LinearMap.range (mfderiv I_Z I ι z).toLinearMap =
      LinearMap.ker (hμ.2.1.differential (ι z)) ⊓ LinearMap.ker (hμ.2.2.1.differential (ι z)) ⊓
        LinearMap.ker (hμ.2.2.2.differential (ι z)) := by
  have hm {σ : SmoothTwoForm I M} {μ : M → Module.Dual ℝ 𝔤} (hσμ : σ.IsMomentMap a μ)
      (ν : Module.Dual ℝ 𝔤) (hl : ∀ w : Z, μ (ι w) = ν) (u : TangentSpace I_Z z) :
      (mfderiv I_Z I ι z).toLinearMap u ∈ LinearMap.ker (hσμ.differential (ι z)) := by
    rw [LinearMap.mem_ker]; ext ξ; rw [LinearMap.zero_apply, hσμ.differential_apply]
    have hc := DFunLike.congr_fun
      (mvfderiv_comp z (hσμ.mdifferentiableAt ξ (ι z)) (hι.mdifferentiableAt (by simp))) u
    have hconst : ((fun y ↦ μ y ξ) ∘ ι) = fun _ ↦ ν ξ := funext fun w ↦ by simp [hl w]
    change mvfderiv I (fun y ↦ μ y ξ) (ι z) (mfderiv I_Z I ι z u) = 0
    rw [← ContinuousLinearMap.comp_apply, ← hc, hconst, mvfderiv_const, zero_apply]
  exact le_antisymm (by rintro _ ⟨u, rfl⟩; exact ⟨⟨hm hμ.2.1 νI (fun w ↦ (hlevel w).1) u,
    hm hμ.2.2.1 νJ (fun w ↦ (hlevel w).2.1) u⟩, hm hμ.2.2.2 νK (fun w ↦ (hlevel w).2.2) u⟩)
    (hker_le z)
variable [RiemannianBundle (fun z : Z ↦ TangentSpace I_Z z)]
private theorem map_orthogonal_ker_eq_hyperkahlerHorizontal {H : SmoothHypercomplexStructure I M}
    (hH : H.IsHyperhermitian) {a : InfinitesimalAction 𝔤 I M}
    {μI μJ μK : M → Module.Dual ℝ 𝔤} (hμ : H.IsHyperkahlerMomentMap a μI μJ μK) {ι : Z → M}
    {p : Z → Q} (hι_metric : ∀ (z : Z) (u v : TangentSpace I_Z z),
      ⟪mfderiv I_Z I ι z u, mfderiv I_Z I ι z v⟫ = ⟪u, v⟫)
    (hrange : ∀ z : Z, LinearMap.range (mfderiv I_Z I ι z).toLinearMap = jointKer hμ (ι z))
    (hvert : ∀ z : Z,
      ((mfderiv I_Z I_Q p z).ker).map (mfderiv I_Z I ι z).toLinearMap = a.orbitTangent (ι z))
    (z : Z) : ((mfderiv I_Z I_Q p z).kerᗮ).map (mfderiv I_Z I ι z).toLinearMap =
      Symplectic.hyperkahlerHorizontal (H.atPoint (ι z)) (a.orbitTangent (ι z)) := by
  obtain ⟨hfI, hfJ, hfK⟩ := fundamentalForm_eq_bilinFormAt hH (ι z)
  have hrange' : LinearMap.range (mfderiv I_Z I ι z).toLinearMap =
      (H.atPoint (ι z)).fundamentalFormI.orthogonal (a.orbitTangent (ι z)) ⊓
        (H.atPoint (ι z)).fundamentalFormJ.orthogonal (a.orbitTangent (ι z)) ⊓
        (H.atPoint (ι z)).fundamentalFormK.orthogonal (a.orbitTangent (ι z)) := by
    rw [hrange z, jointKer, hμ.2.1.ker_differential, hμ.2.2.1.ker_differential,
      hμ.2.2.2.ker_differential, hfI, hfJ, hfK]
  rw [Symplectic.hyperkahlerHorizontal_eq_inf_orthogonal]; ext y
  simp only [Submodule.mem_map, Submodule.mem_inf]
  refine ⟨fun ⟨u, hu, hye⟩ ↦ ?_, fun ⟨⟨⟨hp, hI⟩, hJ⟩, hK⟩ ↦ ?_⟩
  · have hm : (mfderiv I_Z I ι z).toLinearMap u ∈
        LinearMap.range (mfderiv I_Z I ι z).toLinearMap := ⟨u, rfl⟩
    rw [hrange'] at hm; simp only [Submodule.mem_inf] at hm; subst hye
    refine ⟨⟨⟨?_, hm.1.1⟩, hm.1.2⟩, hm.2⟩; rw [Submodule.mem_orthogonal, ← hvert z]
    rintro _ ⟨k, hk, rfl⟩; exact (hι_metric z k u).symm ▸ (Submodule.mem_orthogonal _ _).mp hu k hk
  · obtain ⟨u, rfl⟩ : y ∈ LinearMap.range (mfderiv I_Z I ι z).toLinearMap :=
      hrange' ▸ ⟨⟨hI, hJ⟩, hK⟩
    refine ⟨u, (Submodule.mem_orthogonal _ _).mpr fun k hk ↦ ?_, rfl⟩; rw [← hι_metric z k u]
    exact (Submodule.mem_orthogonal _ _).mp hp _ (hvert z ▸ Submodule.mem_map_of_mem hk)
variable [FiniteDimensional ℝ E_Z]
private theorem ker_mpullback_fundamentalTwoForm_eq [IsManifold I_Z ∞ Z]
    {H : SmoothHypercomplexStructure I M} (hH : H.IsHyperhermitian)
    {a : InfinitesimalAction 𝔤 I M} {μI μJ μK : M → Module.Dual ℝ 𝔤}
    (hμ : H.IsHyperkahlerMomentMap a μI μJ μK) {ι : Z → M} (hι : ContMDiff I_Z I ∞ ι) {p : Z → Q}
    (hι_metric : ∀ (z : Z) (u v : TangentSpace I_Z z),
      ⟪mfderiv I_Z I ι z u, mfderiv I_Z I ι z v⟫ = ⟪u, v⟫)
    (hrange : ∀ z : Z, LinearMap.range (mfderiv I_Z I ι z).toLinearMap = jointKer hμ (ι z))
    (hvert : ∀ z : Z,
      ((mfderiv I_Z I_Q p z).ker).map (mfderiv I_Z I ι z).toLinearMap = a.orbitTangent (ι z))
    (z : Z) : LinearMap.ker ((SmoothForm.mpullback ι hι H.structI.fundamentalTwoForm).bilinFormAt
      z) = (mfderiv I_Z I_Q p z).ker := by
  have hH_at := (isHyperhermitian_iff_forall_atPoint H).mp hH (ι z)
  have hmap := map_orthogonal_ker_eq_hyperkahlerHorizontal hH hμ hι_metric hrange hvert z
  have hsub_ker : (mfderiv I_Z I_Q p z).ker ≤
      LinearMap.ker ((SmoothForm.mpullback ι hι H.structI.fundamentalTwoForm).bilinFormAt z) := by
    intro k hk; rw [LinearMap.mem_ker]; ext w
    rw [LinearMap.zero_apply, SmoothForm.bilinFormAt_apply, SmoothForm.eval₂_mpullback]
    have hm : (mfderiv I_Z I ι z).toLinearMap w ∈
        LinearMap.range (mfderiv I_Z I ι z).toLinearMap := ⟨w, rfl⟩
    rw [hrange z, jointKer, Submodule.mem_inf, Submodule.mem_inf] at hm; have hkw := hm.1.1
    rw [hμ.2.1.ker_differential, LinearMap.BilinForm.mem_orthogonal_iff] at hkw
    simpa [SmoothForm.bilinFormAt_apply] using hkw _ (hvert z ▸ Submodule.mem_map_of_mem hk)
  refine le_antisymm ?_ hsub_ker; intro u hu; let P := (mfderiv I_Z I_Q p z).ker
  have hu_dec : P.starProjection u + Pᗮ.starProjection u = u :=
    Submodule.starProjection_add_starProjection_orthogonal (K := P) u
  have huH_ker : Pᗮ.starProjection u ∈ LinearMap.ker
      ((SmoothForm.mpullback ι hι H.structI.fundamentalTwoForm).bilinFormAt z) :=
    eq_sub_of_add_eq' hu_dec ▸ sub_mem hu (hsub_ker (Submodule.starProjection_apply_mem P u))
  have hI_uH : H.structI (ι z) (mfderiv I_Z I ι z (Pᗮ.starProjection u)) ∈
      (Pᗮ).map (mfderiv I_Z I ι z).toLinearMap := by
    rw [hmap]; simpa only [← SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      ← atPoint_structI] using Symplectic.mem_hyperkahlerHorizontal_structI hH_at
        (hmap ▸ Submodule.mem_map_of_mem (Submodule.starProjection_apply_mem Pᗮ u))
  rcases Submodule.mem_map.mp hI_uH with ⟨w, -, hw_eq⟩
  have hz : ((SmoothForm.mpullback ι hι H.structI.fundamentalTwoForm).bilinFormAt z)
      (Pᗮ.starProjection u) w = 0 := by rw [LinearMap.mem_ker.mp huH_ker, LinearMap.zero_apply]
  rw [SmoothForm.bilinFormAt_apply, SmoothForm.eval₂_mpullback,
    (isHyperhermitian_iff.mp hH).1.fundamentalTwoForm_eval₂_eq, ← hw_eq] at hz
  have hdu0 : mfderiv I_Z I ι z (Pᗮ.starProjection u) = 0 :=
    H.structI.injective (ι z) (by simpa using hw_eq.symm.trans (inner_self_eq_zero.mp hz))
  have huH0 : Pᗮ.starProjection u = 0 :=
    inner_self_eq_zero.mp ((hι_metric z _ _).symm.trans (by rw [hdu0, inner_zero_left]))
  rw [← hu_dec, huH0, add_zero]; exact Submodule.starProjection_apply_mem P u
variable [FiniteDimensional ℝ E_Q] [RiemannianBundle (fun q : Q ↦ TangentSpace I_Q q)]

section QuotientExistence
variable [IsManifold I_Z ∞ Z] [I_Z.Boundaryless] [IsManifold I_Q ∞ Q]
  [IsContMDiffRiemannianBundle I_Q ∞ E_Q (fun q : Q ↦ TangentSpace I_Q q)]
/-- **Hitchin–Karlhede–Lindström–Roček Hyperkähler Quotient Descent**: `Q` carries a unique
hyperkähler structure descending the basic pullbacks `ι^* ω_I, ι^* ω_J, ι^* ω_K`. -/
theorem IsHyperkahler.existsUnique_hyperkahler_quotient {H : SmoothHypercomplexStructure I M}
    (hHK : H.IsHyperkahler) {a : InfinitesimalAction 𝔤 I M} {μI μJ μK : M → Module.Dual ℝ 𝔤}
    (hμ : H.IsHyperkahlerMomentMap a μI μJ μK) {ι : Z → M} (hι : ContMDiff I_Z I ∞ ι)
    (hι_metric : ∀ (z : Z) (u v : TangentSpace I_Z z),
      ⟪mfderiv I_Z I ι z u, mfderiv I_Z I ι z v⟫ = ⟪u, v⟫)
    (hrange : ∀ z : Z, LinearMap.range (mfderiv I_Z I ι z).toLinearMap =
      LinearMap.ker (hμ.2.1.differential (ι z)) ⊓ LinearMap.ker (hμ.2.2.1.differential (ι z)) ⊓
        LinearMap.ker (hμ.2.2.2.differential (ι z)))
    {p : Z → Q} (hp : IsRiemannianSubmersion I_Z I_Q p) (hsurj : Surjective p) (hvert : ∀ z : Z,
      ((mfderiv I_Z I_Q p z).ker).map (mfderiv I_Z I ι z).toLinearMap = a.orbitTangent (ι z))
    (hbasicI : RoughForm.IsBasic I_Q p (SmoothForm.mpullback ι hι H.structI.fundamentalTwoForm).1)
    (hbasicJ : RoughForm.IsBasic I_Q p (SmoothForm.mpullback ι hι H.structJ.fundamentalTwoForm).1)
    (hbasicK : RoughForm.IsBasic I_Q p
      (SmoothForm.mpullback ι hι H.structK.fundamentalTwoForm).1) :
    ∃! H_red : SmoothHypercomplexStructure I_Q Q, H_red.IsHyperkahler ∧
      SmoothForm.mpullback p hp.isSubmersion.contMDiff H_red.structI.fundamentalTwoForm =
        SmoothForm.mpullback ι hι H.structI.fundamentalTwoForm ∧
      SmoothForm.mpullback p hp.isSubmersion.contMDiff H_red.structJ.fundamentalTwoForm =
        SmoothForm.mpullback ι hι H.structJ.fundamentalTwoForm ∧
      SmoothForm.mpullback p hp.isSubmersion.contMDiff H_red.structK.fundamentalTwoForm =
        SmoothForm.mpullback ι hι H.structK.fundamentalTwoForm := by
  have hH := hHK.isHyperhermitian
  have hcyc {G : SmoothHypercomplexStructure I M} {μ₁ μ₂ μ₃ : M → Module.Dual ℝ 𝔤}
      (hG : G.IsHyperkahlerMomentMap a μ₁ μ₂ μ₃) : G.cycle.IsHyperkahlerMomentMap a μ₂ μ₃ μ₁ :=
    ⟨fun ξ ↦ ⟨⟨(hG.1 ξ).1.1, fun _ hW x ↦
      ⟨((hG.1 ξ).1.2 hW x).2.1, ((hG.1 ξ).1.2 hW x).2.2, ((hG.1 ξ).1.2 hW x).1⟩⟩, (hG.1 ξ).2⟩,
      hG.2.2.1, hG.2.2.2, hG.2.1⟩
  have hμ_cyc := hcyc hμ; have hμ_cyc2 := hcyc hμ_cyc
  let αI := SmoothForm.mpullback ι hι H.structI.fundamentalTwoForm
  let αJ := SmoothForm.mpullback ι hι H.structJ.fundamentalTwoForm
  let αK := SmoothForm.mpullback ι hι H.structK.fundamentalTwoForm
  obtain ⟨hcI, hcJ, hcK⟩ := (hH.isHyperkahler_iff_isClosed).mp hHK
  let ωI_r : SmoothTwoForm I_Q Q := SmoothForm.descendedForm hp.isSubmersion hsurj αI hbasicI
  let ωJ_r : SmoothTwoForm I_Q Q := SmoothForm.descendedForm hp.isSubmersion hsurj αJ hbasicJ
  let ωK_r : SmoothTwoForm I_Q Q := SmoothForm.descendedForm hp.isSubmersion hsurj αK hbasicK
  have hsI : ωI_r.IsSymplectic := (SmoothTwoForm.isSymplectic_descendedForm_iff).mpr
    ⟨hcI.mpullback ι hι, ker_mpullback_fundamentalTwoForm_eq hH hμ hι hι_metric hrange hvert⟩
  have hsJ : ωJ_r.IsSymplectic := (SmoothTwoForm.isSymplectic_descendedForm_iff).mpr
    ⟨hcJ.mpullback ι hι, ker_mpullback_fundamentalTwoForm_eq hH.cycle hμ_cyc hι hι_metric
      (fun z ↦ by rw [hrange z]; ext v; simp only [jointKer, Submodule.mem_inf]; tauto) hvert⟩
  have hsK : ωK_r.IsSymplectic := (SmoothTwoForm.isSymplectic_descendedForm_iff).mpr
    ⟨hcK.mpullback ι hι, ker_mpullback_fundamentalTwoForm_eq hH.cycle.cycle hμ_cyc2 hι hι_metric
      (fun z ↦ by rw [hrange z]; ext v; simp only [jointKer, Submodule.mem_inf]; tauto) hvert⟩
  let L (z : Z) (u : TangentSpace I_Q (p z)) : TangentSpace I (ι z) :=
    mfderiv I_Z I ι z (hp.horizontalLift z u)
  have hL_in (z : Z) (u w : TangentSpace I_Q (p z)) : ⟪L z u, L z w⟫ = ⟪u, w⟫ :=
    (hι_metric z _ _).trans ((hp.horizontalLift z).inner_map_map u w)
  have hL_inj (z : Z) : Injective (L z) := fun u w h ↦ sub_eq_zero.mp <| inner_self_eq_zero.mp <|
    (hL_in z (u - w) (u - w)).symm.trans
      (by rw [show L z (u - w) = 0 by simp [L, h], inner_zero_left])
  have hL_mem (z : Z) (u : TangentSpace I_Q (p z)) :
      L z u ∈ Symplectic.hyperkahlerHorizontal (H.atPoint (ι z)) (a.orbitTangent (ι z)) :=
    map_orthogonal_ker_eq_hyperkahlerHorizontal hH hμ hι_metric hrange hvert z ▸
      Submodule.mem_map_of_mem (hp.horizontalLift_mem_orthogonal_ker z u)
  have hinter (ω_r : SmoothTwoForm I_Q Q) (J_a : SmoothAlmostComplexStructure I M)
      (hJa : J_a.IsRiemannianHermitian) (α : SmoothTwoForm I_Z Z)
      (hα : α = SmoothForm.mpullback ι hι J_a.fundamentalTwoForm)
      (hb : RoughForm.IsBasic I_Q p α.1)
      (hω : ω_r = SmoothForm.descendedForm hp.isSubmersion hsurj α hb)
      (hinv : ∀ z u, J_a (ι z) (L z u) ∈
        Symplectic.hyperkahlerHorizontal (H.atPoint (ι z)) (a.orbitTangent (ι z)))
      (z : Z) (u : TangentSpace I_Q (p z)) :
      L z (ω_r.innerOperator (p z) u) = J_a (ι z) (L z u) := by
    have hy := hinv z u
    rw [← map_orthogonal_ker_eq_hyperkahlerHorizontal hH hμ hι_metric hrange hvert z] at hy
    rcases Submodule.mem_map.mp hy with ⟨y₀, hy₀, hye⟩
    have hv : L z (mfderiv I_Z I_Q p z y₀) = J_a (ι z) (L z u) := by
      dsimp only [L]; rw [hp.horizontalLift_mfderiv_of_mem z hy₀]; exact hye
    suffices ω_r.innerOperator (p z) u = mfderiv I_Z I_Q p z y₀ by rw [this, hv]
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [SmoothTwoForm.inner_innerOperator_apply, ← hL_in z _ w, hv, hω]
    calc (SmoothForm.descendedForm hp.isSubmersion hsurj α hb).eval₂ (p z) u w
        = (SmoothForm.descendedForm hp.isSubmersion hsurj α hb).eval₂ (p z)
            (mfderiv I_Z I_Q p z (hp.horizontalLift z u))
            (mfderiv I_Z I_Q p z (hp.horizontalLift z w)) := by simp
      _ = α.eval₂ z (hp.horizontalLift z u) (hp.horizontalLift z w) :=
          SmoothTwoForm.eval₂_descendedForm_mfderiv z _ _
      _ = ⟪J_a (ι z) (L z u), L z w⟫ := by
          rw [hα, SmoothForm.eval₂_mpullback ι hι, hJa.fundamentalTwoForm_eval₂_eq]
  obtain ⟨hHI, hHJ, hHK0⟩ := isHyperhermitian_iff.mp hH
  have hHz (z : Z) := (isHyperhermitian_iff_forall_atPoint H).mp hH (ι z)
  have hinterI := hinter ωI_r H.structI hHI αI rfl hbasicI rfl fun z u ↦ by
    simpa only [← SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← atPoint_structI]
      using Symplectic.mem_hyperkahlerHorizontal_structI (hHz z) (hL_mem z u)
  have hinterJ := hinter ωJ_r H.structJ hHJ αJ rfl hbasicJ rfl fun z u ↦ by
    simpa only [← SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← atPoint_structJ]
      using Symplectic.mem_hyperkahlerHorizontal_structJ (hHz z) (hL_mem z u)
  have hinterK := hinter ωK_r H.structK hHK0 αK rfl hbasicK rfl fun z u ↦ by
    simpa only [← SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ← atPoint_structK]
      using Symplectic.mem_hyperkahlerHorizontal_structK (hHz z) (hL_mem z u)
  let mkACS (ω_r : SmoothTwoForm I_Q Q) (J_a : SmoothAlmostComplexStructure I M)
      (hi : ∀ z u, L z (ω_r.innerOperator (p z) u) = J_a (ι z) (L z u)) :
      SmoothAlmostComplexStructure I_Q Q := ⟨ω_r.innerOperator, fun q ↦ by
    obtain ⟨z, rfl⟩ := hsurj q; ext u; exact hL_inj z (by simp [hi, L])⟩
  let H_red : SmoothHypercomplexStructure I_Q Q :=
    { structI := mkACS ωI_r H.structI hinterI, structJ := mkACS ωJ_r H.structJ hinterJ
      structK := mkACS ωK_r H.structK hinterK
      comp_structI_structJ := fun q u ↦ by
        obtain ⟨z, rfl⟩ := hsurj q; refine hL_inj z ?_
        change L z (ωI_r.innerOperator (p z) (ωJ_r.innerOperator (p z) u)) =
          L z (ωK_r.innerOperator (p z) u); rw [hinterI, hinterJ, hinterK, H.comp_structI_structJ] }
  have hHerm_red : H_red.IsHyperhermitian := isHyperhermitian_of_structI_structJ
    (SmoothAlmostComplexStructure.isRiemannianHermitian_iff.mpr fun q u w ↦ by
      obtain ⟨z, rfl⟩ := hsurj q
      change ⟪ωI_r.innerOperator (p z) u, ωI_r.innerOperator (p z) w⟫ = _
      rw [← hL_in z, hinterI, hinterI, hHI.inner_apply, hL_in z])
    (SmoothAlmostComplexStructure.isRiemannianHermitian_iff.mpr fun q u w ↦ by
      obtain ⟨z, rfl⟩ := hsurj q
      change ⟪ωJ_r.innerOperator (p z) u, ωJ_r.innerOperator (p z) w⟫ = _
      rw [← hL_in z, hinterJ, hinterJ, hHJ.inner_apply, hL_in z])
  have hfund {J_r : SmoothAlmostComplexStructure I_Q Q} {ω_r : SmoothTwoForm I_Q Q}
      (hJr : J_r.IsRiemannianHermitian) (hJ_eq : J_r.toEndomorphism = ω_r.innerOperator) :
      J_r.fundamentalTwoForm = ω_r := SmoothBundleForm.ext_eval₂ fun q u w ↦ by
    rw [hJr.fundamentalTwoForm_eval₂_eq, show J_r q u = ω_r.innerOperator q u from
      congrArg (fun S ↦ S q u) hJ_eq]; exact SmoothTwoForm.inner_innerOperator_apply ω_r q u w
  obtain ⟨hrI, hrJ, hrK⟩ := isHyperhermitian_iff.mp hHerm_red
  have hfundI := hfund hrI rfl; have hfundJ := hfund hrJ rfl; have hfundK := hfund hrK rfl
  refine ⟨H_red, ⟨(hHerm_red.isHyperkahler_iff_isClosed).mpr
    ⟨hfundI ▸ hsI.isClosed, hfundJ ▸ hsJ.isClosed, hfundK ▸ hsK.isClosed⟩,
    hfundI ▸ SmoothForm.mpullback_descendedForm, hfundJ ▸ SmoothForm.mpullback_descendedForm,
    hfundK ▸ SmoothForm.mpullback_descendedForm⟩, ?_⟩
  rintro H' ⟨hHK', hpI, hpJ, -⟩
  obtain ⟨hI', hJ', -⟩ := isHyperhermitian_iff.mp hHK'.isHyperhermitian
  have hI_eq : H'.structI.fundamentalTwoForm = ωI_r := (SmoothForm.eq_descendedForm_iff
    (hf := hp.isSubmersion) (hsurj := hsurj) (hα := hbasicI)).mpr hpI
  have hJ_eq : H'.structJ.fundamentalTwoForm = ωJ_r := (SmoothForm.eq_descendedForm_iff
    (hf := hp.isSubmersion) (hsurj := hsurj) (hα := hbasicJ)).mpr hpJ
  exact ext_of_structI_structJ (SmoothAlmostComplexStructure.eq_of_inner_eq (σ := ωI_r)
      (fun q u v ↦ by rw [← hI_eq, hI'.fundamentalTwoForm_eval₂_apply_right])
      (fun q u v ↦ by rw [← hfundI, hrI.fundamentalTwoForm_eval₂_apply_right]))
    (SmoothAlmostComplexStructure.eq_of_inner_eq (σ := ωJ_r)
      (fun q u v ↦ by rw [← hJ_eq, hJ'.fundamentalTwoForm_eval₂_apply_right])
      (fun q u v ↦ by rw [← hfundJ, hrJ.fundamentalTwoForm_eval₂_apply_right]))

end QuotientExistence

/-- **Manifold hyperkähler quotient dimension formula**: `finrank ℝ E_Q + 4 * finrank ℝ 𝔤 =
finrank ℝ E` when `a.isotropy (ι z₀) = ⊥`. -/
theorem IsHyperkahler.finrank_hyperkahler_quotient
    {H : SmoothHypercomplexStructure I M} (hHK : H.IsHyperkahler)
    {a : InfinitesimalAction 𝔤 I M} {μI μJ μK : M → Module.Dual ℝ 𝔤}
    (hμ : H.IsHyperkahlerMomentMap a μI μJ μK) {ι : Z → M}
    (hι_metric : ∀ (z : Z) (u v : TangentSpace I_Z z),
      ⟪mfderiv I_Z I ι z u, mfderiv I_Z I ι z v⟫ = ⟪u, v⟫)
    (hrange : ∀ z : Z, LinearMap.range (mfderiv I_Z I ι z).toLinearMap =
      LinearMap.ker (hμ.2.1.differential (ι z)) ⊓ LinearMap.ker (hμ.2.2.1.differential (ι z)) ⊓
        LinearMap.ker (hμ.2.2.2.differential (ι z)))
    {p : Z → Q} (hp : IsRiemannianSubmersion I_Z I_Q p) (hvert : ∀ z : Z,
      ((mfderiv I_Z I_Q p z).ker).map (mfderiv I_Z I ι z).toLinearMap = a.orbitTangent (ι z))
    (z₀ : Z) (hfree : a.isotropy (ι z₀) = ⊥) : finrank ℝ E_Q + 4 * finrank ℝ 𝔤 = finrank ℝ E := by
  have hH := hHK.isHyperhermitian
  obtain ⟨hfI, hfJ, hfK⟩ := fundamentalForm_eq_bilinFormAt hH (ι z₀)
  have htri : Symplectic.IsTriIsotropic (H.atPoint (ι z₀)) (a.orbitTangent (ι z₀)) := by
    have hsub : a.orbitTangent (ι z₀) ≤ LinearMap.range (mfderiv I_Z I ι z₀).toLinearMap :=
      hvert z₀ ▸ fun _ ⟨w, _, hw⟩ ↦ ⟨w, hw⟩
    rw [hrange z₀, hμ.2.1.ker_differential, hμ.2.2.1.ker_differential, hμ.2.2.2.ker_differential,
      ← hfI, ← hfJ, ← hfK] at hsub
    refine Symplectic.isTriIsotropic_iff.mpr fun u hu v hv ↦ ?_; have hv' := hsub hv
    simp only [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff] at hv'
    exact ⟨hv'.1.1 u hu, hv'.1.2 u hu, hv'.2 u hu⟩
  have hmap := map_orthogonal_ker_eq_hyperkahlerHorizontal hH hμ hι_metric hrange hvert z₀
  have hι_inj : Injective (mfderiv I_Z I ι z₀).toLinearMap := fun u v huv ↦ sub_eq_zero.mp <|
    inner_self_eq_zero.mp <| (hι_metric z₀ (u - v) (u - v)).symm.trans
      (by rw [show mfderiv I_Z I ι z₀ (u - v) = 0 by simpa [sub_eq_zero] using huv,
        inner_zero_left])
  have hdim_horiz : finrank ℝ (Symplectic.hyperkahlerHorizontal (H.atPoint (ι z₀))
      (a.orbitTangent (ι z₀))) = finrank ℝ E_Q := by
    rw [← hmap, ← ((mfderiv I_Z I_Q p z₀).kerᗮ.equivMapOfInjective
      (mfderiv I_Z I ι z₀).toLinearMap hι_inj).finrank_eq, ← hp.range_horizontalLift z₀,
      ← LinearEquiv.finrank_eq (LinearEquiv.ofInjective (hp.horizontalLift z₀).toLinearMap
        (hp.horizontalLift z₀).injective)]; rfl
  rw [← hdim_horiz, ← a.finrank_orbitTangent_of_isotropy_eq_bot (x := ι z₀) hfree]
  exact htri.finrank_hyperkahlerHorizontal_add_four_mul
    ((isHyperhermitian_iff_forall_atPoint H).mp hH (ι z₀))

end QuotientDescent
end PaperLib.SmoothHypercomplexStructure

namespace PaperLib.Symplectic

/-! #### Concrete non-degenerate $\mathbb{H}^2 \to \mathbb{H}$ hyperkähler quotient witness -/

section QuatTwoWitness
attribute [local instance 100] LieRing.ofAssociativeRing
local instance instHyperkahlerPrequantIsLieAbelianReal : IsLieAbelian ℝ :=
  ⟨fun x y ↦ sub_eq_zero.2 (mul_comm x y)⟩
local notation "ℍ₂" => PiLp 2 fun _ : Fin 2 ↦ ℍ
local notation "Z₅" => WithLp 2 (ℝ × ℍ)
/-- Infinitesimal 1-dimensional translation action along `(1, 0)` on `ℍ²`. -/
def quatCoordZeroAction :
    InfinitesimalAction ℝ 𝓘(ℝ, PiLp 2 fun _ : Fin 2 ↦ ℍ) (PiLp 2 fun _ : Fin 2 ↦ ℍ) :=
  InfinitesimalAction.translation (LinearMap.toSpanSingleton ℝ ℍ₂ (WithLp.toLp 2 ![(1 : ℍ), 0]))
/-- Component `μ_i` (`i = 0, 1, 2` for `I, J, K`) of the hyperkähler moment map on `ℍ²`. -/
def quatCoordZeroMoment (i : Fin 3) (q : PiLp 2 fun _ : Fin 2 ↦ ℍ) : Module.Dual ℝ ℝ :=
  ((leftQuatHypercomplex_isHyperhermitian (Fin 2)).twistorSymplecticForm
    ⟨EuclideanSpace.single i 1, by simp⟩).translationMomentMap
    (LinearMap.toSpanSingleton ℝ ℍ₂ (WithLp.toLp 2 ![(1 : ℍ), 0])) q
private theorem fundamentalTwoForm_flatLeftQuat_one (J₀ : AlmostComplexStructure ℍ₂)
    (hHerm : J₀.constSmooth.IsRiemannianHermitian) (i : Fin 3)
    (htw : ∀ u, (leftQuatHypercomplex (Fin 2)).twistorEndo (EuclideanSpace.single i 1) u = J₀ u) :
    J₀.constSmooth.fundamentalTwoForm = ((leftQuatHypercomplex_isHyperhermitian
      (Fin 2)).twistorSymplecticForm ⟨EuclideanSpace.single i 1, by simp⟩).constSmooth :=
  SmoothBundleForm.ext_eval₂ fun q u w ↦ by
    rw [hHerm.fundamentalTwoForm_eval₂_eq, SymplecticForm.fromTangentSpace_constSmooth_apply,
      (leftQuatHypercomplex_isHyperhermitian (Fin 2)).twistorSymplecticForm_apply]
    change ⟪NormedSpace.fromTangentSpace q (J₀.constSmooth q u),
      NormedSpace.fromTangentSpace q w⟫ = _
    rw [AlmostComplexStructure.fromTangentSpace_constSmooth_apply, htw]
/-- `(quatCoordZeroMoment 0, quatCoordZeroMoment 1, quatCoordZeroMoment 2)` is a hyperkähler
moment map on `(PiLp 2 (fun _ : Fin 2 ↦ ℍ), flatLeftQuatHypercomplex (Fin 2))`. -/
theorem isHyperkahlerMomentMap_quatCoordZero :
    (flatLeftQuatHypercomplex (Fin 2)).IsHyperkahlerMomentMap quatCoordZeroAction
      (quatCoordZeroMoment 0) (quatCoordZeroMoment 1) (quatCoordZeroMoment 2) := by
  let τ : ℝ →ₗ[ℝ] ℍ₂ := LinearMap.toSpanSingleton ℝ ℍ₂ (WithLp.toLp 2 ![(1 : ℍ), 0])
  have hHK := isHyperkahler_flatLeftQuatHypercomplex (Fin 2)
  obtain ⟨hI, hJ, hK⟩ := SmoothHypercomplexStructure.isHyperhermitian_iff.mp hHK.isHyperhermitian
  refine ⟨fun t ↦ ?_, (fundamentalTwoForm_flatLeftQuat_one _ hI 0 fun _ ↦ by simp) ▸
      SymplecticForm.isMomentMap_translationMomentMap _ τ,
    (fundamentalTwoForm_flatLeftQuat_one _ hJ 1 fun _ ↦ by simp) ▸
      SymplecticForm.isMomentMap_translationMomentMap _ τ,
    (fundamentalTwoForm_flatLeftQuat_one _ hK 2 fun _ ↦ by simp) ▸
      SymplecticForm.isMomentMap_translationMomentMap _ τ⟩
  have hconst : (quatCoordZeroAction t : ℍ₂ → ℍ₂) = fun _ ↦ τ t :=
    funext fun _ ↦ InfinitesimalAction.translation_apply τ t _
  have hlc (q : ℍ₂) (u : TangentSpace 𝓘(ℝ, ℍ₂) q) :
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℍ₂) ℍ₂ (quatCoordZeroAction t) q u = 0 := by
    apply (tangentSpaceCastModel 𝓘(ℝ, ℍ₂) q).injective; rw [map_zero]
    have h := Manifold.leviCivitaConnection_eq_fderiv_model_space (F := ℍ₂)
      (V := quatCoordZeroAction t) (x := q) (hconst ▸ differentiableAt_const _)
      (tangentSpaceCastModel 𝓘(ℝ, ℍ₂) q u)
    rw [(tangentSpaceCastModel 𝓘(ℝ, ℍ₂) q).symm_apply_apply u] at h
    rw [h, hconst, fderiv_const_apply, zero_apply]
  refine ⟨hHK.isTriholomorphic_iff_leviCivita_comm.mpr
    ⟨contMDiff_vectorSpace_iff_contDiff.mpr (hconst ▸ contDiff_const),
      fun q v ↦ by simp only [hlc, map_zero, and_self]⟩, ?_⟩
  rw [(CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := ℍ₂)
    𝓘(ℝ, ℍ₂)).isKillingField_iff_inner_self
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := ℍ₂) 𝓘(ℝ, ℍ₂))]
  exact ⟨contMDiff_vectorSpace_iff_contDiff.mpr (hconst ▸ contDiff_const),
    fun q u ↦ by rw [hlc, inner_zero_left]⟩
/-- Isometric inclusion `(t, q) ↦ (t, q)` of the joint zero level `ℝ × ℍ` into `ℍ²`. -/
def quatJointLevelInclusion (z : WithLp 2 (ℝ × ℍ)) : PiLp 2 fun _ : Fin 2 ↦ ℍ :=
  WithLp.toLp 2 ![((WithLp.ofLp z).1 : ℍ), (WithLp.ofLp z).2]
/-- Orthogonal projection `(t, q) ↦ q` from the joint zero level `ℝ × ℍ` onto `ℍ`. -/
def quatQuotientProj (z : WithLp 2 (ℝ × ℍ)) : ℍ := (WithLp.ofLp z).2
private theorem inner_ts_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x : F}
    (v w : TangentSpace 𝓘(ℝ, F) x) :
    inner ℝ v w = inner ℝ (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w) :=
  rfl
private noncomputable def quatJointInclusionLI : Z₅ →ₗᵢ[ℝ] ℍ₂ := LinearMap.isometryOfInner
  { toFun := quatJointLevelInclusion
    map_add' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [quatJointLevelInclusion]
    map_smul' := fun _ _ ↦ PiLp.ext fun i ↦ by
      fin_cases i <;> ext <;> simp [quatJointLevelInclusion] }
  fun x y ↦ by rw [PiLp.inner_apply, Fin.sum_univ_two, WithLp.prod_inner_apply]
               simp [quatJointLevelInclusion, Quaternion.inner_def, mul_comm]
private theorem mfderiv_quatJointLevelInclusion (z : Z₅) :
    mfderiv 𝓘(ℝ, Z₅) 𝓘(ℝ, ℍ₂) quatJointLevelInclusion z =
      quatJointInclusionLI.toContinuousLinearMap := by
  ext v; rw [mfderiv_eq_fderiv]; change (NormedSpace.fromTangentSpace _).symm
    (fderiv ℝ quatJointInclusionLI.toContinuousLinearMap z (NormedSpace.fromTangentSpace z v)) = _
  rw [quatJointInclusionLI.toContinuousLinearMap.fderiv]; rfl
private noncomputable def quatQuotientProjCLM : Z₅ →L[ℝ] ℍ := (ContinuousLinearMap.snd ℝ ℝ ℍ).comp
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℍ).toContinuousLinearMap
private theorem mfderiv_quatQuotientProj (z : Z₅) :
    mfderiv 𝓘(ℝ, Z₅) 𝓘(ℝ, ℍ) quatQuotientProj z = quatQuotientProjCLM := by
  ext v; rw [mfderiv_eq_fderiv]; change (NormedSpace.fromTangentSpace _).symm
    (fderiv ℝ quatQuotientProjCLM z (NormedSpace.fromTangentSpace z v)) = _
  rw [quatQuotientProjCLM.fderiv]; rfl
private theorem isRiemannianSubmersion_quatQuotientProj :
    IsRiemannianSubmersion 𝓘(ℝ, Z₅) 𝓘(ℝ, ℍ) quatQuotientProj := by
  refine ⟨Manifold.IsSubmersionOfComplement.isSubmersion (F := ℝ)
    (Manifold.isSubmersionOfComplement_iff.mpr fun z ↦
      Manifold.IsSubmersionAtOfComplement.mk_of_continuousAt (f := quatQuotientProj)
        (I := 𝓘(ℝ, Z₅)) (J := 𝓘(ℝ, ℍ)) (n := ∞) quatQuotientProjCLM.continuous.continuousAt
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℍ).trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℍ))
        (chartAt Z₅ z) (chartAt ℍ (quatQuotientProj z)) (mem_chart_source Z₅ z)
        (mem_chart_source ℍ _) (IsManifold.chart_mem_maximalAtlas z)
        (IsManifold.chart_mem_maximalAtlas _) fun _ _ ↦ rfl), fun z v hv ↦ ?_⟩
  rw [mfderiv_quatQuotientProj] at hv
  have hv1 : (WithLp.ofLp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v)).1 = 0 := by
    have hw_ker : ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
        (WithLp.toLp 2 ((WithLp.ofLp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v)).1, 0))) ∈
        quatQuotientProjCLM.ker := by
      change quatQuotientProjCLM ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm _) = 0
      rw [NormedSpace.fromTangentSpace_symm_apply]; rfl
    have h0 := (Submodule.mem_orthogonal _ _).mp hv _ hw_ker
    rw [inner_ts_eq, ContinuousLinearEquiv.apply_symm_apply, WithLp.prod_inner_apply] at h0
    simpa [mul_self_eq_zero] using h0
  have hnorm_rhs : ‖v‖ = ‖(WithLp.ofLp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v)).2‖ := by
    rw [norm_tangentSpace_vectorSpace, norm_eq_sqrt_real_inner, WithLp.prod_inner_apply, hv1,
      inner_zero_left, zero_add, ← norm_eq_sqrt_real_inner]
  have hnorm_lhs : ‖mfderiv 𝓘(ℝ, Z₅) 𝓘(ℝ, ℍ) quatQuotientProj z v‖ =
      ‖(WithLp.ofLp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v)).2‖ := by
    rw [norm_tangentSpace_vectorSpace, mfderiv_quatQuotientProj,
      NormedSpace.fromTangentSpace_apply]
    exact congrArg norm (show quatQuotientProjCLM v =
      (WithLp.ofLp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v)).2 by
        rw [NormedSpace.fromTangentSpace_apply]; rfl)
  exact hnorm_lhs.trans hnorm_rhs.symm
/-- **Concrete 8-to-4 flat quaternionic hyperkähler reduction**: reducing `ℍ²` by
`quatCoordZeroAction` at level `(0, 0, 0)` along `quatQuotientProj` uniquely characterizes
`quatHypercomplex.constSmooth` on `ℍ` of real dimension `8 - 4 * 1 = 4`. -/
theorem hyperkahler_quotient_flatQuatTwo :
    let H₂ := flatLeftQuatHypercomplex (Fin 2)
    (∀ (z : WithLp 2 (ℝ × ℍ)) (i : Fin 3), quatCoordZeroMoment i (quatJointLevelInclusion z) = 0) ∧
    (∀ z : WithLp 2 (ℝ × ℍ), quatCoordZeroAction.isotropy (quatJointLevelInclusion z) = ⊥) ∧
    finrank ℝ ℍ + 4 * finrank ℝ ℝ = finrank ℝ (PiLp 2 fun _ : Fin 2 ↦ ℍ) ∧
    ∃ (hp : IsRiemannianSubmersion 𝓘(ℝ, WithLp 2 (ℝ × ℍ)) 𝓘(ℝ, ℍ) quatQuotientProj)
      (hι : ContMDiff 𝓘(ℝ, WithLp 2 (ℝ × ℍ)) 𝓘(ℝ, PiLp 2 fun _ : Fin 2 ↦ ℍ) ∞
        quatJointLevelInclusion), ∀ H_red : SmoothHypercomplexStructure 𝓘(ℝ, ℍ) ℍ,
        (H_red.IsHyperkahler ∧ SmoothForm.mpullback quatQuotientProj hp.isSubmersion.contMDiff
            H_red.structI.fundamentalTwoForm =
              SmoothForm.mpullback quatJointLevelInclusion hι H₂.structI.fundamentalTwoForm ∧
          SmoothForm.mpullback quatQuotientProj hp.isSubmersion.contMDiff
            H_red.structJ.fundamentalTwoForm =
              SmoothForm.mpullback quatJointLevelInclusion hι H₂.structJ.fundamentalTwoForm ∧
          SmoothForm.mpullback quatQuotientProj hp.isSubmersion.contMDiff
            H_red.structK.fundamentalTwoForm =
              SmoothForm.mpullback quatJointLevelInclusion hι H₂.structK.fundamentalTwoForm) ↔
        H_red = quatHypercomplex.constSmooth := by
  intro H₂; have hHK := isHyperkahler_flatLeftQuatHypercomplex (Fin 2)
  have hμ := isHyperkahlerMomentMap_quatCoordZero
  let τ : ℝ →ₗ[ℝ] ℍ₂ := LinearMap.toSpanSingleton ℝ ℍ₂ (WithLp.toLp 2 ![(1 : ℍ), 0])
  have hι : ContMDiff 𝓘(ℝ, Z₅) 𝓘(ℝ, ℍ₂) ∞ quatJointLevelInclusion :=
    quatJointInclusionLI.toContinuousLinearMap.contDiff.contMDiff
  have hι_metric (z : Z₅) (u v : TangentSpace 𝓘(ℝ, Z₅) z) :
      ⟪mfderiv 𝓘(ℝ, Z₅) 𝓘(ℝ, ℍ₂) quatJointLevelInclusion z u,
        mfderiv 𝓘(ℝ, Z₅) 𝓘(ℝ, ℍ₂) quatJointLevelInclusion z v⟫ = ⟪u, v⟫ :=
    mfderiv_quatJointLevelInclusion z ▸ quatJointInclusionLI.inner_map_map u v
  have hp := isRiemannianSubmersion_quatQuotientProj
  have htw0 (z : Z₅) (i : Fin 3) : quatCoordZeroMoment i (quatJointLevelInclusion z) = 0 :=
    LinearMap.ext fun t ↦ (SymplecticForm.translationMomentMap_apply _ _ _ _).trans <| by
      rw [LinearHypercomplexStructure.IsHyperhermitian.twistorSymplecticForm_apply,
        PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;>
        simp [LinearMap.toSpanSingleton_apply, ofLp_leftQuatHypercomplex_structI,
          ofLp_leftQuatHypercomplex_structJ, ofLp_leftQuatHypercomplex_structK,
          quatJointLevelInclusion, Quaternion.inner_def]
  obtain ⟨hI2, hJ2, hK2⟩ :=
    SmoothHypercomplexStructure.isHyperhermitian_iff.mp hHK.isHyperhermitian
  have hker_le : ∀ z : Z₅, LinearMap.ker (hμ.2.1.differential (quatJointLevelInclusion z)) ⊓
      LinearMap.ker (hμ.2.2.1.differential (quatJointLevelInclusion z)) ⊓
      LinearMap.ker (hμ.2.2.2.differential (quatJointLevelInclusion z)) ≤
        LinearMap.range (mfderiv 𝓘(ℝ, Z₅) 𝓘(ℝ, ℍ₂) quatJointLevelInclusion z).toLinearMap := by
    intro z v hv; rw [mfderiv_quatJointLevelInclusion]
    simp only [Submodule.mem_inf, LinearMap.mem_ker] at hv
    have hact : NormedSpace.fromTangentSpace (quatJointLevelInclusion z)
        ((quatCoordZeroAction (1 : ℝ)) (quatJointLevelInclusion z)) =
        WithLp.toLp 2 ![(1 : ℍ), 0] := by
      rw [NormedSpace.fromTangentSpace_apply]
      simp [quatCoordZeroAction, InfinitesimalAction.translation_apply]
    have hv_ts : NormedSpace.fromTangentSpace (quatJointLevelInclusion z) v = (v : ℍ₂) := rfl
    have hev {σ : SmoothTwoForm 𝓘(ℝ, ℍ₂) ℍ₂} {μ : ℍ₂ → Module.Dual ℝ ℝ}
        (hσμ : σ.IsMomentMap quatCoordZeroAction μ) (i : Fin 3)
        (hf : σ = ((leftQuatHypercomplex_isHyperhermitian (Fin 2)).twistorSymplecticForm
          ⟨EuclideanSpace.single i 1, by simp⟩).constSmooth)
        (hd0 : hσμ.differential (quatJointLevelInclusion z) v = 0) := by
      have h := LinearMap.congr_fun hd0 (1 : ℝ)
      rwa [LinearMap.zero_apply, hσμ.differential_apply_eq_eval₂, hf,
        SymplecticForm.fromTangentSpace_constSmooth_apply,
        LinearHypercomplexStructure.IsHyperhermitian.twistorSymplecticForm_apply,
        PiLp.inner_apply, Fin.sum_univ_two, hact, hv_ts] at h
    have himI : (WithLp.ofLp (v : ℍ₂) 0).imI = 0 := by
      simpa [ofLp_leftQuatHypercomplex_structI, Quaternion.inner_def] using
        hev hμ.2.1 0 (fundamentalTwoForm_flatLeftQuat_one _ hI2 0 fun _ ↦ by simp) hv.1.1
    have himJ : (WithLp.ofLp (v : ℍ₂) 0).imJ = 0 := by
      simpa [ofLp_leftQuatHypercomplex_structJ, Quaternion.inner_def] using
        hev hμ.2.2.1 1 (fundamentalTwoForm_flatLeftQuat_one _ hJ2 1 fun _ ↦ by simp) hv.1.2
    have himK : (WithLp.ofLp (v : ℍ₂) 0).imK = 0 := by
      simpa [ofLp_leftQuatHypercomplex_structK, Quaternion.inner_def] using
        hev hμ.2.2.2 2 (fundamentalTwoForm_flatLeftQuat_one _ hK2 2 fun _ ↦ by simp) hv.2
    refine ⟨WithLp.toLp 2 ((WithLp.ofLp (v : ℍ₂) 0).re, WithLp.ofLp (v : ℍ₂) 1),
      PiLp.ext fun i ↦ ?_⟩; fin_cases i
    · change (⟨(WithLp.ofLp (v : ℍ₂) 0).re, 0, 0, 0⟩ : ℍ) = WithLp.ofLp (v : ℍ₂) 0
      ext <;> simp [himI, himJ, himK]
    · rfl
  have hτ_eq (r : ℝ) : τ r = WithLp.toLp 2 ![(r : ℍ), 0] := PiLp.ext fun i ↦ by
    fin_cases i
    · change (r • (1 : ℍ)) = (r : ℍ); rw [← Quaternion.coe_mul_eq_smul, mul_one]
    · change (r • (0 : ℍ)) = 0; simp
  have hvert : ∀ z : Z₅, ((mfderiv 𝓘(ℝ, Z₅) 𝓘(ℝ, ℍ) quatQuotientProj z).ker).map
      (mfderiv 𝓘(ℝ, Z₅) 𝓘(ℝ, ℍ₂) quatJointLevelInclusion z).toLinearMap =
        quatCoordZeroAction.orbitTangent (quatJointLevelInclusion z) := fun z ↦ by
    have hLI (w₀ : Z₅) : (quatJointInclusionLI.toContinuousLinearMap w₀ : ℍ₂) =
        quatJointLevelInclusion w₀ := rfl
    rw [mfderiv_quatQuotientProj, mfderiv_quatJointLevelInclusion]; ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, InfinitesimalAction.mem_orbitTangent_iff,
      quatCoordZeroAction, InfinitesimalAction.translation_apply]
    refine ⟨fun ⟨w, hw, hwe⟩ ↦ ⟨(WithLp.ofLp (w : Z₅)).1, ?_⟩,
      fun ⟨t, hte⟩ ↦ ⟨WithLp.toLp 2 (t, 0), rfl, ?_⟩⟩
    · let wZ : Z₅ := w; have hw' : WithLp.snd wZ = 0 := hw; rw [← hwe]
      change τ (WithLp.ofLp wZ).1 = (quatJointInclusionLI.toContinuousLinearMap wZ : ℍ₂)
      rw [hLI, hτ_eq]; simp [quatJointLevelInclusion, hw']
    · rw [← hte]
      change (quatJointInclusionLI.toContinuousLinearMap (WithLp.toLp 2 (t, 0)) : ℍ₂) = τ t
      rw [hLI, hτ_eq]; rfl
  obtain ⟨hI1, hJ1, hK1⟩ := SmoothHypercomplexStructure.isHyperhermitian_iff.mp
    quatHypercomplex_isHyperhermitian.isHyperkahler_constSmooth.isHyperhermitian
  have hp_one (J₁ : AlmostComplexStructure ℍ) (J₂ : AlmostComplexStructure ℍ₂)
      (h₁ : J₁.constSmooth.IsRiemannianHermitian) (h₂ : J₂.constSmooth.IsRiemannianHermitian)
      (hin : ∀ u w : Z₅, ⟪J₁ (WithLp.ofLp u).2, (WithLp.ofLp w).2⟫ =
        ⟪J₂ (quatJointLevelInclusion u), quatJointLevelInclusion w⟫) :
      SmoothForm.mpullback quatQuotientProj hp.isSubmersion.contMDiff
        J₁.constSmooth.fundamentalTwoForm =
          SmoothForm.mpullback quatJointLevelInclusion hι J₂.constSmooth.fundamentalTwoForm :=
    SmoothBundleForm.ext_eval₂ fun _ u w ↦ by
      rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, mfderiv_quatQuotientProj,
        mfderiv_quatJointLevelInclusion, h₁.fundamentalTwoForm_eval₂_eq,
        h₂.fundamentalTwoForm_eval₂_eq, inner_ts_eq, inner_ts_eq,
        J₁.fromTangentSpace_constSmooth_apply, J₂.fromTangentSpace_constSmooth_apply]
      simp only [NormedSpace.fromTangentSpace_apply]; exact hin u w
  have hpI : SmoothForm.mpullback quatQuotientProj hp.isSubmersion.contMDiff
      quatHypercomplex.constSmooth.structI.fundamentalTwoForm =
      SmoothForm.mpullback quatJointLevelInclusion hι H₂.structI.fundamentalTwoForm :=
    hp_one _ _ hI1 hI2 fun u w ↦ by
      change ⟪quatHypercomplex.structI _, _⟫ = ⟪(leftQuatHypercomplex (Fin 2)).structI _, _⟫
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [quatJointLevelInclusion,
        quatHypercomplex_structI_apply, ofLp_leftQuatHypercomplex_structI, Quaternion.inner_def]
  have hpJ : SmoothForm.mpullback quatQuotientProj hp.isSubmersion.contMDiff
      quatHypercomplex.constSmooth.structJ.fundamentalTwoForm =
      SmoothForm.mpullback quatJointLevelInclusion hι H₂.structJ.fundamentalTwoForm :=
    hp_one _ _ hJ1 hJ2 fun u w ↦ by
      change ⟪quatHypercomplex.structJ _, _⟫ = ⟪(leftQuatHypercomplex (Fin 2)).structJ _, _⟫
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [quatJointLevelInclusion,
        quatHypercomplex_structJ_apply, ofLp_leftQuatHypercomplex_structJ, Quaternion.inner_def]
  have hpK : SmoothForm.mpullback quatQuotientProj hp.isSubmersion.contMDiff
      quatHypercomplex.constSmooth.structK.fundamentalTwoForm =
      SmoothForm.mpullback quatJointLevelInclusion hι H₂.structK.fundamentalTwoForm :=
    hp_one _ _ hK1 hK2 fun u w ↦ by
      change ⟪quatHypercomplex.structK _, _⟫ = ⟪(leftQuatHypercomplex (Fin 2)).structK _, _⟫
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [quatJointLevelInclusion,
        quatHypercomplex_structK_apply, ofLp_leftQuatHypercomplex_structK, Quaternion.inner_def]
  have hfree : ∀ z : Z₅, quatCoordZeroAction.isotropy (quatJointLevelInclusion z) = ⊥ := fun z ↦ by
    rw [eq_bot_iff]; intro t ht; rw [InfinitesimalAction.mem_isotropy_iff] at ht
    have h0 := congrArg (fun v : ℍ₂ ↦ (WithLp.ofLp v 0).re) ht
    change ((quatCoordZeroAction t (quatJointLevelInclusion z) : ℍ₂).ofLp 0).re =
      ((0 : ℍ₂).ofLp 0).re at h0
    simpa [quatCoordZeroAction, InfinitesimalAction.translation_apply,
      LinearMap.toSpanSingleton_apply] using h0
  have hrange :=
    PaperLib.SmoothHypercomplexStructure.IsHyperkahlerMomentMap.range_mfderiv_eq_ker_of_jointLevel
      hμ 0 0 0 hι (fun z ↦ ⟨htw0 z 0, htw0 z 1, htw0 z 2⟩) hker_le
  obtain ⟨H_red, -, huniq⟩ :=
    PaperLib.SmoothHypercomplexStructure.IsHyperkahler.existsUnique_hyperkahler_quotient
      hHK hμ hι hι_metric hrange hp (fun q ↦ ⟨WithLp.toLp 2 (0, q), rfl⟩) hvert
      (by rw [← hpI, SmoothForm.coe_mpullback]; exact RoughForm.isBasic_mpullback _)
      (by rw [← hpJ, SmoothForm.coe_mpullback]; exact RoughForm.isBasic_mpullback _)
      (by rw [← hpK, SmoothForm.coe_mpullback]; exact RoughForm.isBasic_mpullback _)
  have hH_eq : quatHypercomplex.constSmooth = H_red := huniq quatHypercomplex.constSmooth
    ⟨quatHypercomplex_isHyperhermitian.isHyperkahler_constSmooth, hpI, hpJ, hpK⟩
  refine ⟨htw0, hfree,
    PaperLib.SmoothHypercomplexStructure.IsHyperkahler.finrank_hyperkahler_quotient
      hHK hμ hι_metric hrange hp hvert 0 (hfree 0),
    hp, hι, fun H' ↦ ⟨fun hH' ↦ (huniq H' hH').trans hH_eq.symm,
      fun h ↦ h ▸ ⟨quatHypercomplex_isHyperhermitian.isHyperkahler_constSmooth, hpI, hpJ, hpK⟩⟩⟩

end QuatTwoWitness

/-! ### 3. Kostant–Souriau prequantum connections and the Dirac commutator -/

section Prequantization
variable {E H_mod M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H_mod]
  {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M] [ChartedSpace H_mod M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section GeneralBundle
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
/-- Kostant–Souriau prequantum operator `-i ∇_X s + f • s` associated to `(f, X)`. -/
@[expose] def prequantumOperatorAlong (cov : CovariantDerivative I F V) (f : M → ℝ)
    (X : Π x : M, TangentSpace I x) (s : Π x : M, V x) (x : M) : V x :=
  -(Complex.I • cov s x (X x)) + f x • s x
/-- Definitional formula for `PaperLib.Symplectic.prequantumOperatorAlong`. -/
theorem prequantumOperatorAlong_def (cov : CovariantDerivative I F V) (f : M → ℝ)
    (X : Π x : M, TangentSpace I x) (s : Π x : M, V x) :
    prequantumOperatorAlong cov f X s = fun x ↦ -(Complex.I • cov s x (X x)) + f x • s x := rfl
/-- Pointwise evaluation of `PaperLib.Symplectic.prequantumOperatorAlong`. -/
@[simp, grind =] theorem prequantumOperatorAlong_apply (cov : CovariantDerivative I F V)
    (f : M → ℝ) (X : Π x : M, TangentSpace I x) (s : Π x : M, V x) (x : M) :
    prequantumOperatorAlong cov f X s x = -(Complex.I • cov s x (X x)) + f x • s x := rfl
/-- Normalization `Q_{(1, 0)}(s) = s` for `prequantumOperatorAlong`. -/
theorem prequantumOperatorAlong_one (cov : CovariantDerivative I F V) (s : Π x : M, V x)
    (x : M) : prequantumOperatorAlong cov 1 0 s x = s x := by simp [prequantumOperatorAlong]
variable [IsManifold I ∞ M]
/-- **Kostant–Souriau prequantum operator** `Q_f(s) = -i ∇_{X_f} s + f • s`. -/
@[expose] def prequantumOperator (σ : SmoothTwoForm I M) (cov : CovariantDerivative I F V)
    (f : M → ℝ) (s : Π x : M, V x) (x : M) : V x :=
  prequantumOperatorAlong cov f (σ.hamiltonianVectorField f) s x
/-- Definitional formula for `PaperLib.Symplectic.prequantumOperator`. -/
theorem prequantumOperator_def (σ : SmoothTwoForm I M) (cov : CovariantDerivative I F V)
    (f : M → ℝ) (s : Π x : M, V x) : prequantumOperator σ cov f s =
      prequantumOperatorAlong cov f (σ.hamiltonianVectorField f) s := rfl
/-- Pointwise evaluation of `PaperLib.Symplectic.prequantumOperator`. -/
@[simp, grind =] theorem prequantumOperator_apply (σ : SmoothTwoForm I M)
    (cov : CovariantDerivative I F V) (f : M → ℝ) (s : Π x : M, V x) (x : M) :
    prequantumOperator σ cov f s x =
      -(Complex.I • cov s x (σ.hamiltonianVectorField f x)) + f x • s x := rfl
/-- Normalization `Q_1(s) = s` for the constant Hamiltonian `1`. -/
theorem prequantumOperator_one (σ : SmoothTwoForm I M) (cov : CovariantDerivative I F V)
    (s : Π x : M, V x) (x : M) : prequantumOperator σ cov (fun _ ↦ 1) s x = s x := by
  simp [prequantumOperator_apply, σ.hamiltonianVectorField_const 1]
variable [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
/-- A connection `cov` satisfies the **Kostant–Souriau prequantization condition** for `σ` if it
is `ℂ`-linear and its curvature operator equals `i σ(X, Y) • s`. -/
def IsPrequantumConnection (σ : SmoothTwoForm I M) (cov : CovariantDerivative I F V) : Prop :=
  cov.IsComplexConnection ∧ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄ ⦃s : Π x : M, V x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% s) →
    ∀ x : M, cov.curvatureOperator X Y s x = (Complex.I * (σ.eval₂ x (X x) (Y x) : ℂ)) • s x
/-- Unfolding equivalence for `PaperLib.Symplectic.IsPrequantumConnection`. -/
@[grind =] theorem isPrequantumConnection_iff {σ : SmoothTwoForm I M}
    {cov : CovariantDerivative I F V} : IsPrequantumConnection σ cov ↔
      cov.IsComplexConnection ∧ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄ ⦃s : Π x : M, V x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% s) →
        ∀ x : M, cov.curvatureOperator X Y s x =
          (Complex.I * (σ.eval₂ x (X x) (Y x) : ℂ)) • s x := Iff.rfl
/-- **Kostant–Souriau–Dirac commutator theorem (Hamiltonian-pair form)**:
`[Q_{(f, X)}, Q_{(g, Y)}](s) = i Q_{(σ(X, Y), -[X, Y])}(s)`. -/
theorem IsPrequantumConnection.commutator_prequantumOperatorAlong
    [IsManifold I 1 M] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    {σ : SmoothTwoForm I M} {cov : CovariantDerivative I F V}
    [ContMDiffCovariantDerivative cov ∞] (hpre : IsPrequantumConnection σ cov)
    {f g : M → ℝ} {X Y : Π x : M, TangentSpace I x} {s : Π x : M, V x}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hXf : σ.IsHamiltonianVectorField f X) (hYg : σ.IsHamiltonianVectorField g Y)
    (hs : CMDiff ∞ (T% s)) (x : M) :
    prequantumOperatorAlong cov f X (prequantumOperatorAlong cov g Y s) x -
      prequantumOperatorAlong cov g Y (prequantumOperatorAlong cov f X s) x =
      Complex.I • prequantumOperatorAlong cov (fun y ↦ σ.eval₂ y (X y) (Y y))
        (-mlieBracket I X Y) s x := by
  have hrealI (r : ℝ) (w : V x) : r • (Complex.I • w) = Complex.I • (r • w) := by
    rw [← algebraMap_smul ℂ r w, ← algebraMap_smul ℂ r (Complex.I • w), smul_smul, mul_comm,
      ← smul_smul]
  have hexp {f₁ f₂ : M → ℝ} {X₁ X₂ : Π y : M, TangentSpace I y}
      (hf₂ : ContMDiff I 𝓘(ℝ) ∞ f₂) (hX₂ : CMDiff ∞ (T% X₂)) :
      prequantumOperatorAlong cov f₁ X₁ (prequantumOperatorAlong cov f₂ X₂ s) x =
        -cov (fun y ↦ cov s y (X₂ y)) x (X₁ x) - f₂ x • (Complex.I • cov s x (X₁ x)) -
          f₁ x • (Complex.I • cov s x (X₂ x)) -
          (mvfderiv I f₂ x (X₁ x)) • (Complex.I • s x) + (f₁ x * f₂ x) • s x := by
    let s₂ : Π y : M, V y := fun y ↦ cov s y (X₂ y)
    have hd_s₂ : MDiffAt (T% s₂) x := ((cov.contMDiff_apply hX₂ hs) x).mdifferentiableAt (by simp)
    have hd_Is₂ : MDiffAt (T% (Complex.I • s₂)) x := hd_s₂.const_smul_section Complex.I
    have hcov_add := DFunLike.congr_fun (cov.isCovariantDerivativeOnUniv.add
      (mdifferentiableAt_neg_section hd_Is₂) (((hf₂.smul_section hs) x).mdifferentiableAt
      (by simp))) (X₁ x)
    have hcov_neg := DFunLike.congr_fun (cov.isCovariantDerivativeOnUniv.neg hd_Is₂) (X₁ x)
    have hcov_I := DFunLike.congr_fun (hpre.1.complex_I_smul hd_s₂) (X₁ x)
    have hcov_leib := cov.covariantDerivative_smul_section_apply
      (hf₂.mdifferentiableAt (by simp)) ((hs x).mdifferentiableAt (by simp)) (X₁ x)
    change -(Complex.I • cov (-(Complex.I • s₂) + f₂ • s) x (X₁ x)) +
      f₁ x • (-(Complex.I • s₂ x) + f₂ x • s x) = _
    rw [hcov_add, add_apply, hcov_neg, neg_apply, hcov_I, smul_apply, hcov_leib]
    simp only [smul_add, neg_add, smul_neg, neg_neg, smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [← hrealI (mvfderiv I f₂ x (X₁ x)), ← hrealI (f₂ x)]; abel
  rw [hexp hg hY, hexp hf hX]
  have hfY : mvfderiv I f x (Y x) = σ.eval₂ x (X x) (Y x) :=
    (SmoothTwoForm.isHamiltonianVectorField_iff.mp hXf x (Y x)).symm
  have hgX : mvfderiv I g x (X x) = -σ.eval₂ x (X x) (Y x) := by
    rw [← SmoothTwoForm.isHamiltonianVectorField_iff.mp hYg x (X x), SmoothBundleForm.eval₂_swap]
  have hcurv := hpre.2 hX hY hs x; rw [CovariantDerivative.curvatureOperator_apply] at hcurv
  have hsc : (Complex.I * (σ.eval₂ x (X x) (Y x) : ℂ)) • s x =
      (σ.eval₂ x (X x) (Y x)) • (Complex.I • s x) := by
    rw [mul_comm, ← smul_smul, ← algebraMap_smul ℂ (σ.eval₂ x (X x) (Y x)),
      Complex.coe_algebraMap]
  have hcurv' : cov (fun y ↦ cov s y (Y y)) x (X x) = cov (fun y ↦ cov s y (X y)) x (Y x) +
      cov s x (mlieBracket I X Y x) + (σ.eval₂ x (X x) (Y x)) • (Complex.I • s x) := by
    have h1 := sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (hsc ▸ hcurv)); rw [h1]; abel
  have hrhs : Complex.I • prequantumOperatorAlong cov (fun y ↦ σ.eval₂ y (X y) (Y y))
      (-mlieBracket I X Y) s x =
      -cov s x (mlieBracket I X Y x) + (σ.eval₂ x (X x) (Y x)) • (Complex.I • s x) := by
    simp only [prequantumOperatorAlong_apply, Pi.neg_apply, map_neg, smul_neg, neg_neg,
      smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, ← hrealI]
  have hneg_r (r : ℝ) (w : V x) : (-r) • w = -(r • w) := by
    rw [← algebraMap_smul ℂ (-r), map_neg, neg_smul, algebraMap_smul]
  rw [hcurv', hfY, hgX, hneg_r, mul_comm (f x) (g x), hrhs]; abel
/-- **Kostant–Souriau–Dirac commutator theorem**: `[Q_f, Q_g](s) = i Q_{{f, g}}(s)`. -/
theorem IsPrequantumConnection.commutator_prequantumOperator
    [IsManifold I 1 M] [FiniteDimensional ℝ E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {cov : CovariantDerivative I F V}
    [ContMDiffCovariantDerivative cov ∞] (hpre : IsPrequantumConnection σ cov)
    {f g : M → ℝ} {s : Π x : M, V x} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hs : CMDiff ∞ (T% s)) (x : M) :
    prequantumOperator σ cov f (prequantumOperator σ cov g s) x -
      prequantumOperator σ cov g (prequantumOperator σ cov f s) x =
      Complex.I • prequantumOperator σ cov (σ.poissonBracket f g) s x := by
  have hcomm := hpre.commutator_prequantumOperatorAlong hf hg
    (hσ.isNondegenerate.contMDiff_hamiltonianVectorField (n := ∞) le_rfl (by simpa using hf))
    (hσ.isNondegenerate.contMDiff_hamiltonianVectorField (n := ∞) le_rfl (by simpa using hg))
    (hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField f)
    (hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField g) hs x
  have hpb : (fun y ↦ σ.eval₂ y (σ.hamiltonianVectorField f y) (σ.hamiltonianVectorField g y)) =
      σ.poissonBracket f g := funext fun y ↦ (σ.poissonBracket_def f g y).symm
  have hbr := hσ.isNondegenerate.hamiltonianVectorField_poissonBracket hσ.isClosed
    (hf.of_le (by simp)) (hg.of_le (by simp))
  simpa only [prequantumOperator_def, hpb, ← hbr] using hcomm

end GeneralBundle

/-! #### Exact trivial complex line bundle prequantization $\nabla^\theta = d - i\theta$ -/

section TrivialLineBundle
private theorem mdifferentiableAt_of_trivial_section {s : M → ℂ} {x : M}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
      (fun y ↦ TotalSpace.mk' ℂ (E := Bundle.Trivial M ℂ) y (s y)) x) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) s x := by
  simpa only [mdifferentiableAt_section, Trivial.fiberBundle_trivializationAt',
    Trivial.trivialization_apply] using hs
private theorem mvfderiv_mul_complex {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x)
    (v : TangentSpace I x) :
    mvfderiv I (f * g) x v = f x * mvfderiv I g x v + g x * mvfderiv I f x v :=
  DFunLike.congr_fun (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv v
variable [IsManifold I ∞ M]
/-- Connection 1-form `(x, z, v) ↦ -(i θ_x(v) z)` on `Bundle.Trivial M ℂ`. -/
def trivialPrequantumOneForm (θ : SmoothForm I M ℝ 1) (x : M) :
    Bundle.Trivial M ℂ x →L[ℝ] TangentSpace I x →L[ℝ] Bundle.Trivial M ℂ x :=
  let η : TangentSpace I x →L[ℝ] ℂ := Complex.ofRealCLM.comp (SmoothForm.degreeOneEquiv θ x)
  Complex.imCLM.smulRight η - Complex.reCLM.smulRight (Complex.I • η)
/-- Pointwise evaluation of `PaperLib.Symplectic.trivialPrequantumOneForm`. -/
@[simp, grind =] theorem trivialPrequantumOneForm_apply (θ : SmoothForm I M ℝ 1) (x : M) (z : ℂ)
    (v : TangentSpace I x) :
    trivialPrequantumOneForm θ x z v = -(Complex.I * (θ.1 x ![v] : ℂ) * z) := by
  simp only [trivialPrequantumOneForm, sub_apply, ContinuousLinearMap.smulRight_apply,
    Complex.imCLM_apply, Complex.reCLM_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, SmoothForm.degreeOneEquiv_apply_apply_vec, Complex.real_smul]
  apply Complex.ext <;> simp <;> ring
/-- **Exact trivial prequantum connection** `∇^θ_X s = ds(X) - i θ(X) s`. -/
@[expose] def trivialPrequantumConnection (θ : SmoothForm I M ℝ 1) :
    CovariantDerivative I ℂ (Bundle.Trivial M ℂ) :=
  (CovariantDerivative.trivial (I := I) (M := M) ℂ).addOneForm (trivialPrequantumOneForm θ)
/-- Definitional formula for `PaperLib.Symplectic.trivialPrequantumConnection`. -/
theorem trivialPrequantumConnection_def (θ : SmoothForm I M ℝ 1) : trivialPrequantumConnection θ =
    (CovariantDerivative.trivial (I := I) (M := M) ℂ).addOneForm
      (trivialPrequantumOneForm θ) := rfl
/-- Pointwise evaluation of `PaperLib.Symplectic.trivialPrequantumConnection`. -/
@[simp, grind =] theorem trivialPrequantumConnection_apply (θ : SmoothForm I M ℝ 1) (s : M → ℂ)
    (x : M) (v : TangentSpace I x) : trivialPrequantumConnection θ s x v =
      mvfderiv I s x v - Complex.I * (θ.1 x ![v] : ℂ) * s x := by
  rw [trivialPrequantumConnection_def, CovariantDerivative.addOneForm_apply, add_apply,
    CovariantDerivative.trivial_apply, trivialPrequantumOneForm_apply, sub_eq_add_neg]
/-- Smoothness (`ContMDiffCovariantDerivative ... ∞`) of `trivialPrequantumConnection θ`. -/
instance instContMDiffTrivialPrequantumConnection [IsManifold I 1 M] (θ : SmoothForm I M ℝ 1) :
    ContMDiffCovariantDerivative (trivialPrequantumConnection θ) ∞ := by
  refine ⟨⟨fun {s} hs ↦ ?_⟩⟩; rw [contMDiffOn_univ] at hs ⊢
  have hflat : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℂ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℂ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y) x
      (CovariantDerivative.trivial (I := I) (M := M) ℂ s x)) :=
    contMDiffOn_univ.mp <| (ContMDiffCovariantDerivative.contMDiff
      (cov := CovariantDerivative.trivial (I := I) (M := M) ℂ) (k := ∞)).contMDiff hs.contMDiffOn
  have hs_fn : ContMDiff I 𝓘(ℝ, ℂ) ∞ s := fun x ↦ by
    simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using (hs.of_le (m := ∞) (by simp)) x
  refine hflat.add_section fun x₀ ↦ ?_; rw [contMDiffAt_hom_bundle]; refine ⟨contMDiffAt_id, ?_⟩
  have hθ_coord := ((contMDiffAt_hom_bundle _).mp ((SmoothForm.degreeOneEquiv θ).contMDiff x₀)).2
  have hnegIs : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x ↦ -(Complex.I * s x)) x₀ :=
    (contDiff_mul.contMDiff.comp ((contMDiff_const (c := Complex.I)).prodMk_space hs_fn) |>.neg) x₀
  have hsmul : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℂ) ∞ (fun x ↦ ContinuousLinearMap.smulRightL ℝ E ℂ
      (ContinuousLinearMap.inCoordinates E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)
        x₀ x x₀ x (SmoothForm.degreeOneEquiv θ x)) (-(Complex.I * s x))) x₀ :=
    ((ContinuousLinearMap.smulRightL ℝ E ℂ).contDiff.contMDiff.contMDiffAt.comp x₀
      hθ_coord).clm_apply hnegIs
  refine hsmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  ext v; simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRightL_apply_apply,
    trivialPrequantumOneForm_apply, ContinuousLinearMap.smulRight_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec, Complex.real_smul]; ring
/-- `trivialPrequantumConnection θ` is `ℂ`-linear (`IsComplexConnection`). -/
theorem isComplexConnection_trivialPrequantumConnection (θ : SmoothForm I M ℝ 1) :
    (trivialPrequantumConnection θ).IsComplexConnection := by
  rw [CovariantDerivative.isComplexConnection_iff]; intro s x hs; ext v
  rw [trivialPrequantumConnection_apply, smul_apply, trivialPrequantumConnection_apply]
  have hmv := DFunLike.congr_fun
    (TauCeti.mvfderiv_const_smul (𝕜 := ℝ) (mdifferentiableAt_of_trivial_section hs) Complex.I) v
  change mvfderiv I (fun y ↦ Complex.I • s y) x v -
      Complex.I * (θ.1 x ![v] : ℂ) * (Complex.I * s x) =
    Complex.I * (mvfderiv I s x v - Complex.I * (θ.1 x ![v] : ℂ) * s x)
  rw [hmv, smul_apply, smul_eq_mul]; ring
/-- `trivialPrequantumConnection θ` is Hermitian-compatible on `Bundle.Trivial M ℂ`. -/
theorem isHermitianCompatible_trivialPrequantumConnection (θ : SmoothForm I M ℝ 1) :
    (trivialPrequantumConnection θ).IsHermitianCompatible := by
  rw [CovariantDerivative.isHermitianCompatible_iff]; intro x s τ hs hτ v
  have hs' := mdifferentiableAt_of_trivial_section hs
  have hτ' := mdifferentiableAt_of_trivial_section hτ
  have hconj_s : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ (starRingEnd ℂ) (s y)) x :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.mdifferentiableAt
      one_ne_zero).comp x hs'
  have hmv_conj : mvfderiv I (fun y ↦ (starRingEnd ℂ) (s y)) x v =
      (starRingEnd ℂ) (mvfderiv I s x v) :=
    Complex.conjCLE.toContinuousLinearMap.mvfderiv_comp_apply hs' v
  have hfun : (fun y ↦ inner ℂ (s y) (τ y)) = (fun y ↦ (starRingEnd ℂ) (s y)) * τ :=
    funext fun y ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [hfun, mvfderiv_mul_complex hconj_s hτ' v]
  simp only [hmv_conj, trivialPrequantumConnection_apply, RCLike.inner_apply, map_sub, map_mul,
    Complex.conj_I, Complex.conj_ofReal]; ring
/-- **Exact prequantization theorem**: `trivialPrequantumConnection θ` (`∇^θ = d - i θ`) is a
Kostant–Souriau prequantum connection for `-mextDerivₗ I 1 θ` (`σ = -dθ`). -/
theorem isPrequantumConnection_trivialPrequantumConnection [CompleteSpace E]
    (θ : SmoothForm I M ℝ 1) :
    IsPrequantumConnection (-mextDerivₗ I 1 θ) (trivialPrequantumConnection θ) := by
  refine ⟨isComplexConnection_trivialPrequantumConnection θ, fun X Y s hX hY hs x ↦ ?_⟩
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let c₀ := CovariantDerivative.trivial (I := I) (M := M) ℂ; let A := trivialPrequantumOneForm θ
  have hs_fn : ContMDiff I 𝓘(ℝ, ℂ) ∞ s := fun y ↦ by
    simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using hs y
  have hθ_vec (Z : Π y : M, TangentSpace I y) (hZ : CMDiff ∞ (T% Z)) :
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ θ.1 y ![Z y]) := fun y ↦ by
    simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply, SmoothForm.degreeOneEquiv_apply_apply_vec] using
        ((SmoothForm.degreeOneEquiv θ).contMDiff.clm_bundle_apply hZ) y
  have hAZ_md (Z : Π y : M, TangentSpace I y) (hZ : CMDiff ∞ (T% Z)) :
      MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
        (fun y ↦ TotalSpace.mk' ℂ (E := Bundle.Trivial M ℂ) y (A y (s y) (Z y))) x := by
    have hfn : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y ↦ -(Complex.I * (θ.1 y ![Z y] : ℂ) * s y)) :=
      (contDiff_mul.contMDiff.comp ((contDiff_mul.contMDiff.comp
        ((contMDiff_const (c := Complex.I)).prodMk_space
          (Complex.ofRealCLM.contDiff.contMDiff.comp (hθ_vec Z hZ)))).prodMk_space hs_fn)).neg
    have hsec : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ
        (E := Bundle.Trivial M ℂ) y (A y (s y) (Z y))) := fun y ↦ by
      simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
        Trivial.trivialization_apply, A, trivialPrequantumOneForm_apply] using hfn y
    exact (hsec x).mdifferentiableAt (by simp)
  rw [trivialPrequantumConnection_def, c₀.curvatureOperator_addOneForm (𝕜 := ℝ) A
    (((c₀.contMDiff_apply hX hs) x).mdifferentiableAt (by simp))
    (((c₀.contMDiff_apply hY hs) x).mdifferentiableAt (by simp)) (hAZ_md X hX) (hAZ_md Y hY)]
  have hcurv_triv : c₀.curvatureOperator X Y s x = 0 := by
    rw [CovariantDerivative.curvatureOperator_apply]
    simp only [c₀, CovariantDerivative.trivial_apply]
    have hcomm := mvfderiv_mlieBracket (𝕜 := ℝ) (I := I) (F := ℂ) (n := 2)
      ((hs_fn.of_le (by simp)).contMDiffAt) (by rw [minSmoothness_of_isRCLikeNormedField])
      ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
    linear_combination -hcomm
  have hderiv_AZ (Z W : Π y : M, TangentSpace I y) (hZ : CMDiff ∞ (T% Z)) :
      mvfderiv I (fun y ↦ A y (s y) (Z y)) x (W x) =
        -(Complex.I * (mvfderiv I (fun y ↦ θ.1 y ![Z y]) x (W x) : ℂ) * s x) -
          Complex.I * (θ.1 x ![Z x] : ℂ) * mvfderiv I s x (W x) := by
    have hθZ_md := ((hθ_vec Z hZ) x).mdifferentiableAt (by simp)
    have hθZ_C : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ (θ.1 y ![Z y] : ℂ)) x :=
      (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero).comp x
        hθZ_md
    have hIθ : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ Complex.I * (θ.1 y ![Z y] : ℂ)) x :=
      mdifferentiableAt_const.mul hθZ_C
    have hmv_Iθ : mvfderiv I (fun y ↦ Complex.I * (θ.1 y ![Z y] : ℂ)) x (W x) =
        Complex.I * (mvfderiv I (fun y ↦ θ.1 y ![Z y]) x (W x) : ℂ) := by
      have hm := mvfderiv_mul_complex (mdifferentiableAt_const (c := Complex.I)) hθZ_C (W x)
      rw [show (fun y ↦ Complex.I * (θ.1 y ![Z y] : ℂ)) =
          (fun _ ↦ Complex.I) * (fun y ↦ (θ.1 y ![Z y] : ℂ)) from rfl, hm,
        show (fun y ↦ (θ.1 y ![Z y] : ℂ)) = Complex.ofRealCLM ∘ (fun y ↦ θ.1 y ![Z y]) from rfl,
        Complex.ofRealCLM.mvfderiv_comp_apply hθZ_md (W x)]; simp [mvfderiv_const]; rfl
    have hfun : (fun y ↦ A y (s y) (Z y)) = -((fun y ↦ Complex.I * (θ.1 y ![Z y] : ℂ)) * s) :=
      funext fun y ↦ by simp [A, trivialPrequantumOneForm_apply]
    rw [hfun, mvfderiv_neg, neg_apply,
      mvfderiv_mul_complex hIθ ((hs_fn x).mdifferentiableAt (by simp)) (W x), hmv_Iθ]; ring
  have hdθ := SmoothForm.mextDeriv_apply_one (φ := θ)
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
  have heval : (-mextDerivₗ I 1 θ).eval₂ x (X x) (Y x) = -mextDeriv θ.1 x ![X x, Y x] := by
    simp [SmoothBundleForm.eval₂_apply]
  rw [hcurv_triv, zero_add, CovariantDerivative.trivial_apply, CovariantDerivative.trivial_apply,
    hderiv_AZ Y X hY, hderiv_AZ X Y hX, heval, hdθ]
  simp only [c₀, A, CovariantDerivative.trivial_apply, trivialPrequantumOneForm_apply,
    Complex.ofReal_sub, Complex.ofReal_neg, smul_eq_mul]; ring

end TrivialLineBundle
end Prequantization

/-! ### 4. Real and Kähler polarizations and cotangent Schrödinger quantization -/

section Polarizations
variable {E H_mod M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H_mod]
  {I : ModelWithCorners ℝ E H_mod} [TopologicalSpace M] [ChartedSpace H_mod M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section PolarizedSections
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
/-- A smooth section `s` is **polarized** along `P` if `cov s x v = 0` for all `v ∈ P x`. -/
def IsPolarizedSection (cov : CovariantDerivative I F V)
    (P : Π x : M, Submodule ℝ (TangentSpace I x)) (s : Π x : M, V x) : Prop :=
  CMDiff ∞ (T% s) ∧ ∀ (x : M) ⦃v : TangentSpace I x⦄, v ∈ P x → cov s x v = 0
/-- Unfolding equivalence for `PaperLib.Symplectic.IsPolarizedSection`. -/
@[grind =] theorem isPolarizedSection_iff {cov : CovariantDerivative I F V}
    {P : Π x : M, Submodule ℝ (TangentSpace I x)} {s : Π x : M, V x} : IsPolarizedSection cov P s ↔
      CMDiff ∞ (T% s) ∧ ∀ (x : M) ⦃v : TangentSpace I x⦄, v ∈ P x → cov s x v = 0 := Iff.rfl
end PolarizedSections

variable [IsManifold I ∞ M]
/-- A **real polarization** on `(M, σ)` is a smooth involutive Lagrangian distribution `P`. -/
def IsRealPolarization {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (P : Π x : M, Submodule ℝ (TangentSpace I x)) : Prop :=
  (∃ r : ℕ, IsContMDiffDistribution I ∞ r P) ∧ IsInvolutiveDistribution I P ∧
    ∀ x : M, (hσ.isNondegenerate.symplecticFormAt x).IsLagrangian (P x)
/-- Unfolding equivalence for `PaperLib.Symplectic.IsRealPolarization`. -/
@[grind =] theorem isRealPolarization_iff {σ : SmoothTwoForm I M} {hσ : σ.IsSymplectic}
    {P : Π x : M, Submodule ℝ (TangentSpace I x)} : IsRealPolarization hσ P ↔
      (∃ r : ℕ, IsContMDiffDistribution I ∞ r P) ∧ IsInvolutiveDistribution I P ∧
        ∀ x : M, (hσ.isNondegenerate.symplecticFormAt x).IsLagrangian (P x) := Iff.rfl
/-- A **Kähler polarization** on `(M, σ)` is an integrable `σ`-compatible almost complex
structure. -/
def IsKahlerPolarization [FiniteDimensional ℝ E] (σ : SmoothTwoForm I M)
    (J : SmoothAlmostComplexStructure I M) : Prop :=
  σ.IsSymplectic ∧ σ.Compatible J ∧ J.nijenhuis = 0
/-- Unfolding equivalence for `PaperLib.Symplectic.IsKahlerPolarization`. -/
@[grind =] theorem isKahlerPolarization_iff [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} :
    IsKahlerPolarization σ J ↔ σ.IsSymplectic ∧ σ.Compatible J ∧ J.nijenhuis = 0 := Iff.rfl
/-- Every Kähler structure `J` on a Riemannian manifold induces a Kähler polarization for
`J.fundamentalTwoForm`. -/
theorem isKahlerPolarization_of_isKahlerStructure [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure) :
    IsKahlerPolarization J.fundamentalTwoForm J :=
  ⟨hJ.isSymplectic_fundamentalTwoForm, hJ.isRiemannianHermitian.compatible_fundamentalTwoForm,
    hJ.nijenhuis_eq_zero⟩

section HolomorphicPolarization
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
/-- A smooth section `s` is **holomorphically polarized** if `cov s x (J x v) = i • cov s x v`. -/
def IsHolomorphicallyPolarizedSection (cov : CovariantDerivative I F V)
    (J : SmoothAlmostComplexStructure I M) (s : Π x : M, V x) : Prop :=
  CMDiff ∞ (T% s) ∧ ∀ (x : M) (v : TangentSpace I x), cov s x (J x v) = Complex.I • cov s x v
/-- Unfolding equivalence for `PaperLib.Symplectic.IsHolomorphicallyPolarizedSection`. -/
@[grind =] theorem isHolomorphicallyPolarizedSection_iff {cov : CovariantDerivative I F V}
    {J : SmoothAlmostComplexStructure I M} {s : Π x : M, V x} :
    IsHolomorphicallyPolarizedSection cov J s ↔ CMDiff ∞ (T% s) ∧
      ∀ (x : M) (v : TangentSpace I x), cov s x (J x v) = Complex.I • cov s x v := Iff.rfl
/-- Equivalence between `IsHolomorphicallyPolarizedSection` and `J.zeroOnePart (cov s x) = 0`. -/
theorem isHolomorphicallyPolarizedSection_iff_zeroOnePart_eq_zero
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
    {cov : CovariantDerivative I F V} {J : SmoothAlmostComplexStructure I M} {s : Π x : M, V x} :
    IsHolomorphicallyPolarizedSection cov J s ↔
      CMDiff ∞ (T% s) ∧ ∀ x : M, J.zeroOnePart (cov s x) = 0 :=
  isHolomorphicallyPolarizedSection_iff.trans <| and_congr_right' <| forall_congr' fun x ↦ by
    rw [← J.isOneZeroForm_iff_zeroOnePart_eq_zero, J.isOneZeroForm_iff]
end HolomorphicPolarization
end Polarizations

/-! #### Vertical polarization on $T^* L$ and Schrödinger operators on $T^* \mathbb{R}$ -/

section CotangentPolarization
variable {E_L H_L : Type*} [NormedAddCommGroup E_L] [NormedSpace ℝ E_L]
  [TopologicalSpace H_L] (JL : ModelWithCorners ℝ E_L H_L)
  (L : Type*) [TopologicalSpace L] [ChartedSpace H_L L] [IsManifold JL ∞ L]
/-- The **vertical distribution** `z ↦ ker(dπ_z)` on `CotangentBundle JL L`. -/
@[expose] def cotangentVerticalPolarization (z : CotangentBundle JL L) :
    Submodule ℝ (TangentSpace (JL.prod 𝓘(ℝ, E_L →L[ℝ] ℝ)) z) :=
  let _ : IsManifold JL 1 L := IsManifold.of_le (n := ∞) (by simp)
  (mfderiv (JL.prod 𝓘(ℝ, E_L →L[ℝ] ℝ)) JL TotalSpace.proj z).ker
/-- Definitional formula for `PaperLib.Symplectic.cotangentVerticalPolarization`. -/
theorem cotangentVerticalPolarization_def (z : CotangentBundle JL L) :
    let _ : IsManifold JL 1 L := IsManifold.of_le (n := ∞) (by simp)
    cotangentVerticalPolarization JL L z =
      (mfderiv (JL.prod 𝓘(ℝ, E_L →L[ℝ] ℝ)) JL TotalSpace.proj z).ker := rfl
/-- `cotangentVerticalPolarization JL L` is a real polarization of `CotangentBundle JL L`. -/
theorem isRealPolarization_cotangentVerticalPolarization [FiniteDimensional ℝ E_L] :
    IsRealPolarization (CotangentBundle.isSymplectic_symplecticForm (I := JL) (M := L))
      (cotangentVerticalPolarization JL L) := by
  let _ : IsManifold JL 1 L := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold JL 2 L := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold JL (minSmoothness ℝ 2) L :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let _ : FiniteDimensional ℝ (E_L →L[ℝ] ℝ) := ContinuousLinearMap.finiteDimensional
  let _ : IsManifold (JL.prod 𝓘(ℝ, E_L →L[ℝ] ℝ)) (minSmoothness ℝ 2) (CotangentBundle JL L) :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  refine ⟨⟨_, (Bundle.isSubmersion_proj (F := E_L →L[ℝ] ℝ)
    (V := fun x : L ↦ TangentSpace JL x →L[ℝ] ℝ) (n := ∞)).isContMDiffDistribution_ker_mfderiv
    (m := ∞) (by simp)⟩, ?_, CotangentBundle.isLagrangian_ker_mfderiv_proj⟩
  exact (Bundle.contMDiff_proj (n := ∞) (fun x : L ↦
    TangentSpace JL x →L[ℝ] ℝ)).isInvolutiveDistribution_ker_mfderiv
      (by simp [minSmoothness_of_isRCLikeNormedField])
variable {JL L}
/-- Along `v ∈ ker(dπ_z)`, the Liouville connection `∇^λ = d - i λ` reduces to `mvfderiv`. -/
theorem trivialPrequantumConnection_liouvilleForm_eq_mvfderiv_of_mem_vertical
    [IsManifold JL 2 L] (s : CotangentBundle JL L → ℂ) {z : CotangentBundle JL L}
    {v : TangentSpace (JL.prod 𝓘(ℝ, E_L →L[ℝ] ℝ)) z}
    (hv : v ∈ cotangentVerticalPolarization JL L z) :
    trivialPrequantumConnection (CotangentBundle.liouvilleForm JL L) s z v =
      mvfderiv (JL.prod 𝓘(ℝ, E_L →L[ℝ] ℝ)) s z v := by
  let _ : IsManifold JL 1 L := IsManifold.of_le (n := ∞) (by simp)
  have hv0 : mfderiv (JL.prod 𝓘(ℝ, E_L →L[ℝ] ℝ)) JL TotalSpace.proj z v = 0 := hv
  have hliouv : (CotangentBundle.liouvilleForm JL L).1 z ![v] = 0 := by
    rw [CotangentBundle.liouvilleForm_apply, Matrix.cons_val_zero, hv0, map_zero]
  rw [trivialPrequantumConnection_apply, hliouv, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
/-- Every pulled-back smooth base wavefunction `ψ ∘ π` (`ψ : L → ℂ`) is vertically polarized. -/
theorem isPolarizedSection_comp_cotangentProj [IsManifold JL 2 L]
    {ψ : L → ℂ} (hψ : ContMDiff JL 𝓘(ℝ, ℂ) ∞ ψ) :
    IsPolarizedSection (trivialPrequantumConnection (CotangentBundle.liouvilleForm JL L))
      (cotangentVerticalPolarization JL L) (ψ ∘ TotalSpace.proj) := by
  let _ : IsManifold JL 1 L := IsManifold.of_le (n := ∞) (by simp)
  have hpL : ContMDiff (JL.prod 𝓘(ℝ, E_L →L[ℝ] ℝ)) JL ∞
      (TotalSpace.proj : CotangentBundle JL L → L) :=
    Bundle.contMDiff_proj (fun x : L ↦ TangentSpace JL x →L[ℝ] ℝ)
  refine ⟨fun z ↦ by simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
    Trivial.trivialization_apply] using (hψ.comp hpL) z, fun z v hv ↦ ?_⟩
  rw [trivialPrequantumConnection_liouvilleForm_eq_mvfderiv_of_mem_vertical _ hv]
  have hv0 : mfderiv (JL.prod 𝓘(ℝ, E_L →L[ℝ] ℝ)) JL TotalSpace.proj z v = 0 := hv
  have hchain := DFunLike.congr_fun (mvfderiv_comp z (hψ.mdifferentiableAt (by simp))
    ((hpL z).mdifferentiableAt (by simp))) v
  change mvfderiv (JL.prod 𝓘(ℝ, E_L →L[ℝ] ℝ)) (ψ ∘ TotalSpace.proj) z v = 0
  rw [hchain, ContinuousLinearMap.comp_apply, hv0, map_zero]
/-- `Q_{u ∘ π}` acts on vertically polarized sections by `(u z.proj) • s z`. -/
theorem prequantumOperator_comp_cotangentProj_of_isPolarizedSection [FiniteDimensional ℝ E_L]
    [IsManifold JL 2 L] {u : L → ℝ} (hu : MDifferentiable JL 𝓘(ℝ) u) {s : CotangentBundle JL L → ℂ}
    (hs : IsPolarizedSection (trivialPrequantumConnection (CotangentBundle.liouvilleForm JL L))
      (cotangentVerticalPolarization JL L) s) (z : CotangentBundle JL L) :
    prequantumOperator (CotangentBundle.symplecticForm JL L)
      (trivialPrequantumConnection (CotangentBundle.liouvilleForm JL L))
      (u ∘ TotalSpace.proj) s z = u z.proj • s z := by
  let _ : IsManifold JL 1 L := IsManifold.of_le (n := ∞) (by simp)
  let _ : FiniteDimensional ℝ (E_L →L[ℝ] ℝ) := ContinuousLinearMap.finiteDimensional
  let σL := CotangentBundle.symplecticForm JL L
  have hpL : ContMDiff (JL.prod 𝓘(ℝ, E_L →L[ℝ] ℝ)) JL ∞
      (TotalSpace.proj : CotangentBundle JL L → L) :=
    Bundle.contMDiff_proj (fun x : L ↦ TangentSpace JL x →L[ℝ] ℝ)
  have hsymp := CotangentBundle.isSymplectic_symplecticForm (I := JL) (M := L)
  have hvert : σL.hamiltonianVectorField (u ∘ TotalSpace.proj) z ∈
      cotangentVerticalPolarization JL L z := by
    refine SymplecticForm.isCoisotropic_iff.mp
      (CotangentBundle.isLagrangian_ker_mfderiv_proj (I := JL) (M := L) z).isCoisotropic _
      (SymplecticForm.mem_orthogonal_iff.mpr fun w hw ↦ ?_)
    have hw0 : mfderiv (JL.prod 𝓘(ℝ, E_L →L[ℝ] ℝ)) JL TotalSpace.proj z w = 0 := hw
    change (hsymp.isNondegenerate.symplecticFormAt z) w
      (σL.hamiltonianVectorField (u ∘ TotalSpace.proj) z) = 0
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, SmoothBundleForm.eval₂_swap,
      hsymp.isNondegenerate.eval₂_hamiltonianVectorField, neg_eq_zero]
    have hchain := DFunLike.congr_fun
      (mvfderiv_comp z (hu z.proj) ((hpL z).mdifferentiableAt (by simp))) w
    change mvfderiv (JL.prod 𝓘(ℝ, E_L →L[ℝ] ℝ)) (u ∘ TotalSpace.proj) z w = 0
    rw [hchain, ContinuousLinearMap.comp_apply, hw0, map_zero]
  rw [prequantumOperator_apply, hs.2 z hvert, smul_zero, neg_zero, zero_add]; rfl

/-! #### Canonical position and momentum operators on $T^* \mathbb{R}$ -/
private abbrev ICR := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)
/-- Canonical position coordinate `q(z) = z.proj` on `CotangentBundle 𝓘(ℝ, ℝ) ℝ`. -/
def cotangentPositionR (z : CotangentBundle 𝓘(ℝ, ℝ) ℝ) : ℝ := z.proj
/-- Canonical momentum coordinate `p(z) = z.2 1` on `CotangentBundle 𝓘(ℝ, ℝ) ℝ`. -/
def cotangentMomentumR (z : CotangentBundle 𝓘(ℝ, ℝ) ℝ) : ℝ := z.2 1
private theorem contMDiff_cotangentPositionR : ContMDiff ICR 𝓘(ℝ) ∞ cotangentPositionR :=
  Bundle.contMDiff_proj (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ)
private theorem contMDiff_cotangentMomentumR : ContMDiff ICR 𝓘(ℝ) ∞ cotangentMomentumR :=
  fun z₀ ↦ by
    have hcoord := ((contMDiffAt_hom_bundle (𝕜 := ℝ) (F₁ := ℝ) (E₁ := TangentSpace 𝓘(ℝ, ℝ))
      (F₂ := ℝ) (E₂ := Bundle.Trivial ℝ ℝ) (n := ∞) (x₀ := z₀)
      (id : CotangentBundle 𝓘(ℝ, ℝ) ℝ → CotangentBundle 𝓘(ℝ, ℝ) ℝ)).mp
      (contMDiffAt_id (I := ICR))).2
    have hz2 : ContMDiffAt ICR 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞ (fun z : CotangentBundle 𝓘(ℝ, ℝ) ℝ ↦ z.2) z₀ :=
      hcoord.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
        ContinuousLinearMap.ext fun v ↦ by
          simp [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
            Trivial.continuousLinearMapAt_trivialization, TangentBundle.symmL_model_space]; rfl)
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contMDiff.contMDiffAt.comp z₀ hz2
private theorem mvfderiv_cotangentPositionR (z : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    mvfderiv ICR cotangentPositionR z = ContinuousLinearMap.fst ℝ ℝ (ℝ →L[ℝ] ℝ) := by
  ext v; rw [mvfderiv_apply_eq_mfderiv_apply]
  change mfderiv ICR 𝓘(ℝ, ℝ) TotalSpace.proj z v = v.1; rw [Bundle.mfderiv_proj]; rfl
private theorem mvfderiv_cotangentMomentumR (z : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    mvfderiv ICR cotangentMomentumR z =
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →L[ℝ] ℝ)) := by
  let L_lin : ℝ × (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →L[ℝ] ℝ))
  have hwr : writtenInExtChartAt ICR 𝓘(ℝ) z cotangentMomentumR = L_lin := by
    funext w; dsimp only [writtenInExtChartAt, Function.comp_apply, ICR,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    rw [CotangentBundle.extChartAt_symm_apply z w.2 (by simp)]
    simp [cotangentMomentumR, TangentBundle.continuousLinearMapAt_model_space, L_lin]; rfl
  have hhas : HasMFDerivAt ICR 𝓘(ℝ) cotangentMomentumR z L_lin :=
    ⟨(contMDiff_cotangentMomentumR z).continuousAt,
      hwr.symm ▸ L_lin.hasFDerivAt.hasFDerivWithinAt⟩
  ext v; rw [mvfderiv_apply_eq_mfderiv_apply, hhas.mfderiv]; rfl
private theorem hamiltonianVectorField_cotangentPositionR :
    (CotangentBundle.symplecticForm 𝓘(ℝ, ℝ) ℝ).hamiltonianVectorField cotangentPositionR =
      fun z : CotangentBundle 𝓘(ℝ, ℝ) ℝ ↦
        (((0 : ℝ), -ContinuousLinearMap.id ℝ ℝ) : TangentSpace ICR z) := by
  refine ((CotangentBundle.isSymplectic_symplecticForm (I := 𝓘(ℝ, ℝ))
    (M := ℝ)).isNondegenerate.isHamiltonianVectorField_iff_eq.mp ?_).symm
  refine SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun z v ↦
    (CotangentBundle.eval₂_symplecticForm z _ v).trans ?_
  rw [mvfderiv_cotangentPositionR]; exact (strongDualCotangentSymplecticForm_apply (V := ℝ)
    ((0 : ℝ), -ContinuousLinearMap.id ℝ ℝ) v).trans (by simp; rfl)
private theorem hamiltonianVectorField_cotangentMomentumR :
    (CotangentBundle.symplecticForm 𝓘(ℝ, ℝ) ℝ).hamiltonianVectorField cotangentMomentumR =
      fun z : CotangentBundle 𝓘(ℝ, ℝ) ℝ ↦ (((1 : ℝ), (0 : ℝ →L[ℝ] ℝ)) : TangentSpace ICR z) := by
  refine ((CotangentBundle.isSymplectic_symplecticForm (I := 𝓘(ℝ, ℝ))
    (M := ℝ)).isNondegenerate.isHamiltonianVectorField_iff_eq.mp ?_).symm
  refine SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun z v ↦
    (CotangentBundle.eval₂_symplecticForm z _ v).trans ?_
  rw [mvfderiv_cotangentMomentumR]
  exact (strongDualCotangentSymplecticForm_apply (V := ℝ) ((1 : ℝ), (0 : ℝ →L[ℝ] ℝ)) v).trans
    (by simp; rfl)
/-- Canonical Poisson bracket `{q, p} = 1` on `CotangentBundle 𝓘(ℝ, ℝ) ℝ`. -/
@[simp] theorem poissonBracket_cotangentPositionR_cotangentMomentumR
    (z : CotangentBundle 𝓘(ℝ, ℝ) ℝ) : (CotangentBundle.symplecticForm 𝓘(ℝ, ℝ) ℝ).poissonBracket
      cotangentPositionR cotangentMomentumR z = 1 := by
  rw [SmoothTwoForm.poissonBracket_def, CotangentBundle.eval₂_symplecticForm,
    hamiltonianVectorField_cotangentPositionR, hamiltonianVectorField_cotangentMomentumR,
    strongDualCotangentSymplecticForm_apply]; simp
/-- **Schrödinger position operator on `T^* ℝ`**: `Q_q(ψ ∘ π)(z) = z.proj * ψ(z.proj)`. -/
theorem prequantumOperator_cotangentPositionR {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (z : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    prequantumOperator (CotangentBundle.symplecticForm 𝓘(ℝ, ℝ) ℝ)
      (trivialPrequantumConnection (CotangentBundle.liouvilleForm 𝓘(ℝ, ℝ) ℝ)) cotangentPositionR
      (ψ ∘ TotalSpace.proj) z = (z.proj : ℂ) * ψ z.proj := by
  have h := prequantumOperator_comp_cotangentProj_of_isPolarizedSection (JL := 𝓘(ℝ, ℝ)) (u := id)
    mdifferentiable_id (isPolarizedSection_comp_cotangentProj hψ.contMDiff) z
  change prequantumOperator (CotangentBundle.symplecticForm 𝓘(ℝ, ℝ) ℝ)
    (trivialPrequantumConnection (CotangentBundle.liouvilleForm 𝓘(ℝ, ℝ) ℝ))
    (id ∘ TotalSpace.proj) _ z = _; rw [h]; simp [Complex.real_smul]
/-- **Schrödinger momentum operator on `T^* ℝ`**: `Q_p(ψ ∘ π)(z) = -i * deriv ψ (z.proj)`. -/
theorem prequantumOperator_cotangentMomentumR {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (z : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    prequantumOperator (CotangentBundle.symplecticForm 𝓘(ℝ, ℝ) ℝ)
      (trivialPrequantumConnection (CotangentBundle.liouvilleForm 𝓘(ℝ, ℝ) ℝ)) cotangentMomentumR
      (ψ ∘ TotalSpace.proj) z = -Complex.I * deriv ψ z.proj := by
  let v₁ : TangentSpace ICR z := ((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))
  have hchain : mvfderiv ICR (ψ ∘ TotalSpace.proj) z v₁ = deriv ψ z.proj := by
    have hc := DFunLike.congr_fun (mvfderiv_comp z ((hψ.contMDiff z.proj).mdifferentiableAt
      (by simp)) ((Bundle.contMDiff_proj (n := ∞)
        (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) z).mdifferentiableAt (by simp))) v₁
    rw [ContinuousLinearMap.comp_apply, Bundle.mfderiv_proj] at hc; rw [hc]
    change mvfderiv 𝓘(ℝ, ℝ) ψ z.proj (1 : TangentSpace 𝓘(ℝ, ℝ) z.proj) = deriv ψ z.proj
    have hd : HasDerivAt ψ (deriv ψ z.proj) z.proj :=
      ((hψ.differentiable (by simp)) z.proj).hasDerivAt
    rw [TauCeti.mvfderiv_eq_fderiv_apply, hd.hasFDerivAt.fderiv]
    change (ContinuousLinearMap.toSpanSingleton ℝ (deriv ψ z.proj)) (1 : ℝ) = deriv ψ z.proj; simp
  have hliouv : (CotangentBundle.liouvilleForm 𝓘(ℝ, ℝ) ℝ).1 z ![v₁] = z.2 1 := by
    rw [CotangentBundle.liouvilleForm_apply, Matrix.cons_val_zero, Bundle.mfderiv_proj]; rfl
  rw [prequantumOperator_apply, hamiltonianVectorField_cotangentMomentumR]
  change -(Complex.I • (trivialPrequantumConnection (CotangentBundle.liouvilleForm 𝓘(ℝ, ℝ) ℝ)
    (ψ ∘ TotalSpace.proj) z v₁)) + cotangentMomentumR z • (ψ ∘ TotalSpace.proj) z = _
  rw [trivialPrequantumConnection_apply (s := ψ ∘ TotalSpace.proj), hchain, hliouv]
  change -(Complex.I * (deriv ψ z.proj - Complex.I * (z.2 1 : ℂ) * ψ z.proj)) +
    (z.2 1 : ℝ) • ψ z.proj = -Complex.I * deriv ψ z.proj
  rw [Complex.real_smul]; linear_combination (z.2 1 : ℂ) * ψ z.proj * Complex.I_sq
/-- **Canonical commutation relation on `T^* ℝ`**: `[Q_q, Q_p](ψ ∘ π)(z) = i * ψ(z.proj)`. -/
theorem commutator_cotangentPositionR_cotangentMomentumR {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (z : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    let σR := CotangentBundle.symplecticForm 𝓘(ℝ, ℝ) ℝ
    let cov := trivialPrequantumConnection (CotangentBundle.liouvilleForm 𝓘(ℝ, ℝ) ℝ)
    prequantumOperator σR cov cotangentPositionR
      (prequantumOperator σR cov cotangentMomentumR (ψ ∘ TotalSpace.proj)) z -
    prequantumOperator σR cov cotangentMomentumR
      (prequantumOperator σR cov cotangentPositionR (ψ ∘ TotalSpace.proj)) z =
      Complex.I * ψ z.proj := by
  intro σR cov
  let _ : FiniteDimensional ℝ (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.finiteDimensional
  have hpre : IsPrequantumConnection σR cov := by
    rw [show σR = -mextDerivₗ _ 1 (CotangentBundle.liouvilleForm 𝓘(ℝ, ℝ) ℝ) from
      CotangentBundle.symplecticForm_eq_neg_mextDerivₗ]
    exact isPrequantumConnection_trivialPrequantumConnection _
  have hcomm := hpre.commutator_prequantumOperator CotangentBundle.isSymplectic_symplecticForm
    contMDiff_cotangentPositionR contMDiff_cotangentMomentumR
    (isPolarizedSection_comp_cotangentProj (JL := 𝓘(ℝ, ℝ)) hψ.contMDiff).1 z
  rw [show σR.poissonBracket cotangentPositionR cotangentMomentumR = fun _ ↦ 1 from
    funext poissonBracket_cotangentPositionR_cotangentMomentumR, prequantumOperator_one] at hcomm
  simpa [Complex.real_smul] using hcomm

end CotangentPolarization
end PaperLib.Symplectic
