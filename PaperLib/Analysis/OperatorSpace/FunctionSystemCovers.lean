module

public import PaperLib.Analysis.OperatorSpace.CommutingTupleCover

import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Spectral and Polynomial Function System $C^*$-Covers and Unit-Interval Witnesses

This module establishes the minimal $C^*$-cover (`IsMinimalCStarCover`) and Choquet boundary
homeomorphism theorems for spectral function systems $\mathcal{E}_K^{[d]}$ and polynomial
function systems $\mathcal{F}_X^{[d]}$, together with `[Nontrivial]` separation witnesses on the
unit interval.

## Main declarations

- `CStarAlgebra.spectralCoord`, `CStarAlgebra.spectralFunctionSystem`,
  `CStarAlgebra.isMinimalCStarCover_spectralFunctionSystem`, `CStarAlgebra.polyFunctionSystem`,
  `CStarAlgebra.polyMomentMap`, `CStarAlgebra.polyMomentHull`,
  `CStarAlgebra.polyFunctionSystemChoquetBoundaryHomeomorph`,
  `CStarAlgebra.isMinimalCStarCover_polyFunctionSystem`.
- `Submodule.unitIntervalCoord`, `Submodule.unitIntervalOpSys`,
  `Submodule.isCStarCover_and_not_isMinimalCStarCover_unitIntervalOpSys`,
  `Submodule.unitInterval_boundaryCharacter_and_shilov_witness`.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology
open StarSubalgebra (cstarGen isClosed_cstarGen subset_cstarGen cstarGen_le_iff)
open TauCeti (stateSpace)
open WeakDual (characterSpace)

private def charToStarAlgHom {B : Type*} [CStarAlgebra B] (χ : characterSpace ℂ B) :
    B →⋆ₐ[ℂ] ℂ where
  toFun := χ
  map_one' := map_one χ
  map_mul' := map_mul χ
  map_zero' := map_zero χ
  map_add' := map_add χ
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one]
  map_star' := map_star χ

private def starAlgHomToChar {B : Type*} [CStarAlgebra B] (f : B →⋆ₐ[ℂ] ℂ) :
    characterSpace ℂ B := WeakDual.CharacterSpace.equivAlgHom.symm f.toAlgHom

private lemma cstarGen_eq_top_of_closed_subalgebra {B : Type*} [CStarAlgebra B] {s : Set B}
    (h : ∀ T : StarSubalgebra ℂ B, IsClosed (T : Set B) → s ⊆ (T : Set B) → T = ⊤) :
    cstarGen s = ⊤ :=
  eq_top_iff.mpr (le_of_eq (h (cstarGen s) (isClosed_cstarGen s) (subset_cstarGen s)).symm)

private lemma cstarGen_continuousMap_eq_top {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (s : Set C(X, ℂ)) (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ s, f x ≠ f y) :
    cstarGen s = ⊤ := by
  refine cstarGen_eq_top_of_closed_subalgebra fun T hT hs ↦ ?_
  rw [← le_antisymm (StarSubalgebra.topologicalClosure_minimal le_rfl hT)
    (StarSubalgebra.le_topologicalClosure T)]
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints T
    fun x y hxy ↦ ?_
  obtain ⟨f, hfs, hf⟩ := hsep x y hxy
  exact ⟨f, ⟨f, hs hfs, rfl⟩, hf⟩

private def starAlgEquivOfCStarGenTop {B : Type*} [CStarAlgebra B] {s : Set B}
    (hs : cstarGen s = ⊤) : cstarGen s ≃⋆ₐ[ℂ] B :=
  { (cstarGen s).subtype with
    invFun := fun b ↦ ⟨b, hs ▸ StarSubalgebra.mem_top⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-! ### Section 1: Spectral & Polynomial Systems $\mathcal{E}_K^{[d]}$, $\mathcal{F}_X^{[d]}$ -/

namespace CStarAlgebra

section SpectralSystem
/-- The $j$-th coordinate evaluation function $\varepsilon_j(\zeta) = \zeta_j$ on
$K \subseteq \mathbb{R}^d$. -/
@[expose] def spectralCoord {d : ℕ} (K : Set (Fin d → ℝ)) (j : Fin d) : C(K, ℂ) where
  toFun ζ := (ζ.1 j : ℂ)
  continuous_toFun :=
    Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_subtype_val)

@[simp, grind =] theorem spectralCoord_apply {d : ℕ} (K : Set (Fin d → ℝ)) (j : Fin d) (ζ : K) :
    spectralCoord K j ζ = (ζ.1 j : ℂ) := rfl

theorem isSelfAdjoint_spectralCoord {d : ℕ} (K : Set (Fin d → ℝ)) (j : Fin d) :
    IsSelfAdjoint (spectralCoord K j) := by ext ζ; simp [spectralCoord_apply]

/-- The spectral function system $\mathcal{E}_K^{[d]} \subseteq C(K, \mathbb{C})$. -/
@[expose] def spectralFunctionSystem {d : ℕ} (K : Set (Fin d → ℝ)) : Submodule ℂ C(K, ℂ) :=
  Submodule.span ℂ ({1} ∪ Set.range (spectralCoord K))

theorem spectralFunctionSystem_def {d : ℕ} (K : Set (Fin d → ℝ)) :
    spectralFunctionSystem K = Submodule.span ℂ ({1} ∪ Set.range (spectralCoord K)) := rfl

instance finiteDimensional_spectralFunctionSystem {d : ℕ} (K : Set (Fin d → ℝ)) :
    FiniteDimensional ℂ (spectralFunctionSystem K) := FiniteDimensional.span_of_finite ℂ
  ((Set.finite_singleton (1 : C(K, ℂ))).union (Set.finite_range (spectralCoord K)))

theorem spectralFunctionSystem_eq_opSysOfTuple {d : ℕ} (K : Set (Fin d → ℝ)) [CompactSpace K] :
    spectralFunctionSystem K = Submodule.opSysOfTuple (spectralCoord K) := by
  rw [spectralFunctionSystem_def, Submodule.opSysOfTuple_def]; congr 1; ext f
  simp [(isSelfAdjoint_spectralCoord K _).star_eq]

theorem isOperatorSystem_spectralFunctionSystem {d : ℕ} (K : Set (Fin d → ℝ)) [CompactSpace K] :
    PaperLib.Submodule.IsOperatorSystem (spectralFunctionSystem K) :=
  spectralFunctionSystem_eq_opSysOfTuple K ▸ Submodule.isOperatorSystem_opSysOfTuple
    (spectralCoord K)

theorem cstarGen_spectralFunctionSystem_eq_top {d : ℕ} (K : Set (Fin d → ℝ)) [CompactSpace K] :
    cstarGen (spectralFunctionSystem K : Set C(K, ℂ)) = ⊤ :=
  cstarGen_continuousMap_eq_top _ fun x y hxy ↦ by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h ↦ hxy (Subtype.ext h))
    exact ⟨spectralCoord K j, Submodule.subset_span (Or.inr ⟨j, rfl⟩),
      by simpa using Complex.ofReal_injective.ne hj⟩

theorem isCStarCover_spectralFunctionSystem {d : ℕ} (K : Set (Fin d → ℝ)) [CompactSpace K] :
    (spectralFunctionSystem K).IsCStarCover (isOperatorSystem_spectralFunctionSystem K)
      (spectralFunctionSystem K).subtype :=
  (Submodule.isCStarCover_def _ _ _).mpr ⟨⟨rfl, fun _ _ ↦ Iff.rfl⟩,
    (Subtype.range_coe : Set.range (spectralFunctionSystem K).subtype = _).symm ▸
      cstarGen_spectralFunctionSystem_eq_top K⟩

private lemma range_evalTuple_eq_of_cstarGen_top {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {d : ℕ} (a : Fin d → C(X, ℂ))
    (htop : cstarGen (Submodule.opSysOfTuple a : Set C(X, ℂ)) = ⊤) :
    Set.range (PaperLib.Submodule.evalTuple a) =
      Set.range (fun x : X ↦ fun i : Fin d ↦ (a i x).re) := by
  let eB := starAlgEquivOfCStarGenTop htop; ext v; refine ⟨fun ⟨χ, hv⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · let χC := starAlgHomToChar ((charToStarAlgHom χ).comp eB.symm.toStarAlgHom)
    let x := (WeakDual.CharacterSpace.homeoEval X ℂ).symm χC
    refine ⟨x, hv ▸ funext fun i ↦ ?_⟩
    have hv1 := DFunLike.congr_fun
      ((WeakDual.CharacterSpace.homeoEval X ℂ).apply_symm_apply χC) (a i)
    change a i x = χ (eB.symm (a i)) at hv1
    have hres : eB.symm (a i) = PaperLib.Submodule.tupleInCStarGen a i := rfl
    rw [hres] at hv1; change ((a i) x).re = PaperLib.Submodule.evalTuple a χ i
    rw [PaperLib.Submodule.evalTuple_apply]; exact congrArg Complex.re hv1
  · refine ⟨starAlgHomToChar ((ContinuousMap.evalStarAlgHom ℂ ℂ x).comp eB.toStarAlgHom),
      hx ▸ funext fun i ↦ ?_⟩
    change ((ContinuousMap.evalStarAlgHom ℂ ℂ x)
      (eB (PaperLib.Submodule.tupleInCStarGen a i))).re = _
    rfl

theorem realJointNumericalRange_spectralCoord {d : ℕ} (K : Set (Fin d → ℝ)) [CompactSpace K] :
    PaperLib.Submodule.realJointNumericalRange (spectralCoord K) = convexHull ℝ K := by
  rw [← PaperLib.Submodule.convexHull_range_evalTuple_eq_realJointNumericalRange (spectralCoord K)
    (isSelfAdjoint_spectralCoord K) (fun _ _ ↦ Commute.all _ _),
    range_evalTuple_eq_of_cstarGen_top _
      (spectralFunctionSystem_eq_opSysOfTuple K ▸ cstarGen_spectralFunctionSystem_eq_top K)]
  congr 1; ext v; exact ⟨fun ⟨ζ, hζ⟩ ↦ hζ ▸ ζ.2, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩

theorem isMinimalCStarCover_spectralFunctionSystem.{w} {d : ℕ} (K : Set (Fin d → ℝ))
    [CompactSpace K] :
    let e : spectralFunctionSystem K ≃ₗ[ℂ] Submodule.opSysOfTuple (spectralCoord K) :=
      LinearEquiv.ofEq _ _ (spectralFunctionSystem_eq_opSysOfTuple K)
    (spectralFunctionSystem K).IsMinimalCStarCover.{0, 0, w}
      (isOperatorSystem_spectralFunctionSystem K)
      ((PaperLib.Submodule.opSysOfTupleToExtremeC (spectralCoord K)
        (isSelfAdjoint_spectralCoord K) (fun _ _ ↦ Commute.all _ _)).comp e.toLinearMap) := by
  let e : spectralFunctionSystem K ≃ₗ[ℂ] Submodule.opSysOfTuple (spectralCoord K) :=
    LinearEquiv.ofEq _ _ (spectralFunctionSystem_eq_opSysOfTuple K)
  have he : Submodule.IsUCOIso _ _ (isOperatorSystem_spectralFunctionSystem K)
      (Submodule.isOperatorSystem_opSysOfTuple (spectralCoord K)) e :=
    ⟨Subtype.ext rfl, fun _ _ hM ↦ hM, fun _ _ hM ↦ hM⟩
  exact (Submodule.isMinimalCStarCover_opSysOfTuple_commutingSelfAdjoint (spectralCoord K)
    (isSelfAdjoint_spectralCoord K) (fun _ _ ↦ Commute.all _ _)).of_isUCOIso he
end SpectralSystem

section PolySystem
/-- The $(j+1)$-th monomial function $z \mapsto z^{j+1}$ on $X \subseteq \mathbb{C}$. -/
@[expose] def polyCoord (X : Set ℂ) (d : ℕ) (j : Fin d) : C(X, ℂ) where
  toFun z := z.1 ^ (j.1 + 1); continuous_toFun := continuous_subtype_val.pow _

@[simp, grind =] theorem polyCoord_apply (X : Set ℂ) (d : ℕ) (j : Fin d) (z : X) :
    polyCoord X d j z = z.1 ^ (j.1 + 1) := rfl

/-- The $2d$-tuple of real and imaginary parts $\mathrm{Re}(z^k), \mathrm{Im}(z^k)$
($1 \le k \le d$) as continuous functions on $X \subseteq \mathbb{C}$. -/
@[expose] def polyRealImagTuple (X : Set ℂ) (d : ℕ) (k : Fin (2 * d)) : C(X, ℂ) where
  toFun z := if _ : k.1 < d then ((z.1 ^ (k.1 + 1)).re : ℂ) else ((z.1 ^ (k.1 - d + 1)).im : ℂ)
  continuous_toFun := by
    split_ifs
    · exact Complex.continuous_ofReal.comp
        (Complex.continuous_re.comp (continuous_subtype_val.pow _))
    · exact Complex.continuous_ofReal.comp
        (Complex.continuous_im.comp (continuous_subtype_val.pow _))

@[simp, grind =] theorem polyRealImagTuple_apply_lt (X : Set ℂ) (d : ℕ) {k : Fin (2 * d)}
    (hk : k.1 < d) (z : X) : polyRealImagTuple X d k z = ((z.1 ^ (k.1 + 1)).re : ℂ) := by
  simp [polyRealImagTuple, hk]

@[simp, grind =] theorem polyRealImagTuple_apply_ge (X : Set ℂ) (d : ℕ) {k : Fin (2 * d)}
    (hk : d ≤ k.1) (z : X) : polyRealImagTuple X d k z = ((z.1 ^ (k.1 - d + 1)).im : ℂ) := by
  simp [polyRealImagTuple, not_lt.mpr hk]

theorem isSelfAdjoint_polyRealImagTuple (X : Set ℂ) (d : ℕ) (k : Fin (2 * d)) :
    IsSelfAdjoint (polyRealImagTuple X d k) := by
  ext z; by_cases hk : k.1 < d
  · simp [polyRealImagTuple_apply_lt X d hk]
  · simp [polyRealImagTuple_apply_ge X d (not_lt.mp hk)]

/-- Polynomial function system $\mathcal{F}_X^{[d]} \subseteq C(X, \mathbb{C})$. -/
@[expose] def polyFunctionSystem (X : Set ℂ) (d : ℕ) : Submodule ℂ C(X, ℂ) :=
  Submodule.span ℂ ({1} ∪ Set.range (polyCoord X d) ∪ Set.range (fun j ↦ star (polyCoord X d j)))

theorem polyFunctionSystem_def (X : Set ℂ) (d : ℕ) :
    polyFunctionSystem X d = Submodule.span ℂ
      ({1} ∪ Set.range (polyCoord X d) ∪ Set.range (fun j ↦ star (polyCoord X d j))) := rfl

instance finiteDimensional_polyFunctionSystem (X : Set ℂ) (d : ℕ) :
    FiniteDimensional ℂ (polyFunctionSystem X d) := FiniteDimensional.span_of_finite ℂ
  (((Set.finite_singleton (1 : C(X, ℂ))).union (Set.finite_range (polyCoord X d))).union
    (Set.finite_range _))

theorem polyFunctionSystem_eq_opSysOfTuple_polyRealImagTuple (X : Set ℂ) (d : ℕ) [CompactSpace X] :
    polyFunctionSystem X d = Submodule.opSysOfTuple (polyRealImagTuple X d) := by
  rw [polyFunctionSystem_def, Submodule.opSysOfTuple_def]
  have hmem_ri (k : Fin (2 * d)) : polyRealImagTuple X d k ∈ Submodule.span ℂ
      ({1} ∪ Set.range (polyCoord X d) ∪ Set.range (fun j ↦ star (polyCoord X d j))) := by
    by_cases hk : k.1 < d
    · rw [show polyRealImagTuple X d k = (2⁻¹ : ℂ) • (polyCoord X d ⟨k.1, hk⟩ +
          star (polyCoord X d ⟨k.1, hk⟩)) from ContinuousMap.ext fun z ↦ by
        simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.star_apply,
          polyCoord_apply, smul_eq_mul, polyRealImagTuple_apply_lt X d hk, RCLike.star_def]
        have hre := (Complex.add_conj (z.1 ^ (k.1 + 1))).symm
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at hre
        calc ((z.1 ^ (k.1 + 1)).re : ℂ) = 2⁻¹ * (2 * ((z.1 ^ (k.1 + 1)).re : ℂ)) := by ring
          _ = 2⁻¹ * (z.1 ^ (k.1 + 1) + starRingEnd ℂ (z.1 ^ (k.1 + 1))) := by rw [hre]]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span (Or.inl (Or.inr ⟨_, rfl⟩)))
        (Submodule.subset_span (Or.inr ⟨_, rfl⟩)))
    · rw [show polyRealImagTuple X d k = (-(2⁻¹ : ℂ) * Complex.I) •
          (polyCoord X d ⟨k.1 - d, by omega⟩ - star (polyCoord X d ⟨k.1 - d, by omega⟩)) from
        ContinuousMap.ext fun z ↦ by
          simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.star_apply,
            polyCoord_apply, smul_eq_mul, polyRealImagTuple_apply_ge X d (not_lt.mp hk),
            RCLike.star_def]
          have him := (Complex.sub_conj (z.1 ^ (k.1 - d + 1))).symm
          rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at him
          calc ((z.1 ^ (k.1 - d + 1)).im : ℂ)
              = (-(2⁻¹ : ℂ) * Complex.I) * (2 * ((z.1 ^ (k.1 - d + 1)).im : ℂ) * Complex.I) := by
                  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
                  linear_combination ((z.1 ^ (k.1 - d + 1)).im : ℂ) * hI2
            _ = (-(2⁻¹ : ℂ) * Complex.I) *
                  (z.1 ^ (k.1 - d + 1) - starRingEnd ℂ (z.1 ^ (k.1 - d + 1))) := by rw [him]]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span (Or.inl (Or.inr ⟨_, rfl⟩)))
        (Submodule.subset_span (Or.inr ⟨_, rfl⟩)))
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact Submodule.subset_span (Or.inl (Or.inl rfl))
    · rw [show polyCoord X d j = polyRealImagTuple X d ⟨j.1, by omega⟩ +
          Complex.I • polyRealImagTuple X d ⟨d + j.1, by omega⟩ from ContinuousMap.ext fun z ↦ by
        simp only [polyCoord_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
          polyRealImagTuple_apply_lt X d (show (⟨j.1, by omega⟩ : Fin (2 * d)).1 < d from j.2),
          polyRealImagTuple_apply_ge X d (show d ≤ (⟨d + j.1, by omega⟩ : Fin (2 * d)).1 by simp),
          Nat.add_sub_cancel_left]
        exact (Complex.re_add_im _).symm.trans (by simp [mul_comm])]
      exact Submodule.add_mem _ (Submodule.subset_span (Or.inl (Or.inr ⟨_, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inr ⟨_, rfl⟩))))
    · change star (polyCoord X d j) ∈ _
      rw [show star (polyCoord X d j) = polyRealImagTuple X d ⟨j.1, by omega⟩ -
          Complex.I • polyRealImagTuple X d ⟨d + j.1, by omega⟩ from ContinuousMap.ext fun z ↦ by
        simp only [ContinuousMap.star_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
          smul_eq_mul, polyCoord_apply, RCLike.star_def,
          polyRealImagTuple_apply_lt X d (show (⟨j.1, by omega⟩ : Fin (2 * d)).1 < d from j.2),
          polyRealImagTuple_apply_ge X d (show d ≤ (⟨d + j.1, by omega⟩ : Fin (2 * d)).1 by simp),
          Nat.add_sub_cancel_left]
        exact Complex.ext (by rw [Complex.sub_re, Complex.conj_re]; simp)
          (by rw [Complex.sub_im, Complex.conj_im]; simp)]
      exact Submodule.sub_mem _ (Submodule.subset_span (Or.inl (Or.inr ⟨_, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inr ⟨_, rfl⟩))))
  · rintro _ ((rfl | ⟨k, rfl⟩) | ⟨k, rfl⟩)
    · exact Submodule.subset_span (Or.inl (Or.inl rfl))
    · exact hmem_ri k
    · change star (polyRealImagTuple X d k) ∈ _
      rw [(isSelfAdjoint_polyRealImagTuple X d k).star_eq]; exact hmem_ri k

theorem isOperatorSystem_polyFunctionSystem (X : Set ℂ) [CompactSpace X] (d : ℕ) :
    PaperLib.Submodule.IsOperatorSystem (polyFunctionSystem X d) :=
  polyFunctionSystem_eq_opSysOfTuple_polyRealImagTuple X d ▸
    Submodule.isOperatorSystem_opSysOfTuple _

theorem cstarGen_polyFunctionSystem_eq_top (X : Set ℂ) [CompactSpace X] {d : ℕ} (hd : 1 ≤ d) :
    cstarGen (polyFunctionSystem X d : Set C(X, ℂ)) = ⊤ :=
  cstarGen_continuousMap_eq_top _ fun z₁ z₂ hz ↦
    ⟨polyCoord X d ⟨0, hd⟩, Submodule.subset_span (Or.inl (Or.inr ⟨⟨0, hd⟩, rfl⟩)),
      by simpa [polyCoord_apply] using fun h ↦ hz (Subtype.ext h)⟩

/-- The real polynomial moment map $z \mapsto (\mathrm{Re}\,z, \dots, \mathrm{Re}\,z^d,
\mathrm{Im}\,z, \dots, \mathrm{Im}\,z^d)$ on $\mathbb{C}$. -/
@[expose] def polyMomentMap (d : ℕ) (z : ℂ) : Fin (2 * d) → ℝ :=
  fun k ↦ if _ : k.1 < d then (z ^ (k.1 + 1)).re else (z ^ (k.1 - d + 1)).im

theorem continuous_polyMomentMap (d : ℕ) : Continuous (polyMomentMap d) :=
  continuous_pi fun k ↦ by dsimp [polyMomentMap]; split_ifs <;> fun_prop

theorem injective_polyMomentMap {d : ℕ} (hd : 1 ≤ d) : Function.Injective (polyMomentMap d) :=
  fun z₁ z₂ h ↦ Complex.ext
    (by simpa [polyMomentMap, show 0 < d by omega] using congrFun h ⟨0, by omega⟩)
    (by simpa [polyMomentMap, not_lt.mpr le_rfl] using congrFun h ⟨d, by omega⟩)

/-- The convex hull $\mathrm{Conv}(\mu_d(X)) \subseteq \mathbb{R}^{2d}$ of the polynomial
moment image of $X \subseteq \mathbb{C}$. -/
@[expose] def polyMomentHull (X : Set ℂ) (d : ℕ) : Set (Fin (2 * d) → ℝ) :=
  convexHull ℝ (polyMomentMap d '' X)

theorem realJointNumericalRange_polyRealImagTuple (X : Set ℂ) [CompactSpace X] {d : ℕ}
    (hd : 1 ≤ d) :
    PaperLib.Submodule.realJointNumericalRange (polyRealImagTuple X d) = polyMomentHull X d := by
  rw [← PaperLib.Submodule.convexHull_range_evalTuple_eq_realJointNumericalRange
      (polyRealImagTuple X d) (isSelfAdjoint_polyRealImagTuple X d) (fun _ _ ↦ Commute.all _ _),
    range_evalTuple_eq_of_cstarGen_top _
      (polyFunctionSystem_eq_opSysOfTuple_polyRealImagTuple X d ▸
        cstarGen_polyFunctionSystem_eq_top X hd)]
  congr 1; ext v; refine ⟨fun ⟨z, hz⟩ ↦ ⟨z.1, z.2, hz ▸ funext fun k ↦ ?_⟩,
    fun ⟨z, hz, hz_eq⟩ ↦ ⟨⟨z, hz⟩, hz_eq ▸ funext fun k ↦ ?_⟩⟩
  all_goals by_cases hk : k.1 < d <;> simp [polyMomentMap, polyRealImagTuple, hk]

private def boundaryCharEquivOfEq {A : Type*} [CStarAlgebra A] [PartialOrder A]
    {S₁ S₂ : Submodule ℂ A} (hS₁ : PaperLib.Submodule.IsOperatorSystem S₁)
    (hS₂ : PaperLib.Submodule.IsOperatorSystem S₂) (heq : S₁ = S₂) :
    {χ : characterSpace ℂ (cstarGen (S₁ : Set A)) | S₁.IsBoundaryCharacter hS₁ χ} ≃ₜ
      {χ : characterSpace ℂ (cstarGen (S₂ : Set A)) | S₂.IsBoundaryCharacter hS₂ χ} := by
  subst heq
  exact Homeomorph.refl _

/-- **Choquet Boundary Homeomorphism (Polynomial Function System)**. -/
def polyFunctionSystemChoquetBoundaryHomeomorph (X : Set ℂ) [CompactSpace X] {d : ℕ}
    (hd : 1 ≤ d) :
    {χ : characterSpace ℂ (cstarGen (polyFunctionSystem X d : Set C(X, ℂ))) |
      (polyFunctionSystem X d).IsBoundaryCharacter (isOperatorSystem_polyFunctionSystem X d) χ} ≃ₜ
      Set.extremePoints ℝ (polyMomentHull X d) := by
  let S₁ := polyFunctionSystem X d
  let S₂ := Submodule.opSysOfTuple (polyRealImagTuple X d)
  have heq : S₁ = S₂ := polyFunctionSystem_eq_opSysOfTuple_polyRealImagTuple X d
  let e1 : {χ : characterSpace ℂ (cstarGen (S₁ : Set C(X, ℂ))) |
      S₁.IsBoundaryCharacter (isOperatorSystem_polyFunctionSystem X d) χ} ≃ₜ
      {χ : characterSpace ℂ (cstarGen (S₂ : Set C(X, ℂ))) |
        S₂.IsBoundaryCharacter (Submodule.isOperatorSystem_opSysOfTuple _) χ} :=
    boundaryCharEquivOfEq (isOperatorSystem_polyFunctionSystem X d)
      (Submodule.isOperatorSystem_opSysOfTuple _) heq
  let hSpec := PaperLib.Submodule.homeoRealJointSpectrum (polyRealImagTuple X d)
    (isSelfAdjoint_polyRealImagTuple X d)
  have hiff (χ : characterSpace ℂ (cstarGen (S₂ : Set C(X, ℂ)))) :
      S₂.IsBoundaryCharacter (Submodule.isOperatorSystem_opSysOfTuple _) χ ↔
        (hSpec χ).1 ∈ Set.extremePoints ℝ (polyMomentHull X d) := by
    rw [PaperLib.Submodule.isBoundaryCharacter_opSysOfTuple_iff_mem_extremePoints _
      (isSelfAdjoint_polyRealImagTuple X d) (fun _ _ ↦ Commute.all _ _),
      realJointNumericalRange_polyRealImagTuple X hd]
    rfl
  let hsub := hSpec.subtype (q := fun v ↦ v.1 ∈ Set.extremePoints ℝ (polyMomentHull X d)) hiff
  have hex_sub : ∀ x ∈ Set.extremePoints ℝ (polyMomentHull X d),
      x ∈ PaperLib.Submodule.realJointSpectrum (polyRealImagTuple X d) := fun x hx ↦ by
    rw [← realJointNumericalRange_polyRealImagTuple X hd,
      ← PaperLib.Submodule.convexHull_range_evalTuple_eq_realJointNumericalRange
          (polyRealImagTuple X d) (isSelfAdjoint_polyRealImagTuple X d)
          (fun _ _ ↦ Commute.all _ _)] at hx
    exact extremePoints_convexHull_subset hx
  let e2 : {χ : characterSpace ℂ (cstarGen (S₂ : Set C(X, ℂ))) |
      S₂.IsBoundaryCharacter (Submodule.isOperatorSystem_opSysOfTuple _) χ} ≃ₜ
      Set.extremePoints ℝ (polyMomentHull X d) :=
    { toFun := fun y ↦ ⟨(hsub y).1.1, (hsub y).2⟩
      invFun := fun v ↦ hsub.symm ⟨⟨v.1, hex_sub v.1 v.2⟩, v.2⟩
      left_inv := fun y ↦ by simp
      right_inv := fun v ↦ Subtype.ext (by
        have hv := hsub.apply_symm_apply ⟨⟨v.1, hex_sub v.1 v.2⟩, v.2⟩
        exact congrArg (fun u ↦ u.1.1) hv)
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtype_val.comp (continuous_subtype_val.comp hsub.continuous)) _
      continuous_invFun := hsub.symm.continuous.comp
        (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _) }
  exact e1.trans e2

theorem isMinimalCStarCover_polyFunctionSystem.{w} (X : Set ℂ) [CompactSpace X] (d : ℕ) :
    let e : polyFunctionSystem X d ≃ₗ[ℂ] Submodule.opSysOfTuple (polyRealImagTuple X d) :=
      LinearEquiv.ofEq _ _ (polyFunctionSystem_eq_opSysOfTuple_polyRealImagTuple X d)
    (polyFunctionSystem X d).IsMinimalCStarCover.{0, 0, w} (isOperatorSystem_polyFunctionSystem X d)
      ((PaperLib.Submodule.opSysOfTupleToExtremeC (polyRealImagTuple X d)
        (isSelfAdjoint_polyRealImagTuple X d) (fun _ _ ↦ Commute.all _ _)).comp e.toLinearMap) := by
  let e : polyFunctionSystem X d ≃ₗ[ℂ] Submodule.opSysOfTuple (polyRealImagTuple X d) :=
    LinearEquiv.ofEq _ _ (polyFunctionSystem_eq_opSysOfTuple_polyRealImagTuple X d)
  have he : Submodule.IsUCOIso _ _ (isOperatorSystem_polyFunctionSystem X d)
      (Submodule.isOperatorSystem_opSysOfTuple (polyRealImagTuple X d)) e :=
    ⟨Subtype.ext rfl, fun _ _ hM ↦ hM, fun _ _ hM ↦ hM⟩
  exact (Submodule.isMinimalCStarCover_opSysOfTuple_commutingSelfAdjoint (polyRealImagTuple X d)
    (isSelfAdjoint_polyRealImagTuple X d) (fun _ _ ↦ Commute.all _ _)).of_isUCOIso he
end PolySystem
end CStarAlgebra

/-! ### Section 2: `[Nontrivial]` Unit-Interval Separation Witnesses -/

namespace Submodule
section Witnesses
open PaperLib.Submodule (isMulCommutative_cstarGen_opSysOfTuple tupleInCStarGen evalTuple
  realJointNumericalRange isBoundaryCharacter_opSysOfTuple_iff_mem_extremePoints
  opSysOfTupleToExtremeC opSysOfTupleToExtremeC_apply_gen)

private lemma character_apply_gen_eq_re {A : Type*} [CStarAlgebra A] {d : ℕ} {a : Fin d → A}
    (hsa : ∀ i, IsSelfAdjoint (a i))
    (χ : characterSpace ℂ (cstarGen (opSysOfTuple a : Set A))) (i : Fin d) :
    χ (tupleInCStarGen a i) = (evalTuple a χ i : ℂ) :=
  Complex.ext rfl (Complex.conj_eq_iff_im.mp (by
    rw [← Complex.star_def, ← map_star]; exact congrArg χ (Subtype.ext (hsa i).star_eq)))

private lemma eq_on_opSysOfTuple_of_eq_on_gen {A : Type*} [CStarAlgebra A] {d : ℕ} {a : Fin d → A}
    (hsa : ∀ i, IsSelfAdjoint (a i)) {φ₁ φ₂ : WeakDual ℂ (cstarGen (opSysOfTuple a : Set A))}
    (h1 : φ₁ 1 = φ₂ 1) (hgen : ∀ i : Fin d, φ₁ (tupleInCStarGen a i) = φ₂ (tupleInCStarGen a i)) :
    ∀ x : opSysOfTuple a, φ₁ ((opSysOfTuple a).toCStarGen x) = φ₂ ((opSysOfTuple a).toCStarGen x) :=
  fun ⟨_, hx⟩ ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with (rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact h1
      · exact hgen i
      · exact (show (opSysOfTuple a).toCStarGen ⟨star (a i), star_apply_mem_opSysOfTuple a i⟩ =
          tupleInCStarGen a i from Subtype.ext (hsa i).star_eq) ▸ hgen i
    | zero =>
      change φ₁ 0 = φ₂ 0
      rw [map_zero, map_zero]
    | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
      change φ₁ ((opSysOfTuple a).toCStarGen ⟨x₁, hx₁⟩ + (opSysOfTuple a).toCStarGen ⟨x₂, hx₂⟩) =
        φ₂ ((opSysOfTuple a).toCStarGen ⟨x₁, hx₁⟩ + (opSysOfTuple a).toCStarGen ⟨x₂, hx₂⟩)
      rw [map_add, map_add, ih₁, ih₂]
    | smul c x₁ hx₁ ih =>
      change φ₁ (c • (opSysOfTuple a).toCStarGen ⟨x₁, hx₁⟩) =
        φ₂ (c • (opSysOfTuple a).toCStarGen ⟨x₁, hx₁⟩)
      rw [map_smul, map_smul, ih]

/-- The coordinate inclusion $t \mapsto t$ on the unit interval $[0, 1]$. -/
@[expose] def unitIntervalCoord : C(Set.Icc (0 : ℝ) 1, ℂ) where
  toFun t := (t.1 : ℂ); continuous_toFun := Complex.continuous_ofReal.comp continuous_subtype_val

/-- The affine function operator system $\mathrm{span}\{1, t\} \subseteq C([0, 1], \mathbb{C})$. -/
abbrev unitIntervalOpSys : Submodule ℂ C(Set.Icc (0 : ℝ) 1, ℂ) :=
  opSysOfTuple (fun _ : Fin 1 ↦ unitIntervalCoord)

private lemma unitInterval_range_subset :
    realJointNumericalRange (fun _ : Fin 1 ↦ unitIntervalCoord) ⊆
      {v : Fin 1 → ℝ | 0 ≤ v 0 ∧ v 0 ≤ 1} :=
  fun v ⟨ω, hω, hv⟩ ↦ by
    have h0_nn : (0 : C(Set.Icc (0 : ℝ) 1, ℂ)) ≤ unitIntervalCoord := fun t ↦
      Complex.le_def.mpr ⟨t.2.1, rfl⟩
    have h1_nn : (0 : C(Set.Icc (0 : ℝ) 1, ℂ)) ≤ 1 - unitIntervalCoord :=
      sub_nonneg.mpr fun t ↦ Complex.le_def.mpr ⟨t.2.2, rfl⟩
    have h0 := (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hω h0_nn)).1
    have h1 := (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hω h1_nn)).1
    rw [map_sub, TauCeti.map_one_of_mem_stateSpace hω, Complex.sub_re, Complex.one_re] at h1
    exact ⟨(hv 0).symm ▸ h0, (hv 0).symm ▸ by linarith⟩

private lemma unitInterval_eval_mem_range (t : Set.Icc (0 : ℝ) 1) :
    (fun _ : Fin 1 ↦ (t.1 : ℝ)) ∈
      realJointNumericalRange (fun _ : Fin 1 ↦ unitIntervalCoord) :=
  ⟨(starAlgHomToChar (ContinuousMap.evalStarAlgHom ℂ ℂ t) :
      WeakDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ)),
    TauCeti.characterSpace_subset_stateSpace
      (starAlgHomToChar (ContinuousMap.evalStarAlgHom ℂ ℂ t)).2,
    fun i ↦ by fin_cases i; rfl⟩

private lemma unitInterval_extreme_eq_zero_or_one {v : Fin 1 → ℝ}
    (hv : v ∈ Set.extremePoints ℝ (realJointNumericalRange (fun _ : Fin 1 ↦ unitIntervalCoord))) :
    v 0 = 0 ∨ v 0 = 1 := by
  by_contra hne; push Not at hne; have hvr := unitInterval_range_subset hv.1
  have hseg : v ∈ openSegment ℝ (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
    ⟨1 - v 0, v 0, sub_pos.mpr (lt_of_le_of_ne hvr.2 hne.2),
      lt_of_le_of_ne hvr.1 (Ne.symm hne.1), by ring, funext fun i ↦ by fin_cases i; simp⟩
  have h0m : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈
      realJointNumericalRange (fun _ : Fin 1 ↦ unitIntervalCoord) :=
    unitInterval_eval_mem_range ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have h1m : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
      realJointNumericalRange (fun _ : Fin 1 ↦ unitIntervalCoord) :=
    unitInterval_eval_mem_range ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  exact hne.1 (congrFun (hv.2 h0m h1m hseg).symm 0)

theorem isCStarCover_and_not_isMinimalCStarCover_unitIntervalOpSys :
    unitIntervalOpSys.IsCStarCover (isOperatorSystem_opSysOfTuple _) unitIntervalOpSys.toCStarGen ∧
      ¬ unitIntervalOpSys.IsMinimalCStarCover.{0, 0, 0} (isOperatorSystem_opSysOfTuple _)
        unitIntervalOpSys.toCStarGen := by
  refine ⟨isCStarCover_toCStarGen unitIntervalOpSys _, fun hmin ↦ ?_⟩
  have hsa : ∀ i : Fin 1, IsSelfAdjoint ((fun _ : Fin 1 ↦ unitIntervalCoord) i) :=
    fun _ ↦ by ext t; simp [unitIntervalCoord]
  have hcomm : ∀ i j : Fin 1, Commute ((fun _ : Fin 1 ↦ unitIntervalCoord) i)
      ((fun _ : Fin 1 ↦ unitIntervalCoord) j) := fun _ _ ↦ Commute.all _ _
  obtain ⟨e, he, -⟩ := (isMinimalCStarCover_opSysOfTuple_commutingSelfAdjoint
    (fun _ : Fin 1 ↦ unitIntervalCoord) hsa hcomm).unique_starAlgEquiv hmin
  let x₀ : unitIntervalOpSys := ⟨unitIntervalCoord, apply_mem_opSysOfTuple _ 0⟩
  have hmul0 : opSysOfTupleToExtremeC (fun _ : Fin 1 ↦ unitIntervalCoord) hsa hcomm x₀ *
      (opSysOfTupleToExtremeC (fun _ : Fin 1 ↦ unitIntervalCoord) hsa hcomm x₀ - 1) = 0 := by
    ext ⟨k, hk⟩
    have hk_in : k ∈ closure ({v : Fin 1 → ℝ | v 0 = 0} ∪ {v : Fin 1 → ℝ | v 0 = 1}) :=
      closure_mono (fun _ hv ↦ unitInterval_extreme_eq_zero_or_one hv) hk
    rw [((isClosed_eq (continuous_apply 0) continuous_const).union
      (isClosed_eq (continuous_apply 0) continuous_const)).closure_eq] at hk_in
    simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
      ContinuousMap.zero_apply, x₀]; rw [opSysOfTupleToExtremeC_apply_gen (i := 0)]
    rcases hk_in with h0 | h1
    · dsimp only; rw [show k 0 = 0 from h0]; simp
    · dsimp only; rw [show k 0 = 1 from h1]; simp
  have hex₀ : e (opSysOfTupleToExtremeC (fun _ : Fin 1 ↦ unitIntervalCoord) hsa hcomm x₀) =
      unitIntervalOpSys.toCStarGen x₀ := he x₀
  let Ih : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have he_mul : unitIntervalOpSys.toCStarGen x₀ * (unitIntervalOpSys.toCStarGen x₀ - 1) = 0 := by
    have hzero : e (opSysOfTupleToExtremeC (fun _ : Fin 1 ↦ unitIntervalCoord) hsa hcomm x₀ *
        (opSysOfTupleToExtremeC (fun _ : Fin 1 ↦ unitIntervalCoord) hsa hcomm x₀ - 1)) = 0 := by
      rw [hmul0, map_zero]
    rw [map_mul, map_sub, map_one, hex₀] at hzero
    exact hzero
  have he_sq : ((unitIntervalOpSys.toCStarGen x₀ *
      (unitIntervalOpSys.toCStarGen x₀ - 1) : cstarGen (unitIntervalOpSys : Set _)) :
      C(Set.Icc (0 : ℝ) 1, ℂ)) Ih = 0 := by rw [he_mul]; rfl
  change ((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) - 1) = 0 at he_sq
  norm_num at he_sq

theorem unitInterval_boundaryCharacter_and_shilov_witness :
    let B := cstarGen (unitIntervalOpSys : Set C(Set.Icc (0 : ℝ) 1, ℂ))
    let ev (t : Set.Icc (0 : ℝ) 1) : characterSpace ℂ B :=
      WeakDual.CharacterSpace.equivAlgHom.symm
        ((ContinuousMap.evalStarAlgHom ℂ ℂ t).comp B.subtype).toAlgHom
    unitIntervalOpSys.IsBoundaryCharacter (isOperatorSystem_opSysOfTuple _)
      (ev ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ∧
    ¬ unitIntervalOpSys.IsBoundaryCharacter (isOperatorSystem_opSysOfTuple _)
      (ev ⟨1 / 2, by norm_num, by norm_num⟩) ∧
    ∃ b ∈ unitIntervalOpSys.shilovBoundaryIdeal (isOperatorSystem_opSysOfTuple _), b ≠ 0 := by
  intro B ev
  let I0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let I1 : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  let Ih : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hsa : ∀ i : Fin 1, IsSelfAdjoint ((fun _ : Fin 1 ↦ unitIntervalCoord) i) :=
    fun _ ↦ by ext t; simp [unitIntervalCoord]
  have hcomm : ∀ i j : Fin 1, Commute ((fun _ : Fin 1 ↦ unitIntervalCoord) i)
      ((fun _ : Fin 1 ↦ unitIntervalCoord) j) := fun _ _ ↦ Commute.all _ _
  have : IsMulCommutative B := isMulCommutative_cstarGen_opSysOfTuple _ hsa hcomm
  have hev_eval (t : Set.Icc (0 : ℝ) 1) (b : B) :
      (ev t : WeakDual ℂ B) b = (b : C(Set.Icc (0 : ℝ) 1, ℂ)) t := rfl
  have hev0 : evalTuple (fun _ : Fin 1 ↦ unitIntervalCoord) (ev I0) = fun _ ↦ 0 :=
    funext fun i ↦ by fin_cases i; exact Complex.zero_re
  have h0_ext : evalTuple (fun _ : Fin 1 ↦ unitIntervalCoord) (ev I0) ∈
      Set.extremePoints ℝ (realJointNumericalRange (fun _ : Fin 1 ↦ unitIntervalCoord)) := by
    rw [hev0]
    refine ⟨unitInterval_eval_mem_range I0, fun p hp q hq ⟨u, v, hu, hv, huv, hpq⟩ ↦ ?_⟩
    have hp0 := (unitInterval_range_subset hp).1; have hq0 := (unitInterval_range_subset hq).1
    have h0 : u * p 0 + v * q 0 = 0 := congrFun hpq 0
    have hpz : p 0 = 0 := by nlinarith
    ext i; fin_cases i; exact hpz
  refine ⟨(isBoundaryCharacter_opSysOfTuple_iff_mem_extremePoints _ hsa hcomm _).mpr h0_ext,
    fun hhalf ↦ ?_, ?_⟩
  · let ψ : WeakDual ℂ B :=
      (1 / 2 : ℝ) • (ev I0 : WeakDual ℂ B) + (1 / 2 : ℝ) • (ev I1 : WeakDual ℂ B)
    have hψ_apply (b : B) : ψ b =
        ((1 / 2 : ℝ) : ℂ) * (ev I0 : WeakDual ℂ B) b +
          ((1 / 2 : ℝ) : ℂ) * (ev I1 : WeakDual ℂ B) b := by
      have hadd : ψ b = ((1 / 2 : ℝ) • (ev I0 : WeakDual ℂ B)) b +
          ((1 / 2 : ℝ) • (ev I1 : WeakDual ℂ B)) b := rfl
      rw [hadd, WeakDual.real_smul_apply, WeakDual.real_smul_apply]; rfl
    have hψ_state : ψ ∈ stateSpace B := by
      rw [TauCeti.mem_stateSpace_iff_map_one]
      refine ⟨fun b hb ↦ ?_, ?_⟩
      · rw [hψ_apply b]
        have h0 := TauCeti.map_nonneg_of_mem_stateSpace
          (TauCeti.characterSpace_subset_stateSpace (ev I0).2) hb
        have h1 := TauCeti.map_nonneg_of_mem_stateSpace
          (TauCeti.characterSpace_subset_stateSpace (ev I1).2) hb
        exact add_nonneg (mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) h0)
          (mul_nonneg (Complex.zero_le_real.mpr (by norm_num)) h1)
      · rw [hψ_apply 1, show (ev I0 : WeakDual ℂ B) 1 = 1 from map_one (ev I0),
          show (ev I1 : WeakDual ℂ B) 1 = 1 from map_one (ev I1)]
        norm_num
    let x₀ : B := tupleInCStarGen (fun _ : Fin 1 ↦ unitIntervalCoord) 0
    have hψ_eq := hhalf ψ hψ_state (eq_on_opSysOfTuple_of_eq_on_gen hsa
      ((TauCeti.map_one_of_mem_stateSpace hψ_state).trans (map_one (ev Ih)).symm) fun i ↦ by
        fin_cases i
        change ψ x₀ = (ev Ih : WeakDual ℂ B) x₀
        rw [hψ_apply x₀, hev_eval I0 x₀, hev_eval I1 x₀, hev_eval Ih x₀]
        change ((1 / 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) =
          ((1 / 2 : ℝ) : ℂ)
        push_cast; norm_num)
    have hsq := DFunLike.congr_fun hψ_eq (x₀ * x₀)
    rw [hψ_apply (x₀ * x₀), hev_eval I0 (x₀ * x₀), hev_eval I1 (x₀ * x₀),
      hev_eval Ih (x₀ * x₀)] at hsq
    change ((1 / 2 : ℝ) : ℂ) * (((0 : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) +
      ((1 / 2 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) =
      ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) at hsq
    push_cast at hsq; norm_num at hsq
  · let x₀ : B := tupleInCStarGen (fun _ : Fin 1 ↦ unitIntervalCoord) 0
    refine ⟨x₀ * (1 - x₀), ?_, fun h0 ↦ ?_⟩
    · rw [shilovBoundaryIdeal_eq_iInf_character_of_comm, TwoSidedIdeal.mem_iInf]; intro χ
      by_cases hχ : unitIntervalOpSys.IsBoundaryCharacter (isOperatorSystem_opSysOfTuple _) χ
      · rw [iInf_pos hχ, TwoSidedIdeal.mem_ker, map_mul, map_sub, map_one]
        have h01 := unitInterval_extreme_eq_zero_or_one
          ((isBoundaryCharacter_opSysOfTuple_iff_mem_extremePoints _ hsa hcomm χ).mp hχ)
        have hcx : χ x₀ = (evalTuple (fun _ : Fin 1 ↦ unitIntervalCoord) χ 0 : ℂ) :=
          character_apply_gen_eq_re hsa χ 0
        rcases h01 with h0 | h1
        · rw [hcx, h0]; simp
        · rw [hcx, h1]; simp
      · rw [iInf_neg hχ]; exact TwoSidedIdeal.mem_top _
    · have hv : ((x₀ * (1 - x₀) : B) : C(Set.Icc (0 : ℝ) 1, ℂ)) Ih = 0 := by rw [h0]; rfl
      change ((1 / 2 : ℝ) : ℂ) * (1 - ((1 / 2 : ℝ) : ℂ)) = 0 at hv
      push_cast at hv; norm_num at hv
end Witnesses
end Submodule

end
