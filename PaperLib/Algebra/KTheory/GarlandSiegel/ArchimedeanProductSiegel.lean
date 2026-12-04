/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticLocal
public import PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Archimedean Product Siegel Domains and Fourth-Moment Cusp Integrability (`12 ≤ N`)

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment`, the product Lie group
`ArchProd F₀ N` across real and complex infinite places of a number field `F₀`, its diagonal
arithmetic embedding, and fourth-moment integrability over balanced Siegel domains and their left
cusp translates at rank `12 ≤ N`:

1. **Archimedean Place Partition, Product Group, Discreteness, and Path-Connectedness**:
   defines `RealPlace`, `ComplexPlace`, `ArchProd`, `realFieldHom`, `cpxFieldHom`, and `archEmbed`,
   proving injectivity (`1 ≤ N`), discreteness `discrete_archEmbed`, and global path-connectedness
   `pathConn_archProd` (`5 ≤ N`).
2. **Product Matrix Envelope and Balanced Siegel Domains**:
   defines `archEnv`, `fourthArch`, and `BalSiegel`, proving submultiplicative shift bounds
   `matNorm_mul`, `slEnv_mul`, and `archEnv_mul`, together with `moment_balSiegel`,
   `haar_balSiegel`, `moment_shift_siegel`, `haar_shift_siegel`, and `ground_arch_siegel`.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal Pointwise

namespace PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel

/-! ### 1. Archimedean Place Partition, Product Carrier, Discreteness, and Path-Connectedness -/

/-- Real infinite places of a field `F₀` (`\label{def:gs-aps-places}`). -/
@[expose]
def RealPlace (F₀ : Type*) [Field F₀] : Type _ :=
  { w : InfinitePlace F₀ // w.IsReal }

/-- Complex infinite places of a field `F₀` (`\label{def:gs-aps-places}`). -/
@[expose]
def ComplexPlace (F₀ : Type*) [Field F₀] : Type _ :=
  { w : InfinitePlace F₀ // w.IsComplex }

/-- Finite set of real infinite places of a number field `F₀`. -/
scoped instance instFintypeRealPlace (F₀ : Type*) [Field F₀] [NumberField F₀] :
    Fintype (RealPlace F₀) :=
  @Subtype.fintype _ _ (Classical.decPred _) inferInstance

/-- Finite set of complex infinite places of a number field `F₀`. -/
scoped instance instFintypeComplexPlace (F₀ : Type*) [Field F₀] [NumberField F₀] :
    Fintype (ComplexPlace F₀) :=
  @Subtype.fintype _ _ (Classical.decPred _) inferInstance

/-- Archimedean semisimple product `(RealPlace F₀ → SL_N(ℝ)) × (ComplexPlace F₀ → SL_N(ℂ))`
(`\label{def:gs-aps-prod}`). -/
@[expose]
def ArchProd (F₀ : Type*) [Field F₀] (N : ℕ) : Type _ :=
  (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
    (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)

/-- Product group structure on `ArchProd F₀ N`. -/
instance instGroupArchProd (F₀ : Type*) [Field F₀] (N : ℕ) :
    Group (ArchProd F₀ N) :=
  inferInstanceAs (Group ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
    (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)))

/-- Product topology on `ArchProd F₀ N`. -/
instance instTopArchProd (F₀ : Type*) [Field F₀] (N : ℕ) :
    TopologicalSpace (ArchProd F₀ N) :=
  inferInstanceAs (TopologicalSpace ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
    (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)))

/-- Product topological-group structure on `ArchProd F₀ N`. -/
instance instTopGroupArchProd (F₀ : Type*) [Field F₀] (N : ℕ) :
    IsTopologicalGroup (ArchProd F₀ N) :=
  inferInstanceAs (IsTopologicalGroup ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
    (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)))

instance instHausdorffArchProd (F₀ : Type*) [Field F₀] (N : ℕ) :
    T2Space (ArchProd F₀ N) :=
  inferInstanceAs (T2Space ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
    (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)))

instance instLocCompactArchProd (F₀ : Type*) [Field F₀] [NumberField F₀] (N : ℕ) :
    LocallyCompactSpace (ArchProd F₀ N) := by
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := locCompact_sl ℝ N
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := locCompact_sl ℂ N
  exact inferInstanceAs
    (LocallyCompactSpace ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)))

instance instSecCountArchProd (F₀ : Type*) [Field F₀] [NumberField F₀] (N : ℕ) :
    SecondCountableTopology (ArchProd F₀ N) := by
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℝ) := secCount_sl ℝ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℂ) := secCount_sl ℂ N
  exact inferInstanceAs
    (SecondCountableTopology ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)))

/-- Canonical real field embedding `F₀ →+* ℝ` at `w : RealPlace F₀` via `w.1.Completion`
(`\label{def:gs-aps-hom}`). -/
@[expose]
def realFieldHom {F₀ : Type*} [Field F₀] (w : RealPlace F₀) : F₀ →+* ℝ :=
  (InfinitePlace.Completion.ringEquivRealOfIsReal w.2).toRingHom.comp
    (algebraMap F₀ w.1.Completion)

/-- Norm compatibility `‖realFieldHom w x‖ = w.1 x` (`\label{def:gs-aps-hom}`). -/
theorem realFieldHom_norm {F₀ : Type*} [Field F₀] (w : RealPlace F₀) (x : F₀) :
    ‖realFieldHom w x‖ = w.1 x := by
  let he := InfinitePlace.Completion.isometryEquivRealOfIsReal w.2
  have h0 : he 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal w.2)
  have hd := he.isometry.dist_eq (algebraMap F₀ w.1.Completion x) 0
  have h1 : ‖realFieldHom w x‖ = ‖algebraMap F₀ w.1.Completion x‖ := by
    change ‖he (algebraMap F₀ w.1.Completion x)‖ = _
    simpa only [dist_zero_right, h0] using hd
  rw [h1, AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe]
  rfl

/-- Canonical complex field embedding `F₀ →+* ℂ` at `w : ComplexPlace F₀` via `w.1.Completion`
(`\label{def:gs-aps-hom}`). -/
@[expose]
def cpxFieldHom {F₀ : Type*} [Field F₀] (w : ComplexPlace F₀) : F₀ →+* ℂ :=
  (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2).toRingHom.comp
    (algebraMap F₀ w.1.Completion)

/-- Norm compatibility `‖cpxFieldHom w x‖ = w.1 x` (`\label{def:gs-aps-hom}`). -/
@[simp]
theorem cpxFieldHom_norm {F₀ : Type*} [Field F₀] (w : ComplexPlace F₀) (x : F₀) :
    ‖cpxFieldHom w x‖ = w.1 x := by
  let he := InfinitePlace.Completion.isometryEquivComplexOfIsComplex w.2
  have h0 : he 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2)
  have hd := he.isometry.dist_eq (algebraMap F₀ w.1.Completion x) 0
  have h1 : ‖cpxFieldHom w x‖ = ‖algebraMap F₀ w.1.Completion x‖ := by
    change ‖he (algebraMap F₀ w.1.Completion x)‖ = _
    simpa only [dist_zero_right, h0] using hd
  rw [h1, AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe]
  rfl

/-- Diagonal arithmetic embedding `SL_N(𝓞 F₀) →* ArchProd F₀ N`
(`\label{def:gs-aps-embed}`). -/
@[expose]
def archEmbed (F₀ : Type*) [Field F₀] (N : ℕ) :
    Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) →* ArchProd F₀ N :=
  MonoidHom.prod
    (MonoidHom.pi fun w : RealPlace F₀ ↦
      Matrix.SpecialLinearGroup.map ((realFieldHom w).comp (algebraMap (𝓞 F₀) F₀)))
    (MonoidHom.pi fun w : ComplexPlace F₀ ↦
      Matrix.SpecialLinearGroup.map ((cpxFieldHom w).comp (algebraMap (𝓞 F₀) F₀)))

/-- Real-place coordinate of `archEmbed F₀ N` (`\label{def:gs-aps-embed}`). -/
@[simp]
theorem archEmbed_fst {F₀ : Type*} [Field F₀] {N : ℕ}
    (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (w : RealPlace F₀) :
    (archEmbed F₀ N γ).1 w =
      Matrix.SpecialLinearGroup.map ((realFieldHom w).comp (algebraMap (𝓞 F₀) F₀)) γ :=
  rfl

/-- Complex-place coordinate of `archEmbed F₀ N` (`\label{def:gs-aps-embed}`). -/
@[simp]
theorem archEmbed_snd {F₀ : Type*} [Field F₀] {N : ℕ}
    (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (w : ComplexPlace F₀) :
    (archEmbed F₀ N γ).2 w =
      Matrix.SpecialLinearGroup.map ((cpxFieldHom w).comp (algebraMap (𝓞 F₀) F₀)) γ :=
  rfl

/-- Injectivity of `archEmbed F₀ N` over every number field `F₀`
(`\label{lem:gs-aps-discrete}`). -/
theorem archEmbed_inj (F₀ : Type*) [Field F₀] [NumberField F₀] (N : ℕ) :
    Function.Injective (archEmbed F₀ N) := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F₀))
  intro γ₁ γ₂ h
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  rcases InfinitePlace.isReal_or_isComplex w₀ with hw₀ | hw₀
  · have hw := congrArg (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ g.1 i j)
      (congrFun (congrArg Prod.fst h) ⟨w₀, hw₀⟩)
    change realFieldHom ⟨w₀, hw₀⟩ (algebraMap (𝓞 F₀) F₀ (γ₁.1 i j)) =
      realFieldHom ⟨w₀, hw₀⟩ (algebraMap (𝓞 F₀) F₀ (γ₂.1 i j)) at hw
    exact (IsFractionRing.injective (𝓞 F₀) F₀) ((realFieldHom ⟨w₀, hw₀⟩).injective hw)
  · have hw := congrArg (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ g.1 i j)
      (congrFun (congrArg Prod.snd h) ⟨w₀, hw₀⟩)
    change cpxFieldHom ⟨w₀, hw₀⟩ (algebraMap (𝓞 F₀) F₀ (γ₁.1 i j)) =
      cpxFieldHom ⟨w₀, hw₀⟩ (algebraMap (𝓞 F₀) F₀ (γ₂.1 i j)) at hw
    exact (IsFractionRing.injective (𝓞 F₀) F₀) ((cpxFieldHom ⟨w₀, hw₀⟩).injective hw)

/-- Discreteness of `(archEmbed F₀ N).range` in `ArchProd F₀ N`
(`\label{lem:gs-aps-discrete}`). -/
theorem discrete_archEmbed (F₀ : Type*) [Field F₀] [NumberField F₀] (N : ℕ) :
    DiscreteTopology (archEmbed F₀ N).range := by
  classical
  let U_R : Set (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) :=
    ⋂ (w : RealPlace F₀) (i : Fin N) (j : Fin N),
      { f | ‖(f w).1 i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j‖ < (2 : ℝ)⁻¹ }
  let U_C : Set (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) :=
    ⋂ (w : ComplexPlace F₀) (i : Fin N) (j : Fin N),
      { g | ‖(g w).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ < (2 : ℝ)⁻¹ }
  have hUR_open : IsOpen U_R :=
    isOpen_iInter_of_finite fun w ↦ isOpen_iInter_of_finite fun i ↦
      isOpen_iInter_of_finite fun j ↦ isOpen_lt (by fun_prop) continuous_const
  have hUC_open : IsOpen U_C :=
    isOpen_iInter_of_finite fun w ↦ isOpen_iInter_of_finite fun i ↦
      isOpen_iInter_of_finite fun j ↦ isOpen_lt (by fun_prop) continuous_const
  let U : Set (ArchProd F₀ N) := U_R ×ˢ U_C
  have hU_open : IsOpen U := hUR_open.prod hUC_open
  have hpre : (Subtype.val : (archEmbed F₀ N).range → ArchProd F₀ N) ⁻¹' U = {1} := by
    ext ⟨_, ⟨γ, rfl⟩⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
    constructor
    · rintro ⟨hR, hC⟩
      change archEmbed F₀ N γ = 1
      rw [← map_one (archEmbed F₀ N)]
      refine congrArg (archEmbed F₀ N) (Subtype.ext (Matrix.ext fun i j ↦ ?_))
      by_contra hne
      let a : 𝓞 F₀ := γ.1 i j - (1 : Matrix (Fin N) (Fin N) (𝓞 F₀)) i j
      have ha_ne : a ≠ 0 := sub_ne_zero.mpr hne
      let x : F₀ := algebraMap (𝓞 F₀) F₀ a
      have hx0 : x ≠ 0 := fun h0 ↦ ha_ne ((IsFractionRing.injective (𝓞 F₀) F₀)
        (h0.trans (map_zero _).symm))
      let inlPlace : InfinitePlace F₀ → Dynamics.NumberFieldPlace F₀ := Sum.inl
      let S_inf : Finset (Dynamics.NumberFieldPlace F₀) := Finset.univ.image inlPlace
      have hS_inf : ∀ w : InfinitePlace F₀,
          (Sum.inl w : Dynamics.NumberFieldPlace F₀) ∈ S_inf :=
        fun w ↦ Finset.mem_image_of_mem inlPlace (Finset.mem_univ w)
      have hx_int : x ∈ (Dynamics.finitePlacesOf (S_inf : Set _)).integer F₀ :=
        fun p _ ↦ p.valuation_le_one a
      have hge1 := Dynamics.one_le_prod_localScalarNorm_of_mem_sInteger hS_inf hx_int hx0
      have hw_lt : ∀ w : InfinitePlace F₀, w x < 1 := fun w ↦ by
        rcases InfinitePlace.isReal_or_isComplex w with hw | hw
        · have hlt := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hR ⟨w, hw⟩) i) j
          have hent : ((archEmbed F₀ N γ).1 ⟨w, hw⟩).1 i j -
              (1 : Matrix (Fin N) (Fin N) ℝ) i j = realFieldHom ⟨w, hw⟩ x := by
            change realFieldHom ⟨w, hw⟩ (algebraMap (𝓞 F₀) F₀ (γ.1 i j)) -
              (1 : Matrix (Fin N) (Fin N) ℝ) i j = _
            simp only [x, a, map_sub]
            congr 1
            by_cases hij : i = j
            · subst hij
              simp
            · simp [Matrix.one_apply_ne hij]
          rw [← realFieldHom_norm ⟨w, hw⟩ x, ← hent]
          exact hlt.trans (by norm_num)
        · have hlt := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hC ⟨w, hw⟩) i) j
          have hent : ((archEmbed F₀ N γ).2 ⟨w, hw⟩).1 i j -
              (1 : Matrix (Fin N) (Fin N) ℂ) i j = cpxFieldHom ⟨w, hw⟩ x := by
            change cpxFieldHom ⟨w, hw⟩ (algebraMap (𝓞 F₀) F₀ (γ.1 i j)) -
              (1 : Matrix (Fin N) (Fin N) ℂ) i j = _
            simp only [x, a, map_sub]
            congr 1
            by_cases hij : i = j
            · subst hij
              simp
            · simp [Matrix.one_apply_ne hij]
          rw [← cpxFieldHom_norm ⟨w, hw⟩ x, ← hent]
          exact hlt.trans (by norm_num)
      obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F₀))
      let v₀ : S_inf := ⟨Sum.inl w₀, hS_inf w₀⟩
      have hv_lt : ∀ v : S_inf,
          Dynamics.localScalarNorm v.1 (Dynamics.toNumberFieldCompletion F₀ v.1 x) < 1 := by
        rintro ⟨v, hv⟩
        rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
        change ‖algebraMap F₀ w.Completion x‖ ^ w.mult < 1
        rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe]
        exact pow_lt_one₀ (AbsoluteValue.nonneg _ _) (hw_lt w) InfinitePlace.mult_ne_zero
      have hprod_lt : (∏ v : S_inf,
          Dynamics.localScalarNorm v.1 (Dynamics.toNumberFieldCompletion F₀ v.1 x)) < 1 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀)]
        have hrest : (∏ v ∈ Finset.univ.erase v₀,
            Dynamics.localScalarNorm v.1 (Dynamics.toNumberFieldCompletion F₀ v.1 x)) ≤ 1 :=
          (Finset.prod_le_prod₀ (fun v _ ↦ Dynamics.localScalarNorm_nonneg v.1 _)
            fun v _ ↦ (hv_lt v).le).trans_eq Finset.prod_const_one
        have hv₀_pos : 0 <
            Dynamics.localScalarNorm v₀.1 (Dynamics.toNumberFieldCompletion F₀ v₀.1 x) :=
          Dynamics.localScalarNorm_pos fun h0 ↦
            hx0 ((Dynamics.toNumberFieldCompletion F₀ v₀.1).injective (by simpa using h0))
        calc Dynamics.localScalarNorm v₀.1 (Dynamics.toNumberFieldCompletion F₀ v₀.1 x) *
              ∏ v ∈ Finset.univ.erase v₀,
                Dynamics.localScalarNorm v.1 (Dynamics.toNumberFieldCompletion F₀ v.1 x)
            ≤ Dynamics.localScalarNorm v₀.1 (Dynamics.toNumberFieldCompletion F₀ v₀.1 x) * 1 :=
              mul_le_mul_of_nonneg_left hrest hv₀_pos.le
          _ < 1 := by linarith [hv_lt v₀]
      linarith
    · intro h1
      rw [h1]
      refine ⟨Set.mem_iInter.mpr fun w ↦ Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦ ?_,
        Set.mem_iInter.mpr fun w ↦ Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦ ?_⟩
      · change ‖(1 : Matrix (Fin N) (Fin N) ℝ) i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j‖ < 2⁻¹
        rw [sub_self, norm_zero]
        norm_num
      · change ‖(1 : Matrix (Fin N) (Fin N) ℂ) i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ < 2⁻¹
        rw [sub_self, norm_zero]
        norm_num
  refine discreteTopology_of_isOpen_singleton_one ?_
  rw [← hpre]
  exact hU_open.preimage continuous_subtype_val

private theorem pathConn_pi {I X : Type*} [TopologicalSpace X] [One X]
    (hX : IsPathConnected (Set.univ : Set X))
    (h1 : (1 : X) ∈ (Set.univ : Set X)) :
    IsPathConnected (Set.univ : Set (I → X)) := by
  refine ⟨1, trivial, fun f _ ↦ ?_⟩
  choose γ _ using fun i : I ↦ hX.joinedIn 1 h1 (f i) trivial
  exact ⟨{ toFun := fun t i ↦ γ i t
           continuous_toFun := continuous_pi fun i ↦ (γ i).continuous
           source' := funext fun i ↦ (γ i).source
           target' := funext fun i ↦ (γ i).target }, fun _ ↦ trivial⟩

/-- Global path-connectedness of `ArchProd F₀ N` at rank `5 ≤ N`
(`\label{lem:gs-aps-path}`). -/
theorem pathConn_archProd (F₀ : Type*) [Field F₀] {N : ℕ} (_hN : 5 ≤ N) :
    IsPathConnected (Set.univ : Set (ArchProd F₀ N)) := by
  have hR := pathConn_pi (I := RealPlace F₀) (pathConn_sl ℝ N) trivial
  have hC := pathConn_pi (I := ComplexPlace F₀) (pathConn_sl ℂ N) trivial
  change IsPathConnected (Set.univ : Set ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
    (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)))
  rw [← Set.univ_prod_univ]
  exact hR.prod hC

/-! ### 2. Submultiplicative Envelopes, Balanced Siegel Domains, and Moment Bounds (`12 ≤ N`) -/

/-- Submultiplicativity `matNorm (g * h) ≤ matNorm g * matNorm h`
(`\label{lem:gs-aps-submult}`). -/
theorem matNorm_mul {𝕜 : Type*} [NormedField 𝕜] {N : ℕ}
    (g h : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    matNorm (g * h) ≤ matNorm g * matNorm h := by
  rw [matNorm_def, matNorm_def, matNorm_def]
  have hrow_le : ∀ i j k : Fin N,
      ‖g.1 i k * h.1 k j‖ ≤ ‖g.1 i k‖ * ∑ q : Fin N, ‖h.1 k q‖ := fun i j k ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun q _ ↦ norm_nonneg (h.1 k q)) (Finset.mem_univ j))
      (norm_nonneg _)
  calc ∑ i : Fin N, ∑ j : Fin N, ‖(g * h).1 i j‖
      ≤ ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ‖g.1 i k * h.1 k j‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        change ‖(g.1 * h.1) i j‖ ≤ _
        rw [Matrix.mul_apply]
        exact norm_sum_le _ _
    _ = ∑ i : Fin N, ∑ k : Fin N, (‖g.1 i k‖ * ∑ j : Fin N, ‖h.1 k j‖) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [norm_mul, ← Finset.mul_sum]
    _ ≤ ∑ i : Fin N, ∑ k : Fin N, (‖g.1 i k‖ * (∑ r : Fin N, ∑ j : Fin N, ‖h.1 r j‖)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _)
          (Finset.mem_univ k)
    _ = (∑ i : Fin N, ∑ k : Fin N, ‖g.1 i k‖) * (∑ r : Fin N, ∑ j : Fin N, ‖h.1 r j‖) := by
        simp_rw [← Finset.sum_mul]

/-- Envelope submultiplicativity `slEnv (g * h) ≤ slEnv g * slEnv h`
(`\label{lem:gs-aps-submult}`). -/
theorem slEnv_mul {𝕜 : Type*} [NormedField 𝕜] {N : ℕ}
    (g h : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    slEnv (g * h) ≤ slEnv g * slEnv h := by
  rw [slEnv_def, slEnv_def, slEnv_def, mul_inv_rev]
  calc matNorm (g * h) * matNorm (h⁻¹ * g⁻¹)
      ≤ (matNorm g * matNorm h) * (matNorm h⁻¹ * matNorm g⁻¹) :=
        mul_le_mul (matNorm_mul g h) (matNorm_mul h⁻¹ g⁻¹) (matNorm_nonneg _)
          (mul_nonneg (matNorm_nonneg g) (matNorm_nonneg h))
    _ = (matNorm g * matNorm g⁻¹) * (matNorm h * matNorm h⁻¹) := by ring

/-- Continuity and Borel measurability of `slEnv` (`\label{lem:gs-aps-submult}`). -/
theorem meas_slEnv (𝕜 : Type*) [RCLike 𝕜] (N : ℕ)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)] :
    Measurable (slEnv : Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ) := by
  have hcont_norm : Continuous (matNorm : Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ) := by
    have hEq : (matNorm : Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ) =
        fun g ↦ ∑ i : Fin N, ∑ j : Fin N, ‖g.1 i j‖ := funext matNorm_def
    rw [hEq]
    fun_prop
  have hcont : Continuous (slEnv : Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ) := by
    have hEq : (slEnv : Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ) =
        fun g ↦ matNorm g * matNorm g⁻¹ := funext slEnv_def
    rw [hEq]
    exact hcont_norm.mul (hcont_norm.comp continuous_inv)
  exact hcont.measurable

/-- Global archimedean matrix envelope `∑_{w real} slEnv (x.1 w) + ∑_{w cpx} slEnv (x.2 w)`
(`\label{def:gs-aps-env}`). -/
@[expose]
def archEnv {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (x : ArchProd F₀ N) : ℝ :=
  (∑ w : RealPlace F₀, slEnv (x.1 w)) + (∑ w : ComplexPlace F₀, slEnv (x.2 w))

/-- Unfolding rule for `archEnv` (`\label{def:gs-aps-env}`). -/
theorem archEnv_apply {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (x : ArchProd F₀ N) :
    archEnv x = (∑ w : RealPlace F₀, slEnv (x.1 w)) + (∑ w : ComplexPlace F₀, slEnv (x.2 w)) :=
  rfl

/-- Nonnegativity `0 ≤ archEnv x` (`\label{def:gs-aps-env}`). -/
theorem archEnv_nonneg {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (x : ArchProd F₀ N) :
    0 ≤ archEnv x :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ slEnv_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ slEnv_nonneg _)

/-- Inversion symmetry `archEnv x⁻¹ = archEnv x` (`\label{def:gs-aps-env}`). -/
@[simp]
theorem archEnv_inv {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (x : ArchProd F₀ N) :
    archEnv x⁻¹ = archEnv x := by
  rw [archEnv_apply, archEnv_apply]
  congr 1
  · exact Finset.sum_congr rfl fun w _ ↦ slEnv_inv (x.1 w)
  · exact Finset.sum_congr rfl fun w _ ↦ slEnv_inv (x.2 w)

/-- Submultiplicative shift bound `1 + archEnv (x * y) ≤ (1 + archEnv x) * (1 + archEnv y)`
(`\label{lem:gs-aps-submult}`). -/
theorem archEnv_mul {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    (x y : ArchProd F₀ N) :
    1 + archEnv (x * y) ≤ (1 + archEnv x) * (1 + archEnv y) := by
  have hR : ∑ w : RealPlace F₀, slEnv ((x * y).1 w) ≤
      (∑ w : RealPlace F₀, slEnv (x.1 w)) * archEnv y := by
    calc ∑ w : RealPlace F₀, slEnv ((x * y).1 w)
        ≤ ∑ w : RealPlace F₀, slEnv (x.1 w) * slEnv (y.1 w) :=
          Finset.sum_le_sum fun w _ ↦ slEnv_mul (x.1 w) (y.1 w)
      _ ≤ ∑ w : RealPlace F₀, slEnv (x.1 w) * archEnv y := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (slEnv_nonneg _)
          have h1 : slEnv (y.1 w) ≤ ∑ v : RealPlace F₀, slEnv (y.1 v) :=
            Finset.single_le_sum (fun v _ ↦ slEnv_nonneg (y.1 v)) (Finset.mem_univ w)
          rw [archEnv_apply]
          linarith [Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦ slEnv_nonneg (y.2 v)]
      _ = (∑ w : RealPlace F₀, slEnv (x.1 w)) * archEnv y := (Finset.sum_mul _ _ _).symm
  have hC : ∑ w : ComplexPlace F₀, slEnv ((x * y).2 w) ≤
      (∑ w : ComplexPlace F₀, slEnv (x.2 w)) * archEnv y := by
    calc ∑ w : ComplexPlace F₀, slEnv ((x * y).2 w)
        ≤ ∑ w : ComplexPlace F₀, slEnv (x.2 w) * slEnv (y.2 w) :=
          Finset.sum_le_sum fun w _ ↦ slEnv_mul (x.2 w) (y.2 w)
      _ ≤ ∑ w : ComplexPlace F₀, slEnv (x.2 w) * archEnv y := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (slEnv_nonneg _)
          have h1 : slEnv (y.2 w) ≤ ∑ v : ComplexPlace F₀, slEnv (y.2 v) :=
            Finset.single_le_sum (fun v _ ↦ slEnv_nonneg (y.2 v)) (Finset.mem_univ w)
          rw [archEnv_apply]
          linarith [Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦ slEnv_nonneg (y.1 v)]
      _ = (∑ w : ComplexPlace F₀, slEnv (x.2 w)) * archEnv y := (Finset.sum_mul _ _ _).symm
  have hxy : archEnv (x * y) ≤ archEnv x * archEnv y := by
    calc archEnv (x * y)
        = (∑ w : RealPlace F₀, slEnv ((x * y).1 w)) +
            (∑ w : ComplexPlace F₀, slEnv ((x * y).2 w)) := rfl
      _ ≤ (∑ w : RealPlace F₀, slEnv (x.1 w)) * archEnv y +
            (∑ w : ComplexPlace F₀, slEnv (x.2 w)) * archEnv y := add_le_add hR hC
      _ = archEnv x * archEnv y := (add_mul _ _ _).symm
  nlinarith [archEnv_nonneg x, archEnv_nonneg y, hxy]

/-- Fourth-moment product envelope `ENNReal.ofReal ((1 + archEnv x) ^ 4)` on `ArchProd F₀ N`
(`\label{def:gs-aps-env}`). -/
@[expose]
def fourthArch {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (x : ArchProd F₀ N) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + archEnv x) ^ 4)

/-- Unfolding rule for `fourthArch` (`\label{def:gs-aps-env}`). -/
@[simp]
theorem fourthArch_apply {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (x : ArchProd F₀ N) :
    fourthArch x = ENNReal.ofReal ((1 + archEnv x) ^ 4) :=
  rfl

/-- Pointwise lower bound `1 ≤ fourthArch x` (`\label{def:gs-aps-env}`). -/
theorem one_le_fourthArch {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (x : ArchProd F₀ N) :
    (1 : ℝ≥0∞) ≤ fourthArch x := by
  rw [fourthArch_apply, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (le_add_of_nonneg_right (archEnv_nonneg x)))

/-- Balanced global Siegel domain `BalSiegel F₀ N c₀ M B` in `ArchProd F₀ N`, coupling the local
Iwasawa diagonals across all infinite places to a common unimodular profile `t : Fin N → ℝ` within
multiplicative factor `B` (`\label{def:gs-aps-siegel}`). -/
@[expose]
def BalSiegel (F₀ : Type*) [Field F₀] (N : ℕ) (c₀ M B : ℝ) : Set (ArchProd F₀ N) :=
  { x : ArchProd F₀ N | ∃ t : Fin N → ℝ,
      (∀ i, 0 < t i) ∧
      (∀ (i : ℕ) (hi : i + 1 < N), c₀ * t ⟨i + 1, hi⟩ ≤ t ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
      (∏ i : Fin N, t i = 1) ∧
      (∀ w : RealPlace F₀, ∃ (u : GL (Fin N) ℝ) (d : Fin N → ℝ) (k : GL (Fin N) ℝ),
        u ∈ TauCeti.upperUnitriangularGroup (Fin N) ℝ ∧
        (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) ℝ) i j‖ ≤ M) ∧
        (∀ i, 0 < d i) ∧
        (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
        (∀ i, B⁻¹ * t i ≤ d i ∧ d i ≤ B * t i) ∧
        k ∈ unitarySubgroup (GL (Fin N) ℝ) ∧
        (x.1 w).1 = (u : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (fun i ↦ d i) *
          (k : Matrix (Fin N) (Fin N) ℝ)) ∧
      (∀ w : ComplexPlace F₀, ∃ (u : GL (Fin N) ℂ) (d : Fin N → ℝ) (k : GL (Fin N) ℂ),
        u ∈ TauCeti.upperUnitriangularGroup (Fin N) ℂ ∧
        (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ M) ∧
        (∀ i, 0 < d i) ∧
        (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
        (∀ i, B⁻¹ * t i ≤ d i ∧ d i ≤ B * t i) ∧
        k ∈ unitarySubgroup (GL (Fin N) ℂ) ∧
        (x.2 w).1 = (u : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
          (k : Matrix (Fin N) (Fin N) ℂ)) }

/-- Unfolding characterization of `BalSiegel` (`\label{def:gs-aps-siegel}`). -/
theorem mem_balSiegel {F₀ : Type*} [Field F₀] {N : ℕ} {c₀ M B : ℝ} {x : ArchProd F₀ N} :
    x ∈ BalSiegel F₀ N c₀ M B ↔ ∃ t : Fin N → ℝ,
      (∀ i, 0 < t i) ∧
      (∀ (i : ℕ) (hi : i + 1 < N), c₀ * t ⟨i + 1, hi⟩ ≤ t ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
      (∏ i : Fin N, t i = 1) ∧
      (∀ w : RealPlace F₀, ∃ (u : GL (Fin N) ℝ) (d : Fin N → ℝ) (k : GL (Fin N) ℝ),
        u ∈ TauCeti.upperUnitriangularGroup (Fin N) ℝ ∧
        (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) ℝ) i j‖ ≤ M) ∧
        (∀ i, 0 < d i) ∧
        (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
        (∀ i, B⁻¹ * t i ≤ d i ∧ d i ≤ B * t i) ∧
        k ∈ unitarySubgroup (GL (Fin N) ℝ) ∧
        (x.1 w).1 = (u : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (fun i ↦ d i) *
          (k : Matrix (Fin N) (Fin N) ℝ)) ∧
      (∀ w : ComplexPlace F₀, ∃ (u : GL (Fin N) ℂ) (d : Fin N → ℝ) (k : GL (Fin N) ℂ),
        u ∈ TauCeti.upperUnitriangularGroup (Fin N) ℂ ∧
        (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ M) ∧
        (∀ i, 0 < d i) ∧
        (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
        (∀ i, B⁻¹ * t i ≤ d i ∧ d i ≤ B * t i) ∧
        k ∈ unitarySubgroup (GL (Fin N) ℂ) ∧
        (x.2 w).1 = (u : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
          (k : Matrix (Fin N) (Fin N) ℂ)) :=
  Iff.rfl

/-- Identity membership `1 ∈ BalSiegel F₀ N 1 0 1` (`\label{def:gs-aps-siegel}`). -/
theorem one_mem_balSiegel (F₀ : Type*) [Field F₀] (N : ℕ) :
    (1 : ArchProd F₀ N) ∈ BalSiegel F₀ N 1 0 1 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun _ _ ↦ by norm_num, Finset.prod_const_one,
    fun _ ↦ ⟨1, fun _ ↦ 1, 1, one_mem _, fun i j hij ↦ ?_, fun _ ↦ one_pos,
      fun _ _ ↦ by norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩, one_mem _, ?_⟩,
    fun _ ↦ ⟨1, fun _ ↦ 1, 1, one_mem _, fun i j hij ↦ ?_, fun _ ↦ one_pos,
      fun _ _ ↦ by norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩, one_mem _, ?_⟩⟩
  · rw [Units.val_one, Matrix.one_apply_ne hij.ne, norm_zero]
  · change (1 : Matrix (Fin N) (Fin N) ℝ) = _
    simp
  · rw [Units.val_one, Matrix.one_apply_ne hij.ne, norm_zero]
  · change (1 : Matrix (Fin N) (Fin N) ℂ) = _
    simp

/-- Monotonicity of `BalSiegel` when relaxing `(c₀, M, B)` (`\label{def:gs-aps-siegel}`). -/
theorem balSiegel_mono {F₀ : Type*} [Field F₀] {N : ℕ}
    {c₁ c₂ M₁ M₂ B₁ B₂ : ℝ} (hc : c₂ ≤ c₁) (hM : M₁ ≤ M₂) (hB₀ : 0 < B₁) (hB : B₁ ≤ B₂) :
    BalSiegel F₀ N c₁ M₁ B₁ ⊆ BalSiegel F₀ N c₂ M₂ B₂ := by
  rintro x ⟨t, ht_pos, ht_rat, ht_prod, hR, hC⟩
  have hB_inv : B₂⁻¹ ≤ B₁⁻¹ := inv_anti₀ hB₀ hB
  refine ⟨t, ht_pos, fun i hi ↦ (mul_le_mul_of_nonneg_right hc (ht_pos _).le).trans (ht_rat i hi),
    ht_prod, fun w ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨u, d, k, hu, huM, hd_pos, hd_rat, hd_bal, hk, hx⟩ := hR w
    exact ⟨u, d, k, hu, fun i j hij ↦ (huM i j hij).trans hM, hd_pos,
      fun i hi ↦ (mul_le_mul_of_nonneg_right hc (hd_pos _).le).trans (hd_rat i hi),
      fun i ↦ ⟨(mul_le_mul_of_nonneg_right hB_inv (ht_pos i).le).trans (hd_bal i).1,
        (hd_bal i).2.trans (mul_le_mul_of_nonneg_right hB (ht_pos i).le)⟩, hk, hx⟩
  · obtain ⟨u, d, k, hu, huM, hd_pos, hd_rat, hd_bal, hk, hx⟩ := hC w
    exact ⟨u, d, k, hu, fun i j hij ↦ (huM i j hij).trans hM, hd_pos,
      fun i hi ↦ (mul_le_mul_of_nonneg_right hc (hd_pos _).le).trans (hd_rat i hi),
      fun i ↦ ⟨(mul_le_mul_of_nonneg_right hB_inv (ht_pos i).le).trans (hd_bal i).1,
        (hd_bal i).2.trans (mul_le_mul_of_nonneg_right hB (ht_pos i).le)⟩, hk, hx⟩

private theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    calc 1 + (f a + ∑ i ∈ s, f i)
        ≤ (1 + f a) * (1 + ∑ i ∈ s, f i) := by nlinarith
      _ ≤ (1 + f a) * ∏ i ∈ s, (1 + f i) := by gcongr

private theorem lintegral_pi_prod_fin :
    ∀ (k : ℕ) {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)]
      (ν : ∀ i : Fin k, Measure (X i)) [∀ i, IsFiniteMeasure (ν i)]
      (g : ∀ i : Fin k, X i → ℝ≥0∞),
      (∀ i, Measurable (g i)) →
      (∫⁻ f : (∀ i : Fin k, X i), ∏ i : Fin k, g i (f i) ∂Measure.pi ν) =
        ∏ i : Fin k, ∫⁻ x, g i x ∂(ν i)
  | 0, X, _, ν, _, _, _ => by
    have h1 : (Measure.pi ν) Set.univ = 1 := by
      have hu : (Set.univ : Set (∀ i : Fin 0, X i)) =
          Set.univ.pi fun i ↦ (Set.univ : Set (X i)) := by
        ext f
        simp
      rw [hu, Measure.pi_pi]
      simp
    simp [h1]
  | k + 1, X, _, ν, _, g, hg => by
    let i₀ : Fin (k + 1) := 0
    have mp := measurePreserving_piFinSuccAbove ν i₀
    have h_emb := mp.lintegral_comp_emb
      (f := fun p : X i₀ × (∀ j : Fin k, X (i₀.succAbove j)) ↦
        g i₀ p.1 * ∏ j : Fin k, g (i₀.succAbove j) (p.2 j))
      (MeasurableEquiv.piFinSuccAbove X i₀).measurableEmbedding
    have hcongr : ∀ f : (∀ i : Fin (k + 1), X i),
        (∏ i : Fin (k + 1), g i (f i)) =
          g i₀ ((MeasurableEquiv.piFinSuccAbove X i₀ f).1) *
            ∏ j : Fin k, g (i₀.succAbove j) ((MeasurableEquiv.piFinSuccAbove X i₀ f).2 j) :=
      fun f ↦ Fin.prod_univ_succAbove (fun i ↦ g i (f i)) i₀
    simp_rw [hcongr]
    rw [h_emb]
    have hmeas2 : Measurable
        (fun f : (∀ j : Fin k, X (i₀.succAbove j)) ↦
          ∏ j : Fin k, g (i₀.succAbove j) (f j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        (hg (i₀.succAbove j)).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hg i₀).aemeasurable hmeas2.aemeasurable,
      lintegral_pi_prod_fin k (fun j ↦ ν (i₀.succAbove j))
        (fun j ↦ g (i₀.succAbove j)) (fun j ↦ hg (i₀.succAbove j)),
      ← Fin.prod_univ_succAbove (fun i ↦ ∫⁻ x, g i x ∂(ν i)) i₀]

private theorem lintegral_pi_prod_fintype {I X : Type*} [Fintype I] [MeasurableSpace X]
    (ν : I → Measure X) [∀ i, IsFiniteMeasure (ν i)]
    (g : X → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ f : I → X, ∏ i : I, g (f i) ∂Measure.pi ν) = ∏ i : I, ∫⁻ x, g x ∂(ν i) := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let me := MeasurableEquiv.piCongrLeft (fun _ : I ↦ X) e
  have mp : MeasurePreserving me (Measure.pi fun j : Fin (Fintype.card I) ↦ ν (e j))
      (Measure.pi ν) :=
    MeasureTheory.measurePreserving_piCongrLeft ν e
  have h_emb := mp.lintegral_comp_emb (f := fun f : I → X ↦ ∏ i : I, g (f i))
    me.measurableEmbedding
  rw [← h_emb]
  have hcomp : ∀ h : Fin (Fintype.card I) → X,
      (∏ i : I, g (me h i)) = ∏ j : Fin (Fintype.card I), g (h j) := fun h ↦ by
    rw [← Equiv.prod_comp e (fun i ↦ g (me h i))]
    refine Finset.prod_congr rfl fun j _ ↦ congrArg g ?_
    change Equiv.piCongrLeft (fun _ : I ↦ X) e h (e j) = h j
    exact Equiv.piCongrLeft_apply_apply (fun _ : I ↦ X) e h j
  simp_rw [hcomp]
  rw [lintegral_pi_prod_fin (Fintype.card I) (fun j ↦ ν (e j)) (fun _ ↦ g) (fun _ ↦ hg)]
  exact Equiv.prod_comp e (fun i ↦ ∫⁻ x, g x ∂(ν i))

private theorem moment_balSiegel_aux (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 12 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μ : Measure ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ))) [μ.IsHaarMeasure]
    {c₀ M B : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    (∫⁻ x in (BalSiegel F₀ N c₀ M B :
        Set ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
          (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ))),
      fourthArch (x : ArchProd F₀ N) ∂μ) < ⊤ := by
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := locCompact_sl ℝ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℝ) := secCount_sl ℝ N
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := locCompact_sl ℂ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℂ) := secCount_sl ℂ N
  have _ : BorelSpace (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) := Pi.borelSpace
  have _ : BorelSpace (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) := Pi.borelSpace
  have _ : BorelSpace ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)) := Prod.borelSpace
  let S_bal : Set ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)) := BalSiegel F₀ N c₀ M B
  have hsub : S_bal ⊆
      (Set.univ.pi fun _ : RealPlace F₀ ↦ siegelSL ℝ N c₀ M) ×ˢ
        (Set.univ.pi fun _ : ComplexPlace F₀ ↦ siegelSL ℂ N c₀ M) := by
    rintro x ⟨_, _, _, _, hR, hC⟩
    refine ⟨fun w _ ↦ ?_, fun w _ ↦ ?_⟩
    · obtain ⟨u, d, k, hu, huM, hd_pos, hd_rat, _, hk, hx⟩ := hR w
      exact ⟨u, d, k, hu, huM, hd_pos, hd_rat, hk, hx⟩
    · obtain ⟨u, d, k, hu, huM, hd_pos, hd_rat, _, hk, hx⟩ := hC w
      exact ⟨u, d, k, hu, huM, hd_pos, hd_rat, hk, hx⟩
  let μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ) := Measure.haar
  let μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ) := Measure.haar
  let μPiR : Measure (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) :=
    Measure.pi fun _ ↦ μR
  let μPiC : Measure (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) :=
    Measure.pi fun _ ↦ μC
  let μProd0 := μPiR.prod μPiC
  have _ : μPiR.IsHaarMeasure := inferInstance
  have _ : μPiC.IsHaarMeasure := inferInstance
  have _ : μProd0.IsHaarMeasure := inferInstance
  let νR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ) := μR.restrict (siegelSL ℝ N c₀ M)
  let νC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ) := μC.restrict (siegelSL ℂ N c₀ M)
  have _ : IsFiniteMeasure νR :=
    ⟨by rw [Measure.restrict_apply_univ]; exact haar_siegel_real μR hc₀ hM⟩
  have _ : IsFiniteMeasure νC :=
    ⟨by rw [Measure.restrict_apply_univ]; exact haar_siegel_cpx μC hc₀ hM⟩
  have hmeas4R : Measurable (momentEnv 4 : Matrix.SpecialLinearGroup (Fin N) ℝ → ℝ≥0∞) :=
    ENNReal.measurable_ofReal.comp (((continuous_pow 4).measurable).comp
      ((measurable_const.add (meas_slEnv ℝ N))))
  have hmeas4C : Measurable (momentEnv 4 : Matrix.SpecialLinearGroup (Fin N) ℂ → ℝ≥0∞) :=
    ENNReal.measurable_ofReal.comp (((continuous_pow 4).measurable).comp
      ((measurable_const.add (meas_slEnv ℂ N))))
  have hpoint : ∀ x : (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ),
      fourthArch (x : ArchProd F₀ N) ≤
        (∏ w : RealPlace F₀, momentEnv 4 (x.1 w)) *
          (∏ w : ComplexPlace F₀, momentEnv 4 (x.2 w)) := by
    intro x
    let xA : ArchProd F₀ N := x
    have h1 := one_add_sum_le_prod Finset.univ (f := fun w : RealPlace F₀ ↦ slEnv (xA.1 w))
      (fun w _ ↦ slEnv_nonneg (xA.1 w))
    have h2 := one_add_sum_le_prod Finset.univ (f := fun w : ComplexPlace F₀ ↦ slEnv (xA.2 w))
      (fun w _ ↦ slEnv_nonneg (xA.2 w))
    have hle : 1 + archEnv xA ≤
        (∏ w : RealPlace F₀, (1 + slEnv (xA.1 w))) *
          (∏ w : ComplexPlace F₀, (1 + slEnv (xA.2 w))) := by
      have ha : 0 ≤ ∑ w : RealPlace F₀, slEnv (xA.1 w) :=
        Finset.sum_nonneg fun w _ ↦ slEnv_nonneg _
      have hb : 0 ≤ ∑ w : ComplexPlace F₀, slEnv (xA.2 w) :=
        Finset.sum_nonneg fun w _ ↦ slEnv_nonneg _
      have h12 : 1 + archEnv xA ≤
          (1 + ∑ w : RealPlace F₀, slEnv (xA.1 w)) *
            (1 + ∑ w : ComplexPlace F₀, slEnv (xA.2 w)) := by
        rw [archEnv_apply]
        nlinarith
      exact h12.trans (mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1))
    have hnn : 0 ≤ 1 + archEnv xA := add_nonneg zero_le_one (archEnv_nonneg xA)
    have hpow := pow_le_pow_left₀ hnn hle 4
    rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow] at hpow
    refine (ENNReal.ofReal_le_ofReal hpow).trans_eq ?_
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun w _ ↦ pow_nonneg
        (add_nonneg zero_le_one (slEnv_nonneg (xA.1 w))) 4),
      ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ pow_nonneg
        (add_nonneg zero_le_one (slEnv_nonneg (xA.1 w))) 4),
      ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ pow_nonneg
        (add_nonneg zero_le_one (slEnv_nonneg (xA.2 w))) 4)]
    rfl
  have hProd_lt : (∫⁻ x in (Set.univ.pi fun _ : RealPlace F₀ ↦ siegelSL ℝ N c₀ M) ×ˢ
        (Set.univ.pi fun _ : ComplexPlace F₀ ↦ siegelSL ℂ N c₀ M),
        fourthArch (x : ArchProd F₀ N) ∂μProd0) < ⊤ := by
    rw [← Measure.prod_restrict, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
    have hmeasProdR : Measurable
        (fun f : RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ ↦
          ∏ w : RealPlace F₀, momentEnv 4 (f w)) :=
      Finset.measurable_prod Finset.univ fun w _ ↦ hmeas4R.comp (measurable_pi_apply w)
    have hmeasProdC : Measurable
        (fun g : ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ ↦
          ∏ w : ComplexPlace F₀, momentEnv 4 (g w)) :=
      Finset.measurable_prod Finset.univ fun w _ ↦ hmeas4C.comp (measurable_pi_apply w)
    calc (∫⁻ x, fourthArch (x : ArchProd F₀ N) ∂(Measure.pi fun _ : RealPlace F₀ ↦ νR).prod
            (Measure.pi fun _ : ComplexPlace F₀ ↦ νC))
        ≤ ∫⁻ x, (∏ w : RealPlace F₀, momentEnv 4 (x.1 w)) *
            (∏ w : ComplexPlace F₀, momentEnv 4 (x.2 w))
            ∂(Measure.pi fun _ : RealPlace F₀ ↦ νR).prod
              (Measure.pi fun _ : ComplexPlace F₀ ↦ νC) := lintegral_mono hpoint
      _ = (∫⁻ f, ∏ w : RealPlace F₀, momentEnv 4 (f w) ∂Measure.pi fun _ ↦ νR) *
            (∫⁻ g, ∏ w : ComplexPlace F₀, momentEnv 4 (g w) ∂Measure.pi fun _ ↦ νC) :=
          lintegral_prod_mul hmeasProdR.aemeasurable hmeasProdC.aemeasurable
      _ = (∏ _ : RealPlace F₀, ∫⁻ g in siegelSL ℝ N c₀ M, momentEnv 4 g ∂μR) *
            (∏ _ : ComplexPlace F₀, ∫⁻ g in siegelSL ℂ N c₀ M, momentEnv 4 g ∂μC) := by
          rw [lintegral_pi_prod_fintype (fun _ ↦ νR) (momentEnv 4) hmeas4R,
            lintegral_pi_prod_fintype (fun _ ↦ νC) (momentEnv 4) hmeas4C]
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.prod_lt_top fun _ _ ↦ moment_siegel_real (by omega) μR hc₀ hM)
          (ENNReal.prod_lt_top fun _ _ ↦ moment_siegel_cpx (by omega) μC hc₀ hM)
  let f4 : (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) → ℝ≥0∞ :=
    fun x ↦ fourthArch (x : ArchProd F₀ N)
  have hBal0_lt : (∫⁻ x in S_bal, f4 x ∂μProd0) < ⊤ :=
    (lintegral_mono_set hsub).trans_lt hProd_lt
  have hsmul : μ = (Measure.haarScalarFactor μ μProd0 : ℝ≥0∞) • μProd0 := by
    rw [← ENNReal.smul_def]
    exact Measure.isMulLeftInvariant_eq_smul μ μProd0
  change (∫⁻ x in S_bal, f4 x ∂μ) < ⊤
  rw [hsmul, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hBal0_lt

/-- **Global Fourth-Moment Integrability on `BalSiegel` (`12 ≤ N`)**: every Borel left Haar
measure `μ` on `ArchProd F₀ N` integrates `fourthArch` finitely over `BalSiegel F₀ N c₀ M B`
(`\label{thm:gs-aps-moment}`). -/
theorem moment_balSiegel (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 12 ≤ N)
    [m : MeasurableSpace (ArchProd F₀ N)] [b : BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [hμ : μ.IsHaarMeasure]
    {c₀ M B : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    (∫⁻ x in BalSiegel F₀ N c₀ M B, fourthArch x ∂μ) < ⊤ := by
  let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := borel _
  have _ : BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := ⟨rfl⟩
  let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := borel _
  have _ : BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := ⟨rfl⟩
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℝ) := secCount_sl ℝ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℂ) := secCount_sl ℂ N
  have _ : BorelSpace (RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) := Pi.borelSpace
  have _ : BorelSpace (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) := Pi.borelSpace
  have hbProd : BorelSpace ((RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ)) := Prod.borelSpace
  have hmeq : m = Prod.instMeasurableSpace :=
    (@BorelSpace.measurable_eq _ _ m b).trans hbProd.measurable_eq.symm
  cases hmeq
  exact @moment_balSiegel_aux F₀ _ _ N hN _ _ _ _ μ hμ c₀ M B hc₀ hM

/-- Finite Haar measure of `BalSiegel F₀ N c₀ M B` at rank `12 ≤ N`
(`\label{cor:gs-aps-haar}`). -/
theorem haar_balSiegel (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    {c₀ M B : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    μ (BalSiegel F₀ N c₀ M B) < ⊤ := by
  calc μ (BalSiegel F₀ N c₀ M B)
      = ∫⁻ _ in BalSiegel F₀ N c₀ M B, (1 : ℝ≥0∞) ∂μ := (setLIntegral_one _).symm
    _ ≤ ∫⁻ x in BalSiegel F₀ N c₀ M B, fourthArch x ∂μ := lintegral_mono one_le_fourthArch
    _ < ⊤ := moment_balSiegel F₀ hN μ hc₀ hM

/-- Fourth-moment integrability on any left cusp translate `θ⁻¹ • BalSiegel F₀ N c₀ M B` (`12 ≤ N`)
(`\label{cor:gs-aps-shift}`). -/
theorem moment_shift_siegel (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (θ : ArchProd F₀ N) {c₀ M B : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    (∫⁻ x in θ⁻¹ • BalSiegel F₀ N c₀ M B, fourthArch x ∂μ) < ⊤ := by
  let shiftHomeo : ArchProd F₀ N ≃ₜ ArchProd F₀ N := Homeomorph.mulLeft θ⁻¹
  have hmp : MeasurePreserving shiftHomeo μ μ :=
    ⟨shiftHomeo.continuous.measurable, map_mul_left_eq_self μ θ⁻¹⟩
  have himg : shiftHomeo '' BalSiegel F₀ N c₀ M B = θ⁻¹ • BalSiegel F₀ N c₀ M B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact Set.smul_mem_smul_set hy
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  have hmeas_fa : Measurable (fourthArch : ArchProd F₀ N → ℝ≥0∞) := by
    have hcont : Continuous (archEnv : ArchProd F₀ N → ℝ) := by
      have hEq : (archEnv : ArchProd F₀ N → ℝ) = fun x ↦
          (∑ w : RealPlace F₀, ∑ i : Fin N, ∑ j : Fin N, ‖(x.1 w).1 i j‖ *
            ∑ i' : Fin N, ∑ j' : Fin N, ‖((x.1 w)⁻¹).1 i' j'‖) +
          (∑ w : ComplexPlace F₀, ∑ i : Fin N, ∑ j : Fin N, ‖(x.2 w).1 i j‖ *
            ∑ i' : Fin N, ∑ j' : Fin N, ‖((x.2 w)⁻¹).1 i' j'‖) := by
        funext x
        rw [archEnv_apply]
        congr 1
        · refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [slEnv_def, matNorm_def, matNorm_def, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
        · refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [slEnv_def, matNorm_def, matNorm_def, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
      rw [hEq]
      fun_prop
    exact ENNReal.measurable_ofReal.comp (((continuous_pow 4).comp
      (continuous_const.add hcont)).measurable)
  rw [← himg, ← hmp.setLIntegral_comp_emb shiftHomeo.measurableEmbedding fourthArch]
  have hbound : ∀ s : ArchProd F₀ N,
      fourthArch (shiftHomeo s) ≤
        ENNReal.ofReal ((1 + archEnv θ⁻¹) ^ 4) * fourthArch s := fun s ↦ by
    have hnn : 0 ≤ 1 + archEnv (θ⁻¹ * s) := add_nonneg zero_le_one (archEnv_nonneg (θ⁻¹ * s))
    have hle := pow_le_pow_left₀ hnn (archEnv_mul θ⁻¹ s) 4
    rw [mul_pow] at hle
    have hc_nn : 0 ≤ (1 + archEnv θ⁻¹) ^ 4 :=
      pow_nonneg (add_nonneg zero_le_one (archEnv_nonneg θ⁻¹)) 4
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_mul hc_nn)
  calc ∫⁻ s in BalSiegel F₀ N c₀ M B, fourthArch (shiftHomeo s) ∂μ
      ≤ ∫⁻ s in BalSiegel F₀ N c₀ M B,
          ENNReal.ofReal ((1 + archEnv θ⁻¹) ^ 4) * fourthArch s ∂μ :=
        lintegral_mono hbound
    _ = ENNReal.ofReal ((1 + archEnv θ⁻¹) ^ 4) *
          ∫⁻ s in BalSiegel F₀ N c₀ M B, fourthArch s ∂μ := lintegral_const_mul _ hmeas_fa
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (moment_balSiegel F₀ hN μ hc₀ hM)

/-- Finite Haar measure of any left cusp translate `θ⁻¹ • BalSiegel F₀ N c₀ M B` (`12 ≤ N`)
(`\label{cor:gs-aps-shift}`). -/
theorem haar_shift_siegel (F₀ : Type*) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (θ : ArchProd F₀ N) {c₀ M B : ℝ} (hc₀ : 0 < c₀) (hM : 0 ≤ M) :
    μ (θ⁻¹ • BalSiegel F₀ N c₀ M B) < ⊤ := by
  calc μ (θ⁻¹ • BalSiegel F₀ N c₀ M B)
      = ∫⁻ _ in θ⁻¹ • BalSiegel F₀ N c₀ M B, (1 : ℝ≥0∞) ∂μ := (setLIntegral_one _).symm
    _ ≤ ∫⁻ x in θ⁻¹ • BalSiegel F₀ N c₀ M B, fourthArch x ∂μ := lintegral_mono one_le_fourthArch
    _ < ⊤ := moment_shift_siegel F₀ hN μ θ hc₀ hM

/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness exercising `ArchProd`, `archEmbed`, `discrete_archEmbed`, `pathConn_archProd`,
`archEnv`, `fourthArch`, and `BalSiegel` over `ℚ` at rank `12`
(`\label{prop:gs-aps-ground}`). -/
theorem ground_arch_siegel :
    Function.Injective (archEmbed ℚ 12) ∧
      DiscreteTopology (archEmbed ℚ 12).range ∧
      IsPathConnected (Set.univ : Set (ArchProd ℚ 12)) ∧
      (1 : ArchProd ℚ 12) ∈ BalSiegel ℚ 12 1 0 1 ∧
      0 ≤ archEnv (1 : ArchProd ℚ 12) ∧
      (1 : ℝ≥0∞) ≤ fourthArch (1 : ArchProd ℚ 12) :=
  ⟨archEmbed_inj ℚ 12, discrete_archEmbed ℚ 12, pathConn_archProd ℚ (by omega),
    one_mem_balSiegel ℚ 12, archEnv_nonneg 1, one_le_fourthArch 1⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel

end
