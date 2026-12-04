/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.CuspCocycleModerate
public import PaperLib.Algebra.KTheory.GarlandSiegel.FieldBruhatSplit
public import PaperLib.RepresentationTheory.Continuous.StronglyContinuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.MeasureTheory.Group.ModularCharacter

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ContinuousPreimage

/-!
# Siegel Fundamental-Domain Koopman Action and Eckmann–Shapiro Descent (`12 ≤ N`)

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`CuspCocycleModerate`, `FieldBruhatSplit`, and `RepresentationTheory.Continuous.StronglyContinuous`,
the unimodularity of `ArchProd F₀ N`, the strongly continuous unitary Koopman representation on
`Lp ℝ 2 (μ.restrict C.fundDom)`, and Fubini–Tonelli Borel coboundary descent from `ArchProd F₀ N`
to `congElem F₀ N`:

1. **Abelian Triviality of `SL_N(K)` and Unimodularity of `ArchProd F₀ N` (`5 ≤ N`)**:
   proves `sl_hom_trivial`, `modular_arch_one`, `right_inv_arch`, and `inv_haar_arch`.
2. **Measure-Preserving Fundamental-Domain Action and Unitary Koopman Representation**:
   proves `pres_actDom` (`5 ≤ N`), constructs `fundKoopman`, and proves `unitary_fundKoopman` and
   joint strong continuity `cont_fundKoopman` (`12 ≤ N`).
3. **Strong Measurability of `shapiroCocycle` and Fubini–Tonelli Coboundary Descent (`12 ≤ N`)**:
   proves `meas_shapiroCocycle`, `shapiro_cocycle_eq`, `coboundary_of_shapiro`, and
   `ground_koopman_shapiro`.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CoverTorusSymbol
open PaperLib.Algebra.KTheory.GarlandSiegel.FieldBruhatSplit
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.ArithmeticFiniteGen
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.GarlandSiegel.CuspCocycleModerate
open scoped BigOperators commutatorElement ENNReal InnerProductSpace Matrix MatrixGroups NNReal
  Pointwise symmDiff

namespace PaperLib.Algebra.KTheory.GarlandSiegel.SiegelKoopmanShapiro

/-! ### 1. Abelian Triviality of `SL_N(K)` and Unimodularity of `ArchProd F₀ N` (`5 ≤ N`) -/

private theorem countable_cong_set (F₀ : Type*) [Field F₀] [NumberField F₀] (N : ℕ) :
    Countable (congElem F₀ N) := by
  have _ : Countable F₀ :=
    Function.Injective.countable (Module.Basis.ofVectorSpace ℚ F₀).equivFun.injective
  have _ : Countable (𝓞 F₀) :=
    Function.Injective.countable (IsFractionRing.injective (𝓞 F₀) F₀)
  have _ : Countable (Matrix (Fin N) (Fin N) (𝓞 F₀)) :=
    Function.Injective.countable
      (f := fun (A : Matrix (Fin N) (Fin N) (𝓞 F₀)) (i j : Fin N) ↦ A i j)
      fun _ _ h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h i) j
  have _ : Countable (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) := Subtype.countable
  have _ : Countable (elemSubgroup N (𝓞 F₀)) := Subtype.countable
  exact Subtype.countable

/-- Every multiplicative homomorphism from `SL_N(K)` (`5 ≤ N`) into a commutative monoid `M` is
identically `1` (`\label{prop:gs-sks-unimod}`). -/
theorem sl_hom_trivial {N : ℕ} (hN : 5 ≤ N) {K : Type*} [Field K] {M : Type*} [CommMonoid M]
    (φ : Matrix.SpecialLinearGroup (Fin N) K →* M)
    (g : Matrix.SpecialLinearGroup (Fin N) K) :
    φ g = 1 := by
  have hcomm_one : ∀ a b : Matrix.SpecialLinearGroup (Fin N) K, φ ⁅a, b⁆ = 1 := fun a b ↦ by
    rw [commutatorElement_def, map_mul, map_mul, map_mul]
    calc φ a * φ b * φ a⁻¹ * φ b⁻¹
        = (φ a * φ a⁻¹) * (φ b * φ b⁻¹) := by ac_rfl
      _ = φ (a * a⁻¹) * φ (b * b⁻¹) := by rw [← map_mul, ← map_mul]
      _ = 1 := by rw [mul_inv_cancel, mul_inv_cancel, map_one, mul_one]
  let K_ker : Subgroup (Matrix.SpecialLinearGroup (Fin N) K) :=
    { carrier := { x | φ x = 1 }
      one_mem' := φ.map_one
      mul_mem' := fun {a b} ha hb ↦ by
        change φ (a * b) = 1
        rw [map_mul, ha, hb, mul_one]
      inv_mem' := fun {a} ha ↦ by
        have h1 : φ (a⁻¹ * a) = 1 := by rw [inv_mul_cancel, map_one]
        rw [map_mul, ha, mul_one] at h1
        exact h1 }
  have hnorm0 : NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) 0 :=
    ⟨isCocycle_zero _, rfl⟩
  let _ : Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) 0) := ⟨hnorm0⟩
  let ψ : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) 0 →* Multiplicative ℝ :=
    { toFun := fun z ↦ Multiplicative.ofAdd z.fiber
      map_one' := rfl
      map_mul' := fun _ _ ↦ congrArg Multiplicative.ofAdd (add_zero _) }
  have hfib0 : ∀ a b : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) 0,
      (⁅a, b⁆).fiber = 0 := fun a b ↦ by
    change Multiplicative.toAdd (ψ ⁅a, b⁆) = 0
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
    rfl
  obtain ⟨⟨z, hz⟩, rfl⟩ :=
    (elemCover_bij (N := N) hN (α := 0) (fun _ _ ↦ hfib0 _ _)).2 g
  have hle : elemCover hN (α := 0) ≤ K_ker.comap (coverBase (α := 0)) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i, j, hij, r, rfl⟩
    change φ (liftGen hN (α := 0) hij r).base = 1
    rw [liftGen_base]
    let mVal : ℕ :=
      if i.1 ≠ 0 ∧ j.1 ≠ 0 then 0
      else if i.1 ≠ 1 ∧ j.1 ≠ 1 then 1
      else 2
    have hm_lt : mVal < N := by
      dsimp only [mVal]
      split_ifs
      · omega
      · omega
      · omega
    let m : Fin N := ⟨mVal, hm_lt⟩
    have him : i ≠ m := fun heq ↦ by
      have hv : i.1 = mVal := congrArg Fin.val heq
      dsimp only [mVal] at hv
      split_ifs at hv with h0 h1
      · exact h0.1 hv
      · exact h1.1 hv
      · omega
    have hmj : m ≠ j := fun heq ↦ by
      have hv : mVal = j.1 := congrArg Fin.val heq
      dsimp only [mVal] at hv
      split_ifs at hv with h0 h1
      · exact h0.2 hv.symm
      · exact h1.2 hv.symm
      · omega
    have hch := congrArg (coverBase (α := 0))
      (liftGen_chain (α := 0) hN him hmj hij (1 : K) r)
    rw [map_commutatorElement] at hch
    change ⁅(liftGen hN (α := 0) him (1 : K)).base, (liftGen hN (α := 0) hmj r).base⁆ =
      (liftGen hN (α := 0) hij (1 * r)).base at hch
    rw [liftGen_base, liftGen_base, liftGen_base, one_mul] at hch
    rw [← hch]
    exact hcomm_one _ _
  exact hle hz

/-- Triviality of `Measure.modularCharacter` on `ArchProd F₀ N` (`5 ≤ N`)
(`\label{prop:gs-sks-unimod}`). -/
@[scoped simp]
theorem modular_arch_one {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 5 ≤ N)
    (g : ArchProd F₀ N) :
    Measure.modularCharacter g = 1 := by
  classical
  let mkArch (xR : RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ)
      (xC : ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) : ArchProd F₀ N :=
    (xR, xC)
  let inlR (w : RealPlace F₀) : Matrix.SpecialLinearGroup (Fin N) ℝ →* ArchProd F₀ N :=
    { toFun := fun x ↦ mkArch (fun v ↦ if v = w then x else 1) 1
      map_one' := by
        change mkArch (fun v ↦ if v = w then 1 else 1) 1 = mkArch (fun _ ↦ 1) 1
        simp only [ite_self]
      map_mul' := fun x y ↦ Prod.ext
        (funext fun v ↦ by
          change (if v = w then x * y else 1) =
            (if v = w then x else 1) * (if v = w then y else 1)
          split_ifs
          · rfl
          · exact (one_mul 1).symm)
        (one_mul 1).symm }
  let inrC (w : ComplexPlace F₀) : Matrix.SpecialLinearGroup (Fin N) ℂ →* ArchProd F₀ N :=
    { toFun := fun x ↦ mkArch 1 (fun v ↦ if v = w then x else 1)
      map_one' := by
        change mkArch 1 (fun v ↦ if v = w then 1 else 1) = mkArch 1 (fun _ ↦ 1)
        simp only [ite_self]
      map_mul' := fun x y ↦ Prod.ext (one_mul 1).symm
        (funext fun v ↦ by
          change (if v = w then x * y else 1) =
            (if v = w then x else 1) * (if v = w then y else 1)
          split_ifs
          · rfl
          · exact (one_mul 1).symm) }
  have hR_set : ∀ S : Finset (RealPlace F₀),
      Measure.modularCharacter (mkArch (fun v ↦ if v ∈ S then g.1 v else 1) 1) = 1 := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
        have hone : mkArch (fun v : RealPlace F₀ ↦ if v ∈ (∅ : Finset _) then g.1 v else 1) 1 =
            (1 : ArchProd F₀ N) :=
          Prod.ext (funext fun _ ↦ rfl) rfl
        rw [hone, map_one]
    | cons a s has ih =>
        have hmul : mkArch (fun v ↦ if v ∈ Finset.cons a s has then g.1 v else 1) 1 =
            inlR a (g.1 a) * mkArch (fun v ↦ if v ∈ s then g.1 v else 1) 1 := by
          refine Prod.ext (funext fun v ↦ ?_) (one_mul 1).symm
          change (if v ∈ Finset.cons a s has then (g : (_ → _) × (_ → _)).1 v else 1) =
            (if v = a then (g : (_ → _) × (_ → _)).1 a else 1) *
              (if v ∈ s then (g : (_ → _) × (_ → _)).1 v else 1)
          by_cases hva : v = a
          · subst hva
            have hnot : v ∉ s := has
            simp [hnot]
          · simp [hva]
        have h1 : Measure.modularCharacter (inlR a (g.1 a)) = 1 :=
          sl_hom_trivial hN (Measure.modularCharacter.comp (inlR a)) (g.1 a)
        rw [hmul, map_mul, h1, ih, one_mul]
  have hC_set : ∀ S : Finset (ComplexPlace F₀),
      Measure.modularCharacter (mkArch 1 (fun v ↦ if v ∈ S then g.2 v else 1)) = 1 := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
        have hone : mkArch 1 (fun v : ComplexPlace F₀ ↦ if v ∈ (∅ : Finset _) then g.2 v else 1) =
            (1 : ArchProd F₀ N) :=
          Prod.ext rfl (funext fun _ ↦ rfl)
        rw [hone, map_one]
    | cons a s has ih =>
        have hmul : mkArch 1 (fun v ↦ if v ∈ Finset.cons a s has then g.2 v else 1) =
            inrC a (g.2 a) * mkArch 1 (fun v ↦ if v ∈ s then g.2 v else 1) := by
          refine Prod.ext (one_mul 1).symm (funext fun v ↦ ?_)
          change (if v ∈ Finset.cons a s has then (g : (_ → _) × (_ → _)).2 v else 1) =
            (if v = a then (g : (_ → _) × (_ → _)).2 a else 1) *
              (if v ∈ s then (g : (_ → _) × (_ → _)).2 v else 1)
          by_cases hva : v = a
          · subst hva
            have hnot : v ∉ s := has
            simp [hnot]
          · simp [hva]
        have h1 : Measure.modularCharacter (inrC a (g.2 a)) = 1 :=
          sl_hom_trivial hN (Measure.modularCharacter.comp (inrC a)) (g.2 a)
        rw [hmul, map_mul, h1, ih, one_mul]
  have hg_eq : g =
      mkArch (fun v ↦ if v ∈ (Finset.univ : Finset (RealPlace F₀)) then g.1 v else 1) 1 *
        mkArch 1 (fun v ↦ if v ∈ (Finset.univ : Finset (ComplexPlace F₀)) then g.2 v else 1) := by
    refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
    · change g.1 v = (if v ∈ Finset.univ then g.1 v else 1) * 1
      simp
    · change g.2 v = 1 * (if v ∈ Finset.univ then g.2 v else 1)
      simp
  rw [hg_eq, map_mul, hR_set Finset.univ, hC_set Finset.univ, one_mul]

/-- Right multiplication invariance of every Borel left Haar measure on `ArchProd F₀ N` (`5 ≤ N`)
(`\label{prop:gs-sks-unimod}`). -/
theorem right_inv_arch {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 5 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  have hwd : (μ.withDensity fun x : ArchProd F₀ N ↦ (Measure.modularCharacter x : ℝ≥0∞)) = μ := by
    have hfun : (fun x : ArchProd F₀ N ↦ (Measure.modularCharacter x : ℝ≥0∞)) = 1 := by
      funext x
      rw [modular_arch_one hN x, ENNReal.coe_one, Pi.one_apply]
    rw [hfun, withDensity_one]
  rw [← hwd]
  exact Measure.isMulRightInvariant_withDensity_modularCharacter μ

/-- Inversion invariance `μ.inv = μ` of every Borel left Haar measure on `ArchProd F₀ N` (`5 ≤ N`)
(`\label{prop:gs-sks-unimod}`). -/
theorem inv_haar_arch {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 5 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] :
    μ.inv = μ := by
  rw [Measure.inv_eq_withDensity_modularCharacter μ]
  have hfun : (fun x : ArchProd F₀ N ↦ (Measure.modularCharacter x : ℝ≥0∞)) = 1 := by
    funext x
    rw [modular_arch_one hN x, ENNReal.coe_one, Pi.one_apply]
  rw [hfun, withDensity_one]

/-! ### 2. Measure-Preserving Fundamental-Domain Action and Unitary Koopman Representation -/

/-- Measure preservation of `q ↦ actDom C q g` on `μ.restrict C.fundDom` (`5 ≤ N`)
(`\label{def:gs-sks-koopman}`). -/
theorem pres_actDom {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 5 ≤ N)
    [m : MeasurableSpace (ArchProd F₀ N)] [b : BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N) (g : ArchProd F₀ N) :
    MeasurePreserving (fun q ↦ actDom C q g) (μ.restrict C.fundDom) (μ.restrict C.fundDom) := by
  have _ : Countable (congElem F₀ N) := countable_cong_set F₀ N
  have _ : μ.IsMulRightInvariant := right_inv_arch hN μ
  have hfund : MeasurableSet C.fundDom := b.measurable_eq ▸ C.measFund
  have hm_act : Measurable fun q : ArchProd F₀ N ↦ actDom C q g := fun B hB ↦
    (measurable_id.prodMk measurable_const) (measurable_actDom C hB)
  refine ⟨hm_act, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hm_act hA, Measure.restrict_apply (hm_act hA), Measure.restrict_apply hA]
  let L (γ : congElem F₀ N) : Set (ArchProd F₀ N) :=
    { q ∈ C.fundDom | actDom C q g ∈ A ∧ retElem C q g = γ }
  let R (δ : congElem F₀ N) : Set (ArchProd F₀ N) :=
    { y ∈ C.fundDom | y ∈ A ∧ retElem C y g⁻¹ = δ }
  have hL_meas : ∀ γ, MeasurableSet (L γ) := fun γ ↦ by
    have hset : L γ = C.fundDom ∩ ((fun q ↦ actDom C q g) ⁻¹' A) ∩
        ((fun q ↦ (q, g)) ⁻¹' { p | retElem C p.1 p.2 = γ }) := by
      ext q
      simp only [L, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_preimage]
      tauto
    rw [hset]
    exact (hfund.inter (hm_act hA)).inter
      ((measurable_slice_ret C γ).preimage (measurable_id.prodMk measurable_const))
  have hR_meas : ∀ δ, MeasurableSet (R δ) := fun δ ↦ by
    have hset : R δ = C.fundDom ∩ A ∩
        ((fun y ↦ (y, g⁻¹)) ⁻¹' { p | retElem C p.1 p.2 = δ }) := by
      ext y
      simp only [R, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_preimage]
      tauto
    rw [hset]
    exact (hfund.inter hA).inter
      ((measurable_slice_ret C δ).preimage (measurable_id.prodMk measurable_const))
  have hL_union : ((fun q ↦ actDom C q g) ⁻¹' A) ∩ C.fundDom = ⋃ γ : congElem F₀ N, L γ := by
    ext q
    simp only [L, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred]
    exact ⟨fun ⟨ha, hq⟩ ↦ ⟨retElem C q g, hq, ha, rfl⟩, fun ⟨_, hq, ha, _⟩ ↦ ⟨ha, hq⟩⟩
  have hR_union : A ∩ C.fundDom = ⋃ γ : congElem F₀ N, R γ⁻¹ := by
    ext y
    simp only [R, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred]
    refine ⟨fun ⟨hyA, hyF⟩ ↦ ⟨(retElem C y g⁻¹)⁻¹, hyF, hyA, (inv_inv _).symm⟩, ?_⟩
    rintro ⟨_, hyF, hyA, _⟩
    exact ⟨hyA, hyF⟩
  have hL_disj : Pairwise (Disjoint on L) := fun γ₁ γ₂ hne ↦
    Set.disjoint_left.mpr fun q h₁ h₂ ↦ hne (h₁.2.2.symm.trans h₂.2.2)
  have hR_disj : Pairwise (Disjoint on fun γ : congElem F₀ N ↦ R γ⁻¹) := fun γ₁ γ₂ hne ↦
    Set.disjoint_left.mpr fun y h₁ h₂ ↦ hne (inv_injective (h₁.2.2.symm.trans h₂.2.2))
  have hslice_eq : ∀ γ : congElem F₀ N, μ (L γ) = μ (R γ⁻¹) := fun γ ↦ by
    let T : ArchProd F₀ N → ArchProd F₀ N := fun q ↦ congEmbed F₀ N γ * (q * g)
    have hmp : MeasurePreserving T μ μ :=
      (measurePreserving_mul_left μ (congEmbed F₀ N γ)).comp (measurePreserving_mul_right μ g)
    have hpre : T ⁻¹' (R γ⁻¹) = L γ := by
      ext q
      simp only [T, R, L, Set.mem_preimage, Set.mem_ofPred]
      constructor
      · rintro ⟨hTF, hTA, hTret⟩
        have hret_q : retElem C q g = γ := (retElem_eq_iff C q g γ).mpr hTF
        have hact_eq : actDom C q g = congEmbed F₀ N γ * (q * g) := by
          change congEmbed F₀ N (retElem C q g) * (q * g) = _
          rw [hret_q]
        have hqF : q ∈ C.fundDom := by
          have hmem := (retElem_eq_iff C (congEmbed F₀ N γ * (q * g)) g⁻¹ γ⁻¹).mp hTret
          have hsimp : congEmbed F₀ N γ⁻¹ * (congEmbed F₀ N γ * (q * g) * g⁻¹) = q := by
            rw [map_inv]
            group
          rwa [hsimp] at hmem
        exact ⟨hqF, hact_eq.symm ▸ hTA, hret_q⟩
      · rintro ⟨hqF, hactA, hret_q⟩
        have hact_eq : actDom C q g = congEmbed F₀ N γ * (q * g) := by
          change congEmbed F₀ N (retElem C q g) * (q * g) = _
          rw [hret_q]
        have hTF : congEmbed F₀ N γ * (q * g) ∈ C.fundDom := hact_eq ▸ actDom_mem C q g
        have hTret : retElem C (congEmbed F₀ N γ * (q * g)) g⁻¹ = γ⁻¹ := by
          rw [retElem_eq_iff, map_inv]
          have hsimp : (congEmbed F₀ N γ)⁻¹ * (congEmbed F₀ N γ * (q * g) * g⁻¹) = q := by group
          rwa [hsimp]
        exact ⟨hTF, hact_eq ▸ hactA, hTret⟩
    rw [← hpre, hmp.measure_preimage (hR_meas γ⁻¹).nullMeasurableSet]
  rw [hL_union, hR_union, measure_iUnion hL_disj hL_meas,
    measure_iUnion hR_disj (fun γ ↦ hR_meas γ⁻¹)]
  exact tsum_congr hslice_eq

/-- Continuous Koopman representation `g ↦ (φ ↦ φ ∘ (actDom C · g))` on
`Lp ℝ 2 (μ.restrict C.fundDom)` (`5 ≤ N`) (`\label{def:gs-sks-koopman}`). -/
@[expose]
def fundKoopman {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 5 ≤ N)
    [m : MeasurableSpace (ArchProd F₀ N)] [b : BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N) :
    ContRepresentation ℝ (ArchProd F₀ N) (Lp ℝ 2 (μ.restrict C.fundDom)) where
  toMonoidHom :=
    { toFun := fun g ↦
        (Lp.compMeasurePreservingₗᵢ ℝ (fun q ↦ actDom C q g)
          (pres_actDom hN μ C g)).toContinuousLinearMap
      map_one' := by
        have hfund : MeasurableSet C.fundDom := b.measurable_eq ▸ C.measFund
        refine ContinuousLinearMap.ext fun φ ↦ Lp.ext_iff.mpr ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving φ (pres_actDom hN μ C 1),
          ae_restrict_mem hfund] with q hcomp hq
        change (Lp.compMeasurePreserving (fun x ↦ actDom C x 1) (pres_actDom hN μ C 1) φ) q = φ q
        rw [hcomp, Function.comp_apply, actDom_one C hq]
      map_mul' := fun g₁ g₂ ↦ by
        refine ContinuousLinearMap.ext fun φ ↦ ?_
        have hcomp_fun : (fun q ↦ actDom C q (g₁ * g₂)) =
            (fun y ↦ actDom C y g₂) ∘ (fun q ↦ actDom C q g₁) :=
          funext fun q ↦ actDom_mul C q g₁ g₂
        change Lp.compMeasurePreserving (fun q ↦ actDom C q (g₁ * g₂))
            (pres_actDom hN μ C (g₁ * g₂)) φ =
          Lp.compMeasurePreserving (fun q ↦ actDom C q g₁) (pres_actDom hN μ C g₁)
            (Lp.compMeasurePreserving (fun y ↦ actDom C y g₂) (pres_actDom hN μ C g₂) φ)
        have hpres_eq : MeasurePreserving ((fun y ↦ actDom C y g₂) ∘ (fun q ↦ actDom C q g₁))
            (μ.restrict C.fundDom) (μ.restrict C.fundDom) :=
          (pres_actDom hN μ C g₂).comp (pres_actDom hN μ C g₁)
        rw [← Lp.compMeasurePreserving_comp_apply φ (pres_actDom hN μ C g₂)
          (pres_actDom hN μ C g₁)]
        refine Lp.ext_iff.mpr ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving φ (pres_actDom hN μ C (g₁ * g₂)),
          Lp.coeFn_compMeasurePreserving φ hpres_eq] with q h1 h2
        rw [h1, h2, hcomp_fun] }

/-- Evaluation of `fundKoopman` via `Lp.compMeasurePreserving`
(`\label{def:gs-sks-koopman}`). -/
@[scoped simp]
theorem fundKoopman_apply {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 5 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N) (g : ArchProd F₀ N) (φ : Lp ℝ 2 (μ.restrict C.fundDom)) :
    fundKoopman hN μ C g φ =
      Lp.compMeasurePreserving (fun q ↦ actDom C q g) (pres_actDom hN μ C g) φ :=
  rfl

/-- Unitarity of `fundKoopman` (`5 ≤ N`) (`\label{thm:gs-sks-cont}`). -/
theorem unitary_fundKoopman {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 5 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N) :
    (fundKoopman hN μ C).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g φ ↦
    (Lp.compMeasurePreservingₗᵢ ℝ (fun q ↦ actDom C q g) (pres_actDom hN μ C g)).norm_map φ

private theorem symmDiff_actDom_tendsto {F₀ : Type*} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 12 ≤ N)
    [m : MeasurableSpace (ArchProd F₀ N)] [b : BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N) {A : Set (ArchProd F₀ N)}
    (hA : MeasurableSet A) (hA_sub : A ⊆ C.fundDom) :
    Tendsto (fun g : ArchProd F₀ N ↦
      (μ.restrict C.fundDom) (((fun q ↦ actDom C q g) ⁻¹' A) ∆ A)) (𝓝 1) (𝓝 0) := by
  have _ : Countable (congElem F₀ N) := countable_cong_set F₀ N
  have hN' : 5 ≤ N := le_trans (by norm_num : 5 ≤ 12) hN
  have _ : μ.IsMulRightInvariant := right_inv_arch hN' μ
  have hfund : MeasurableSet C.fundDom := b.measurable_eq ▸ C.measFund
  let Atilde : Set (ArchProd F₀ N) :=
    ⋃ γ : congElem F₀ N, (fun y ↦ congEmbed F₀ N γ * y) ⁻¹' A
  have hAt_meas : MeasurableSet Atilde :=
    MeasurableSet.iUnion fun γ ↦
      hA.preimage (show Continuous fun y : ArchProd F₀ N ↦ congEmbed F₀ N γ * y by
        fun_prop).measurable
  have hact_iff : ∀ q g : ArchProd F₀ N, actDom C q g ∈ A ↔ q * g ∈ Atilde := fun q g ↦ by
    simp only [Atilde, Set.mem_iUnion, Set.mem_preimage]
    refine ⟨fun h ↦ ⟨retElem C q g, h⟩, ?_⟩
    rintro ⟨γ, hγ⟩
    have hγ_eq : retElem C q g = γ := (retElem_eq_iff C q g γ).mpr (hA_sub hγ)
    have hact_eq : actDom C q g = congEmbed F₀ N γ * (q * g) := by
      change congEmbed F₀ N (retElem C q g) * (q * g) = _
      rw [hγ_eq]
    rwa [hact_eq]
  have hfund_iff : ∀ {q : ArchProd F₀ N}, q ∈ C.fundDom → (q ∈ A ↔ q ∈ Atilde) := fun {q} hq ↦ by
    have h1 := hact_iff q 1
    rwa [actDom_one C hq, mul_one] at h1
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K₀, _, hK₀_comp, _, hK₀_diff⟩ :=
    hfund.exists_isCompact_isClosed_sdiff_lt (haar_cong_fund hN μ C).ne hε2.ne'
  obtain ⟨U₁, hU₁_comp, hU₁_nhds⟩ := exists_compact_mem_nhds (1 : ArchProd F₀ N)
  have h1_U₁ : (1 : ArchProd F₀ N) ∈ U₁ := mem_of_mem_nhds hU₁_nhds
  let W : Set (ArchProd F₀ N) := K₀ * U₁
  have hW_comp : IsCompact W := hK₀_comp.mul hU₁_comp
  let E : Set (ArchProd F₀ N) := Atilde ∩ W
  have hE_meas : MeasurableSet E := hAt_meas.inter hW_comp.isClosed.measurableSet
  have hE_fin : μ E ≠ ∞ :=
    ((measure_mono Set.inter_subset_right).trans_lt hW_comp.measure_lt_top).ne
  let mulMap : ArchProd F₀ N → C(ArchProd F₀ N, ArchProd F₀ N) :=
    fun g ↦ ⟨fun x ↦ x * g, continuous_mul_const g⟩
  have hmul_cont : Continuous mulMap :=
    ContinuousMap.continuous_of_continuous_uncurry mulMap
      (show Continuous fun p : ArchProd F₀ N × ArchProd F₀ N ↦ p.2 * p.1 by fun_prop)
  have hmul_pres : ∀ g : ArchProd F₀ N, MeasurePreserving (mulMap g) μ μ :=
    fun g ↦ measurePreserving_mul_right μ g
  have htend_E := tendsto_measure_symmDiff_preimage_nhds_zero
    (hmul_cont.tendsto 1) (Eventually.of_forall hmul_pres) (hmul_pres 1)
    hE_meas.nullMeasurableSet hE_fin
  have hmul1_E : (mulMap 1) ⁻¹' E = E := by
    ext x
    change x * 1 ∈ E ↔ x ∈ E
    rw [mul_one]
  rw [hmul1_E] at htend_E
  have hev_E : ∀ᶠ g in 𝓝 (1 : ArchProd F₀ N), μ (((mulMap g) ⁻¹' E) ∆ E) ≤ ε / 2 :=
    (ENNReal.tendsto_nhds_zero.mp htend_E) (ε / 2) hε2
  filter_upwards [hU₁_nhds, hev_E] with g hg_U₁ hg_E
  have hm_act : Measurable fun q : ArchProd F₀ N ↦ actDom C q g := fun B hB ↦
    (measurable_id.prodMk measurable_const) (measurable_actDom C hB)
  have hmeas_symm : MeasurableSet (((fun q ↦ actDom C q g) ⁻¹' A) ∆ A) :=
    (hA.preimage hm_act).symmDiff hA
  rw [Measure.restrict_apply hmeas_symm]
  have hsub_split : (((fun q ↦ actDom C q g) ⁻¹' A) ∆ A) ∩ C.fundDom ⊆
      (((mulMap g) ⁻¹' E) ∆ E) ∪ (C.fundDom \ K₀) := by
    intro q ⟨hq_sd, hq_F⟩
    by_cases hq_K₀ : q ∈ K₀
    · left
      have hq_W : q ∈ W := ⟨q, hq_K₀, 1, h1_U₁, mul_one q⟩
      have hqg_W : q * g ∈ W := ⟨q, hq_K₀, g, hg_U₁, rfl⟩
      rcases hq_sd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨⟨(hact_iff q g).mp h1, hqg_W⟩, fun hE ↦ h2 ((hfund_iff hq_F).mpr hE.1)⟩
      · right
        exact ⟨⟨(hfund_iff hq_F).mp h1, hq_W⟩, fun hE ↦ h2 ((hact_iff q g).mpr hE.1)⟩
    · exact Or.inr ⟨hq_F, hq_K₀⟩
  calc μ ((((fun q ↦ actDom C q g) ⁻¹' A) ∆ A) ∩ C.fundDom)
      ≤ μ ((((mulMap g) ⁻¹' E) ∆ E) ∪ (C.fundDom \ K₀)) := measure_mono hsub_split
    _ ≤ μ (((mulMap g) ⁻¹' E) ∆ E) + μ (C.fundDom \ K₀) := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hg_E hK₀_diff.le
    _ = ε := ENNReal.add_halves ε

/-- **Strong (Joint) Continuity of `fundKoopman` (`12 ≤ N`)**: at rank `12 ≤ N`, `fundKoopman` is
jointly continuous on `ArchProd F₀ N × Lp ℝ 2 (μ.restrict C.fundDom)`
(`\label{thm:gs-sks-cont}`). -/
theorem cont_fundKoopman {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 12 ≤ N)
    [m : MeasurableSpace (ArchProd F₀ N)] [b : BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N) :
    (fundKoopman (le_trans (by norm_num : 5 ≤ 12) hN) μ C).IsJointlyContinuous := by
  let hN' : 5 ≤ N := le_trans (by norm_num : 5 ≤ 12) hN
  let ν := μ.restrict C.fundDom
  let π := fundKoopman hN' μ C
  have hunit := unitary_fundKoopman hN' μ C
  have hfund : MeasurableSet C.fundDom := b.measurable_eq ▸ C.measFund
  rw [hunit.isJointlyContinuous_iff_forall_continuousAt_one]
  refine Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (motive := fun φ : Lp ℝ 2 ν ↦ ContinuousAt (fun g : ArchProd F₀ N ↦ π g φ) 1) ?_ ?_ ?_
  · intro c s hs hνs
    let A : Set (ArchProd F₀ N) := s ∩ C.fundDom
    have hA : MeasurableSet A := hs.inter hfund
    have hνA : ν A ≠ ∞ := ((measure_mono Set.inter_subset_left).trans_lt hνs).ne
    have hind_eq : (Lp.simpleFunc.indicatorConst 2 hs hνs.ne c : Lp ℝ 2 ν) =
        indicatorConstLp 2 hA hνA c := by
      rw [Lp.simpleFunc.coe_indicatorConst]
      refine Lp.ext_iff.mpr ?_
      filter_upwards [indicatorConstLp_coeFn (s := s) (p := 2) (hs := hs) (hμs := hνs.ne) (c := c),
        indicatorConstLp_coeFn (s := A) (p := 2) (hs := hA) (hμs := hνA) (c := c),
        ae_restrict_mem hfund] with q h1 h2 hq
      rw [h1, h2]
      by_cases hqs : q ∈ s
      · have hqA : q ∈ A := ⟨hqs, hq⟩
        rw [Set.indicator_of_mem hqs, Set.indicator_of_mem hqA]
      · have hqA : q ∉ A := fun h ↦ hqs h.1
        rw [Set.indicator_of_notMem hqs, Set.indicator_of_notMem hqA]
    rw [hind_eq]
    rw [ContinuousAt, map_one, one_apply_eq_self]
    have hstep : (fun g : ArchProd F₀ N ↦ π g (indicatorConstLp 2 hA hνA c)) =
        fun g ↦ indicatorConstLp 2
          (hA.preimage (pres_actDom hN' μ C g).measurable)
          (by rwa [(pres_actDom hN' μ C g).measure_preimage hA.nullMeasurableSet]) c :=
      funext fun g ↦ Lp.indicatorConstLp_compMeasurePreserving hA hνA c (pres_actDom hN' μ C g)
    rw [hstep]
    exact tendsto_indicatorConstLp_set (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (symmDiff_actDom_tendsto hN μ C hA Set.inter_subset_right)
  · intro f₁ f₂ hf₁ hf₂ _ h1 h2
    have hadd : (fun g : ArchProd F₀ N ↦ π g (hf₁.toLp f₁ + hf₂.toLp f₂)) =
        fun g ↦ π g (hf₁.toLp f₁) + π g (hf₂.toLp f₂) :=
      funext fun g ↦ (π g).map_add _ _
    rw [hadd]
    exact h1.add h2
  · rw [isClosed_iff_nhds]
    intro φ hcl
    change ContinuousAt (fun g : ArchProd F₀ N ↦ π g φ) 1
    rw [ContinuousAt, map_one, one_apply_eq_self, Metric.tendsto_nhds]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    obtain ⟨ψ, hψ_dist, hψ_mem⟩ := hcl (Metric.ball φ (ε / 3)) (Metric.ball_mem_nhds φ hε3)
    have hφψ : ‖φ - ψ‖ < ε / 3 := by simpa [dist_eq_norm'] using hψ_dist
    have hψ_cont : ContinuousAt (fun g : ArchProd F₀ N ↦ π g ψ) 1 := hψ_mem
    rw [ContinuousAt, map_one, one_apply_eq_self, Metric.tendsto_nhds] at hψ_cont
    filter_upwards [hψ_cont (ε / 3) hε3] with g hg_ψ
    rw [dist_eq_norm] at hg_ψ ⊢
    have hsplit : π g φ - φ = π g (φ - ψ) + (π g ψ - ψ) + (ψ - φ) := by
      rw [map_sub]
      abel
    rw [hsplit]
    have hnorm1 : ‖π g (φ - ψ)‖ = ‖φ - ψ‖ := hunit.norm_map g (φ - ψ)
    have hnorm3 : ‖ψ - φ‖ = ‖φ - ψ‖ := norm_sub_rev ψ φ
    calc ‖π g (φ - ψ) + (π g ψ - ψ) + (ψ - φ)‖
        ≤ ‖π g (φ - ψ) + (π g ψ - ψ)‖ + ‖ψ - φ‖ := norm_add_le _ _
      _ ≤ ‖π g (φ - ψ)‖ + ‖π g ψ - ψ‖ + ‖ψ - φ‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = 2 * ‖φ - ψ‖ + ‖π g ψ - ψ‖ := by
          rw [hnorm1, hnorm3]
          ring
      _ < 2 * (ε / 3) + ε / 3 := by linarith
      _ = ε := by ring

/-! ### 3. Strong Measurability of `shapiroCocycle` and Fubini–Tonelli Descent (`12 ≤ N`) -/

private theorem measurable_of_inner {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SecondCountableTopology V]
    [mV : MeasurableSpace V] [bV : BorelSpace V]
    {β : X → V} (hinner : ∀ ψ : V, Measurable fun x ↦ ⟪β x, ψ⟫_ℝ) :
    StronglyMeasurable β := by
  classical
  refine Measurable.stronglyMeasurable ?_
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq V
  have hclosedBall : ∀ (v₀ : V) {s : ℝ}, 0 ≤ s →
      MeasurableSet (β ⁻¹' Metric.closedBall v₀ s) := fun v₀ {s} hs ↦ by
    have hset : β ⁻¹' Metric.closedBall v₀ s =
        ⋂ n : ℕ, { x : X | 2 * (⟪β x, d n⟫_ℝ - ⟪v₀, d n⟫_ℝ) - ‖d n‖ ^ 2 ≤ s ^ 2 } := by
      ext x
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, Set.mem_iInter,
        Set.mem_ofPred]
      let w : V := β x - v₀
      have hw_inner : ∀ n : ℕ, ⟪β x, d n⟫_ℝ - ⟪v₀, d n⟫_ℝ = ⟪w, d n⟫_ℝ :=
        fun n ↦ (inner_sub_left (β x) v₀ (d n)).symm
      have hw_id : ∀ n : ℕ, 2 * ⟪w, d n⟫_ℝ - ‖d n‖ ^ 2 = ‖w‖ ^ 2 - ‖w - d n‖ ^ 2 := fun n ↦ by
        have hns := norm_sub_sq_real w (d n)
        linarith
      constructor
      · intro hle n
        rw [hw_inner n, hw_id n]
        have hsq : ‖w‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hle 2
        linarith [sq_nonneg ‖w - d n‖]
      · intro hall
        by_contra hgt
        have hgt' : s < ‖w‖ := not_le.mp hgt
        have hdiff_pos : 0 < ‖w‖ ^ 2 - s ^ 2 :=
          sub_pos.mpr (pow_lt_pow_left₀ hgt' hs (by omega))
        let δ : ℝ := Real.sqrt (‖w‖ ^ 2 - s ^ 2)
        have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hdiff_pos
        obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
          Metric.mem_closure_iff.mp (hd_dense.closure_eq ▸ Set.mem_univ w) δ hδ_pos
        rw [dist_eq_norm] at hn
        have hn_sq : ‖w - d n‖ ^ 2 < ‖w‖ ^ 2 - s ^ 2 := by
          calc ‖w - d n‖ ^ 2
              < δ ^ 2 := pow_lt_pow_left₀ hn (norm_nonneg _) (by omega)
            _ = ‖w‖ ^ 2 - s ^ 2 := Real.sq_sqrt hdiff_pos.le
        have hall_n := hall n
        rw [hw_inner n, hw_id n] at hall_n
        linarith
    rw [hset]
    refine MeasurableSet.iInter fun n ↦ ?_
    have hm_fn : Measurable fun x : X ↦ 2 * (⟪β x, d n⟫_ℝ - ⟪v₀, d n⟫_ℝ) - ‖d n‖ ^ 2 :=
      ((measurable_const.mul ((hinner (d n)).sub measurable_const)).sub measurable_const)
    exact measurableSet_Iic.preimage hm_fn
  have hball : ∀ (v₀ : V) (r : ℝ), MeasurableSet (β ⁻¹' Metric.ball v₀ r) := fun v₀ r ↦ by
    by_cases hr : r ≤ 0
    · rw [Metric.ball_eq_empty.mpr hr, Set.preimage_empty]
      exact MeasurableSet.empty
    · have hr' : 0 < r := not_le.mp hr
      have hball_eq : Metric.ball v₀ r =
          ⋃ m : ℕ, Metric.closedBall v₀ (r * ((m : ℝ) / ((m : ℝ) + 1))) := by
        ext v
        simp only [Metric.mem_ball, Set.mem_iUnion, Metric.mem_closedBall]
        constructor
        · intro hlt
          have hpos : 0 < r - dist v v₀ := sub_pos.mpr hlt
          obtain ⟨m, hm⟩ := exists_nat_gt (r / (r - dist v v₀))
          refine ⟨m, ?_⟩
          have hm1 : 0 < (m : ℝ) + 1 := by positivity
          have hdiv : r < ((m : ℝ) + 1) * (r - dist v v₀) := by
            have h1 : r < (m : ℝ) * (r - dist v v₀) := (div_lt_iff₀ hpos).mp hm
            linarith
          rw [mul_div_assoc', le_div_iff₀ hm1]
          nlinarith
        · rintro ⟨m, hm⟩
          have hm1 : 0 < (m : ℝ) + 1 := by positivity
          have hfrac_lt : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one hm1).mpr (by linarith)
          exact hm.trans_lt (mul_lt_of_lt_one_right hr' hfrac_lt)
      rw [hball_eq, Set.preimage_iUnion]
      exact MeasurableSet.iUnion fun m ↦ hclosedBall v₀ (by positivity)
  suffices hgen : @Measurable X V _ (borel V) β by
    rwa [← bV.measurable_eq] at hgen
  refine measurable_generateFrom fun U (hU : IsOpen U) ↦ ?_
  have hU_eq : U = ⋃ (n : ℕ) (k : ℕ),
      if Metric.ball (d n) (1 / ((k : ℝ) + 1)) ⊆ U then
        Metric.ball (d n) (1 / ((k : ℝ) + 1))
      else ∅ := by
    ext v
    simp only [Set.mem_iUnion]
    constructor
    · intro hvU
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU v hvU
      have hr2 : 0 < r / 2 := by linarith
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr2
      have hk_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
        Metric.mem_closure_iff.mp (hd_dense.closure_eq ▸ Set.mem_univ v)
          (1 / ((k : ℝ) + 1)) hk_pos
      have hball_sub : Metric.ball (d n) (1 / ((k : ℝ) + 1)) ⊆ U := fun z hz ↦ by
        refine hsub (Metric.mem_ball.mpr ?_)
        calc dist z v
            ≤ dist z (d n) + dist (d n) v := dist_triangle z (d n) v
          _ = dist z (d n) + dist v (d n) := by rw [dist_comm (d n) v]
          _ < 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_lt_add (Metric.mem_ball.mp hz) hn
          _ < r / 2 + r / 2 := add_lt_add hk hk
          _ = r := add_halves r
      refine ⟨n, k, ?_⟩
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hball_sub)]
      exact Metric.mem_ball.mpr hn
    · rintro ⟨n, k, hmem⟩
      by_cases hsub : Metric.ball (d n) (1 / ((k : ℝ) + 1)) ⊆ U
      · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hsub)] at hmem
        exact hsub hmem
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hsub h)] at hmem
        exact False.elim hmem
  rw [hU_eq, Set.preimage_iUnion]
  refine MeasurableSet.iUnion fun n ↦ ?_
  rw [Set.preimage_iUnion]
  refine MeasurableSet.iUnion fun k ↦ ?_
  split_ifs
  · exact hball (d n) _
  · rw [Set.preimage_empty]
    exact MeasurableSet.empty

/-- **Strong Measurability of `shapiroCocycle` (`12 ≤ N`)**: `shapiroCocycle` is Borel strongly
measurable on `ArchProd F₀ N × ArchProd F₀ N` (`\label{thm:gs-sks-descent}`). -/
theorem meas_shapiroCocycle {F₀ : Type} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)] :
    StronglyMeasurable (shapiroCocycle hN μ C α) := by
  let ν := μ.restrict C.fundDom
  have _ : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact haar_cong_fund hN μ C⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let _ : MeasurableSpace ↥(Lp ℝ 2 ν) := borel ↥(Lp ℝ 2 ν)
  have _ : BorelSpace ↥(Lp ℝ 2 ν) := ⟨rfl⟩
  refine measurable_of_inner fun ψ ↦ ?_
  have hmod_meas := measurable_modRet (le_trans (by norm_num : 5 ≤ 12) hN) C α
  have hψ_meas : Measurable (ψ : ArchProd F₀ N → ℝ) := (Lp.stronglyMeasurable ψ).measurable
  have hprod_meas : Measurable
      fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
        ψ x.2 * modRetCocycle (le_trans (by norm_num : 5 ≤ 12) hN) C α x.1 x.2 :=
    (hψ_meas.comp measurable_snd).mul hmod_meas
  have hint_sm : StronglyMeasurable fun p : ArchProd F₀ N × ArchProd F₀ N ↦
      ∫ q, ψ q * modRetCocycle (le_trans (by norm_num : 5 ≤ 12) hN) C α p q ∂ν :=
    hprod_meas.stronglyMeasurable.integral_prod_right'
  have hinner_eq : (fun p : ArchProd F₀ N × ArchProd F₀ N ↦
      ⟪shapiroCocycle hN μ C α p, ψ⟫_ℝ) =
      fun p ↦ ∫ q, ψ q *
        modRetCocycle (le_trans (by norm_num : 5 ≤ 12) hN) C α p q ∂ν := by
    funext p
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_modRet hN μ C α p).coeFn_toLp] with q hq
    have hsh : shapiroCocycle hN μ C α p =
        (memLp_modRet hN μ C α p).toLp
          (modRetCocycle (le_trans (by norm_num : 5 ≤ 12) hN) C α p) := rfl
    change RCLike.re (ψ q * starRingEnd ℝ ((shapiroCocycle hN μ C α p) q)) = _
    rw [hsh, hq, starRingEnd_apply, star_trivial, RCLike.re_to_real]
  rw [hinner_eq]
  exact hint_sm.measurable

/-- **Inhomogeneous `2`-Cocycle Identity for `shapiroCocycle` (`12 ≤ N`)** under `fundKoopman`
(`\label{thm:gs-sks-descent}`). -/
theorem shapiro_cocycle_eq {F₀ : Type} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)]
    (g₁ g₂ g₃ : ArchProd F₀ N) :
    fundKoopman (le_trans (by norm_num : 5 ≤ 12) hN) μ C g₁
        (shapiroCocycle hN μ C α (g₂, g₃)) -
      shapiroCocycle hN μ C α (g₁ * g₂, g₃) +
      shapiroCocycle hN μ C α (g₁, g₂ * g₃) -
      shapiroCocycle hN μ C α (g₁, g₂) = 0 := by
  let hN' : 5 ≤ N := le_trans (by norm_num : 5 ≤ 12) hN
  let ν := μ.restrict C.fundDom
  let β := shapiroCocycle hN μ C α
  let π := fundKoopman hN' μ C
  have hsh : ∀ p : ArchProd F₀ N × ArchProd F₀ N,
      β p = (memLp_modRet hN μ C α p).toLp (modRetCocycle hN' C α p) :=
    fun _ ↦ rfl
  refine Lp.ext_iff.mpr ?_
  have hcomp_ae : (π g₁ (β (g₂, g₃)) : ArchProd F₀ N → ℝ) =ᵐ[ν]
      fun q ↦ modRetCocycle hN' C α (g₂, g₃) (actDom C q g₁) := by
    refine (Lp.coeFn_compMeasurePreserving (β (g₂, g₃)) (pres_actDom hN' μ C g₁)).trans ?_
    rw [hsh (g₂, g₃)]
    exact (pres_actDom hN' μ C g₁).quasiMeasurePreserving.ae_eq_comp
      (memLp_modRet hN μ C α (g₂, g₃)).coeFn_toLp
  filter_upwards [Lp.coeFn_sub (π g₁ (β (g₂, g₃)) - β (g₁ * g₂, g₃) + β (g₁, g₂ * g₃))
      (β (g₁, g₂)),
    Lp.coeFn_add (π g₁ (β (g₂, g₃)) - β (g₁ * g₂, g₃)) (β (g₁, g₂ * g₃)),
    Lp.coeFn_sub (π g₁ (β (g₂, g₃))) (β (g₁ * g₂, g₃)),
    Lp.coeFn_zero ℝ 2 ν,
    hcomp_ae,
    (memLp_modRet hN μ C α (g₁ * g₂, g₃)).coeFn_toLp,
    (memLp_modRet hN μ C α (g₁, g₂ * g₃)).coeFn_toLp,
    (memLp_modRet hN μ C α (g₁, g₂)).coeFn_toLp] with q hs1 ha hs2 hz hc hm12 hm23 hm1
  rw [hs1, Pi.sub_apply, ha, Pi.add_apply, hs2, Pi.sub_apply, hz, Pi.zero_apply]
  rw [hsh (g₁ * g₂, g₃), hsh (g₁, g₂ * g₃), hsh (g₁, g₂), hc, hm12, hm23, hm1]
  exact modRetCocycle_cocycle hN' C α g₁ g₂ g₃ q

private theorem exists_joint_rep {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X]
    {ν : Measure X} [IsFiniteMeasure ν]
    {F : X → Lp ℝ 2 ν} (hF : StronglyMeasurable F) :
    ∃ fRep : X → X → ℝ,
      Measurable (fun p : X × X ↦ fRep p.1 p.2) ∧
        ∀ g : X, (fun q ↦ fRep g q) =ᵐ[ν] F g := by
  classical
  have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let _ : MeasurableSpace ↥(Lp ℝ 2 ν) := borel ↥(Lp ℝ 2 ν)
  have _ : BorelSpace ↥(Lp ℝ 2 ν) := ⟨rfl⟩
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq ↥(Lp ℝ 2 ν)
  have hex : ∀ (k : ℕ) (g : X), ∃ m : ℕ, ‖F g - d m‖ < (1 / 2 : ℝ) ^ k := fun k g ↦ by
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ :=
      Metric.mem_closure_iff.mp (hd_dense.closure_eq ▸ Set.mem_univ (F g))
        ((1 / 2 : ℝ) ^ k) (by positivity)
    exact ⟨m, by simpa [dist_eq_norm] using hm⟩
  let idx (k : ℕ) (g : X) : ℕ := Nat.find (hex k g)
  have hidx_spec : ∀ (k : ℕ) (g : X), ‖F g - d (idx k g)‖ < (1 / 2 : ℝ) ^ k :=
    fun k g ↦ Nat.find_spec (hex k g)
  have hidx_meas : ∀ (k m : ℕ), MeasurableSet { g : X | idx k g = m } := fun k m ↦ by
    let H (l : ℕ) : Set X := { g : X | ‖F g - d l‖ < (1 / 2 : ℝ) ^ k }
    have hH_meas : ∀ l : ℕ, MeasurableSet (H l) := fun l ↦
      isOpen_Iio.measurableSet.preimage
        ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.comp hF.measurable)
    have hset : { g : X | idx k g = m } = H m \ ⋃ l ∈ Finset.range m, H l := by
      ext g
      simp only [idx, Set.mem_ofPred, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, not_exists,
        Nat.find_eq_iff, H]
    rw [hset]
    exact (hH_meas m).diff (Finset.measurableSet_biUnion (Finset.range m) fun l _ ↦ hH_meas l)
  let approx (k : ℕ) (p : X × X) : ℝ := (d (idx k p.1) : X → ℝ) p.2
  have happrox_sm : ∀ k : ℕ, StronglyMeasurable (approx k) := fun k ↦ by
    refine Measurable.stronglyMeasurable fun B hB ↦ ?_
    have hset : approx k ⁻¹' B =
        ⋃ m : ℕ, { g : X | idx k g = m } ×ˢ ((d m : X → ℝ) ⁻¹' B) := by
      ext ⟨g, q⟩
      simp only [approx, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred]
      exact ⟨fun h ↦ ⟨idx k g, rfl, h⟩, fun ⟨m, hm, hq⟩ ↦ hm.symm ▸ hq⟩
    rw [hset]
    exact MeasurableSet.iUnion fun m ↦
      (hidx_meas k m).prod ((Lp.stronglyMeasurable (d m)).measurable hB)
  let fRep (g q : X) : ℝ := limUnder atTop (fun k : ℕ ↦ approx k (g, q))
  have hfRep_meas : Measurable fun p : X × X ↦ fRep p.1 p.2 :=
    (StronglyMeasurable.limUnder happrox_sm).measurable
  refine ⟨fRep, hfRep_meas, fun g ↦ ?_⟩
  let fn (k : ℕ) : X → ℝ := fun q ↦ approx k (g, q)
  have hfn_asm : ∀ k : ℕ, AEStronglyMeasurable (fn k) ν :=
    fun k ↦ Lp.aestronglyMeasurable (d (idx k g))
  let B_seq (N₀ : ℕ) : ℝ≥0∞ := ENNReal.ofReal (3 * (1 / 2 : ℝ) ^ N₀)
  have hB_sum : ∑' N₀ : ℕ, B_seq N₀ ≠ ∞ := by
    have hgeom : Summable fun N₀ : ℕ ↦ (3 : ℝ) * (1 / 2 : ℝ) ^ N₀ :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 3
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
    exact ENNReal.ofReal_ne_top
  have hcau : ∀ N₀ n m : ℕ, N₀ ≤ n → N₀ ≤ m → eLpNorm (fn n - fn m) 2 ν < B_seq N₀ := by
    intro N₀ n m hn hm
    have hpow_n : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N₀ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hn
    have hpow_m : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N₀ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hm
    have hnorm_lt : ‖d (idx n g) - d (idx m g)‖ < 3 * (1 / 2 : ℝ) ^ N₀ := by
      have hpos0 : 0 < (1 / 2 : ℝ) ^ N₀ := by positivity
      have htri : ‖d (idx n g) - d (idx m g)‖ ≤
          ‖F g - d (idx n g)‖ + ‖F g - d (idx m g)‖ := by
        have heq : d (idx n g) - d (idx m g) = (F g - d (idx m g)) - (F g - d (idx n g)) := by abel
        rw [heq]
        exact (norm_sub_le _ _).trans_eq (add_comm _ _)
      linarith [hidx_spec n g, hidx_spec m g, hpow_n, hpow_m, hpos0]
    have hel : eLpNorm (fn n - fn m) 2 ν = ENNReal.ofReal ‖d (idx n g) - d (idx m g)‖ := by
      have hsub_ae : fn n - fn m =ᵐ[ν] ⇑(d (idx n g) - d (idx m g)) :=
        (Lp.coeFn_sub (d (idx n g)) (d (idx m g))).symm
      rw [eLpNorm_congr_ae hsub_ae, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    rw [hel]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hnorm_lt
  have hae_lim : ∀ᵐ q ∂ν, Tendsto (fun k ↦ fn k q) atTop (𝓝 (fRep g q)) := by
    filter_upwards [Lp.ae_tendsto_of_cauchy_eLpNorm hfn_asm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hB_sum hcau] with q ⟨l, hl⟩
    have hl_eq : fRep g q = l := hl.limUnder_eq
    rwa [hl_eq]
  have htend_rep : Tendsto (fun k ↦ eLpNorm (fn k - fRep g) 2 ν) atTop (𝓝 0) :=
    Lp.cauchy_tendsto_of_tendsto hfn_asm (fRep g) hB_sum hcau hae_lim
  have htend_F : Tendsto (fun k ↦ eLpNorm (⇑(F g) - fn k) 2 ν) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    have hε_pos : 0 < (min ε 1).toReal :=
      ENNReal.toReal_pos (lt_min hε zero_lt_one).ne'
        (min_le_right ε 1 |>.trans_lt ENNReal.one_lt_top).ne
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε_pos (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hel : eLpNorm (⇑(F g) - fn k) 2 ν = ENNReal.ofReal ‖F g - d (idx k g)‖ := by
      have hsub_ae : ⇑(F g) - fn k =ᵐ[ν] ⇑(F g - d (idx k g)) :=
        (Lp.coeFn_sub (F g) (d (idx k g))).symm
      rw [eLpNorm_congr_ae hsub_ae, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    rw [hel]
    have hlt1 : ‖F g - d (idx k g)‖ ≤ (min ε 1).toReal :=
      (hidx_spec k g).le.trans
        ((pow_le_pow_of_le_one (by positivity) (by norm_num) hk).trans hK.le)
    calc ENNReal.ofReal ‖F g - d (idx k g)‖
        ≤ ENNReal.ofReal (min ε 1).toReal := ENNReal.ofReal_le_ofReal hlt1
      _ = min ε 1 := ENNReal.ofReal_toReal (min_le_right ε 1 |>.trans_lt ENNReal.one_lt_top).ne
      _ ≤ ε := min_le_left ε 1
  have hzero_sub : eLpNorm (fRep g - ⇑(F g)) 2 ν = 0 := by
    refine le_antisymm ?_ zero_le
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa only [zero_add] using htend_F.add htend_rep) fun k ↦ ?_
    have heq_f : fRep g - ⇑(F g) = -((⇑(F g) - fn k) + (fn k - fRep g)) := by
      funext q
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]
      ring
    rw [heq_f, eLpNorm_neg]
    exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  exact (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hzero_sub |>.mono
    fun q hq ↦ sub_eq_zero.mp hq

private theorem haar_fund_ne_zero {F₀ : Type*} [Field F₀] [NumberField F₀] {N : ℕ}
    [m : MeasurableSpace (ArchProd F₀ N)] [b : BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N) :
    μ C.fundDom ≠ 0 := by
  have _ : Countable (congElem F₀ N) := countable_cong_set F₀ N
  intro hzero
  have huniv_eq : (Set.univ : Set (ArchProd F₀ N)) =
      ⋃ γ : congElem F₀ N, (fun x ↦ congEmbed F₀ N γ * x) ⁻¹' C.fundDom := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, true_iff]
    exact ⟨(C.orbitUnique x).choose, (C.orbitUnique x).choose_spec.1⟩
  have huniv_pos : 0 < μ Set.univ :=
    IsOpen.measure_pos μ isOpen_univ Set.univ_nonempty
  have huniv_zero : μ Set.univ = 0 := by
    refine le_antisymm ?_ zero_le
    rw [huniv_eq]
    refine (measure_iUnion_le _).trans ?_
    have hterm : ∀ γ : congElem F₀ N,
        μ ((fun x ↦ congEmbed F₀ N γ * x) ⁻¹' C.fundDom) = 0 := fun γ ↦ by
      rw [(measurePreserving_mul_left μ (congEmbed F₀ N γ)).measure_preimage
        (b.measurable_eq ▸ C.measFund).nullMeasurableSet]
      exact hzero
    simp only [hterm, tsum_zero, le_rfl]
  exact huniv_pos.ne' huniv_zero

/-- **Fubini–Tonelli Eckmann–Shapiro Coboundary Descent (`12 ≤ N`)**: if `shapiroCocycle` is the
inhomogeneous coboundary of a Borel strongly measurable `1`-cochain
`F : ArchProd F₀ N → Lp ℝ 2 (μ.restrict C.fundDom)` under `fundKoopman`, then `α` is a
`2`-coboundary on `congElem F₀ N` (`\label{thm:gs-sks-descent}`). -/
theorem coboundary_of_shapiro {F₀ : Type} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 12 ≤ N)
    [m : MeasurableSpace (ArchProd F₀ N)] [b : BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    (C : CongCover F₀ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [hα : Fact (NormCocycle (congElem F₀ N) α)]
    {F : ArchProd F₀ N → Lp ℝ 2 (μ.restrict C.fundDom)}
    (hF_meas : StronglyMeasurable F)
    (hF_cob : ∀ g₁ g₂ : ArchProd F₀ N,
      shapiroCocycle hN μ C α (g₁, g₂) =
        fundKoopman (le_trans (by norm_num : 5 ≤ 12) hN) μ C g₁ (F g₂) - F (g₁ * g₂) + F g₁) :
    IsCoboundary (congElem F₀ N) α := by
  let hN' : 5 ≤ N := le_trans (by norm_num : 5 ≤ 12) hN
  let ν := μ.restrict C.fundDom
  have _ : Countable (congElem F₀ N) := countable_cong_set F₀ N
  have _ : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact haar_cong_fund hN μ C⟩
  have hfund : MeasurableSet C.fundDom := b.measurable_eq ▸ C.measFund
  obtain ⟨fRep, hfRep_meas, hfRep_ae⟩ := exists_joint_rep hF_meas
  let Φ (g q : ArchProd F₀ N) : ℝ := fRep g q - retCochain hN' C α g q
  have hΦ_meas : Measurable fun p : ArchProd F₀ N × ArchProd F₀ N ↦ Φ p.1 p.2 :=
    hfRep_meas.sub (measurable_retCochain hN' C α)
  let lhsFn (x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N) : ℝ :=
    α (retElem C (actDom C x.2 x.1.1) x.1.2, retElem C x.2 x.1.1)
  let rhsFn (x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N) : ℝ :=
    Φ x.1.2 (actDom C x.2 x.1.1) - Φ (x.1.1 * x.1.2) x.2 + Φ x.1.1 x.2
  have hlhs_meas : Measurable lhsFn := by
    have heq : lhsFn = fun x ↦
        modRetCocycle hN' C α x.1 x.2 -
          retCochain hN' C α x.1.2 (actDom C x.2 x.1.1) +
          retCochain hN' C α (x.1.1 * x.1.2) x.2 -
          retCochain hN' C α x.1.1 x.2 := by
      funext x
      have hc := modRetCocycle_cohom hN' C α x.1.1 x.1.2 x.2
      dsimp only [lhsFn]
      linarith
    rw [heq]
    have hrc := measurable_retCochain hN' C α
    have had := measurable_actDom C
    have hm_arg1 : Measurable
        fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
          (x.1.2, actDom C x.2 x.1.1) :=
      (measurable_snd.comp measurable_fst).prodMk
        (fun B hB ↦ (measurable_snd.prodMk (measurable_fst.comp measurable_fst)) (had hB))
    have hm_arg2 : Measurable
        fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦ (x.1.1 * x.1.2, x.2) :=
      ((show Continuous fun p : ArchProd F₀ N × ArchProd F₀ N ↦ p.1 * p.2 by
        fun_prop).measurable.comp measurable_fst).prodMk measurable_snd
    have hm_arg3 : Measurable
        fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦ (x.1.1, x.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hm1 : Measurable
        fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
          retCochain hN' C α x.1.2 (actDom C x.2 x.1.1) :=
      fun B hB ↦ hm_arg1 (hrc hB)
    have hm2 : Measurable
        fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
          retCochain hN' C α (x.1.1 * x.1.2) x.2 :=
      fun B hB ↦ hm_arg2 (hrc hB)
    have hm3 : Measurable
        fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
          retCochain hN' C α x.1.1 x.2 :=
      fun B hB ↦ hm_arg3 (hrc hB)
    exact (((measurable_modRet hN' C α).sub hm1).add hm2).sub hm3
  have hrhs_meas : Measurable rhsFn := by
    have had := measurable_actDom C
    have hm_arg1 : Measurable
        fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
          (x.1.2, actDom C x.2 x.1.1) :=
      (measurable_snd.comp measurable_fst).prodMk
        (fun B hB ↦ (measurable_snd.prodMk (measurable_fst.comp measurable_fst)) (had hB))
    have hm_arg2 : Measurable
        fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦ (x.1.1 * x.1.2, x.2) :=
      ((show Continuous fun p : ArchProd F₀ N × ArchProd F₀ N ↦ p.1 * p.2 by
        fun_prop).measurable.comp measurable_fst).prodMk measurable_snd
    have hm_arg3 : Measurable
        fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦ (x.1.1, x.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hm1 : Measurable
        fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
          Φ x.1.2 (actDom C x.2 x.1.1) :=
      fun B hB ↦ hm_arg1 (hΦ_meas hB)
    have hm2 : Measurable
        fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
          Φ (x.1.1 * x.1.2) x.2 :=
      fun B hB ↦ hm_arg2 (hΦ_meas hB)
    have hm3 : Measurable
        fun x : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N ↦
          Φ x.1.1 x.2 :=
      fun B hB ↦ hm_arg3 (hΦ_meas hB)
    exact (hm1.sub hm2).add hm3
  let Bad : Set ((ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N) :=
    (Set.univ ×ˢ C.fundDom) ∩ { x | lhsFn x ≠ rhsFn x }
  have hneq_meas : MeasurableSet { x | lhsFn x ≠ rhsFn x } :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet.preimage
      (hlhs_meas.prodMk hrhs_meas)
  have hBad_meas : MeasurableSet Bad :=
    (MeasurableSet.univ.prod hfund).inter hneq_meas
  have hBad_fiber : ∀ p : ArchProd F₀ N × ArchProd F₀ N,
      μ (Prod.mk p ⁻¹' Bad) = 0 := fun ⟨g₁, g₂⟩ ↦ by
    have hcomp_ae : (fundKoopman hN' μ C g₁ (F g₂) : ArchProd F₀ N → ℝ) =ᵐ[ν]
        fun q ↦ fRep g₂ (actDom C q g₁) := by
      rw [fundKoopman_apply]
      exact (Lp.coeFn_compMeasurePreserving (F g₂) (pres_actDom hN' μ C g₁)).trans
        ((pres_actDom hN' μ C g₁).quasiMeasurePreserving.ae_eq_comp (hfRep_ae g₂).symm)
    have hcob_ae : (shapiroCocycle hN μ C α (g₁, g₂) : ArchProd F₀ N → ℝ) =ᵐ[ν]
        fun q ↦ fRep g₂ (actDom C q g₁) - fRep (g₁ * g₂) q + fRep g₁ q := by
      rw [hF_cob g₁ g₂]
      filter_upwards [Lp.coeFn_add (fundKoopman hN' μ C g₁ (F g₂) - F (g₁ * g₂)) (F g₁),
        Lp.coeFn_sub (fundKoopman hN' μ C g₁ (F g₂)) (F (g₁ * g₂)),
        hcomp_ae, hfRep_ae (g₁ * g₂), hfRep_ae g₁] with q ha hs hc h12 h1
      rw [ha, Pi.add_apply, hs, Pi.sub_apply, hc, h12, h1]
    have hmod_ae : (fun q ↦ modRetCocycle hN' C α (g₁, g₂) q) =ᵐ[ν]
        fun q ↦ fRep g₂ (actDom C q g₁) - fRep (g₁ * g₂) q + fRep g₁ q :=
      (memLp_modRet hN μ C α (g₁, g₂)).coeFn_toLp.symm.trans hcob_ae
    have heq_ae : ∀ᵐ q ∂ν, lhsFn ((g₁, g₂), q) = rhsFn ((g₁, g₂), q) := by
      filter_upwards [hmod_ae] with q hq
      have hcohom := modRetCocycle_cohom hN' C α g₁ g₂ q
      dsimp only [lhsFn, rhsFn, Φ]
      linarith
    have hnull_ν : ν { q | lhsFn ((g₁, g₂), q) ≠ rhsFn ((g₁, g₂), q) } = 0 :=
      ae_iff.mp heq_ae
    have hmeas_neq : MeasurableSet { q | lhsFn ((g₁, g₂), q) ≠ rhsFn ((g₁, g₂), q) } :=
      hneq_meas.preimage (measurable_const.prodMk measurable_id)
    rw [Measure.restrict_apply hmeas_neq] at hnull_ν
    have hpre_eq : Prod.mk (g₁, g₂) ⁻¹' Bad =
        { q | lhsFn ((g₁, g₂), q) ≠ rhsFn ((g₁, g₂), q) } ∩ C.fundDom := by
      ext q
      simp only [Bad, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
        Set.mem_ofPred, and_comm]
    rwa [hpre_eq]
  let shear (γ₁ γ₂ : congElem F₀ N)
      (t : ArchProd F₀ N × (ArchProd F₀ N × ArchProd F₀ N)) :
      (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N :=
    ((t.1⁻¹ * congEmbed F₀ N γ₁⁻¹ * t.2.1, t.2.1⁻¹ * congEmbed F₀ N γ₂⁻¹ * t.2.2), t.1)
  have hshear_null : ∀ γ₁ γ₂ : congElem F₀ N,
      (μ.prod (μ.prod μ)) (shear γ₁ γ₂ ⁻¹' Bad) = 0 := fun γ₁ γ₂ ↦ by
    have hs_meas : Measurable (shear γ₁ γ₂) :=
      (show Continuous (shear γ₁ γ₂) by fun_prop).measurable
    let indB : (ArchProd F₀ N × ArchProd F₀ N) × ArchProd F₀ N → ℝ≥0∞ :=
      Bad.indicator (fun _ ↦ (1 : ℝ≥0∞))
    have hind_meas : Measurable indB := measurable_const.indicator hBad_meas
    rw [← lintegral_indicator_one (hBad_meas.preimage hs_meas)]
    have hind_eq : ∀ t : ArchProd F₀ N × (ArchProd F₀ N × ArchProd F₀ N),
        (shear γ₁ γ₂ ⁻¹' Bad).indicator 1 t = indB (shear γ₁ γ₂ t) := fun t ↦ by
      by_cases ht : shear γ₁ γ₂ t ∈ Bad
      · have ht' : t ∈ shear γ₁ γ₂ ⁻¹' Bad := ht
        rw [Set.indicator_of_mem ht', Pi.one_apply]
        dsimp only [indB]
        rw [Set.indicator_of_mem ht]
      · have ht' : t ∉ shear γ₁ γ₂ ⁻¹' Bad := ht
        rw [Set.indicator_of_notMem ht']
        dsimp only [indB]
        rw [Set.indicator_of_notMem ht]
    have hm_ind_shear : Measurable
        fun t : ArchProd F₀ N × (ArchProd F₀ N × ArchProd F₀ N) ↦ indB (shear γ₁ γ₂ t) :=
      fun B hB ↦ hs_meas (hind_meas hB)
    rw [lintegral_congr hind_eq, lintegral_prod _ hm_ind_shear.aemeasurable]
    have hinner : ∀ q₀ : ArchProd F₀ N,
        (∫⁻ r : ArchProd F₀ N × ArchProd F₀ N, indB (shear γ₁ γ₂ (q₀, r)) ∂(μ.prod μ)) =
          ∫⁻ p : ArchProd F₀ N × ArchProd F₀ N, indB (p, q₀) ∂(μ.prod μ) := fun q₀ ↦ by
      have hm_q₀ : Measurable fun r : ArchProd F₀ N × ArchProd F₀ N ↦
          indB (shear γ₁ γ₂ (q₀, r)) :=
        fun B hB ↦ (measurable_const.prodMk measurable_id) (hm_ind_shear hB)
      rw [lintegral_prod _ hm_q₀.aemeasurable]
      have hstep2 : ∀ q₁ : ArchProd F₀ N,
          (∫⁻ q₂ : ArchProd F₀ N, indB (shear γ₁ γ₂ (q₀, (q₁, q₂))) ∂μ) =
            ∫⁻ g₂ : ArchProd F₀ N,
              indB ((q₀⁻¹ * congEmbed F₀ N γ₁⁻¹ * q₁, g₂), q₀) ∂μ := fun q₁ ↦ by
        change (∫⁻ q₂, indB ((q₀⁻¹ * congEmbed F₀ N γ₁⁻¹ * q₁,
          (q₁⁻¹ * congEmbed F₀ N γ₂⁻¹) * q₂), q₀) ∂μ) = _
        exact lintegral_mul_left_eq_self
          (fun g₂ ↦ indB ((q₀⁻¹ * congEmbed F₀ N γ₁⁻¹ * q₁, g₂), q₀))
          (q₁⁻¹ * congEmbed F₀ N γ₂⁻¹)
      simp_rw [hstep2]
      have hstep1 : (∫⁻ q₁ : ArchProd F₀ N,
          (∫⁻ g₂ : ArchProd F₀ N,
            indB (((q₀⁻¹ * congEmbed F₀ N γ₁⁻¹) * q₁, g₂), q₀) ∂μ) ∂μ) =
          ∫⁻ g₁ : ArchProd F₀ N,
            (∫⁻ g₂ : ArchProd F₀ N, indB ((g₁, g₂), q₀) ∂μ) ∂μ :=
        lintegral_mul_left_eq_self
          (fun g₁ ↦ ∫⁻ g₂, indB ((g₁, g₂), q₀) ∂μ) (q₀⁻¹ * congEmbed F₀ N γ₁⁻¹)
      have hm_p_q₀ : Measurable fun p : ArchProd F₀ N × ArchProd F₀ N ↦ indB (p, q₀) :=
        fun B hB ↦ (measurable_id.prodMk measurable_const) (hind_meas hB)
      rw [hstep1, ← lintegral_prod _ hm_p_q₀.aemeasurable]
    simp_rw [hinner]
    have hm_swap : Measurable
        (Function.uncurry fun (q₀ : ArchProd F₀ N)
          (p : ArchProd F₀ N × ArchProd F₀ N) ↦ indB (p, q₀)) :=
      fun B hB ↦ (measurable_snd.prodMk measurable_fst) (hind_meas hB)
    rw [lintegral_lintegral_swap hm_swap.aemeasurable]
    have hzero_p : ∀ p : ArchProd F₀ N × ArchProd F₀ N,
        (∫⁻ q₀ : ArchProd F₀ N, indB (p, q₀) ∂μ) = 0 := fun p ↦ by
      have hp_ind : ∀ q₀ : ArchProd F₀ N,
          indB (p, q₀) = (Prod.mk p ⁻¹' Bad).indicator 1 q₀ := fun q₀ ↦ by
        by_cases hq₀ : (p, q₀) ∈ Bad
        · have hq₀' : q₀ ∈ Prod.mk p ⁻¹' Bad := hq₀
          dsimp only [indB]
          rw [Set.indicator_of_mem hq₀, Set.indicator_of_mem hq₀', Pi.one_apply]
        · have hq₀' : q₀ ∉ Prod.mk p ⁻¹' Bad := hq₀
          dsimp only [indB]
          rw [Set.indicator_of_notMem hq₀, Set.indicator_of_notMem hq₀']
      have hm_pk : Measurable (Prod.mk p : ArchProd F₀ N → _) := measurable_prodMk_left
      rw [lintegral_congr hp_ind, lintegral_indicator_one (hBad_meas.preimage hm_pk)]
      exact hBad_fiber p
    simp_rw [hzero_p]
    exact lintegral_zero
  let AllBad : Set (ArchProd F₀ N × (ArchProd F₀ N × ArchProd F₀ N)) :=
    ⋃ (γ₁ : congElem F₀ N) (γ₂ : congElem F₀ N), shear γ₁ γ₂ ⁻¹' Bad
  have hAll_null : (μ.prod (μ.prod μ)) AllBad = 0 := by
    refine le_antisymm ?_ zero_le
    refine (measure_iUnion_le _).trans ?_
    have h1 : ∀ γ₁ : congElem F₀ N,
        (μ.prod (μ.prod μ)) (⋃ γ₂ : congElem F₀ N, shear γ₁ γ₂ ⁻¹' Bad) = 0 := fun γ₁ ↦ by
      refine le_antisymm ((measure_iUnion_le _).trans ?_) zero_le
      simp only [hshear_null γ₁, tsum_zero, le_rfl]
    simp only [h1, tsum_zero, le_rfl]
  let Cube : Set (ArchProd F₀ N × (ArchProd F₀ N × ArchProd F₀ N)) :=
    C.fundDom ×ˢ (C.fundDom ×ˢ C.fundDom)
  have hCube_ne : (μ.prod (μ.prod μ)) Cube ≠ 0 := by
    rw [Measure.prod_prod, Measure.prod_prod]
    have hne := haar_fund_ne_zero μ C
    exact mul_ne_zero hne (mul_ne_zero hne hne)
  have hdiff_nonempty : (Cube \ AllBad).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hCube_ne (le_antisymm ((measure_mono hempty).trans_eq hAll_null) zero_le)
  obtain ⟨⟨q₀, q₁, q₂⟩, ⟨hq₀, hq₁, hq₂⟩, hnot_bad⟩ := hdiff_nonempty
  let h₀₁ (γ : congElem F₀ N) : ℝ := Φ (q₀⁻¹ * congEmbed F₀ N γ⁻¹ * q₁) q₀
  let h₁₂ (γ : congElem F₀ N) : ℝ := Φ (q₁⁻¹ * congEmbed F₀ N γ⁻¹ * q₂) q₁
  let h₀₂ (γ : congElem F₀ N) : ℝ := Φ (q₀⁻¹ * congEmbed F₀ N γ⁻¹ * q₂) q₀
  have hrel : ∀ γ₁ γ₂ : congElem F₀ N,
      α (γ₂, γ₁) = h₁₂ γ₂ - h₀₂ (γ₂ * γ₁) + h₀₁ γ₁ := fun γ₁ γ₂ ↦ by
    have hnot_12 : shear γ₁ γ₂ (q₀, (q₁, q₂)) ∉ Bad := fun hb ↦
      hnot_bad (Set.mem_iUnion₂.mpr ⟨γ₁, γ₂, hb⟩)
    have heq_lr : lhsFn (shear γ₁ γ₂ (q₀, (q₁, q₂))) =
        rhsFn (shear γ₁ γ₂ (q₀, (q₁, q₂))) := by
      by_contra hne
      exact hnot_12 ⟨⟨trivial, hq₀⟩, hne⟩
    let g₁ := q₀⁻¹ * congEmbed F₀ N γ₁⁻¹ * q₁
    let g₂ := q₁⁻¹ * congEmbed F₀ N γ₂⁻¹ * q₂
    obtain ⟨hr₁, ha₁⟩ := retElem_shift C q₀ hq₁ γ₁
    obtain ⟨hr₂, _⟩ := retElem_shift C q₁ hq₂ γ₂
    have hmul_g : g₁ * g₂ = q₀⁻¹ * congEmbed F₀ N (γ₂ * γ₁)⁻¹ * q₂ := by
      dsimp only [g₁, g₂]
      rw [mul_inv_rev, map_mul]
      group
    dsimp only [lhsFn, rhsFn, shear] at heq_lr
    change α (retElem C (actDom C q₀ g₁) g₂, retElem C q₀ g₁) =
      Φ g₂ (actDom C q₀ g₁) - Φ (g₁ * g₂) q₀ + Φ g₁ q₀ at heq_lr
    rw [ha₁, hr₁, hr₂, hmul_g] at heq_lr
    exact heq_lr
  have hα_one_r : ∀ γ : congElem F₀ N, α (γ, 1) = 0 :=
    fun γ ↦ (cocycle_unit_eq hα.out.1 γ).1.trans hα.out.2
  have hα_one_l : ∀ γ : congElem F₀ N, α (1, γ) = 0 :=
    fun γ ↦ (cocycle_unit_eq hα.out.1 γ).2.trans hα.out.2
  refine ⟨fun γ ↦ h₀₂ γ - h₀₁ 1 - h₁₂ 1, ?_⟩
  funext ⟨γ₂, γ₁⟩
  have heq_12 := hrel γ₁ γ₂
  have heq_r := hrel 1 γ₂
  have heq_l := hrel γ₁ 1
  rw [mul_one, hα_one_r γ₂] at heq_r
  rw [one_mul, hα_one_l γ₁] at heq_l
  rw [cobdryPair_apply]
  linarith

/-! ### 4. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness exercising `modular_arch_one`, `unitary_fundKoopman`, and `cont_fundKoopman` over
`ℚ` at rank `12` (`\label{prop:gs-sks-ground}`). -/
theorem ground_koopman_shapiro :
    let _ : MeasurableSpace (ArchProd ℚ 12) := borel (ArchProd ℚ 12)
    have _ : BorelSpace (ArchProd ℚ 12) := ⟨rfl⟩
    let μ : Measure (ArchProd ℚ 12) := Measure.haar
    let C := congCover ℚ (by omega : 5 ≤ 12)
    Measure.modularCharacter (1 : ArchProd ℚ 12) = 1 ∧
      (fundKoopman (by omega : 5 ≤ 12) μ C).IsUnitary ∧
      (fundKoopman (by omega : 5 ≤ 12) μ C).IsJointlyContinuous := by
  let _ : MeasurableSpace (ArchProd ℚ 12) := borel (ArchProd ℚ 12)
  have _ : BorelSpace (ArchProd ℚ 12) := ⟨rfl⟩
  let μ : Measure (ArchProd ℚ 12) := Measure.haar
  let C := congCover ℚ (by omega : 5 ≤ 12)
  exact ⟨modular_arch_one (by omega : 5 ≤ 12) 1,
    unitary_fundKoopman (by omega : 5 ≤ 12) μ C,
    cont_fundKoopman (by omega : 12 ≤ 12) μ C⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.SiegelKoopmanShapiro
