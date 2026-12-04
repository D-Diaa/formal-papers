module

public import PaperLib.AlgebraicGeometry.Birational.BAB
public import PaperLib.AlgebraicGeometry.Birational.BCHM
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing

import PaperLib.AlgebraicGeometry.WeilDivisor.RegularPicard
import TauCeti.AlgebraicGeometry.CartierDivisor.Degree

/-!
# MMP Singularity Hierarchy, Log Canonical Thresholds, DCC/ACC Sets, and Monotonic Complements

standard Lean axioms Minimal Model Program foundations extending `LogPair`, `BCHM`, and `BAB`:
1. Pullback outside exceptional loci, effectivity of `ℝ`-Cartier pullback, the full MMP singularity
   hierarchy (`ForallExceptionalLogDiscrepancy`, `IsTerminal`, `IsCanonical`, `IsPlt`, `IsDlt`,
   `IsKlt`, `IsLogCanonical`), `Scheme.IsQFactorial.of_smooth`, and terminal/canonical Fano
   varieties (`Scheme.IsTerminalFano`, `Scheme.IsCanonicalFano`).
2. Log canonical thresholds (`logDiscrepancy_add_smul`, `lctAdmissibleSet`, `logCanonicalThreshold`)
   with nonnegativity, boundedness, supremum attainment, interval characterization, positive
   homogeneity, and boundary antitonicity.
3. DCC/ACC sets (`exists_isGreatest_of_wellFoundedGT`), hyperstandard sets (`hyperstandardSet`,
   `isWF_hyperstandardSet_of_finite`) with separation witnesses, `ℝ`-numerical triviality
   (`SchemeRealWeilDivisor.IsRNumericallyTrivial`), and monotonic `n`-complements
   (`SchemeWeilDivisor.IsMonotonicComplement`).
4. Concrete witnesses under standard Lean axioms on `Spec ℚ[X]` and `ℙ¹_k`.

## Main declarations

- `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.pullbackRCartier_nonneg`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.ForallExceptionalLogDiscrepancy`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsTerminal`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsCanonical`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsPlt`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsDlt`,
  `TauCeti.AlgebraicGeometry.Scheme.IsTerminalFano`,
  `TauCeti.AlgebraicGeometry.Scheme.IsCanonicalFano`.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.lctAdmissibleSet`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.logCanonicalThreshold`,
  `TauCeti.AlgebraicGeometry.exists_isGreatest_of_wellFoundedGT`,
  `TauCeti.AlgebraicGeometry.hyperstandardSet`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.IsRNumericallyTrivial`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsMonotonicComplement`.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory Polynomial TopologicalSpace
open scoped TensorProduct
universe u
namespace TauCeti.AlgebraicGeometry
noncomputable section

/-! ### Part 1: Pullback Helpers and Full MMP Singularity Hierarchy -/
namespace SchemeRealWeilDivisor
section PullbackHelpers
open TauCeti.AlgebraicGeometry.Scheme (CartierDivisor RealCartierDivisor)

private lemma exists_fin_sum_tmul {X : Scheme.{u}} [IsIntegral X] (C : RealCartierDivisor X) :
    ∃ (n : ℕ) (r : Fin n → ℝ) (E : Fin n → CartierDivisor X), C = ∑ i, r i ⊗ₜ[ℤ] E i := by
  induction C using TensorProduct.inductionOn with
  | tmul a e => exact ⟨1, fun _ ↦ a, fun _ ↦ e, by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨n₁, r₁, E₁, rfl⟩ := h₁; obtain ⟨n₂, r₂, E₂, rfl⟩ := h₂
    exact ⟨n₁ + n₂, Fin.addCases r₁ r₂, Fin.addCases E₁ E₂, by
      rw [Fin.sum_univ_add]; simp only [Fin.addCases_left, Fin.addCases_right]⟩

private lemma cartierDivisor_isEffective_toWeilDivisor_nonneg {Z : Scheme.{u}} [IsIntegral Z]
    [IsNoetherian Z] {C : CartierDivisor Z} (hC : C.IsEffective) : 0 ≤ C.toWeilDivisor := fun z ↦ by
  obtain ⟨g, hg, c, hc⟩ := CartierDivisor.isEffective_iff_exists.mp hC z.1
  obtain ⟨U, hzU, hU⟩ := CartierDivisor.isLocalEquationAt_iff.mp hg
  have : Nonempty U := ⟨⟨z.1, hzU⟩⟩; change (0 : ℤ) ≤ WeilDivisor.coeff C.toWeilDivisor z
  rw [CartierDivisor.coeff_toWeilDivisor_eq_ord C z hzU g hU, ← hc]
  exact Scheme.ord_algebraMap_stalk_nonneg z.2 specializes_rfl c

private lemma rat_cone_implies_real_cone {n : ℕ} {ι : Type*} (S : Finset ι)
    (a : ι → Fin n → ℤ) (b : Fin n → ℤ)
    (hq : ∀ q : Fin n → ℚ, (∀ x ∈ S, 0 ≤ ∑ i, q i * (a x i : ℚ)) → 0 ≤ ∑ i, q i * (b i : ℚ))
    {r : Fin n → ℝ} (hr : ∀ x ∈ S, 0 ≤ ∑ i, r i * (a x i : ℝ)) :
    0 ≤ ∑ i, r i * (b i : ℝ) := by
  classical
  let W : Submodule ℚ ℝ := Submodule.span ℚ (Set.range r)
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range r)
  let d := Module.finrank ℚ W; let B : Module.Basis (Fin d) ℚ W := Module.finBasis ℚ W
  let c : Fin n → Fin d → ℚ := fun i l ↦ B.repr ⟨r i, Submodule.subset_span ⟨i, rfl⟩⟩ l
  let t₀ : Fin d → ℝ := fun l ↦ (B l : ℝ)
  have hr_eq : ∀ i, r i = ∑ l, (c i l : ℝ) * t₀ l := fun i ↦ by
    have h := congrArg Subtype.val (B.sum_repr ⟨r i, Submodule.subset_span ⟨i, rfl⟩⟩)
    rw [Submodule.coe_sum] at h; simpa [Submodule.coe_smul, Rat.smul_def, c, t₀] using h.symm
  have hzero : ∀ x ∈ S, ∑ i, r i * (a x i : ℝ) = 0 → ∀ l, ∑ i, c i l * (a x i : ℚ) = 0 :=
    fun x _ hx0 l ↦ Fintype.linearIndependent_iff.mp B.linearIndependent
      (fun l' ↦ ∑ i, c i l' * (a x i : ℚ)) (Subtype.ext <| by
        simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, Rat.smul_def]
        have h1 : ∑ l', (↑(∑ i, c i l' * (a x i : ℚ)) : ℝ) * (B l' : ℝ) =
            ∑ i, (∑ l', (c i l' : ℝ) * t₀ l') * (a x i : ℝ) := by
          simp_rw [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l' _ ↦ by simp [t₀]; ring
        rw [h1]; simpa only [← hr_eq] using hx0) l
  by_contra hneg; push Not at hneg
  let Spos := S.filter fun x ↦ 0 < ∑ i, r i * (a x i : ℝ)
  let fb : (Fin d → ℝ) → ℝ := fun t ↦ ∑ i, (∑ l, (c i l : ℝ) * t l) * (b i : ℝ)
  let fa : ι → (Fin d → ℝ) → ℝ := fun x t ↦ ∑ i, (∑ l, (c i l : ℝ) * t l) * (a x i : ℝ)
  let U : Set (Fin d → ℝ) := { t | fb t < 0 } ∩ ⋂ x ∈ Spos, { t | 0 < fa x t }
  have hU_open : IsOpen U := (isOpen_lt (by fun_prop) continuous_const).inter
    (Spos.finite_toSet.isOpen_biInter fun x _ ↦ isOpen_lt continuous_const (by fun_prop))
  have ht₀U : t₀ ∈ U := ⟨by change fb t₀ < 0; simpa [fb, ← hr_eq] using hneg, by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact fun x hx ↦ by simpa [fa, ← hr_eq] using (Finset.mem_filter.mp hx).2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open t₀ ht₀U
  have hq_ex : ∀ l : Fin d, ∃ q : ℚ, |(q : ℝ) - t₀ l| < ε := fun l ↦ by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (sub_lt_self (t₀ l) hε)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose qt hqt_dist using hq_ex
  have hqtU : (fun l ↦ (qt l : ℝ)) ∈ U := hball (Metric.mem_ball.mpr <|
    (dist_pi_lt_iff hε).mpr fun l ↦ by rw [Real.dist_eq]; exact hqt_dist l)
  let q : Fin n → ℚ := fun i ↦ ∑ l, c i l * qt l
  have hq_nonneg : ∀ x ∈ S, 0 ≤ ∑ i, q i * (a x i : ℚ) := fun x hx ↦ by
    rcases (hr x hx).eq_or_lt with hx0 | hxpos
    · suffices ∑ i, q i * (a x i : ℚ) = 0 from this.ge
      rw [show ∑ i, (∑ l, c i l * qt l) * (a x i : ℚ) = ∑ l, (∑ i, c i l * (a x i : ℚ)) * qt l by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [hzero x hx hx0.symm l, zero_mul]
    · have hgt : 0 < fa x (fun l ↦ (qt l : ℝ)) :=
        Set.mem_iInter₂.mp hqtU.2 x (Finset.mem_filter.mpr ⟨hx, hxpos⟩)
      exact_mod_cast ((show ((∑ i, q i * (a x i : ℚ) : ℚ) : ℝ) = fa x (fun l ↦ (qt l : ℝ)) by
        simp [q, fa]) ▸ hgt).le
  have hqb : (0 : ℝ) ≤ fb (fun l ↦ (qt l : ℝ)) := by
    rw [show fb (fun l ↦ (qt l : ℝ)) = ((∑ i, q i * (b i : ℚ) : ℚ) : ℝ) by simp [q, fb]]
    exact_mod_cast hq q hq_nonneg
  linarith [show fb (fun l ↦ (qt l : ℝ)) < 0 from hqtU.1]

variable {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsIntegral Y] [IsNoetherian Y]

private lemma ord_functionFieldMap_of_notMem_exceptionalLocus (f : Y ⟶ X) [IsBirational f]
    (g : X.functionField) {y : Y} (hy : y ∉ f.exceptionalLocus) :
    Y.ord (f.functionFieldMap g) y = X.ord g (f y) := by
  have hfyW : f y ∈ f.maxIsoOpen := not_not.mp (f.mem_exceptionalLocus_iff.not.mp hy)
  have : Nonempty f.maxIsoOpen := ⟨⟨f y, hfyW⟩⟩
  have : Nonempty (f ⁻¹ᵁ f.maxIsoOpen) := ⟨⟨y, hfyW⟩⟩
  have : IsDominant f.maxIsoOpen.ι :=
    ⟨f.maxIsoOpen.ι.isOpenEmbedding.isOpen_range.dense ⟨f y, ⟨⟨f y, hfyW⟩, rfl⟩⟩⟩
  have : IsDominant (f ⁻¹ᵁ f.maxIsoOpen).ι :=
    ⟨(f ⁻¹ᵁ f.maxIsoOpen).ι.isOpenEmbedding.isOpen_range.dense ⟨y, ⟨⟨y, hfyW⟩, rfl⟩⟩⟩
  have : IsIso (f ∣_ f.maxIsoOpen) := f.isIso_morphismRestrict_maxIsoOpen
  have : IsDominant (f ∣_ f.maxIsoOpen) := ⟨(f ∣_ f.maxIsoOpen).homeomorph.surjective.denseRange⟩
  let y' : (f ⁻¹ᵁ f.maxIsoOpen).toScheme := ⟨y, hfyW⟩
  have hpt : f.maxIsoOpen.ι ((f ∣_ f.maxIsoOpen) y') = f y := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]; rfl
  have hff : f.maxIsoOpen.ι.functionFieldMap ≫ (f ∣_ f.maxIsoOpen).functionFieldMap =
      f.functionFieldMap ≫ (f ⁻¹ᵁ f.maxIsoOpen).ι.functionFieldMap := by
    rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp,
      Scheme.Hom.eq_functionFieldMap_iff, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk,
      morphismRestrict_ι]
  have h2 : (f ⁻¹ᵁ f.maxIsoOpen).ι.functionFieldMap (f.functionFieldMap g) =
      (f ∣_ f.maxIsoOpen).functionFieldMap (f.maxIsoOpen.ι.functionFieldMap g) := by
    simpa only [CommRingCat.comp_apply] using congrArg (fun φ ↦ φ g) hff.symm
  have hy_eq : (f ⁻¹ᵁ f.maxIsoOpen).ι y' = y := rfl
  rw [← hy_eq, ← Scheme.ord_functionFieldMap (f ⁻¹ᵁ f.maxIsoOpen).ι (f.functionFieldMap g) y', h2,
    Scheme.ord_functionFieldMap (f ∣_ f.maxIsoOpen) (f.maxIsoOpen.ι.functionFieldMap g) y',
    Scheme.ord_functionFieldMap f.maxIsoOpen.ι g ((f ∣_ f.maxIsoOpen) y'), hpt, hy_eq]

private lemma pullback_cartier_apply_of_notMem_exceptionalLocus (f : Y ⟶ X) [IsBirational f]
    (C : CartierDivisor X) {y : CodimensionOnePoint Y} (hy : (y : Y) ∉ f.exceptionalLocus)
    {x : CodimensionOnePoint X} (hfx : f (y : Y) = (x : X)) :
    (CartierDivisor.pullback f C).toWeilDivisor y = C.toWeilDivisor x := by
  obtain ⟨g, hg⟩ := C.exists_isLocalEquationAt (f y.1)
  obtain ⟨U, hyU, hU⟩ := CartierDivisor.isLocalEquationAt_iff.mp hg
  obtain ⟨V, hyV, hV⟩ := CartierDivisor.isLocalEquationAt_iff.mp (hg.pullback f)
  have : Nonempty U := ⟨⟨f y.1, hyU⟩⟩; have : Nonempty V := ⟨⟨y.1, hyV⟩⟩
  change WeilDivisor.coeff _ y = WeilDivisor.coeff _ x
  rw [CartierDivisor.coeff_toWeilDivisor_eq_ord _ y hyV _ hV,
    CartierDivisor.coeff_toWeilDivisor_eq_ord _ x (hfx ▸ hyU) _ hU, ← hfx]
  exact ord_functionFieldMap_of_notMem_exceptionalLocus f (g : X.functionField) hy

variable [IsNormalScheme X]

/-- Outside `f.exceptionalLocus` of a birational morphism `f : Y ⟶ X`, dominant pullback of any
`ℝ`-Cartier divisor `D` satisfies `pullbackRCartier f D hD y = D x` whenever `f y = x`. -/
theorem pullbackRCartier_apply_of_notMem_exceptionalLocus (f : Y ⟶ X) [IsBirational f]
    {D : SchemeRealWeilDivisor X} (hD : IsRCartier D) {y : CodimensionOnePoint Y}
    (hy : (y : Y) ∉ f.exceptionalLocus) {x : CodimensionOnePoint X}
    (hfx : f (y : Y) = (x : X)) : pullbackRCartier f D hD y = D x := by
  obtain ⟨C, hC⟩ := hD; rw [pullbackRCartier_eq_of_eq f ⟨C, hC⟩ hC, ← hC]; clear hC
  induction C using TensorProduct.inductionOn with
  | tmul r C₀ =>
    rw [RealCartierDivisor.pullback_tmul, RealCartierDivisor.toSchemeRealWeilDivisor_tmul,
      RealCartierDivisor.toSchemeRealWeilDivisor_tmul, Finsupp.coe_smul, Finsupp.coe_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, WeilDivisor.toRealWeilDivisor_apply,
      WeilDivisor.toRealWeilDivisor_apply,
      pullback_cartier_apply_of_notMem_exceptionalLocus f C₀ hy hfx]
  | add C₁ C₂ h₁ h₂ => simp only [map_add, Finsupp.coe_add, Pi.add_apply, h₁, h₂]

/-- Dominant pullback of an effective `ℝ`-Cartier divisor on a normal Noetherian integral scheme
is effective. -/
theorem pullbackRCartier_nonneg (f : Y ⟶ X) [IsDominant f] {D : SchemeRealWeilDivisor X}
    (hD : IsRCartier D) (hD0 : 0 ≤ D) : 0 ≤ pullbackRCartier f D hD := by
  classical
  obtain ⟨C, hC⟩ := hD; obtain ⟨n, r, E, rfl⟩ := exists_fin_sum_tmul C
  rw [pullbackRCartier_eq_of_eq f ⟨_, hC⟩ hC]; intro y
  let S : Finset (CodimensionOnePoint X) := Finset.univ.biUnion fun i ↦ (E i).toWeilDivisor.support
  let a : CodimensionOnePoint X → Fin n → ℤ := fun x i ↦ (E i).toWeilDivisor x
  let b : Fin n → ℤ := fun i ↦ (CartierDivisor.pullback f (E i)).toWeilDivisor y
  have hD_eval : ∀ x, D x = ∑ i, r i * (a x i : ℝ) := fun x ↦ by
    rw [← hC, map_sum, Finset.sum_apply']
    simp [RealCartierDivisor.toSchemeRealWeilDivisor_tmul, WeilDivisor.toRealWeilDivisor_apply, a]
  rw [map_sum, map_sum, Finset.sum_apply']
  simp only [RealCartierDivisor.pullback_tmul, RealCartierDivisor.toSchemeRealWeilDivisor_tmul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, WeilDivisor.toRealWeilDivisor_apply]
  refine rat_cone_implies_real_cone S a b (fun q hqS ↦ ?_) (fun x _ ↦ hD_eval x ▸ hD0 x)
  let N : ℕ := ∏ i : Fin n, (q i).den
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ (q i).pos)
  let z : Fin n → ℤ := fun i ↦ (q i).num * (N / (q i).den : ℕ)
  have hsum_eq : ∀ v : Fin n → ℤ, (N : ℚ) * ∑ i, q i * (v i : ℚ) = ((∑ i, z i * v i : ℤ) : ℚ) :=
    fun v ↦ by
      push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiv : ((N / (q i).den : ℕ) : ℚ) = (N : ℚ) / ((q i).den : ℚ) := by
        rw [eq_div_iff (Nat.cast_ne_zero.mpr (q i).den_nz)]
        exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      have hz : (z i : ℚ) = (N : ℚ) * q i := by
        simp only [z, Int.cast_mul, Int.cast_natCast, hdiv]
        rw [mul_div_assoc', mul_comm ((q i).num : ℚ), mul_div_assoc, Rat.num_div_den]
      rw [hz]; ring
  let C_int : CartierDivisor X := ∑ i, z i • E i
  have hC_int_nonneg : 0 ≤ C_int.toWeilDivisor := fun x ↦ by
    have hval : C_int.toWeilDivisor x = ∑ i, z i * a x i := by
      rw [← CartierDivisor.toWeilDivisorHom_apply, map_sum, Finset.sum_apply']
      simp [map_zsmul, CartierDivisor.toWeilDivisorHom_apply, a]
    rw [hval]; suffices (0 : ℚ) ≤ ((∑ i, z i * a x i : ℤ) : ℚ) by exact_mod_cast this
    rw [← hsum_eq (a x)]; refine mul_nonneg hN_pos.le ?_
    by_cases hxS : x ∈ S
    · exact hqS x hxS
    · have h0 : ∀ i, a x i = 0 := fun i ↦ Finsupp.notMem_support_iff.mp fun hi ↦
        hxS (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
      simp [h0]
  have hpb_nonneg : (0 : ℤ) ≤ (CartierDivisor.pullback f C_int).toWeilDivisor y :=
    cartierDivisor_isEffective_toWeilDivisor_nonneg
      (((CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme C_int).mpr
        hC_int_nonneg).pullback f) y
  have hpb_val : (CartierDivisor.pullback f C_int).toWeilDivisor y = ∑ i, z i * b i := by
    rw [← CartierDivisor.toWeilDivisorHom_apply, map_sum, map_sum, Finset.sum_apply']
    simp [map_zsmul, CartierDivisor.toWeilDivisorHom_apply, b]
  exact nonneg_of_mul_nonneg_right
    (by rw [hsum_eq b]; exact_mod_cast hpb_val ▸ hpb_nonneg) hN_pos
end PullbackHelpers
end SchemeRealWeilDivisor

namespace SchemeWeilDivisor
section SingularityHierarchy
open SchemeRealWeilDivisor

variable (k : Type u) [Field k] {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
  [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- Along a compatible birational morphism `f : Y ⟶ X`, `logDiscrepancy` at any non-exceptional
`y ∉ f.exceptionalLocus` equals `1 - Δ x` for `x = f y`. -/
theorem logDiscrepancy_of_notMem_exceptionalLocus {K_X : SchemeWeilDivisor X}
    {Δ : SchemeRealWeilDivisor X} {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of k))]
    [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (f : Y ⟶ X) [IsBirational f] {K_Y : SchemeWeilDivisor Y}
    (hcomp : IsCompatibleCanonicalDivisor k f K_X K_Y)
    (hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ))
    {y : CodimensionOnePoint Y} (hy : (y : Y) ∉ f.exceptionalLocus) :
    ∃ x : CodimensionOnePoint X, f (y : Y) = (x : X) ∧
      logDiscrepancy f K_X Δ hRC K_Y y = 1 - Δ x := by
  obtain ⟨x, hfx, hKeq⟩ := hcomp.2.2 y hy
  exact ⟨x, hfx, by
    rw [logDiscrepancy_def, Finsupp.coe_sub, Pi.sub_apply,
      pullbackRCartier_apply_of_notMem_exceptionalLocus f hRC hy hfx, Finsupp.coe_add, Pi.add_apply,
      WeilDivisor.toRealWeilDivisor_apply, WeilDivisor.toRealWeilDivisor_apply, hKeq]; ring⟩

section HierarchyDefs
variable (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
/-- Universal condition `P (logDiscrepancy f K_X Δ hRC K_Y y)` over all exceptional divisors
`y ∈ f.exceptionalLocus` on all compatible `k`-modifications `f : Y ⟶ X`. -/
def ForallExceptionalLogDiscrepancy (hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ))
    (P : ℝ → Prop) : Prop :=
  ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
    [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
    IsCompatibleCanonicalDivisor k f K_X K_Y → ∀ y : CodimensionOnePoint Y,
      (y : Y) ∈ f.exceptionalLocus → P (logDiscrepancy f K_X Δ hRC K_Y y)
/-- Definitional unfolding of `SchemeWeilDivisor.ForallExceptionalLogDiscrepancy`. -/
theorem forallExceptionalLogDiscrepancy_def
    (hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ)) (P : ℝ → Prop) :
    ForallExceptionalLogDiscrepancy k K_X Δ hRC P =
      ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
        [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
        [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
        IsCompatibleCanonicalDivisor k f K_X K_Y → ∀ y : CodimensionOnePoint Y,
          (y : Y) ∈ f.exceptionalLocus → P (logDiscrepancy f K_X Δ hRC K_Y y) := rfl

/-- Characterization of `SchemeWeilDivisor.ForallExceptionalLogDiscrepancy`. -/
theorem forallExceptionalLogDiscrepancy_iff
    (hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ)) (P : ℝ → Prop) :
    ForallExceptionalLogDiscrepancy k K_X Δ hRC P ↔
      ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
        [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
        [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
        IsCompatibleCanonicalDivisor k f K_X K_Y → ∀ y : CodimensionOnePoint Y,
          (y : Y) ∈ f.exceptionalLocus → P (logDiscrepancy f K_X Δ hRC K_Y y) := Iff.rfl

/-- `(X, Δ)` is **terminal** if `K_X` is canonical, `0 ≤ Δ`, `∀ x, Δ x < 1`, `K_X + Δ` is
`ℝ`-Cartier, and every exceptional divisor over `X` has log discrepancy `> 1`. -/
def IsTerminal : Prop := K_X.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧ (∀ x : CodimensionOnePoint X, Δ x < 1) ∧
  ∃ hRC, ForallExceptionalLogDiscrepancy k K_X Δ hRC (1 < ·)

/-- Definitional unfolding of `SchemeWeilDivisor.IsTerminal`. -/
theorem isTerminal_def : IsTerminal k K_X Δ = (K_X.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
    (∀ x : CodimensionOnePoint X, Δ x < 1) ∧
    ∃ hRC, ForallExceptionalLogDiscrepancy k K_X Δ hRC (1 < ·)) := rfl

/-- `(X, Δ)` is **canonical** if `K_X` is canonical, `0 ≤ Δ`, `∀ x, Δ x ≤ 1`, `K_X + Δ` is
`ℝ`-Cartier, and every exceptional divisor over `X` has log discrepancy `≥ 1`. -/
def IsCanonical : Prop := K_X.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
  (∀ x : CodimensionOnePoint X, Δ x ≤ 1) ∧
  ∃ hRC, ForallExceptionalLogDiscrepancy k K_X Δ hRC (1 ≤ ·)

/-- Definitional unfolding of `SchemeWeilDivisor.IsCanonical`. -/
theorem isCanonical_def : IsCanonical k K_X Δ = (K_X.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
    (∀ x : CodimensionOnePoint X, Δ x ≤ 1) ∧
    ∃ hRC, ForallExceptionalLogDiscrepancy k K_X Δ hRC (1 ≤ ·)) := rfl

/-- `(X, Δ)` is **purely log terminal (plt)** if `K_X` is canonical, `0 ≤ Δ`, `∀ x, Δ x ≤ 1`,
`K_X + Δ` is `ℝ`-Cartier, and every exceptional divisor has log discrepancy `> 0`. -/
def IsPlt : Prop := K_X.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧ (∀ x : CodimensionOnePoint X, Δ x ≤ 1) ∧
  ∃ hRC, ForallExceptionalLogDiscrepancy k K_X Δ hRC (0 < ·)

/-- Definitional unfolding of `SchemeWeilDivisor.IsPlt`. -/
theorem isPlt_def : IsPlt k K_X Δ = (K_X.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
    (∀ x : CodimensionOnePoint X, Δ x ≤ 1) ∧
    ∃ hRC, ForallExceptionalLogDiscrepancy k K_X Δ hRC (0 < ·)) := rfl

/-- `(X, Δ)` is **divisorial log terminal (dlt)** (Kollár–Mori Def. 2.37) if it is lc and admits
a smooth open `U ⊆ X` where `Supp(Δ)|_U` is normal crossings and every exceptional divisor centered
outside `U` has log discrepancy `> 0`. -/
def IsDlt : Prop := IsLogCanonical k K_X Δ ∧ ∃ U : X.Opens,
  let _ : Scheme.Over U.toScheme (Spec (.of k)) := ⟨U.ι ≫ (X ↘ Spec (.of k))⟩
  Smooth (U.toScheme ↘ Spec (.of k)) ∧ (∃ D_I : U.toScheme.IdealSheafData,
    D_I.IsNormalCrossings k ∧ (D_I.support : Set U.toScheme) =
      { u : U.toScheme | ∃ x : CodimensionOnePoint X, Δ x ≠ 0 ∧ x.1 ⤳ U.ι u }) ∧
  ∃ hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ),
    ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
      [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
      [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
      IsCompatibleCanonicalDivisor k f K_X K_Y → ∀ y : CodimensionOnePoint Y,
        (y : Y) ∈ f.exceptionalLocus → f (y : Y) ∉ U → 0 < logDiscrepancy f K_X Δ hRC K_Y y

/-- Definitional unfolding of `SchemeWeilDivisor.IsDlt`. -/
theorem isDlt_def : IsDlt k K_X Δ = (IsLogCanonical k K_X Δ ∧ ∃ U : X.Opens,
    let _ : Scheme.Over U.toScheme (Spec (.of k)) := ⟨U.ι ≫ (X ↘ Spec (.of k))⟩
    Smooth (U.toScheme ↘ Spec (.of k)) ∧ (∃ D_I : U.toScheme.IdealSheafData,
      D_I.IsNormalCrossings k ∧ (D_I.support : Set U.toScheme) =
        { u : U.toScheme | ∃ x : CodimensionOnePoint X, Δ x ≠ 0 ∧ x.1 ⤳ U.ι u }) ∧
    ∃ hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ),
      ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
        [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
        [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
        IsCompatibleCanonicalDivisor k f K_X K_Y → ∀ y : CodimensionOnePoint Y,
          (y : Y) ∈ f.exceptionalLocus → f (y : Y) ∉ U → 0 < logDiscrepancy f K_X Δ hRC K_Y y) :=
  rfl
end HierarchyDefs

variable {K_X : SchemeWeilDivisor X} {Δ : SchemeRealWeilDivisor X}
/-- Monotonicity of `ForallExceptionalLogDiscrepancy` in `P`. -/
theorem ForallExceptionalLogDiscrepancy.mono {hRC} {P Q : ℝ → Prop}
    (h : ForallExceptionalLogDiscrepancy k K_X Δ hRC P) (hPQ : ∀ a, P a → Q a) :
    ForallExceptionalLogDiscrepancy k K_X Δ hRC Q :=
  fun Y _ _ _ _ _ f _ _ K_Y hc y hy ↦ hPQ _ (h Y f K_Y hc y hy)
/-- Restricting `ForallLogDiscrepancy` to exceptional divisors. -/
theorem ForallLogDiscrepancy.toExceptional {hRC} {P : ℝ → Prop}
    (h : ForallLogDiscrepancy k K_X Δ hRC P) : ForallExceptionalLogDiscrepancy k K_X Δ hRC P :=
  fun Y _ _ _ _ _ f _ _ K_Y hc y _ ↦ h Y f K_Y hc y

private lemma forallLogDiscrepancy_of_exceptional {hRC} {P : ℝ → Prop}
    (hB : ∀ x : CodimensionOnePoint X, P (1 - Δ x))
    (hE : ForallExceptionalLogDiscrepancy k K_X Δ hRC P) : ForallLogDiscrepancy k K_X Δ hRC P :=
  fun Y _ _ _ _ _ f _ _ K_Y hc y ↦ by
    by_cases hy : (y : Y) ∈ f.exceptionalLocus
    · exact hE Y f K_Y hc y hy
    · obtain ⟨x, _, hEq⟩ := logDiscrepancy_of_notMem_exceptionalLocus k f hc hRC hy
      exact hEq ▸ hB x

/-- Characterization of terminal log pairs. -/
@[grind =] theorem isTerminal_iff : IsTerminal k K_X Δ ↔ K_X.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
    (∀ x : CodimensionOnePoint X, Δ x < 1) ∧
    ∃ hRC, ForallExceptionalLogDiscrepancy k K_X Δ hRC (1 < ·) := Iff.rfl
/-- Every terminal pair has an `ℝ`-Cartier log canonical divisor. -/
theorem IsTerminal.isRCartier (h : IsTerminal k K_X Δ) :
    IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ) := h.2.2.2.choose
/-- Characterization of canonical log pairs. -/
@[grind =] theorem isCanonical_iff : IsCanonical k K_X Δ ↔ K_X.IsCanonicalDivisor k ∧
    0 ≤ Δ ∧ (∀ x : CodimensionOnePoint X, Δ x ≤ 1) ∧
    ∃ hRC, ForallExceptionalLogDiscrepancy k K_X Δ hRC (1 ≤ ·) := Iff.rfl
/-- Every canonical pair has an `ℝ`-Cartier log canonical divisor. -/
theorem IsCanonical.isRCartier (h : IsCanonical k K_X Δ) :
    IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ) := h.2.2.2.choose
/-- Characterization of purely log terminal (plt) log pairs. -/
@[grind =] theorem isPlt_iff : IsPlt k K_X Δ ↔ K_X.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
    (∀ x : CodimensionOnePoint X, Δ x ≤ 1) ∧
    ∃ hRC, ForallExceptionalLogDiscrepancy k K_X Δ hRC (0 < ·) := Iff.rfl
/-- Every plt pair has an `ℝ`-Cartier log canonical divisor. -/
theorem IsPlt.isRCartier (h : IsPlt k K_X Δ) :
    IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ) := h.2.2.2.choose
/-- Characterization of divisorial log terminal (dlt) log pairs. -/
@[grind =] theorem isDlt_iff : IsDlt k K_X Δ ↔ IsLogCanonical k K_X Δ ∧ ∃ U : X.Opens,
    let _ : Scheme.Over U.toScheme (Spec (.of k)) := ⟨U.ι ≫ (X ↘ Spec (.of k))⟩
    Smooth (U.toScheme ↘ Spec (.of k)) ∧ (∃ D_I : U.toScheme.IdealSheafData,
      D_I.IsNormalCrossings k ∧ (D_I.support : Set U.toScheme) =
        { u : U.toScheme | ∃ x : CodimensionOnePoint X, Δ x ≠ 0 ∧ x.1 ⤳ U.ι u }) ∧
    ∃ hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ),
      ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
        [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
        [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
        IsCompatibleCanonicalDivisor k f K_X K_Y → ∀ y : CodimensionOnePoint Y,
          (y : Y) ∈ f.exceptionalLocus → f (y : Y) ∉ U → 0 < logDiscrepancy f K_X Δ hRC K_Y y :=
  Iff.rfl
/-- Every dlt pair has an `ℝ`-Cartier log canonical divisor. -/
theorem IsDlt.isRCartier (h : IsDlt k K_X Δ) :
    IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ) := h.1.isRCartier k
/-- Every terminal pair is canonical. -/
theorem IsTerminal.isCanonical (h : IsTerminal k K_X Δ) : IsCanonical k K_X Δ :=
  ⟨h.1, h.2.1, fun x ↦ (h.2.2.1 x).le, h.2.2.2.choose, h.2.2.2.choose_spec.mono k fun _ ↦ le_of_lt⟩
/-- Every terminal pair with zero boundary is `1`-log canonical. -/
theorem IsTerminal.isEpsLogCanonical_one_of_zero (h : IsTerminal k K_X 0) :
    IsEpsLogCanonical k 1 K_X 0 :=
  ⟨h.1, h.2.1, h.2.2.2.choose, forallLogDiscrepancy_of_exceptional k (fun _ ↦ by simp)
    (h.2.2.2.choose_spec.mono k fun _ ↦ le_of_lt)⟩
/-- Every canonical pair with zero boundary is `1`-log canonical. -/
theorem IsCanonical.isEpsLogCanonical_one_of_zero (h : IsCanonical k K_X 0) :
    IsEpsLogCanonical k 1 K_X 0 :=
  ⟨h.1, h.2.1, h.2.2.2.choose, forallLogDiscrepancy_of_exceptional k (fun _ ↦ by simp)
    h.2.2.2.choose_spec⟩
/-- Every terminal pair is Kawamata log terminal (klt). -/
theorem IsTerminal.isKlt (h : IsTerminal k K_X Δ) : IsKlt k K_X Δ :=
  ⟨h.1, h.2.1, h.2.2.2.choose, forallLogDiscrepancy_of_exceptional k
    (fun x ↦ sub_pos.mpr (h.2.2.1 x)) (h.2.2.2.choose_spec.mono k fun _ ha ↦ zero_lt_one.trans ha)⟩
/-- Every terminal pair with zero boundary is klt. -/
theorem IsTerminal.isKlt_of_zero (h : IsTerminal k K_X 0) : IsKlt k K_X 0 := h.isKlt k
/-- Every canonical pair with zero boundary is klt. -/
theorem IsCanonical.isKlt_of_zero (h : IsCanonical k K_X 0) : IsKlt k K_X 0 :=
  (h.isEpsLogCanonical_one_of_zero k).isKlt_of_pos k zero_lt_one
/-- Every klt pair is purely log terminal (plt). -/
theorem IsKlt.isPlt (h : IsKlt k K_X Δ) : IsPlt k K_X Δ :=
  ⟨h.1, h.2.1, fun x ↦ (h.coeff_lt_one k x).le, h.2.2.choose, h.2.2.choose_spec.toExceptional k⟩
/-- Every plt pair is log canonical. -/
theorem IsPlt.isLogCanonical (h : IsPlt k K_X Δ) : IsLogCanonical k K_X Δ :=
  ⟨h.1, h.2.1, h.2.2.2.choose, forallLogDiscrepancy_of_exceptional k
    (fun x ↦ sub_nonneg.mpr (h.2.2.1 x)) (h.2.2.2.choose_spec.mono k fun _ ↦ le_of_lt)⟩
/-- Every plt pair is dlt, witnessed by the empty open subscheme `⊥ ⊆ X`. -/
theorem IsPlt.isDlt (h : IsPlt k K_X Δ) : IsDlt k K_X Δ := by
  refine ⟨h.isLogCanonical k, ⊥, ?_⟩
  let _ : Scheme.Over (⊥ : X.Opens).toScheme (Spec (.of k)) :=
    ⟨(⊥ : X.Opens).ι ≫ (X ↘ Spec (.of k))⟩
  have hnc : (⊤ : (⊥ : X.Opens).toScheme.IdealSheafData).IsNormalCrossings k :=
    (Scheme.IdealSheafData.isNormalCrossings_iff k ⊤).mpr fun u ↦ u.2.elim
  exact ⟨hnc.smooth_over, ⟨⊤, hnc, by ext u; exact u.2.elim⟩, h.2.2.2.choose,
    fun Y _ _ _ _ _ f _ _ K_Y hc y hy _ ↦ h.2.2.2.choose_spec Y f K_Y hc y hy⟩
/-- Every klt pair is dlt. -/
theorem IsKlt.isDlt (h : IsKlt k K_X Δ) : IsDlt k K_X Δ := (h.isPlt k).isDlt k
/-- Every dlt pair is log canonical. -/
theorem IsDlt.isLogCanonical (h : IsDlt k K_X Δ) : IsLogCanonical k K_X Δ := h.1
/-- `0`-log canonicality is equivalent to log canonicality. -/
theorem isEpsLogCanonical_zero_iff_isLogCanonical :
    IsEpsLogCanonical k 0 K_X Δ ↔ IsLogCanonical k K_X Δ := Iff.rfl
/-- Every terminal pair is plt. -/
theorem IsTerminal.isPlt (h : IsTerminal k K_X Δ) : IsPlt k K_X Δ := (h.isKlt k).isPlt k
/-- Every canonical pair is log canonical. -/
theorem IsCanonical.isLogCanonical (h : IsCanonical k K_X Δ) : IsLogCanonical k K_X Δ :=
  IsPlt.isLogCanonical k ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.choose,
    h.2.2.2.choose_spec.mono k fun _ ha ↦ zero_lt_one.trans_le ha⟩
end SingularityHierarchy
end SchemeWeilDivisor

namespace Scheme
/-- Every smooth Noetherian normal integral `k`-scheme of arbitrary dimension is `ℚ`-factorial. -/
theorem IsQFactorial.of_smooth (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [Smooth (X ↘ Spec (.of k))] : IsQFactorial X := by
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of k))
  have := IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular X
  exact IsQFactorial.of_locallyFactorial

section TerminalCanonicalFano
variable (k : Type u) [Field k] (d : ℕ) (X : Scheme.{u}) [X.Over (Spec (.of k))]
/-- A normal projective `d`-dimensional `k`-variety `X` with `(X, 0)` terminal and `-K_X` ample. -/
def IsTerminalFano : Prop :=
  ∃ (_ : IsIntegral X) (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k),
    X.varietyDim k = d ∧ ∃ K_X : SchemeWeilDivisor X, SchemeWeilDivisor.IsTerminal k K_X 0 ∧
      SchemeRealWeilDivisor.IsRAmple (-WeilDivisor.toRealWeilDivisor K_X)
/-- Definitional unfolding of `Scheme.IsTerminalFano`. -/
theorem isTerminalFano_def : IsTerminalFano k d X = (∃ (_ : IsIntegral X) (_ : IsNormalScheme X)
    (_ : IsNoetherian X) (_ : X.IsProjectiveOver k), X.varietyDim k = d ∧
      ∃ K_X : SchemeWeilDivisor X, SchemeWeilDivisor.IsTerminal k K_X 0 ∧
        SchemeRealWeilDivisor.IsRAmple (-WeilDivisor.toRealWeilDivisor K_X)) := rfl

/-- Characterization of $d$-dimensional terminal Fano varieties over $k$. -/
@[grind =] theorem isTerminalFano_iff : IsTerminalFano k d X ↔ ∃ (_ : IsIntegral X)
    (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k), X.varietyDim k = d ∧
      ∃ K_X : SchemeWeilDivisor X, SchemeWeilDivisor.IsTerminal k K_X 0 ∧
        SchemeRealWeilDivisor.IsRAmple (-WeilDivisor.toRealWeilDivisor K_X) := Iff.rfl

/-- A normal projective `d`-dimensional `k`-variety `X` with `(X, 0)` canonical and `-K_X` ample. -/
def IsCanonicalFano : Prop :=
  ∃ (_ : IsIntegral X) (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k),
    X.varietyDim k = d ∧ ∃ K_X : SchemeWeilDivisor X, SchemeWeilDivisor.IsCanonical k K_X 0 ∧
      SchemeRealWeilDivisor.IsRAmple (-WeilDivisor.toRealWeilDivisor K_X)

/-- Definitional unfolding of `Scheme.IsCanonicalFano`. -/
theorem isCanonicalFano_def : IsCanonicalFano k d X = (∃ (_ : IsIntegral X) (_ : IsNormalScheme X)
    (_ : IsNoetherian X) (_ : X.IsProjectiveOver k), X.varietyDim k = d ∧
      ∃ K_X : SchemeWeilDivisor X, SchemeWeilDivisor.IsCanonical k K_X 0 ∧
        SchemeRealWeilDivisor.IsRAmple (-WeilDivisor.toRealWeilDivisor K_X)) := rfl

/-- Characterization of $d$-dimensional canonical Fano varieties over $k$. -/
@[grind =] theorem isCanonicalFano_iff : IsCanonicalFano k d X ↔ ∃ (_ : IsIntegral X)
    (_ : IsNormalScheme X) (_ : IsNoetherian X) (_ : X.IsProjectiveOver k), X.varietyDim k = d ∧
      ∃ K_X : SchemeWeilDivisor X, SchemeWeilDivisor.IsCanonical k K_X 0 ∧
        SchemeRealWeilDivisor.IsRAmple (-WeilDivisor.toRealWeilDivisor K_X) := Iff.rfl
variable {k d X}
/-- Every terminal Fano variety is a canonical Fano variety. -/
theorem IsTerminalFano.isCanonicalFano (h : IsTerminalFano k d X) : IsCanonicalFano k d X :=
  let ⟨hI, hN, hNoeth, hP, hdim, K_X, hterm, hamp⟩ := h
  ⟨hI, hN, hNoeth, hP, hdim, K_X, hterm.isCanonical k, hamp⟩
/-- Every canonical Fano variety is a `1`-lc Fano variety. -/
theorem IsCanonicalFano.isEpsLcFano_one (h : IsCanonicalFano k d X) :
    PaperLib.AlgebraicGeometry.Birational.Scheme.IsEpsLcFano k d 1 X :=
  let ⟨hI, hN, hNoeth, hP, hdim, K_X, hcan, hamp⟩ := h
  ⟨hI, hN, hNoeth, hP, hdim, K_X, hcan.isEpsLogCanonical_one_of_zero k, hamp⟩
/-- Every canonical Fano variety is a `1`-lc Fano-type variety. -/
theorem IsCanonicalFano.isEpsLcFanoType_one (h : IsCanonicalFano k d X) :
    PaperLib.AlgebraicGeometry.Birational.Scheme.IsEpsLcFanoType k d 1 X :=
  h.isEpsLcFano_one.isEpsLcFanoType
/-- Every terminal Fano variety is a `1`-lc Fano variety. -/
theorem IsTerminalFano.isEpsLcFano_one (h : IsTerminalFano k d X) :
    PaperLib.AlgebraicGeometry.Birational.Scheme.IsEpsLcFano k d 1 X :=
  h.isCanonicalFano.isEpsLcFano_one
/-- Every terminal Fano variety is a `1`-lc Fano-type variety. -/
theorem IsTerminalFano.isEpsLcFanoType_one (h : IsTerminalFano k d X) :
    PaperLib.AlgebraicGeometry.Birational.Scheme.IsEpsLcFanoType k d 1 X :=
  h.isEpsLcFano_one.isEpsLcFanoType
end TerminalCanonicalFano
end Scheme

/-! ### Part 2: Log Canonical Threshold (LCT) standard Lean axioms API -/
namespace SchemeWeilDivisor
section LogCanonicalThreshold
open SchemeRealWeilDivisor
variable {X Y : Scheme.{u}} [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
  [IsIntegral Y] [IsNoetherian Y]

/-- Affine dependence of log discrepancies under `Δ ↦ Δ + t • M`. -/
theorem logDiscrepancy_add_smul (f : Y ⟶ X) [IsDominant f] (K_X : SchemeWeilDivisor X)
    (Δ M : SchemeRealWeilDivisor X) (t : ℝ)
    (hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ)) (hM : IsRCartier M)
    (hRC' : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + (Δ + t • M)))
    (K_Y : SchemeWeilDivisor Y) (y : CodimensionOnePoint Y) :
    logDiscrepancy f K_X (Δ + t • M) hRC' K_Y y =
      logDiscrepancy f K_X Δ hRC K_Y y - t * pullbackRCartier f M hM y := by
  have hpb : pullbackRCartier f (WeilDivisor.toRealWeilDivisor K_X + (Δ + t • M)) hRC' =
      pullbackRCartier f (WeilDivisor.toRealWeilDivisor K_X + Δ) hRC +
        t • pullbackRCartier f M hM := by
    have hC : Scheme.RealCartierDivisor.toSchemeRealWeilDivisor (hRC.choose + t • hM.choose) =
        WeilDivisor.toRealWeilDivisor K_X + (Δ + t • M) := by
      rw [map_add, map_smul, hRC.choose_spec, hM.choose_spec, add_assoc]
    rw [pullbackRCartier_eq_of_eq f hRC' hC, map_add, map_smul, map_add, map_smul]; rfl
  rw [logDiscrepancy_def, logDiscrepancy_def, hpb, Finsupp.coe_sub, Finsupp.coe_sub,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]; ring

variable (k : Type u) [Field k] [Scheme.Over X (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]
section LctDefs
variable (K_X : SchemeWeilDivisor X) (Δ M : SchemeRealWeilDivisor X)
/-- The admissible threshold set `{ t ≥ 0 | IsLogCanonical k K_X (Δ + t • M) }`. -/
def lctAdmissibleSet : Set ℝ := { t : ℝ | 0 ≤ t ∧ IsLogCanonical k K_X (Δ + t • M) }
/-- Definitional unfolding of `SchemeWeilDivisor.lctAdmissibleSet`. -/
theorem lctAdmissibleSet_def :
    lctAdmissibleSet k K_X Δ M = { t : ℝ | 0 ≤ t ∧ IsLogCanonical k K_X (Δ + t • M) } := rfl
/-- The **log canonical threshold** `sSup (lctAdmissibleSet k K_X Δ M)`. -/
def logCanonicalThreshold : ℝ := sSup (lctAdmissibleSet k K_X Δ M)
/-- Definitional unfolding of `SchemeWeilDivisor.logCanonicalThreshold`. -/
theorem logCanonicalThreshold_def :
    logCanonicalThreshold k K_X Δ M = sSup (lctAdmissibleSet k K_X Δ M) := rfl
end LctDefs
variable {K_X : SchemeWeilDivisor X} {Δ Δ₁ Δ₂ M : SchemeRealWeilDivisor X}

/-- Reducing a log canonical boundary by an effective `ℝ`-Cartier divisor preserves lc. -/
theorem IsLogCanonical.of_le (hΔ₁ : 0 ≤ Δ₁) (hle : Δ₁ ≤ Δ₂) (hRC_sub : IsRCartier (Δ₂ - Δ₁))
    (hlc : IsLogCanonical k K_X Δ₂) : IsLogCanonical k K_X Δ₁ := by
  have hRC₁ : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ₁) := by
    rw [show WeilDivisor.toRealWeilDivisor K_X + Δ₁ =
      (WeilDivisor.toRealWeilDivisor K_X + Δ₂) - (Δ₂ - Δ₁) by abel]
    exact Submodule.sub_mem _ (hlc.isRCartier k) hRC_sub
  refine ⟨hlc.1, hΔ₁, hRC₁, fun Y _ _ _ _ _ f _ _ K_Y hc y ↦ ?_⟩
  have h2eq : Δ₁ + (1 : ℝ) • (Δ₂ - Δ₁) = Δ₂ := by simp
  have hRC₂' : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + (Δ₁ + (1 : ℝ) • (Δ₂ - Δ₁))) :=
    h2eq.symm ▸ hlc.isRCartier k
  have hdiscr := logDiscrepancy_add_smul f K_X Δ₁ (Δ₂ - Δ₁) 1 hRC₁ hRC_sub hRC₂' K_Y y
  have hlc_y : 0 ≤ logDiscrepancy f K_X (Δ₁ + (1 : ℝ) • (Δ₂ - Δ₁)) hRC₂' K_Y y :=
    ((show ∀ D₁ D₂ h₁ h₂, D₁ = D₂ →
      logDiscrepancy f K_X D₁ h₁ K_Y y = logDiscrepancy f K_X D₂ h₂ K_Y y by
        rintro _ _ _ _ rfl; rfl) _ _ hRC₂' hlc.2.2.choose h2eq).symm ▸
      hlc.2.2.choose_spec Y f K_Y hc y
  have hpb : (0 : ℝ) ≤ pullbackRCartier f (Δ₂ - Δ₁) hRC_sub y :=
    pullbackRCartier_nonneg f hRC_sub (sub_nonneg.mpr hle) y
  linarith

/-- Membership characterization for `lctAdmissibleSet k K_X Δ M`. -/
@[grind =] theorem mem_lctAdmissibleSet_iff {t : ℝ} :
    t ∈ lctAdmissibleSet k K_X Δ M ↔ 0 ≤ t ∧ IsLogCanonical k K_X (Δ + t • M) := Iff.rfl
/-- If `(X, Δ)` is lc, then `0 ∈ lctAdmissibleSet k K_X Δ M`. -/
theorem zero_mem_lctAdmissibleSet (hlc : IsLogCanonical k K_X Δ) :
    (0 : ℝ) ∈ lctAdmissibleSet k K_X Δ M := ⟨le_rfl, by simpa using hlc⟩
/-- If `(X, Δ)` is lc, then `lctAdmissibleSet k K_X Δ M` is nonempty. -/
theorem lctAdmissibleSet_nonempty (hlc : IsLogCanonical k K_X Δ) :
    (lctAdmissibleSet k K_X Δ M).Nonempty := ⟨0, zero_mem_lctAdmissibleSet k hlc⟩
/-- For any nonzero effective `M ≥ 0`, `lctAdmissibleSet k K_X Δ M` is bounded above. -/
theorem bddAbove_lctAdmissibleSet (hM : 0 ≤ M) (hM_ne : M ≠ 0) :
    BddAbove (lctAdmissibleSet k K_X Δ M) := by
  have hex : ∃ x, M x ≠ 0 := by by_contra h; push Not at h; exact hM_ne (Finsupp.ext h)
  obtain ⟨x, hx⟩ := hex; have hxpos : 0 < M x := lt_of_le_of_ne (hM x) hx.symm
  refine ⟨(1 - Δ x) / M x, fun t ht ↦ ?_⟩
  have hle := ht.2.coeff_le_one_sub k x
  rw [sub_zero, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
  rw [le_div_iff₀ hxpos]; linarith
/-- For lc `(X, Δ)` and nonzero effective `M`, `0 ≤ logCanonicalThreshold k K_X Δ M`. -/
theorem logCanonicalThreshold_nonneg (hlc : IsLogCanonical k K_X Δ) (hM : 0 ≤ M) (hM_ne : M ≠ 0) :
    0 ≤ logCanonicalThreshold k K_X Δ M :=
  le_csSup (bddAbove_lctAdmissibleSet k hM hM_ne) (zero_mem_lctAdmissibleSet k hlc)
/-- Any `t ≥ 0` with `(X, Δ + t • M)` lc satisfies `t ≤ logCanonicalThreshold k K_X Δ M`. -/
theorem le_logCanonicalThreshold_of_isLogCanonical (hM : 0 ≤ M) (hM_ne : M ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) (hlc : IsLogCanonical k K_X (Δ + t • M)) :
    t ≤ logCanonicalThreshold k K_X Δ M :=
  le_csSup (bddAbove_lctAdmissibleSet k hM hM_ne) ⟨ht, hlc⟩
/-- **Supremum attainment**: `(X, Δ + lct(X, Δ; M) • M)` is log canonical. -/
theorem isLogCanonical_add_logCanonicalThreshold (hlc : IsLogCanonical k K_X Δ) (hM : 0 ≤ M)
    (hM_ne : M ≠ 0) (hRC_M : IsRCartier M) :
    IsLogCanonical k K_X (Δ + logCanonicalThreshold k K_X Δ M • M) := by
  set c := logCanonicalThreshold k K_X Δ M
  have hc0 : 0 ≤ c := logCanonicalThreshold_nonneg k hlc hM hM_ne
  have hRC_Δ := hlc.isRCartier k
  have hRC_c : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + (Δ + c • M)) := by
    rw [← add_assoc]; exact hRC_Δ.add (hRC_M.smul c)
  refine ⟨hlc.1, add_nonneg hlc.2.1 (smul_nonneg hc0 hM), hRC_c,
    fun Y _ _ _ _ _ f _ _ K_Y hc y ↦ ?_⟩
  rw [logDiscrepancy_add_smul f K_X Δ M c hRC_Δ hRC_M hRC_c K_Y y]
  set a := logDiscrepancy f K_X Δ hRC_Δ K_Y y; set m := pullbackRCartier f M hRC_M y
  have ha0 : 0 ≤ a := hlc.2.2.choose_spec Y f K_Y hc y
  rcases le_or_gt m 0 with hm | hm
  · nlinarith
  · have hle : c ≤ a / m := csSup_le (lctAdmissibleSet_nonempty k hlc) fun t ht ↦ by
      have hdiscr := ht.2.2.2.choose_spec Y f K_Y hc y
      rw [logDiscrepancy_add_smul f K_X Δ M t hRC_Δ hRC_M (ht.2.isRCartier k) K_Y y] at hdiscr
      rw [le_div_iff₀ hm]; linarith
    linarith [(le_div_iff₀ hm).mp hle]
/-- Ray convexity: for `0 ≤ t ≤ lct(X, Δ; M)`, `(X, Δ + t • M)` is log canonical. -/
theorem isLogCanonical_add_smul_of_le (hlc : IsLogCanonical k K_X Δ) (hM : 0 ≤ M) (hM_ne : M ≠ 0)
    (hRC_M : IsRCartier M) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ logCanonicalThreshold k K_X Δ M) :
    IsLogCanonical k K_X (Δ + t • M) := by
  have hsub : Δ + logCanonicalThreshold k K_X Δ M • M - (Δ + t • M) =
      (logCanonicalThreshold k K_X Δ M - t) • M := by rw [sub_smul]; abel
  exact (isLogCanonical_add_logCanonicalThreshold k hlc hM hM_ne hRC_M).of_le k
    (add_nonneg hlc.2.1 (smul_nonneg ht0 hM))
    (by rw [← sub_nonneg, hsub]; exact smul_nonneg (sub_nonneg.mpr ht) hM) (hsub ▸ hRC_M.smul _)
/-- Closed-interval characterization: `t ∈ [0, lct(X, Δ; M)]` iff `0 ≤ t` and `(X, Δ + t • M)` lc.
-/
theorem mem_Icc_logCanonicalThreshold_iff (hlc : IsLogCanonical k K_X Δ) (hM : 0 ≤ M)
    (hM_ne : M ≠ 0) (hRC_M : IsRCartier M) {t : ℝ} :
    t ∈ Set.Icc 0 (logCanonicalThreshold k K_X Δ M) ↔
      0 ≤ t ∧ IsLogCanonical k K_X (Δ + t • M) :=
  ⟨fun ⟨ht0, ht⟩ ↦ ⟨ht0, isLogCanonical_add_smul_of_le k hlc hM hM_ne hRC_M ht0 ht⟩,
   fun ⟨ht0, hlc_t⟩ ↦ ⟨ht0, le_logCanonicalThreshold_of_isLogCanonical k hM hM_ne ht0 hlc_t⟩⟩

private lemma sSup_mul_image_of_pos (S : Set ℝ) {c : ℝ} (hc : 0 < c) :
    sSup ((fun x ↦ c * x) '' S) = c * sSup S := by
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddAbove S
    · refine le_antisymm (csSup_le (hne.image _) fun _ ⟨x, hx, hEq⟩ ↦
        hEq ▸ mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hc.le) ?_
      rw [← le_div_iff₀' hc]; refine csSup_le hne fun x hx ↦ ?_; rw [le_div_iff₀' hc]
      obtain ⟨B, hB⟩ := hbdd
      exact le_csSup ⟨c * B, fun _ ⟨y, hy, hEq⟩ ↦
        hEq ▸ mul_le_mul_of_nonneg_left (hB hy) hc.le⟩ ⟨x, hx, rfl⟩
    · have hnb : ¬ BddAbove ((fun x ↦ c * x) '' S) := fun ⟨B, hB⟩ ↦ hbdd ⟨B / c, fun x hx ↦ by
        rw [le_div_iff₀' hc]; exact hB ⟨x, hx, rfl⟩⟩
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnb, mul_zero]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty, mul_zero]

/-- Positive homogeneity: for `r > 0`, `lct(X, Δ; r • M) = lct(X, Δ; M) / r`. -/
theorem logCanonicalThreshold_smul_pos {r : ℝ} (hr : 0 < r) :
    logCanonicalThreshold k K_X Δ (r • M) = logCanonicalThreshold k K_X Δ M / r := by
  have hset : lctAdmissibleSet k K_X Δ (r • M) =
      (fun s ↦ r⁻¹ * s) '' lctAdmissibleSet k K_X Δ M := by
    ext t; simp only [mem_lctAdmissibleSet_iff, Set.mem_image]
    refine ⟨fun ⟨ht0, hlc⟩ ↦ ⟨r * t, ⟨mul_nonneg hr.le ht0, by rwa [mul_comm, ← smul_smul]⟩,
      inv_mul_cancel_left₀ hr.ne' t⟩, fun ⟨s, ⟨hs0, hlc⟩, hs⟩ ↦ hs ▸
        ⟨mul_nonneg (inv_nonneg.mpr hr.le) hs0,
          by rwa [smul_smul, mul_comm r⁻¹ s, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]⟩⟩
  rw [logCanonicalThreshold_def, hset, sSup_mul_image_of_pos _ (inv_pos.mpr hr),
    ← logCanonicalThreshold_def, div_eq_inv_mul]
/-- Antitonicity in the boundary: `0 ≤ Δ₁ ≤ Δ₂` with `Δ₂ - Δ₁` `ℝ`-Cartier implies
`lct(X, Δ₂; M) ≤ lct(X, Δ₁; M)`. -/
theorem logCanonicalThreshold_antitone_boundary (hΔ₁ : 0 ≤ Δ₁) (hle : Δ₁ ≤ Δ₂)
    (hRC_sub : IsRCartier (Δ₂ - Δ₁)) (hlc₂ : IsLogCanonical k K_X Δ₂)
    (hM : 0 ≤ M) (hM_ne : M ≠ 0) :
    logCanonicalThreshold k K_X Δ₂ M ≤ logCanonicalThreshold k K_X Δ₁ M :=
  csSup_le_csSup (bddAbove_lctAdmissibleSet k hM hM_ne) (lctAdmissibleSet_nonempty k hlc₂)
    fun t ht ↦ ⟨ht.1, ht.2.of_le k (add_nonneg hΔ₁ (smul_nonneg ht.1 hM))
      (add_le_add hle le_rfl) (by rwa [show (Δ₂ + t • M) - (Δ₁ + t • M) = Δ₂ - Δ₁ by abel])⟩
end LogCanonicalThreshold
end SchemeWeilDivisor

/-! ### Part 3: DCC/ACC Sets, Hyperstandard Sets, Numerical Triviality, & Monotonic Complements -/
section DccAccSets
/-- Every nonempty `s : Set ℝ` satisfying ACC (`WellFoundedGT s`) has a greatest element. -/
theorem exists_isGreatest_of_wellFoundedGT {s : Set ℝ} (hacc : WellFoundedGT s)
    (hne : s.Nonempty) : ∃ m, IsGreatest s m := by
  have : Nonempty s := hne.to_subtype
  obtain ⟨⟨m, hm⟩, _, hmax⟩ := hacc.has_min Set.univ Set.univ_nonempty
  exact ⟨m, hm, fun x hx ↦ by
    by_contra hlt; push Not at hlt; exact hmax ⟨x, hx⟩ (Set.mem_univ _) hlt⟩
/-- The **hyperstandard set** `D(R) = { 1 - r / m ∈ [0, 1] | r ∈ R, 1 ≤ m }`. -/
def hyperstandardSet (R : Set ℚ) : Set ℝ :=
  { x ∈ Set.Icc (0 : ℝ) 1 | ∃ r ∈ R, ∃ m : ℕ, 1 ≤ m ∧ x = 1 - (r : ℝ) / (m : ℝ) }
/-- Definitional unfolding of `hyperstandardSet`. -/
theorem hyperstandardSet_def (R : Set ℚ) : hyperstandardSet R =
    { x ∈ Set.Icc (0 : ℝ) 1 | ∃ r ∈ R, ∃ m : ℕ, 1 ≤ m ∧ x = 1 - (r : ℝ) / (m : ℝ) } := rfl
/-- Membership characterization for `hyperstandardSet R`. -/
@[grind =] theorem mem_hyperstandardSet_iff {R : Set ℚ} {x : ℝ} :
    x ∈ hyperstandardSet R ↔
      x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ r ∈ R, ∃ m : ℕ, 1 ≤ m ∧ x = 1 - (r : ℝ) / (m : ℝ) := Iff.rfl
/-- Every hyperstandard set lies in `[0, 1]`. -/
theorem hyperstandardSet_subset_Icc (R : Set ℚ) : hyperstandardSet R ⊆ Set.Icc (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

private lemma isWF_range_of_monotone {f : ℕ → ℝ} (hf : Monotone f) : Set.IsWF (Set.range f) := by
  classical
  let toNat : Set.range f → ℕ := fun x ↦ Nat.find x.2
  exact Subrelation.wf (r := InvImage (· < ·) toNat) (fun {a b} hab ↦ by
    change toNat a < toNat b; change (a : ℝ) < (b : ℝ) at hab
    rw [← Nat.find_spec a.2, ← Nat.find_spec b.2] at hab
    by_contra hge; exact not_lt_of_ge (hf (Nat.le_of_not_lt hge)) hab)
    (InvImage.wf toNat Nat.lt_wfRel.wf)

/-- For every finite `R : Set ℚ`, `hyperstandardSet R` satisfies DCC (`Set.IsWF`). -/
theorem isWF_hyperstandardSet_of_finite {R : Set ℚ} (hR : R.Finite) :
    Set.IsWF (hyperstandardSet R) := by
  have hR0 : (R ∩ Set.Ici (0 : ℚ)).Finite := hR.inter_of_left _
  refine Set.IsWF.mono ?_ (show hyperstandardSet R ⊆
      ⋃ r ∈ hR0.toFinset, Set.range (fun n : ℕ ↦ 1 - (r : ℝ) / ((n + 1 : ℕ) : ℝ)) from by
    rintro x ⟨⟨_, hx1⟩, r, hrR, m, hm, rfl⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hr0 : (0 : ℚ) ≤ r := by
      have hdiv : (0 : ℝ) ≤ (r : ℝ) / (m : ℝ) := by linarith
      exact_mod_cast ((div_nonneg_iff.mp hdiv).resolve_right fun h ↦ not_lt_of_ge h.2 hm_pos).1
    exact Set.mem_biUnion (hR0.mem_toFinset.mpr ⟨hrR, hr0⟩) ⟨m - 1, by
      dsimp only; rw [Nat.sub_add_cancel hm]⟩)
  suffices ∀ F : Finset ℚ, (∀ r ∈ F, (0 : ℚ) ≤ r) →
      (⋃ r ∈ F, Set.range (fun n : ℕ ↦ 1 - (r : ℝ) / ((n + 1 : ℕ) : ℝ))).IsWF from
    this hR0.toFinset fun r hr ↦ (hR0.mem_toFinset.mp hr).2
  intro F; induction F using Finset.induction_on with
  | empty => intro _; simp
  | @insert r s _ ih =>
    intro hle; rw [Finset.set_biUnion_insert]
    refine Set.IsWF.union (isWF_range_of_monotone fun a b hab ↦ ?_)
      (ih fun x hx ↦ hle x (Finset.mem_insert_of_mem hx))
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hle r (Finset.mem_insert_self r s)
    linarith [div_le_div_of_nonneg_left hr0 (Nat.cast_pos.mpr (Nat.succ_pos a))
      (show ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_le_succ hab)]
/-- Concrete DCC witness: `{ 1 - 1 / n | 1 ≤ n }` is well-founded (`Set.IsWF`). -/
theorem isWF_one_sub_inv_nat : Set.IsWF { x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 - 1 / (n : ℝ) } :=
  (isWF_hyperstandardSet_of_finite (Set.finite_singleton (1 : ℚ))).mono fun _ ⟨n, hn, hEq⟩ ↦ by
    subst hEq; have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast hn)
    have h0 : 0 ≤ 1 / (n : ℝ) := div_nonneg zero_le_one hpos.le
    exact ⟨⟨by linarith, by linarith⟩, 1, Set.mem_singleton 1, n, hn, by simp⟩
/-- Concrete DCC-not-ACC witness: `{ 1 - 1 / n | 1 ≤ n }` fails `WellFoundedGT`. -/
theorem not_wellFoundedGT_one_sub_inv_nat :
    ¬ WellFoundedGT ({ x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 - 1 / (n : ℝ) } : Set ℝ) := fun hacc ↦ by
  obtain ⟨_, ⟨n, hn, rfl⟩, hmax⟩ :=
    exists_isGreatest_of_wellFoundedGT hacc ⟨0, 1, le_rfl, by norm_num⟩
  linarith [hmax ⟨n + 1, Nat.le_add_left 1 n, rfl⟩, one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hn)
    (show (n : ℝ) < ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self n)]
/-- Concrete ACC witness: `{ 1 / n | 1 ≤ n }` satisfies `WellFoundedGT`. -/
theorem wellFoundedGT_inv_nat :
    WellFoundedGT ({ x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ) } : Set ℝ) := by
  classical
  let toNat : ({ x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ) } : Set ℝ) → ℕ := fun x ↦ Nat.find x.2
  exact Subrelation.wf (r := InvImage (· < ·) toNat) (fun {a b} hab ↦ by
    have ha := Nat.find_spec a.2; have hb := Nat.find_spec b.2
    change toNat a < toNat b; change (b : ℝ) < (a : ℝ) at hab; rw [ha.2, hb.2] at hab
    exact_mod_cast (one_div_lt_one_div (Nat.cast_pos.mpr hb.1) (Nat.cast_pos.mpr ha.1)).mp hab)
    (InvImage.wf toNat Nat.lt_wfRel.wf)
/-- Concrete ACC-not-DCC witness: `{ 1 / n | 1 ≤ n }` fails `Set.IsWF`. -/
theorem not_isWF_inv_nat : ¬ Set.IsWF { x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ) } := fun hwf ↦ by
  have hne : ({ x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ) } : Set ℝ).Nonempty :=
    ⟨1, 1, le_rfl, by norm_num⟩
  obtain ⟨n, hn, hmeq⟩ := hwf.min_mem hne
  have hle := hmeq ▸ hwf.min_le hne ⟨n + 1, Nat.le_add_left 1 n, rfl⟩
  linarith [one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hn)
    (show (n : ℝ) < ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.lt_succ_self n)]
end DccAccSets

namespace SchemeRealWeilDivisor
section NumericalTriviality
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
/-- `D` is **`ℝ`-numerically trivial** if both `D` and `-D` are `ℝ`-nef. -/
def IsRNumericallyTrivial (D : SchemeRealWeilDivisor X) : Prop := IsRNef D ∧ IsRNef (-D)
/-- Definitional unfolding of `SchemeRealWeilDivisor.IsRNumericallyTrivial`. -/
theorem isRNumericallyTrivial_def (D : SchemeRealWeilDivisor X) :
    IsRNumericallyTrivial D = (IsRNef D ∧ IsRNef (-D)) := rfl
variable {D D₁ D₂ : SchemeRealWeilDivisor X}
/-- Characterization of $\mathbb{R}$-numerical triviality of an $\mathbb{R}$-Weil divisor. -/
@[grind =] theorem isRNumericallyTrivial_iff :
    IsRNumericallyTrivial D ↔ IsRNef D ∧ IsRNef (-D) := Iff.rfl
/-- Every `ℝ`-numerically trivial divisor is `ℝ`-Cartier. -/
theorem IsRNumericallyTrivial.isRCartier (h : IsRNumericallyTrivial D) : IsRCartier D := h.1.1
/-- The zero divisor is `ℝ`-numerically trivial. -/
@[simp] theorem isRNumericallyTrivial_zero :
    IsRNumericallyTrivial (0 : SchemeRealWeilDivisor X) :=
  ⟨isRNef_zero, by simpa using (isRNef_zero (X := X))⟩
/-- Negation preserves `ℝ`-numerical triviality. -/
theorem IsRNumericallyTrivial.neg (h : IsRNumericallyTrivial D) : IsRNumericallyTrivial (-D) :=
  ⟨h.2, by simpa using h.1⟩
/-- Sums of `ℝ`-numerically trivial divisors are `ℝ`-numerically trivial. -/
theorem IsRNumericallyTrivial.add (h₁ : IsRNumericallyTrivial D₁)
    (h₂ : IsRNumericallyTrivial D₂) : IsRNumericallyTrivial (D₁ + D₂) :=
  ⟨h₁.1.add h₂.1, by rw [neg_add]; exact h₁.2.add h₂.2⟩
/-- Real scalar multiples of `ℝ`-numerically trivial divisors are `ℝ`-numerically trivial. -/
theorem IsRNumericallyTrivial.smul (h : IsRNumericallyTrivial D) (r : ℝ) :
    IsRNumericallyTrivial (r • D) := by
  rcases le_or_gt 0 r with hr | hr
  · exact ⟨h.1.smul hr, by rw [← smul_neg]; exact h.2.smul hr⟩
  · have hr' : 0 ≤ -r := by linarith
    exact ⟨by simpa [neg_smul, smul_neg] using h.2.smul hr', by simpa [neg_smul] using h.1.smul hr'⟩
/-- `ℝ`-numerical triviality is invariant under `ℝ`-linear equivalence. -/
theorem IsRLinearEquiv.isRNumericallyTrivial_iff (h : IsRLinearEquiv D₁ D₂) :
    IsRNumericallyTrivial D₁ ↔ IsRNumericallyTrivial D₂ :=
  and_congr h.isRNef_iff (by simpa [neg_one_smul] using (h.smul (-1)).isRNef_iff)
/-- Every divisor `ℝ`-linearly equivalent to `0` is `ℝ`-numerically trivial. -/
theorem IsRLinearEquiv.isRNumericallyTrivial_of_zero (h : IsRLinearEquiv D 0) :
    IsRNumericallyTrivial D := h.isRNumericallyTrivial_iff.mpr isRNumericallyTrivial_zero
end NumericalTriviality
end SchemeRealWeilDivisor

namespace SchemeWeilDivisor
section MonotonicComplement
open SchemeRealWeilDivisor
variable (k : Type u) [Field k] {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
  [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
section CompDefs
variable (n : ℕ) (K_X : SchemeWeilDivisor X) (B BPlus : SchemeRealWeilDivisor X)
/-- `BPlus ≥ B` is a **monotonic `n`-complement** of `(X, B)` if `1 ≤ n`, `0 ≤ B ≤ BPlus`,
`(X, BPlus)` is lc, and `n • (K_X + BPlus)` comes from a trivial Cartier divisor `C`. -/
def IsMonotonicComplement : Prop :=
  1 ≤ n ∧ 0 ≤ B ∧ B ≤ BPlus ∧ IsLogCanonical k K_X BPlus ∧
    ∃ C : Scheme.CartierDivisor X, WeilDivisor.toRealWeilDivisor C.toWeilDivisor =
      (n : ℝ) • (WeilDivisor.toRealWeilDivisor K_X + BPlus) ∧ C.toLineBundleClass = 1
/-- Definitional unfolding of `SchemeWeilDivisor.IsMonotonicComplement`. -/
theorem isMonotonicComplement_def : IsMonotonicComplement k n K_X B BPlus =
    (1 ≤ n ∧ 0 ≤ B ∧ B ≤ BPlus ∧ IsLogCanonical k K_X BPlus ∧ ∃ C : Scheme.CartierDivisor X,
      WeilDivisor.toRealWeilDivisor C.toWeilDivisor =
        (n : ℝ) • (WeilDivisor.toRealWeilDivisor K_X + BPlus) ∧ C.toLineBundleClass = 1) := rfl
end CompDefs
variable {n : ℕ} {K_X : SchemeWeilDivisor X} {B BPlus : SchemeRealWeilDivisor X}
/-- Characterization of monotonic $n$-complements of a log pair $(X, B)$. -/
@[grind =] theorem isMonotonicComplement_iff : IsMonotonicComplement k n K_X B BPlus ↔
    1 ≤ n ∧ 0 ≤ B ∧ B ≤ BPlus ∧ IsLogCanonical k K_X BPlus ∧ ∃ C : Scheme.CartierDivisor X,
      WeilDivisor.toRealWeilDivisor C.toWeilDivisor =
        (n : ℝ) • (WeilDivisor.toRealWeilDivisor K_X + BPlus) ∧ C.toLineBundleClass = 1 := Iff.rfl
/-- A monotonic `n`-complement satisfies `K_X + BPlus ∼_ℝ 0`. -/
theorem IsMonotonicComplement.isRLinearEquiv_zero (h : IsMonotonicComplement k n K_X B BPlus) :
    IsRLinearEquiv (WeilDivisor.toRealWeilDivisor K_X + BPlus) 0 := by
  obtain ⟨hn, _, _, _, C, hCeq, hCtriv⟩ := h
  obtain ⟨g, hg⟩ := Scheme.CartierDivisor.toLineBundleClass_eq_one_iff.mp hCtriv
  have hmem : (n : ℝ) • (WeilDivisor.toRealWeilDivisor K_X + BPlus) ∈
      SchemeRealWeilDivisor.principalSpan (X := X) := by
    rw [← hCeq, show C.toWeilDivisor =
      (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul g) by
        rw [← Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor (Additive.ofMul g),
          toMul_ofMul, hg]]
    exact Submodule.subset_span ⟨Additive.ofMul g, rfl⟩
  rw [isRLinearEquiv_iff, sub_zero]
  have hsmul := Submodule.smul_mem _ (n : ℝ)⁻¹ hmem
  rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by omega))] at hsmul
/-- A monotonic `n`-complement has `K_X + BPlus` `ℝ`-numerically trivial. -/
theorem IsMonotonicComplement.isRNumericallyTrivial (h : IsMonotonicComplement k n K_X B BPlus) :
    IsRNumericallyTrivial (WeilDivisor.toRealWeilDivisor K_X + BPlus) :=
  (h.isRLinearEquiv_zero k).isRNumericallyTrivial_of_zero
end MonotonicComplement
end SchemeWeilDivisor

/-! ### Part 4: standard Lean axioms Concrete Witnesses -/
section ConcreteWitnesses
open SchemeWeilDivisor SchemeRealWeilDivisor

/-- On `Spec ℚ[X]`, `(Spec ℚ[X], 0)` is terminal. -/
theorem isTerminal_zero_spec_ratPoly :
    IsTerminal ℚ (0 : SchemeWeilDivisor (Spec (.of ℚ[X]))) 0 :=
  ⟨isCanonicalDivisor_zero_spec_ratPoly, le_rfl, fun _ ↦ by simp,
    isQFactorial_spec_ratPoly.isRCartier _, fun _ _ _ _ _ _ f _ _ _ _ _ hy ↦ by
      have := isIso_of_isModification_spec_ratPoly f
      rw [f.exceptionalLocus_eq_empty_of_isIso] at hy; exact hy.elim⟩
/-- On `Spec ℚ[X]`, `(Spec ℚ[X], [0])` is plt while not terminal. -/
theorem isPlt_zero_origin_spec_ratPoly :
    IsPlt ℚ (0 : SchemeWeilDivisor (Spec (.of ℚ[X]))) (Finsupp.single specRatPolyOrigin 1) :=
  ⟨isCanonicalDivisor_zero_spec_ratPoly, Finsupp.single_nonneg.mpr zero_le_one,
    fun x ↦ by classical by_cases h : x = specRatPolyOrigin
               · subst h; simp
               · rw [Finsupp.single_eq_of_ne h]; exact zero_le_one,
    isQFactorial_spec_ratPoly.isRCartier _, fun _ _ _ _ _ _ f _ _ _ _ _ hy ↦ by
      have := isIso_of_isModification_spec_ratPoly f
      rw [f.exceptionalLocus_eq_empty_of_isIso] at hy; exact hy.elim⟩
/-- Non-tautology witness: `(Spec ℚ[X], [0])` is not terminal. -/
theorem not_isTerminal_zero_origin_spec_ratPoly :
    ¬ IsTerminal ℚ (0 : SchemeWeilDivisor (Spec (.of ℚ[X])))
      (Finsupp.single specRatPolyOrigin 1) := fun h ↦
  not_lt_of_ge (by simp : (1 : ℝ) ≤ (Finsupp.single specRatPolyOrigin (1 : ℝ)) specRatPolyOrigin)
    (h.2.2.1 specRatPolyOrigin)
/-- Non-tautology witness: `(Spec ℚ[X], 2[0])` is not dlt. -/
theorem not_isDlt_zero_two_origin_spec_ratPoly :
    ¬ IsDlt ℚ (0 : SchemeWeilDivisor (Spec (.of ℚ[X]))) (Finsupp.single specRatPolyOrigin 2) :=
  fun h ↦ not_isLogCanonical_zero_two_origin_spec_ratPoly (h.isLogCanonical ℚ)
/-- Over any field `k`, `(ℙ¹_k, 0)` with `K_{ℙ¹_k} = -2[∞]` is terminal. -/
theorem isTerminal_projectiveLine (k : Type u) [Field k] :
    IsTerminal k (projectiveLineCanonicalDivisor k) 0 :=
  ⟨isCanonicalDivisor_projectiveLineCanonicalDivisor k, le_rfl, fun _ ↦ by simp,
    (isQFactorial_projectiveLine k).isRCartier _, fun _ _ _ _ _ _ f _ _ _ _ _ hy ↦ by
      have := isIso_of_isModification_projectiveLine k f
      rw [f.exceptionalLocus_eq_empty_of_isIso] at hy; exact hy.elim⟩
/-- Over any field `k`, `ℙ¹_k` is a `1`-dimensional terminal Fano variety. -/
theorem isTerminalFano_projectiveLine (k : Type u) [Field k] :
    Scheme.IsTerminalFano k 1 (projectiveLine k) := by
  obtain ⟨hI, hN, hNoeth, hP, hdim, K_X, heps, hamp⟩ :=
    PaperLib.AlgebraicGeometry.Birational.isEpsLcFano_projectiveLine k (le_rfl : (1 : ℝ) ≤ 1)
  exact ⟨hI, hN, hNoeth, hP, hdim, K_X, ⟨heps.1, le_rfl, fun _ ↦ by simp, heps.isRCartier k,
    fun _ _ _ _ _ _ f _ _ _ _ _ hy ↦ by
      have := isIso_of_isModification_projectiveLine k f
      rw [f.exceptionalLocus_eq_empty_of_isIso] at hy; exact hy.elim⟩, hamp⟩
/-- Non-tautology witness: `Spec k[X]` is not a canonical Fano variety in any dimension. -/
theorem not_isCanonicalFano_spec_polynomial (k : Type u) [Field k] (d : ℕ) :
    ¬ Scheme.IsCanonicalFano k d (Spec (.of k[X])) :=
  fun h ↦ PaperLib.AlgebraicGeometry.Birational.not_isEpsLcFanoType_spec_polynomial k d 1
    h.isEpsLcFanoType_one

/-- Exact log canonical threshold on `ℙ¹_k`: `lct(ℙ¹_k, a[∞]; [∞]) = 1 - a` for `0 ≤ a ≤ 1`. -/
theorem logCanonicalThreshold_projectiveLine_inf_eq_sub (k : Type u) [Field k] {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    logCanonicalThreshold k (projectiveLineCanonicalDivisor k)
        (Finsupp.single (projectiveLineInfinityCodimOne k) a)
        (Finsupp.single (projectiveLineInfinityCodimOne k) 1) = 1 - a := by
  classical
  let p := projectiveLineInfinityCodimOne k
  have hM0 : (0 : SchemeRealWeilDivisor (projectiveLine k)) ≤ Finsupp.single p 1 :=
    Finsupp.single_nonneg.mpr zero_le_one
  have hM_ne : (Finsupp.single p (1 : ℝ)) ≠ 0 := fun h ↦ by
    have := congrArg (fun D : SchemeRealWeilDivisor (projectiveLine k) ↦ D p) h; simp at this
  have hlc_single : ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      IsLogCanonical k (projectiveLineCanonicalDivisor k) (Finsupp.single p c) := fun c hc0 hc1 ↦
    isEpsLogCanonical_projectiveLine_of_forall_le k (Finsupp.single_nonneg.mpr hc0) fun x ↦ by
      by_cases hx : x = p
      · subst hx; simpa using hc1
      · change Finsupp.single p c x ≤ 1 - 0; rw [Finsupp.single_eq_of_ne hx]; norm_num
  apply le_antisymm
  · refine csSup_le (lctAdmissibleSet_nonempty k (hlc_single a ha0 ha1)) fun t ht ↦ ?_
    have hle := ht.2.coeff_le_one_sub k p
    rw [sub_zero, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one] at hle; linarith
  · refine le_logCanonicalThreshold_of_isLogCanonical k hM0 hM_ne (sub_nonneg.mpr ha1) ?_
    rw [show Finsupp.single p a + (1 - a) • Finsupp.single p (1 : ℝ) = Finsupp.single p 1 by
      ext x; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]; split_ifs <;> ring]
    exact hlc_single 1 zero_le_one le_rfl
/-- Exact log canonical threshold on `ℙ¹_k`: `lct(ℙ¹_k, 0; [∞]) = 1`. -/
theorem logCanonicalThreshold_projectiveLine_inf_eq_one (k : Type u) [Field k] :
    logCanonicalThreshold k (projectiveLineCanonicalDivisor k) 0
        (Finsupp.single (projectiveLineInfinityCodimOne k) 1) = 1 := by
  simpa using logCanonicalThreshold_projectiveLine_inf_eq_sub k le_rfl zero_le_one

/-- The origin point `[0] ∈ (ℙ¹_k)^(1)` corresponding to the `(X)`-adic place. -/
def projectiveLineZeroCodimOne (k : Type u) [Field k] : CodimensionOnePoint (projectiveLine k) :=
  (projectiveLineCodimOneEquivPlace k).symm
    (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (0 : k)))
/-- Definitional unfolding of `projectiveLineZeroCodimOne`. -/
theorem projectiveLineZeroCodimOne_def (k : Type u) [Field k] :
    projectiveLineZeroCodimOne k = (projectiveLineCodimOneEquivPlace k).symm
      (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (0 : k))) := rfl
/-- The origin `[0]` and infinity `[∞]` are distinct points of `(ℙ¹_k)^(1)`. -/
theorem projectiveLineZeroCodimOne_ne_infinity (k : Type u) [Field k] :
    projectiveLineZeroCodimOne k ≠ projectiveLineInfinityCodimOne k := fun h ↦ by
  have h1 := congrArg (projectiveLineCodimOneEquivPlace k) h
  rw [projectiveLineZeroCodimOne_def, Equiv.apply_symm_apply,
    projectiveLineCodimOneEquivPlace_infinity] at h1
  exact Place.adicOfIrreducible_ne_infty (Polynomial.irreducible_X_sub_C (0 : k)) h1

private lemma toRealWeilDivisor_ofPoint_local {P : Type*} (x : P) :
    WeilDivisor.toRealWeilDivisor (WeilDivisor.ofPoint x) = Finsupp.single x (1 : ℝ) := by
  rw [WeilDivisor.toRealWeilDivisor_def, AddMonoidHom.comp_apply,
    WeilDivisor.toRatWeilDivisor_ofPoint]
  exact (RatWeilDivisor.toRealWeilDivisor_single x 1).trans (by simp)

/-- Over any field `k`, `B⁺ = [0] + [∞]` is a monotonic `2`-complement of `(ℙ¹_k, 0)`:
`(ℙ¹_k, B⁺)` is log canonical and `2(K_{ℙ¹_k} + B⁺) = 2([0] - [∞]) ∼ 0`. -/
theorem isMonotonicComplement_two_projectiveLine (k : Type u) [Field k] :
    IsMonotonicComplement k 2 (projectiveLineCanonicalDivisor k) 0
      (Finsupp.single (projectiveLineZeroCodimOne k) 1 +
        Finsupp.single (projectiveLineInfinityCodimOne k) 1) := by
  classical
  let p₀ := projectiveLineZeroCodimOne k; let pinf := projectiveLineInfinityCodimOne k
  have hne : p₀ ≠ pinf := projectiveLineZeroCodimOne_ne_infinity k
  let BPlus : SchemeRealWeilDivisor (projectiveLine k) :=
    Finsupp.single p₀ 1 + Finsupp.single pinf 1
  have hB0 : 0 ≤ BPlus :=
    add_nonneg (Finsupp.single_nonneg.mpr zero_le_one) (Finsupp.single_nonneg.mpr zero_le_one)
  have hlc : IsLogCanonical k (projectiveLineCanonicalDivisor k) BPlus :=
    isEpsLogCanonical_projectiveLine_of_forall_le k hB0 fun x ↦ by
      simp only [BPlus, sub_zero, Finsupp.coe_add, Pi.add_apply]
      by_cases hx0 : x = p₀
      · subst hx0; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]; norm_num
      · by_cases hxinf : x = pinf
        · subst hxinf; rw [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same]; norm_num
        · rw [Finsupp.single_eq_of_ne hx0, Finsupp.single_eq_of_ne hxinf]; norm_num
  let D_weil : SchemeWeilDivisor (projectiveLine k) :=
    (2 : ℤ) • (WeilDivisor.ofPoint p₀ - WeilDivisor.ofPoint pinf)
  have : IsRegular (projectiveLine k) := IsRegular.of_smooth (projectiveLine k ↘ Spec (.of k))
  have hP := SchemeWeilDivisor.isLocallyPrincipal_of_isRegular D_weil
  let C := hP.cartierDivisorOfIsNormalScheme
  have hC : C.toWeilDivisor = D_weil :=
    SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hP
  have hdeg_pt : ∀ q : CodimensionOnePoint (projectiveLine k),
      (projectiveLineCodimOneEquivPlace k q).degree = 1 →
      (projectiveLine k ↘ Spec (.of k)).residueDegree (q : projectiveLine k) = 1 := fun q hq ↦ by
    have := Scheme.toPlace_degree_eq_residueDegree (k := k) (x := (q : projectiveLine k))
    have := projectiveLineCodimOneEquivPlace_degree k q; omega
  have hdeg0 := hdeg_pt p₀ <| by
    rw [show p₀ = projectiveLineZeroCodimOne k from rfl, projectiveLineZeroCodimOne_def,
      Equiv.apply_symm_apply]; exact Place.degree_adicOfIrreducible_X_sub_C (0 : k)
  have hdeginf := hdeg_pt pinf <| by
    rw [show pinf = projectiveLineInfinityCodimOne k from rfl,
      projectiveLineCodimOneEquivPlace_infinity]; exact Place.degree_infty k
  have hdegC : C.toLineBundleClass.eulerDegree k = 0 := by
    rw [Scheme.CartierDivisor.eulerDegree_toLineBundleClass (k := k)
      (Scheme.IsCurveOver.coheight_le_one (k := k)) C, Scheme.CartierDivisor.relativeDegree_apply,
      hC, map_zsmul, map_sub, SchemeWeilDivisor.relativeDegree_ofPoint,
      SchemeWeilDivisor.relativeDegree_ofPoint, hdeg0, hdeginf]; norm_num
  refine ⟨by decide, le_rfl, hB0, hlc, C, ?_, by
    apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
    simp only [Function.comp_apply, projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, hdegC,
      LineBundleClass.eulerDegree_one]⟩
  rw [hC, map_zsmul, map_sub, toRealWeilDivisor_ofPoint_local, toRealWeilDivisor_ofPoint_local,
    projectiveLineCanonicalDivisor_def, map_zsmul, toRealWeilDivisor_ofPoint_local]
  ext x; simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.smul_apply,
    Pi.sub_apply, Pi.add_apply, zsmul_eq_mul, smul_eq_mul]; norm_num; ring
/-- Non-tautology witness: the ample hyperplane divisor on `ℙ¹_ℚ` is not `ℝ`-numerically trivial.
-/
theorem not_isRNumericallyTrivial_projectiveLineRatHyperplane :
    ¬ IsRNumericallyTrivial projectiveLineRatHyperplane :=
  fun h ↦ not_isRNef_neg_projectiveLineRatHyperplane h.2

end ConcreteWitnesses
end
end TauCeti.AlgebraicGeometry
