module

public import PaperLib.NumberTheory.LanglandsTrace.NgoOrbitalIntegrals
public import PaperLib.NumberTheory.LanglandsTrace.OrbitalConvolution
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Theorem
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.TateNakayama

import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic

/-!
# Ngô's Fundamental Lemma for Reductive Group Schemes over Local Fields

Base cases under standard Lean axioms ($\mathbb{G}_m / \mathcal{O}_{\mathbb{Q}_3}$,
$\mathrm{GL}_2(F)$, $\mathrm{SL}_2 / \mathcal{O}_{\mathbb{Q}_3}$), sharpness counterexamples,
the canonical Tate–Nakayama character `endoscopicKappa`, and `ngo_fundamental_lemma`.

## References
- B. C. Ngô, *Publ. Math. IHÉS* 111 (2010), 1–169, Thm. 1; J.-L. Waldspurger, *Compos. Math.*
  105(2) (1997), 153–236, Thm. 1.5, *J. Inst. Math. Jussieu* 5(3) (2006), 423–525, Thm. 1.5, &
  *Mem. Amer. Math. Soc.* 194, no. 908 (2008), §4.3; R. E. Kottwitz, *Math. Ann.* 275 (1986),
  365–399, Prop. 7.1; R. P. Langlands & D. Shelstad, *Math. Ann.* 278 (1987), 219–271, Thm. 2.6.A
  & Lem. 3.4.A; T. C. Hales, *Contemp. Math.* 145 (1993), 109–134, §6.
-/
@[expose] public section
open CategoryTheory MeasureTheory TauCeti ValuativeRel WithConv
open scoped BigOperators ENNReal MatrixGroups TensorProduct
namespace AutomorphicForm
universe u
/-! ### 1. Base-Case (under standard Lean axioms) Witnesses & Hypothesis-Sharpness Counterexamples
-/
section BaseCaseCocommutativeAndTorus
/-- On a commutative (cocommutative) group scheme, every stable conjugacy class consists of a
single rational conjugacy class. -/
theorem subsingleton_stableConjClassQuot_of_isCocomm (F : Type u) [Field F] [ValuativeRel F]
    (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F]) [Coalgebra.IsCocomm 𝒪[F] G.obj]
    (γ : LocalPoints F G) : Subsingleton (StableConjClassQuot F G γ) := by
  refine ⟨fun c₁ c₂ ↦ Quotient.inductionOn₂ c₁ c₂ fun a b ↦ Quotient.sound ?_⟩
  rcases a.2 with ⟨g₁, h1⟩; rcases b.2 with ⟨g₂, h2⟩
  have ha : a.1 = γ := geomPointsInclusion_injective F G
    (by rw [← h1, mul_comm g₁⁻¹, mul_assoc, inv_mul_cancel, mul_one])
  have hb : b.1 = γ := geomPointsInclusion_injective F G
    (by rw [← h2, mul_comm g₂⁻¹, mul_assoc, inv_mul_cancel, mul_one])
  change IsRationallyConjugate F G a.1 b.1; rw [ha, hb]; exact .refl F G γ

/-- For a commutative group scheme with unit-mass orbit measure $\mu$, the rational orbital
integral of $\mathbf{1}_{K_G}$ at $\gamma$ equals $1$ if $\gamma \in K_G$ and $0$ otherwise. -/
theorem orbitalIntegral_sphericalHeckeUnit_of_isCocomm (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])
    [Coalgebra.IsCocomm 𝒪[F] G.obj] (γ : LocalPoints F G) (μ : OrbitMeasure F G γ)
    (hμ : μ Set.univ = 1) : orbitalIntegral F G γ (sphericalHeckeUnit F G) μ =
      @ite ℂ (γ ∈ hyperspecialSubgroup F G) (Classical.propDecidable _) 1 0 := by
  let _ : MeasurableSpace (RightCosetQuotient (centralizerSubgroup F G γ)) := borel _
  have hconst : ∀ q, conjOrbEval F G γ q = γ := fun q ↦ Quotient.inductionOn q fun g ↦ by
    rw [conjOrbEval_mk, mul_comm g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  rw [orbitalIntegral_def]; simp_rw [hconst]
  rw [integral_const, measureReal_def, hμ, ENNReal.toReal_one, one_smul]
  by_cases hm : γ ∈ hyperspecialSubgroup F G
  · rw [sphericalHeckeUnit_apply_of_mem F G hm, ite_eq_left hm]
  · rw [sphericalHeckeUnit_apply_of_notMem F G hm, ite_eq_right hm]

/-- **Base Case 1 (Commutative Groups)**: proved under standard Lean axioms, Fundamental Lemma
identity on any commutative
group scheme with $D_G(\gamma) = 1$, transfer factor $\Delta_0 = 1$, and
$O_\gamma^\kappa(\mathbf{1}_{K_G}, \mu) = SO_\gamma(\mathbf{1}_{K_G}, \mu)$. -/
theorem fundamental_lemma_of_isCocomm (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} 𝒪[F])
    [Coalgebra.IsCocomm 𝒪[F] G.obj] (γ : LocalPoints F G)
    (κ : StableConjClassQuot F G γ → ℂ) (hκ : κ (stableConjBasepoint F G γ) = 1)
    (μ : OrbitMeasureFamily F G γ) :
    weylDiscriminant F G γ = 1 ∧
      ‖(1 : ℂ)‖ = weylDiscriminantFactor F G γ / weylDiscriminantFactor F G γ ∧
      (1 : ℂ) * kappaOrbitalIntegral F G γ κ (sphericalHeckeUnit F G) μ =
        stableOrbitalIntegral F G γ (sphericalHeckeUnit F G) μ := by
  let _ := subsingleton_stableConjClassQuot_of_isCocomm F G γ
  have hD := weylDiscriminant_eq_one_of_isCocomm F G γ; refine ⟨hD, by simp [hD], ?_⟩
  rw [one_mul, stableOrbitalIntegral_eq_orbitalIntegral_of_subsingleton, kappaOrbitalIntegral_def,
    tsum_eq_single (stableConjBasepoint F G γ)
      fun c hc ↦ absurd (Subsingleton.elim c _) hc, hκ, one_mul]

/-- Local primality fact for $p = 3$ used in $3$-adic torus witnesses. -/
local instance factPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private lemma mem_integerRing_padic3_iff (a : ℚ_[3]) : a ∈ 𝒪[ℚ_[3]] ↔ ‖a‖ ≤ 1 := by
  rw [Padic.integerRing_eq_subring]; exact PadicInt.mem_subring_iff 3

/-- Rank-1 split torus $\mathbb{G}_m / \mathcal{O}_{\mathbb{Q}_3}$. -/
noncomputable abbrev splitTorusGm : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} 𝒪[ℚ_[3]] :=
  DiagonalizableGroup.coordinateRing 𝒪[ℚ_[3]] (SplitTorus.characterGroup (Fin 1))

/-- Local point $3 \in \mathbb{G}_m(\mathbb{Q}_3)$ lying outside $\mathbb{Z}_3^\times$. -/
noncomputable def splitTorusGmThree : LocalPoints ℚ_[3] splitTorusGm :=
  (SplitTorus.pointsMulEquiv (R := 𝒪[ℚ_[3]]) (A := ℚ_[3]) (σ := Fin 1)).symm
    (fun _ ↦ Units.mk0 (3 : ℚ_[3]) (by norm_num))

private lemma splitTorusGmThree_notMem_hyperspecial :
    splitTorusGmThree ∉ hyperspecialSubgroup ℚ_[3] splitTorusGm := by
  rintro ⟨x, hx⟩; have hc :=
    congrArg (fun p ↦ SplitTorus.pointsMulEquiv (R := 𝒪[ℚ_[3]]) (A := ℚ_[3]) p 0) hx
  rw [integralPointsInclusion_def, SplitTorus.pointsMulEquiv_mapValue, splitTorusGmThree,
    MulEquiv.apply_symm_apply] at hc
  let u := SplitTorus.pointsMulEquiv (R := 𝒪[ℚ_[3]]) (A := 𝒪[ℚ_[3]]) x 0
  have hu3 : (u : 𝒪[ℚ_[3]]) = 3 := Subtype.ext (congrArg Units.val hc)
  obtain ⟨v, hv⟩ := (hu3 ▸ u.isUnit : IsUnit (3 : 𝒪[ℚ_[3]])).exists_right_inv
  have hle : ‖(v : ℚ_[3])‖ ≤ 1 := (mem_integerRing_padic3_iff v).mp v.2
  have hnorm : ‖(3 : ℚ_[3])‖ * ‖(v : ℚ_[3])‖ = 1 := by
    rw [← norm_mul, show (3 : ℚ_[3]) * (v : ℚ_[3]) = 1 from congrArg Subtype.val hv, norm_one]
  have h3n : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 3)
  nlinarith

/-- Negative `[Nontrivial]` witness for `IsStablyConjugate`: $1$ and $3$ are not stably conjugate
in $\mathbb{G}_m(\mathbb{Q}_3)$. -/
theorem not_isStablyConjugate_splitTorusGm_one_three :
    ¬ IsStablyConjugate ℚ_[3] splitTorusGm 1 splitTorusGmThree := by
  rw [isStablyConjugate_one_iff]; intro h
  exact splitTorusGmThree_notMem_hyperspecial (h.symm ▸ (hyperspecialSubgroup ℚ_[3] _).one_mem)

/-- Positive witness for `IsStronglyRegularSemisimple`: the identity element
$1 \in \mathbb{G}_m(\mathbb{Q}_3)$ is strongly regular semisimple. -/
theorem isStronglyRegularSemisimple_splitTorusGm_one :
    IsStronglyRegularSemisimple ℚ_[3] splitTorusGm 1 := by
  let G_F := genericFiber ℚ_[3] splitTorusGm; refine ⟨⊥, ?_, ?_⟩
  · rw [TauCeti.HopfIdeal.isMaximalTorus_iff]
    refine ⟨?_, fun J _ _ ↦ bot_le⟩
    have hsplit : splitTorusCommHopfAlgProperty ℚ_[3] G_F := by
      rw [splitTorusCommHopfAlgProperty_iff]; refine ⟨1, ⟨?_⟩⟩
      let eChar : Multiplicative (ULift.{0} (Fin 1) →₀ ℤ) ≃* Multiplicative (Fin 1 →₀ ℤ) :=
        AddEquiv.toMultiplicative
          (Finsupp.domCongr (M := ℤ) (α := ULift.{0} (Fin 1)) (β := Fin 1) Equiv.ulift)
      let eDom : DiagonalizableGroup.coordinateRing ℚ_[3]
            (SplitTorus.characterGroup (ULift.{0} (Fin 1))) ≅
          DiagonalizableGroup.coordinateRing ℚ_[3] (SplitTorus.characterGroup (Fin 1)) :=
        ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk
          (MonoidAlgebra.domCongrBialgEquiv ℚ_[3] ℚ_[3] eChar))
      exact eDom ≪≫ (DiagonalizableGroup.baseChangeCoordinateRingIso 𝒪[ℚ_[3]] ℚ_[3]
          (SplitTorus.characterGroup (Fin 1))).symm
    exact (torusCommHopfAlgProperty ℚ_[3]).prop_of_iso
      (FiniteTypeCommHopfAlgCat.quotientBotIso G_F).symm
      (splitTorusCommHopfAlgProperty.torus ℚ_[3] G_F hsplit)
  · rw [CommHopfAlgCat.quotientPointsSubgroup_bot, map_one]
    ext x; simp [Subgroup.mem_centralizer_iff]

/-- Positive witness for `IsUnramifiedEndoscopicMatching`: self-matching of $1$ on
$\mathbb{G}_m / \mathcal{O}_{\mathbb{Q}_3}$. -/
theorem isUnramifiedEndoscopicMatching_splitTorusGm_one :
    IsUnramifiedEndoscopicMatching ℚ_[3] splitTorusGm splitTorusGm 1 1 :=
  isUnramifiedEndoscopicMatching_refl_of_isCocomm ℚ_[3] splitTorusGm
    isStronglyRegularSemisimple_splitTorusGm_one

/-- Concrete topological group isomorphism $\mathbb{G}_m(\mathbb{Q}_3) \simeq
Z_{\mathbb{G}_m(\mathbb{Q}_3)}(1)$. -/
noncomputable def splitTorusGmCentralizerOneEquiv :
    LocalPoints ℚ_[3] splitTorusGm ≃ₜ* centralizerSubgroup ℚ_[3] splitTorusGm 1 where
  toFun x := ⟨x, by simp [mem_centralizerSubgroup_iff]⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_id.subtype_mk (fun x ↦ by simp [mem_centralizerSubgroup_iff])
  continuous_invFun := continuous_subtype_val

/-- Underlying local point of `splitTorusGmCentralizerOneEquiv`. -/
@[simp] lemma splitTorusGmCentralizerOneEquiv_coe (x : LocalPoints ℚ_[3] splitTorusGm) :
    (splitTorusGmCentralizerOneEquiv x : LocalPoints ℚ_[3] splitTorusGm) = x := rfl

/-- Inverse evaluation of `splitTorusGmCentralizerOneEquiv`. -/
@[simp] lemma splitTorusGmCentralizerOneEquiv_symm_apply
    (x : centralizerSubgroup ℚ_[3] splitTorusGm 1) :
    splitTorusGmCentralizerOneEquiv.symm x = x.1 := rfl

/-- Positive witness for `IsWeilQuotientMeasure` on the nontrivial local group
$\mathbb{G}_m(\mathbb{Q}_3)$ at $\gamma = 1$, using the Dirac measure on the singleton quotient
and the pushforward of the hyperspecial Haar measure to $Z_{\mathbb{G}_m(\mathbb{Q}_3)}(1)$. -/
theorem isWeilQuotientMeasure_splitTorusGm_one :
    @IsWeilQuotientMeasure (LocalPoints ℚ_[3] splitTorusGm) _ _
      (centralizerSubgroup ℚ_[3] splitTorusGm 1) (borel _) (borel _)
      (hyperspecialHaarMeasure ℚ_[3] splitTorusGm)
      (@Measure.map _ _ (borel _) (@Subtype.instMeasurableSpace _ _ (borel _))
        splitTorusGmCentralizerOneEquiv (hyperspecialHaarMeasure ℚ_[3] splitTorusGm))
      (@Measure.dirac _ (borel _)
        (Quotient.mk (QuotientGroup.rightRel (centralizerSubgroup ℚ_[3] splitTorusGm 1)) 1)) := by
  let H := centralizerSubgroup ℚ_[3] splitTorusGm 1
  let _ : MeasurableSpace (LocalPoints ℚ_[3] splitTorusGm) := borel _
  let _ : BorelSpace (LocalPoints ℚ_[3] splitTorusGm) := ⟨rfl⟩
  let _ : MeasurableSpace (RightCosetQuotient H) := borel _
  have _ : Measure.IsHaarMeasure (hyperspecialHaarMeasure ℚ_[3] splitTorusGm) :=
    Measure.isHaarMeasure_haarMeasure (hyperspecialPositiveCompacts ℚ_[3] splitTorusGm)
  have hsub : Subsingleton (RightCosetQuotient H) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound <|
      QuotientGroup.rightRel_apply.mpr (by simp [H])⟩
  let q₀ : RightCosetQuotient H := Quotient.mk (QuotientGroup.rightRel H) 1
  refine ⟨fun g₀ ↦ ?_, fun U hUopen _ ↦ ?_⟩
  · have hid : (rightMulCoset H g₀ : RightCosetQuotient H → RightCosetQuotient H) = id :=
      funext fun q ↦ Subsingleton.elim _ _
    rw [hid, Measure.map_id]
  · let f : RightCosetQuotient H → ℝ≥0∞ := fun q ↦
      (Measure.map splitTorusGmCentralizerOneEquiv (hyperspecialHaarMeasure ℚ_[3] splitTorusGm))
        {h : H | (h : LocalPoints ℚ_[3] splitTorusGm) * Quotient.out q ∈ U}
    have hf : Measurable f := by
      have hconst : f = fun _ ↦ f q₀ := funext fun q ↦ congrArg f (Subsingleton.elim q q₀)
      rw [hconst]; exact measurable_const
    rw [lintegral_dirac' _ hf]; dsimp only [f]; let g₀ := Quotient.out q₀
    have hS : MeasurableSet {h : H | (h : LocalPoints ℚ_[3] splitTorusGm) * g₀ ∈ U} :=
      (hUopen.preimage (continuous_subtype_val.mul continuous_const)).measurableSet
    have hmeas : Measurable splitTorusGmCentralizerOneEquiv :=
      splitTorusGmCentralizerOneEquiv.continuous.measurable
    rw [Measure.map_apply hmeas hS]; have hpre : splitTorusGmCentralizerOneEquiv ⁻¹'
        {h : H | (h : LocalPoints ℚ_[3] splitTorusGm) * g₀ ∈ U} = (g₀ * ·) ⁻¹' U := by
      ext x; change x * g₀ ∈ U ↔ g₀ * x ∈ U; rw [mul_comm]
    rw [hpre, measure_preimage_mul]

/-- Negative witness for `IsWeilQuotientMeasure`: the zero orbit measure never satisfies the Weil
quotient measure identity against the normalized hyperspecial Haar measure on
$\mathbb{G}_m(\mathbb{Q}_3)$. -/
theorem not_isWeilQuotientMeasure_zero_splitTorusGm
    (μH : @Measure (centralizerSubgroup ℚ_[3] splitTorusGm 1)
      (@Subtype.instMeasurableSpace _ _ (borel _))) :
    ¬ @IsWeilQuotientMeasure (LocalPoints ℚ_[3] splitTorusGm) _ _
        (centralizerSubgroup ℚ_[3] splitTorusGm 1) (borel _) (borel _)
        (hyperspecialHaarMeasure ℚ_[3] splitTorusGm) μH 0 := by
  intro hW; have h1 := hW.2 (hyperspecialSubgroup ℚ_[3] splitTorusGm)
    (isOpen_hyperspecialSubgroup ℚ_[3] splitTorusGm)
    (isCompact_hyperspecialSubgroup ℚ_[3] splitTorusGm)
  rw [hyperspecialHaarMeasure_apply_hyperspecial, lintegral_zero_measure] at h1
  exact one_ne_zero h1

/-- Positive witness for `IsCompatibleWeilOrbitMeasures` on
$\mathbb{G}_m / \mathcal{O}_{\mathbb{Q}_3}$ at $\gamma = \gamma_H = 1$. -/
theorem isCompatibleWeilOrbitMeasures_splitTorusGm_one :
    IsCompatibleWeilOrbitMeasures ℚ_[3] splitTorusGm splitTorusGm 1 1
      (fun c ↦ @Measure.dirac _ (borel _) (Quotient.mk (QuotientGroup.rightRel
          (centralizerSubgroup ℚ_[3] splitTorusGm (stableConjRep ℚ_[3] splitTorusGm 1 c))) 1))
      (fun c ↦ @Measure.dirac _ (borel _) (Quotient.mk (QuotientGroup.rightRel
          (centralizerSubgroup ℚ_[3] splitTorusGm (stableConjRep ℚ_[3] splitTorusGm 1 c))) 1)) := by
  let _ : MeasurableSpace (LocalPoints ℚ_[3] splitTorusGm) := borel _
  let _ : BorelSpace (LocalPoints ℚ_[3] splitTorusGm) := ⟨rfl⟩
  let _ := subsingleton_stableConjClassQuot_of_isCocomm ℚ_[3] splitTorusGm 1
  have _ : Measure.IsHaarMeasure (hyperspecialHaarMeasure ℚ_[3] splitTorusGm) :=
    Measure.isHaarMeasure_haarMeasure (hyperspecialPositiveCompacts ℚ_[3] splitTorusGm)
  let μT := Measure.map splitTorusGmCentralizerOneEquiv (hyperspecialHaarMeasure ℚ_[3] splitTorusGm)
  have hHaar : Measure.IsHaarMeasure μT :=
    splitTorusGmCentralizerOneEquiv.isHaarMeasure_map (hyperspecialHaarMeasure ℚ_[3] splitTorusGm)
  refine ⟨μT, hHaar, fun c ↦ ?_, fun c ↦ ?_⟩
  · have hrep : stableConjRep ℚ_[3] splitTorusGm 1 c = 1 := by
      rw [Subsingleton.elim c (stableConjBasepoint ℚ_[3] splitTorusGm 1), stableConjRep_basepoint]
    suffices ∀ γ' : LocalPoints ℚ_[3] splitTorusGm, γ' = 1 →
        ∃ (φ : centralizerSubgroup ℚ_[3] splitTorusGm 1 ≃ₜ*
            centralizerSubgroup ℚ_[3] splitTorusGm γ') (g : GeomPoints ℚ_[3] splitTorusGm),
          g⁻¹ * geomPointsInclusion ℚ_[3] splitTorusGm 1 * g =
            geomPointsInclusion ℚ_[3] splitTorusGm γ' ∧
          (∀ t, geomPointsInclusion ℚ_[3] splitTorusGm (φ t).1 =
            g⁻¹ * geomPointsInclusion ℚ_[3] splitTorusGm t.1 * g) ∧
          @IsWeilQuotientMeasure (LocalPoints ℚ_[3] splitTorusGm) _ _
            (centralizerSubgroup ℚ_[3] splitTorusGm γ') (borel _) (borel _)
            (hyperspecialHaarMeasure ℚ_[3] splitTorusGm)
            (@Measure.map _ _ (@Subtype.instMeasurableSpace _ _ (borel _))
              (@Subtype.instMeasurableSpace _ _ (borel _)) φ μT)
            (@Measure.dirac _ (borel _) (Quotient.mk (QuotientGroup.rightRel
                (centralizerSubgroup ℚ_[3] splitTorusGm γ')) 1)) from
      this _ hrep
    rintro _ rfl
    exact ⟨ContinuousMulEquiv.refl _, 1, by simp, fun t ↦ by simp, by
      simpa [μT] using isWeilQuotientMeasure_splitTorusGm_one⟩
  · have hrep : stableConjRep ℚ_[3] splitTorusGm 1 c = 1 := by
      rw [Subsingleton.elim c (stableConjBasepoint ℚ_[3] splitTorusGm 1), stableConjRep_basepoint]
    suffices ∀ γ' : LocalPoints ℚ_[3] splitTorusGm, γ' = 1 →
        ∃ ψ : centralizerSubgroup ℚ_[3] splitTorusGm 1 ≃ₜ*
            centralizerSubgroup ℚ_[3] splitTorusGm γ',
          @IsWeilQuotientMeasure (LocalPoints ℚ_[3] splitTorusGm) _ _
            (centralizerSubgroup ℚ_[3] splitTorusGm γ') (borel _) (borel _)
            (hyperspecialHaarMeasure ℚ_[3] splitTorusGm)
            (@Measure.map _ _ (@Subtype.instMeasurableSpace _ _ (borel _))
              (@Subtype.instMeasurableSpace _ _ (borel _)) ψ μT)
            (@Measure.dirac _ (borel _) (Quotient.mk (QuotientGroup.rightRel
                (centralizerSubgroup ℚ_[3] splitTorusGm γ')) 1)) from
      this _ hrep
    rintro _ rfl; exact ⟨ContinuousMulEquiv.refl _, by
      simpa [μT] using isWeilQuotientMeasure_splitTorusGm_one⟩

/-- Negative witness for `IsCompatibleWeilOrbitMeasures`: the identically zero orbit measure family
fails compatibility on $\mathbb{G}_m / \mathcal{O}_{\mathbb{Q}_3}$ at $\gamma = \gamma_H = 1$. -/
theorem not_isCompatibleWeilOrbitMeasures_zero_splitTorusGm :
    ¬ IsCompatibleWeilOrbitMeasures ℚ_[3] splitTorusGm splitTorusGm 1 1
        (fun _ ↦ 0) (fun _ ↦ 0) := by
  rintro ⟨μT, -, hG, -⟩; obtain ⟨φ, -, -, -, hW⟩ := hG (stableConjBasepoint ℚ_[3] splitTorusGm 1)
  have h1 := hW.2 (hyperspecialSubgroup ℚ_[3] splitTorusGm)
    (isOpen_hyperspecialSubgroup ℚ_[3] splitTorusGm)
    (isCompact_hyperspecialSubgroup ℚ_[3] splitTorusGm)
  rw [hyperspecialHaarMeasure_apply_hyperspecial, lintegral_zero_measure] at h1
  exact one_ne_zero h1

/-- Exact orbital integral $O_1(\mathbf{1}_{\mathbb{Z}_3^\times}, \mu) = 1$ on
$\mathbb{G}_m(\mathbb{Q}_3)$ for any unit-mass orbit measure $\mu$. -/
theorem orbitalIntegral_splitTorusGm_one (μ : OrbitMeasure ℚ_[3] splitTorusGm 1)
    (hμ : μ Set.univ = 1) :
    orbitalIntegral ℚ_[3] splitTorusGm 1 (sphericalHeckeUnit ℚ_[3] splitTorusGm) μ = 1 := by
  rw [orbitalIntegral_sphericalHeckeUnit_of_isCocomm ℚ_[3] splitTorusGm 1 μ hμ,
    ite_eq_left (hyperspecialSubgroup ℚ_[3] splitTorusGm).one_mem]

/-- Exact orbital integral $O_3(\mathbf{1}_{\mathbb{Z}_3^\times}, \mu) = 0$ on
$\mathbb{G}_m(\mathbb{Q}_3)$ for any unit-mass orbit measure $\mu$. -/
theorem orbitalIntegral_splitTorusGm_three
    (μ : OrbitMeasure ℚ_[3] splitTorusGm splitTorusGmThree) (hμ : μ Set.univ = 1) :
    orbitalIntegral ℚ_[3] splitTorusGm splitTorusGmThree
      (sphericalHeckeUnit ℚ_[3] splitTorusGm) μ = 0 := by
  rw [orbitalIntegral_sphericalHeckeUnit_of_isCocomm ℚ_[3] splitTorusGm splitTorusGmThree μ hμ,
    ite_eq_right splitTorusGmThree_notMem_hyperspecial]

/-- **Sharpness Counterexample 3 (Spherical Hecke Unit)**: $O_1(2 \cdot \mathbf{1}_K) \ne
SO_1(\mathbf{1}_K)$ on $\mathbb{G}_m(\mathbb{Q}_3)$. -/
theorem sharpness_sphericalHeckeUnit_splitTorusGm (μ : OrbitMeasureFamily ℚ_[3] splitTorusGm 1)
    (hμ : μ (stableConjBasepoint ℚ_[3] splitTorusGm 1) Set.univ = 1) :
    orbitalIntegral ℚ_[3] splitTorusGm
        (stableConjRep ℚ_[3] splitTorusGm 1 (stableConjBasepoint ℚ_[3] splitTorusGm 1))
        ((2 : ℂ) • sphericalHeckeUnit ℚ_[3] splitTorusGm)
        (μ (stableConjBasepoint ℚ_[3] splitTorusGm 1)) ≠ stableOrbitalIntegral ℚ_[3] splitTorusGm 1
        (sphericalHeckeUnit ℚ_[3] splitTorusGm) μ := by
  let _ := subsingleton_stableConjClassQuot_of_isCocomm ℚ_[3] splitTorusGm 1
  rw [stableOrbitalIntegral_eq_orbitalIntegral_of_subsingleton, orbitalIntegral_smul,
    orbitalIntegral_sphericalHeckeUnit_of_isCocomm ℚ_[3] splitTorusGm _ _ hμ,
    stableConjRep_basepoint, ite_eq_left (hyperspecialSubgroup ℚ_[3] splitTorusGm).one_mem]
  norm_num
end BaseCaseCocommutativeAndTorus
section BaseCaseGL2Stability
/-- **Base Case 2 ($\mathrm{GL}_2(F)$ Regular Elliptic Stability)**: two irreducible elliptic
matrices in $\mathrm{GL}_2(F)$ with equal trace and determinant are conjugate over $F$. -/
theorem gl2_conjugate_of_isGL2IrreducibleElliptic {K : Type*} [Field K] {γ₁ γ₂ : GL (Fin 2) K}
    (h₁ : IsGL2IrreducibleElliptic γ₁) (htr : Matrix.trace γ₁.1 = Matrix.trace γ₂.1)
    (hdet : Matrix.det γ₁.1 = Matrix.det γ₂.1) :
    ∃ g : GL (Fin 2) K, g⁻¹ * γ₁ * g = γ₂ := by
  have h₂ : IsGL2IrreducibleElliptic γ₂ := fun x hx ↦ h₁ x (by rw [htr, hdet]; exact hx)
  let t : K := Matrix.trace γ₁.1; let d : K := Matrix.det γ₁.1
  let C : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, -d], ![1, t]]
  have mkP : ∀ γ : GL (Fin 2) K, IsGL2IrreducibleElliptic γ → Matrix.trace γ.1 = t →
      Matrix.det γ.1 = d → ∃ P : GL (Fin 2) K, (P⁻¹ * γ * P : GL (Fin 2) K).1 = C :=
    fun γ hγ ht hd ↦ by
      have htr' : γ.1 0 0 + γ.1 1 1 = t := by rw [← Matrix.trace_fin_two]; exact ht
      have hdet' : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = d := by
        rw [← Matrix.det_fin_two]; exact hd
      have hc : γ.1 1 0 ≠ 0 := fun h0 ↦ hγ (γ.1 0 0) (by rw [ht, hd, ← htr', ← hdet', h0]; ring)
      let M : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, γ.1 0 0], ![0, γ.1 1 0]]
      let P : GL (Fin 2) K :=
        Matrix.GeneralLinearGroup.mk'' M (by rw [Matrix.det_fin_two]; simp [M, hc])
      have hmul : γ.1 * M = M * C := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, M, C]
        · linear_combination γ.1 0 0 * htr' - hdet'
        · linear_combination γ.1 1 0 * htr'
      exact ⟨P, by
        simp only [Units.val_mul]
        rw [Matrix.mul_assoc, show P.1 = M from rfl, hmul, ← Matrix.mul_assoc,
          show M = P.1 from rfl, Units.inv_mul, Matrix.one_mul]⟩
  obtain ⟨P₁, hP₁⟩ := mkP γ₁ h₁ rfl rfl; obtain ⟨P₂, hP₂⟩ := mkP γ₂ h₂ htr.symm hdet.symm
  have hC : P₁⁻¹ * γ₁ * P₁ = P₂⁻¹ * γ₂ * P₂ := Units.ext (hP₁.trans hP₂.symm); exact ⟨P₁ * P₂⁻¹, by
    have h : (P₁ * P₂⁻¹)⁻¹ * γ₁ * (P₁ * P₂⁻¹) = P₂ * (P₁⁻¹ * γ₁ * P₁) * P₂⁻¹ := by group
    rw [h, hC]; group⟩
end BaseCaseGL2Stability
section BaseCaseSL2AndSharpness
/-- Local primality fact for $p = 3$ used in $3$-adic $\mathrm{SL}_2$ witnesses. -/
local instance factPrimeThreeSL2 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Group isomorphism on $A$-points induced by `e : H₂ ≅ H₁` in `CommHopfAlgCat R`. -/
noncomputable def pointsMulEquivOfIso {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {H₁ H₂ : _root_.CommHopfAlgCat.{u} R} (e : H₂ ≅ H₁) :
    WithConv (H₁ →ₐ[R] A) ≃* WithConv (H₂ →ₐ[R] A) where
  toFun := BialgHom.mapDomain e.hom.hom
  invFun := BialgHom.mapDomain e.inv.hom
  left_inv _ := WithConv.ofConv_injective <| AlgHom.ext fun _ ↦ by
    simp [BialgHom.mapDomain_apply]
  right_inv _ := WithConv.ofConv_injective <| AlgHom.ext fun _ ↦ by
    simp [BialgHom.mapDomain_apply]
  map_mul' x y := map_mul (BialgHom.mapDomain e.hom.hom) x y

/-- Integral group scheme $\mathrm{SL}_2 / \mathcal{O}_{\mathbb{Q}_3}$. -/
noncomputable abbrev sl2Scheme3 : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} 𝒪[ℚ_[3]] :=
  SpecialLinear.finiteTypeCoordinateHopfAlgebra 𝒪[ℚ_[3]] 2

/-- Group isomorphism between local points of $\mathrm{SL}_2 / \mathcal{O}_F$ and
$\mathrm{SL}_2(F)$. -/
noncomputable def sl2LocalPointsEquiv (F : Type u) [Field F] [ValuativeRel F] :
    LocalPoints F (SpecialLinear.finiteTypeCoordinateHopfAlgebra 𝒪[F] 2) ≃* SL(2, F) :=
  (pointsMulEquivOfIso
      (eqToIso (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj 𝒪[F] 2).symm)).trans
    (SpecialLinear.pointsMulEquiv (R := 𝒪[F]) (A := F) 2)

/-- Group isomorphism between geometric points of $\mathrm{SL}_2 / \mathcal{O}_F$ and
$\mathrm{SL}_2(\overline{F})$. -/
noncomputable def sl2GeomPointsEquiv (F : Type u) [Field F] [ValuativeRel F] :
    GeomPoints F (SpecialLinear.finiteTypeCoordinateHopfAlgebra 𝒪[F] 2) ≃*
      SL(2, AlgebraicClosure F) :=
  let eObj := eqToIso (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj 𝒪[F] 2)
  let eBase := (CommHopfAlgCat.baseChangeFunctor (K := F)).mapIso eObj ≪≫
    SpecialLinear.coordinateHopfAlgebraBaseChangeIso 𝒪[F] F 2
  (pointsMulEquivOfIso eBase.symm).trans
    (SpecialLinear.pointsMulEquiv (R := F) (A := AlgebraicClosure F) 2)

private lemma sl2LocalPointsEquiv_apply_entry (F : Type u) [Field F] [ValuativeRel F]
    (g : LocalPoints F (SpecialLinear.finiteTypeCoordinateHopfAlgebra 𝒪[F] 2)) (i j : Fin 2) :
    (sl2LocalPointsEquiv F g : Matrix (Fin 2) (Fin 2) F) i j =
      g.ofConv ((eqToIso (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj 𝒪[F] 2)).inv.hom
        ((GeneralLinear.genericMatrix 𝒪[F] 2).map
          (SpecialLinear.coordinateMap 𝒪[F] 2).hom i j)) := by
  rw [sl2LocalPointsEquiv, MulEquiv.trans_apply, SpecialLinear.coe_pointsMulEquiv_apply]
  simp [pointsMulEquivOfIso, BialgHom.mapDomain_apply]

private lemma sl2GeomPointsEquiv_geomPointsInclusion (F : Type u) [Field F] [ValuativeRel F]
    (M : SL(2, F)) :
    sl2GeomPointsEquiv F (geomPointsInclusion F
      (SpecialLinear.finiteTypeCoordinateHopfAlgebra 𝒪[F] 2) ((sl2LocalPointsEquiv F).symm M)) =
      Matrix.SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F)) M := by
  let eObj := eqToIso (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj 𝒪[F] 2)
  let iso := SpecialLinear.coordinateHopfAlgebraBaseChangeIso 𝒪[F] F 2
  let eBase := (CommHopfAlgCat.baseChangeFunctor (K := F)).mapIso eObj ≪≫ iso
  apply Matrix.SpecialLinearGroup.ext; intro i j
  rw [sl2GeomPointsEquiv, MulEquiv.trans_apply, SpecialLinear.coe_pointsMulEquiv_apply,
    Matrix.SpecialLinearGroup.map_apply_coe]
  let gF := (GeneralLinear.genericMatrix F 2).map (SpecialLinear.coordinateMap F 2).hom i j
  let gO := (GeneralLinear.genericMatrix 𝒪[F] 2).map (SpecialLinear.coordinateMap 𝒪[F] 2).hom i j
  have hgen : eBase.symm.hom.hom gF = (1 : F) ⊗ₜ[𝒪[F]] (eObj.inv.hom gO) := by
    apply (ConcreteCategory.bijective_of_isIso eBase.hom).1
    have h1 : eBase.hom.hom (eBase.symm.hom.hom gF) = gF :=
      congrArg (fun f ↦ f.hom gF) eBase.inv_hom_id
    have h2 : eObj.hom.hom (eObj.inv.hom gO) = gO := congrArg (fun f ↦ f.hom gO) eObj.inv_hom_id
    change eBase.hom.hom (eBase.symm.hom.hom gF) = _; rw [h1]
    change gF = iso.hom.hom ((CommHopfAlgCat.baseChangeMap (K := F) eObj.hom).hom
      ((1 : F) ⊗ₜ[𝒪[F]] eObj.inv.hom gO))
    rw [CommHopfAlgCat.baseChangeMap_apply_tmul, h2]; dsimp only [gO, gF, iso, Matrix.map_apply]
    rw [SpecialLinear.coordinateHopfAlgebraBaseChangeIso_hom_tmul_coordinateMap]
    exact congrArg (SpecialLinear.coordinateMap F 2).hom (congrFun (congrFun
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_genericMatrix 𝒪[F] F 2) i) j).symm
  have hev : (pointsMulEquivOfIso eBase.symm (geomPointsInclusion F _
      ((sl2LocalPointsEquiv F).symm M))).ofConv gF = algebraMap F (AlgebraicClosure F)
        (((sl2LocalPointsEquiv F).symm M).ofConv (eObj.inv.hom gO)) := by
    simp only [pointsMulEquivOfIso, MulEquiv.coe_mk, Equiv.coe_fn_mk, BialgHom.mapDomain_apply,
      geomPointsInclusion_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply, Algebra.ofId_apply,
      genericFiberPointEquiv_def]
    erw [hgen, AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul]
  rw [hev, ← sl2LocalPointsEquiv_apply_entry, MulEquiv.apply_symm_apply]; rfl

private lemma mem_hyperspecialSubgroup_sl2_iff {g : LocalPoints ℚ_[3] sl2Scheme3} :
    g ∈ hyperspecialSubgroup ℚ_[3] sl2Scheme3 ↔
      ∀ i j : Fin 2, ‖(sl2LocalPointsEquiv ℚ_[3] g).1 i j‖ ≤ 1 := by
  let eObj := eqToIso (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj 𝒪[ℚ_[3]] 2)
  refine ⟨fun hg i j ↦ ?_, fun hle ↦ ?_⟩
  · rw [sl2LocalPointsEquiv_apply_entry, ← mem_integerRing_padic3_iff]
    exact (mem_hyperspecialSubgroup_iff_forall_mem_integer ℚ_[3] sl2Scheme3).mp hg _
  · let M : Matrix (Fin 2) (Fin 2) 𝒪[ℚ_[3]] := Matrix.of fun i j ↦
      ⟨(sl2LocalPointsEquiv ℚ_[3] g).1 i j, (mem_integerRing_padic3_iff _).mpr (hle i j)⟩
    have hdet : M.det = 1 := Subtype.ext (by
      rw [Matrix.det_fin_two]
      change (sl2LocalPointsEquiv ℚ_[3] g).1 0 0 * (sl2LocalPointsEquiv ℚ_[3] g).1 1 1 -
        (sl2LocalPointsEquiv ℚ_[3] g).1 0 1 * (sl2LocalPointsEquiv ℚ_[3] g).1 1 0 = 1
      rw [← Matrix.det_fin_two]; exact (sl2LocalPointsEquiv ℚ_[3] g).2)
    let y := (SpecialLinear.pointsMulEquiv (R := 𝒪[ℚ_[3]]) (A := 𝒪[ℚ_[3]]) 2).symm ⟨M, hdet⟩
    refine ⟨pointsMulEquivOfIso eObj y, (sl2LocalPointsEquiv ℚ_[3]).injective ?_⟩
    apply Matrix.SpecialLinearGroup.ext; intro i j; rw [sl2LocalPointsEquiv_apply_entry]
    let gO := (GeneralLinear.genericMatrix 𝒪[ℚ_[3]] 2).map
      (SpecialLinear.coordinateMap 𝒪[ℚ_[3]] 2).hom i j
    have hx : (pointsMulEquivOfIso eObj y).ofConv (eObj.inv.hom gO) = M i j := by
      have h2 : eObj.hom.hom (eObj.inv.hom gO) = gO := congrArg (fun f ↦ f.hom gO) eObj.inv_hom_id
      rw [show (pointsMulEquivOfIso eObj y).ofConv (eObj.inv.hom gO) =
          y.ofConv (eObj.hom.hom (eObj.inv.hom gO)) by
        simp [pointsMulEquivOfIso, BialgHom.mapDomain_apply], h2]
      exact SpecialLinear.ofConv_pointsMulEquiv_symm_genericMatrix 𝒪[ℚ_[3]] 2 ⟨M, hdet⟩ i j
    rw [integralPointsInclusion_def, AlgHom.mapValue_apply]
    change (((pointsMulEquivOfIso eObj y).ofConv (eObj.inv.hom gO) : 𝒪[ℚ_[3]]) : ℚ_[3]) = _
    rw [hx]; rfl

/-- Elliptic matrix $\gamma = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{Q}_3)$. -/
noncomputable def sl2EllipticGammaMat : SL(2, ℚ_[3]) :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by rw [Matrix.det_fin_two]; norm_num⟩

/-- Stably conjugate elliptic matrix $\gamma' = \begin{pmatrix} 0 & -3 \\ 1/3 & 0 \end{pmatrix}
\in \mathrm{SL}_2(\mathbb{Q}_3)$. -/
noncomputable def sl2EllipticGammaPrimeMat : SL(2, ℚ_[3]) :=
  ⟨Matrix.of ![![0, -3], ![1 / 3, 0]], by rw [Matrix.det_fin_two]; norm_num⟩

/-- Local point of $\mathrm{SL}_2(\mathbb{Q}_3)$ corresponding to `sl2EllipticGammaMat`. -/
noncomputable def sl2EllipticGamma : LocalPoints ℚ_[3] sl2Scheme3 :=
  (sl2LocalPointsEquiv ℚ_[3]).symm sl2EllipticGammaMat

/-- Matrix image of `sl2EllipticGamma` under `sl2LocalPointsEquiv`. -/
@[simp] lemma sl2LocalPointsEquiv_sl2EllipticGamma :
    sl2LocalPointsEquiv ℚ_[3] sl2EllipticGamma = sl2EllipticGammaMat :=
  (sl2LocalPointsEquiv ℚ_[3]).apply_symm_apply _

/-- Local point of $\mathrm{SL}_2(\mathbb{Q}_3)$ corresponding to `sl2EllipticGammaPrimeMat`. -/
noncomputable def sl2EllipticGammaPrime : LocalPoints ℚ_[3] sl2Scheme3 :=
  (sl2LocalPointsEquiv ℚ_[3]).symm sl2EllipticGammaPrimeMat

/-- Matrix image of `sl2EllipticGammaPrime` under `sl2LocalPointsEquiv`. -/
@[simp] lemma sl2LocalPointsEquiv_sl2EllipticGammaPrime :
    sl2LocalPointsEquiv ℚ_[3] sl2EllipticGammaPrime = sl2EllipticGammaPrimeMat :=
  (sl2LocalPointsEquiv ℚ_[3]).apply_symm_apply _

private lemma sl2EllipticGamma_mem_hyperspecial :
    sl2EllipticGamma ∈ hyperspecialSubgroup ℚ_[3] sl2Scheme3 := by
  rw [mem_hyperspecialSubgroup_sl2_iff]; intro i j
  rw [sl2EllipticGamma, MulEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;> simp [sl2EllipticGammaMat]

/-- **Base Case 3 ($\mathrm{SL}_2(\mathbb{Q}_3)$ Stable Conjugacy)**: $\gamma \sim_{\mathrm{st}}
\gamma'$ via $\mathrm{diag}(\alpha^{-1}, \alpha)$ with $\alpha^2 = 3$. -/
theorem isStablyConjugate_sl2Elliptic :
    IsStablyConjugate ℚ_[3] sl2Scheme3 sl2EllipticGamma sl2EllipticGammaPrime := by
  let K := AlgebraicClosure ℚ_[3]
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (3 : K)) (by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2) (3 : K)]; norm_num)
  have hα2 : α ^ 2 = 3 := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hα)
  have hαne : α ≠ 0 := fun h0 ↦ by rw [h0] at hα2; norm_num at hα2
  let D : SL(2, K) := ⟨Matrix.of ![![α⁻¹, 0], ![0, α]], by rw [Matrix.det_fin_two]; simp [hαne]⟩
  let Di : SL(2, K) := ⟨Matrix.of ![![α, 0], ![0, α⁻¹]], by rw [Matrix.det_fin_two]; simp [hαne]⟩
  have hDinv : D⁻¹ = Di := inv_eq_of_mul_eq_one_left (by
    apply Matrix.SpecialLinearGroup.ext; intro i j; rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [D, Di, Matrix.mul_apply, Fin.sum_univ_two, hαne])
  refine ⟨(sl2GeomPointsEquiv ℚ_[3]).symm D, (sl2GeomPointsEquiv ℚ_[3]).injective ?_⟩
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, hDinv,
    sl2EllipticGamma, sl2EllipticGammaPrime, sl2GeomPointsEquiv_geomPointsInclusion]
  apply Matrix.SpecialLinearGroup.ext; intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.map_apply_coe]
  fin_cases i <;> fin_cases j <;> simp [D, Di, sl2EllipticGammaMat, sl2EllipticGammaPrimeMat,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat]
  · field_simp [hαne]; rw [hα2]
  · field_simp [hαne, show (3 : K) ≠ 0 by norm_num]; rw [hα2]

private lemma padic3_norm_sq_add_sq (x y : ℚ_[3]) : max (‖x‖ ^ 2) (‖y‖ ^ 2) ≤ ‖x ^ 2 + y ^ 2‖ := by
  have hmain : ∀ a b : ℚ_[3], ‖b‖ ≤ ‖a‖ → ‖a‖ ^ 2 ≤ ‖a ^ 2 + b ^ 2‖ := by
    intro a b hle; by_cases ha : a = 0
    · simp [ha]
    · let t : ℤ_[3] := ⟨b / a, (PadicInt.mem_subring_iff 3).mpr
        (by rw [norm_div]; exact div_le_one_of_le₀ hle (norm_nonneg _))⟩
      have hno : ∀ r : ZMod 3, 1 + r ^ 2 ≠ 0 := by decide
      have h1t : ‖((1 + t ^ 2 : ℤ_[3]) : ℚ_[3])‖ = 1 := le_antisymm (PadicInt.norm_le_one _)
        (not_lt.mp fun hlt ↦ hno (PadicInt.toZMod t) <| by
          have hz : PadicInt.toZMod (1 + t ^ 2) = 0 := by
            rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
              Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def]
            exact hlt
          simpa [map_add, map_one, map_pow] using hz)
      have hfac : a ^ 2 + b ^ 2 = a ^ 2 * ((1 + t ^ 2 : ℤ_[3]) : ℚ_[3]) := by
        change a ^ 2 + b ^ 2 = a ^ 2 * (1 + (b / a) ^ 2); field_simp [ha]
      rw [hfac, norm_mul, h1t, mul_one, norm_pow]
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact max_le (hmain x y h) ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans (hmain x y h))
  · rw [add_comm]
    exact max_le ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans (hmain y x h)) (hmain y x h)

private lemma padic3_norm_le_of_sq_le {x : ℚ_[3]} {n : ℤ}
    (h : ‖x‖ ^ 2 ≤ (3 : ℝ) ^ (2 * n + 1)) : ‖x‖ ≤ (3 : ℝ) ^ n := by
  by_cases hx : x = 0
  · rw [hx, norm_zero]; exact zpow_nonneg (by norm_num) n
  · rw [Padic.norm_eq_zpow_neg_valuation hx] at h ⊢; rw [← zpow_natCast, ← zpow_mul] at h
    have hle := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)).le_iff_le.mp h
    exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)).monotone (by omega)

private lemma sl2_conj_antidiag (M : SL(2, ℚ_[3])) (u v : ℚ_[3])
    (huv : (Matrix.of ![![0, u], ![v, 0]]).det = 1) :
    let X : SL(2, ℚ_[3]) := ⟨Matrix.of ![![0, u], ![v, 0]], huv⟩
    (M⁻¹ * X * M).1 1 0 = v * M.1 0 0 ^ 2 - u * M.1 1 0 ^ 2 ∧
      (M⁻¹ * X * M).1 0 1 = -(v * M.1 0 1 ^ 2 - u * M.1 1 1 ^ 2) := by
  intro X; refine ⟨?_, ?_⟩ <;>
    (rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv]
     simp [X, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring)

/-- No $\mathrm{SL}_2(\mathbb{Q}_3)$-conjugate of $\gamma'$ lies in $K_G$. -/
theorem sl2EllipticGammaPrime_conj_notMem_hyperspecial (h : LocalPoints ℚ_[3] sl2Scheme3) :
    h⁻¹ * sl2EllipticGammaPrime * h ∉ hyperspecialSubgroup ℚ_[3] sl2Scheme3 := by
  intro hmem; rw [mem_hyperspecialSubgroup_sl2_iff] at hmem; let M := sl2LocalPointsEquiv ℚ_[3] h
  have h3n : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 3)
  have hbound : ∀ x y : ℚ_[3], ‖(1 / 3 : ℚ_[3]) * x ^ 2 - (-3 : ℚ_[3]) * y ^ 2‖ ≤ 1 →
      ‖x‖ ≤ 3⁻¹ ∧ ‖y‖ ≤ 1 := fun x y hxy ↦ by
    have heq : (1 / 3 : ℚ_[3]) * x ^ 2 - (-3 : ℚ_[3]) * y ^ 2 =
        3 * ((x / 3) ^ 2 + y ^ 2) := by field_simp [show (3 : ℚ_[3]) ≠ 0 by norm_num]; ring
    rw [heq, norm_mul, h3n] at hxy; have hsq := (padic3_norm_sq_add_sq (x / 3) y).trans
      (by linarith : ‖(x / 3) ^ 2 + y ^ 2‖ ≤ 3)
    have hx : ‖x‖ ^ 2 ≤ (3 : ℝ) ^ (2 * (-1 : ℤ) + 1) := by
      have h1 := (le_max_left _ _).trans hsq; rw [norm_div, h3n] at h1; norm_num at h1 ⊢; linarith
    have hy : ‖y‖ ^ 2 ≤ (3 : ℝ) ^ (2 * (0 : ℤ) + 1) := by
      simpa using (le_max_right _ _).trans hsq
    exact ⟨by simpa using padic3_norm_le_of_sq_le hx, by simpa using padic3_norm_le_of_sq_le hy⟩
  have hconj := sl2_conj_antidiag M (-3) (1 / 3) sl2EllipticGammaPrimeMat.2
  have hm : ∀ i j : Fin 2, ‖(M⁻¹ * sl2EllipticGammaPrimeMat * M).1 i j‖ ≤ 1 := fun i j ↦ by
    have h1 := hmem i j
    rw [map_mul, map_mul, map_inv, sl2EllipticGammaPrime, MulEquiv.apply_symm_apply] at h1
    exact h1
  obtain ⟨ha, hc⟩ := hbound (M.1 0 0) (M.1 1 0) (hconj.1 ▸ hm 1 0)
  obtain ⟨hb, hd⟩ := hbound (M.1 0 1) (M.1 1 1) (by rw [← norm_neg, ← hconj.2]; exact hm 0 1)
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
  have htri : (1 : ℝ) ≤ ‖M.1 0 0‖ * ‖M.1 1 1‖ + ‖M.1 0 1‖ * ‖M.1 1 0‖ := by
    simpa [hdet, norm_mul] using norm_sub_le (M.1 0 0 * M.1 1 1) (M.1 0 1 * M.1 1 0)
  nlinarith [norm_nonneg (M.1 0 0), norm_nonneg (M.1 0 1),
    norm_nonneg (M.1 1 0), norm_nonneg (M.1 1 1)]

/-- **Non-Rational Conjugacy in $\mathrm{SL}_2(\mathbb{Q}_3)$**: $\gamma \not\sim \gamma'$. -/
theorem not_isRationallyConjugate_sl2Elliptic :
    ¬ IsRationallyConjugate ℚ_[3] sl2Scheme3 sl2EllipticGamma sl2EllipticGammaPrime := by
  rintro ⟨h, hh⟩
  have hinv : (h⁻¹)⁻¹ * sl2EllipticGammaPrime * h⁻¹ = sl2EllipticGamma := by rw [← hh]; group
  exact sl2EllipticGammaPrime_conj_notMem_hyperspecial h⁻¹
    (hinv ▸ sl2EllipticGamma_mem_hyperspecial)

/-- Negative `[Nontrivial]` witness for `IsStablyConjugate` on $\mathrm{SL}_2(\mathbb{Q}_3)$:
$1$ and the elliptic element $\gamma$ are not stably conjugate. -/
theorem not_isStablyConjugate_sl2_one_elliptic :
    ¬ IsStablyConjugate ℚ_[3] sl2Scheme3 1 sl2EllipticGamma := by
  rw [isStablyConjugate_one_iff]; intro h
  have hmat := congrArg (fun x ↦ (sl2LocalPointsEquiv ℚ_[3] x).1 0 0) h
  simp [sl2EllipticGammaMat] at hmat

/-- Exact vanishing $O_{\gamma'}(\mathbf{1}_{K_G}, \mu) = 0$ for every Borel orbit measure $\mu$
on the rational conjugacy class of $\gamma'$ in $\mathrm{SL}_2(\mathbb{Q}_3)$. -/
theorem orbitalIntegral_sl2EllipticGammaPrime_eq_zero
    (μ : OrbitMeasure ℚ_[3] sl2Scheme3 sl2EllipticGammaPrime) :
    orbitalIntegral ℚ_[3] sl2Scheme3 sl2EllipticGammaPrime
      (sphericalHeckeUnit ℚ_[3] sl2Scheme3) μ = 0 :=
  orbitalIntegral_eq_zero_of_disjoint _ _ _ _ _ fun g ↦
    sphericalHeckeUnit_apply_of_notMem _ _ (sl2EllipticGammaPrime_conj_notMem_hyperspecial g)

/-- Conjugation criterion $h^{-1} \gamma h \in K_G \iff h \in K_G$ for the elliptic element
$\gamma \in \mathrm{SL}_2(\mathbb{Q}_3)$. -/
theorem sl2EllipticGamma_conj_mem_hyperspecial_iff (h : LocalPoints ℚ_[3] sl2Scheme3) :
    h⁻¹ * sl2EllipticGamma * h ∈ hyperspecialSubgroup ℚ_[3] sl2Scheme3 ↔
      h ∈ hyperspecialSubgroup ℚ_[3] sl2Scheme3 := by
  refine ⟨fun hmem ↦ ?_, fun hh ↦ Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.inv_mem _ hh) sl2EllipticGamma_mem_hyperspecial) hh⟩
  rw [mem_hyperspecialSubgroup_sl2_iff] at hmem ⊢; let M := sl2LocalPointsEquiv ℚ_[3] h
  have hconj := sl2_conj_antidiag M (-1) 1 sl2EllipticGammaMat.2
  have hm : ∀ i j : Fin 2, ‖(M⁻¹ * sl2EllipticGammaMat * M).1 i j‖ ≤ 1 := fun i j ↦ by
    have h1 := hmem i j
    rw [map_mul, map_mul, map_inv, sl2EllipticGamma, MulEquiv.apply_symm_apply] at h1; exact h1
  have hsq1 : max (‖M.1 0 0‖ ^ 2) (‖M.1 1 0‖ ^ 2) ≤ 1 := by
    refine (padic3_norm_sq_add_sq _ _).trans ?_
    have h10 := hm 1 0
    have hc1 : (M⁻¹ * sl2EllipticGammaMat * M).1 1 0 = M.1 0 0 ^ 2 + M.1 1 0 ^ 2 := by
      have h := hconj.1; change (M⁻¹ * sl2EllipticGammaMat * M).1 1 0 = _ at h; rw [h]; ring
    rwa [hc1] at h10
  have hsq2 : max (‖M.1 0 1‖ ^ 2) (‖M.1 1 1‖ ^ 2) ≤ 1 := by
    refine (padic3_norm_sq_add_sq _ _).trans ?_
    have h01 := hm 0 1
    have hc2 : (M⁻¹ * sl2EllipticGammaMat * M).1 0 1 = -(M.1 0 1 ^ 2 + M.1 1 1 ^ 2) := by
      have h := hconj.2; change (M⁻¹ * sl2EllipticGammaMat * M).1 0 1 = _ at h; rw [h]; ring
    rw [hc2, norm_neg] at h01; exact h01
  have hle_of_sq : ∀ x : ℝ, x ^ 2 ≤ 1 → x ≤ 1 := fun x hx ↦ by nlinarith
  have h00 : ‖M.1 0 0‖ ≤ 1 := hle_of_sq _ ((le_max_left _ _).trans hsq1)
  have h10 : ‖M.1 1 0‖ ≤ 1 := hle_of_sq _ ((le_max_right _ _).trans hsq1)
  have h01 : ‖M.1 0 1‖ ≤ 1 := hle_of_sq _ ((le_max_left _ _).trans hsq2)
  have h11 : ‖M.1 1 1‖ ≤ 1 := hle_of_sq _ ((le_max_right _ _).trans hsq2)
  intro i j; fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- Exact evaluation $O_\gamma(\mathbf{1}_{K_G}, \mu) = 1$ for normalized Borel measure $\mu$. -/
theorem orbitalIntegral_sl2EllipticGamma_eq_one
    (μ : OrbitMeasure ℚ_[3] sl2Scheme3 sl2EllipticGamma)
    (hμ : μ (Quotient.mk (QuotientGroup.rightRel
        (centralizerSubgroup ℚ_[3] sl2Scheme3 sl2EllipticGamma)) ''
      (hyperspecialSubgroup ℚ_[3] sl2Scheme3 : Set _)) = 1) :
    orbitalIntegral ℚ_[3] sl2Scheme3 sl2EllipticGamma (sphericalHeckeUnit ℚ_[3] sl2Scheme3) μ =
      1 := by
  let H := centralizerSubgroup ℚ_[3] sl2Scheme3 sl2EllipticGamma
  let K := hyperspecialSubgroup ℚ_[3] sl2Scheme3
  let A : Set (RightCosetQuotient H) := Quotient.mk (QuotientGroup.rightRel H) '' (K : Set _)
  let _ : MeasurableSpace (RightCosetQuotient H) := borel _
  let _ : BorelSpace (RightCosetQuotient H) := ⟨rfl⟩
  have hHK : H ≤ K := fun h hh ↦ by
    rw [← sl2EllipticGamma_conj_mem_hyperspecial_iff h,
      show h⁻¹ * sl2EllipticGamma * h = sl2EllipticGamma by
        rw [mul_assoc, (mem_centralizerSubgroup_iff _ _).mp hh, ← mul_assoc, inv_mul_cancel,
          one_mul]]
    exact sl2EllipticGamma_mem_hyperspecial
  have hiff : ∀ g : LocalPoints ℚ_[3] sl2Scheme3,
      Quotient.mk (QuotientGroup.rightRel H) g ∈ A ↔ g ∈ K := fun g ↦ ⟨fun ⟨k, hkK, hkg⟩ ↦ by
        simpa using K.mul_mem (hHK (QuotientGroup.rightRel_apply.mp (Quotient.exact hkg))) hkK,
      fun hg ↦ ⟨g, hg, rfl⟩⟩
  have hAmeas : MeasurableSet A := IsOpen.measurableSet <| by
    rw [isOpen_coinduced]; convert isOpen_hyperspecialSubgroup ℚ_[3] sl2Scheme3 using 1
    exact Set.ext hiff
  have hfn : (fun q ↦ sphericalHeckeUnit ℚ_[3] sl2Scheme3
      (conjOrbEval ℚ_[3] sl2Scheme3 sl2EllipticGamma q)) =
      Set.indicator A (fun _ ↦ (1 : ℂ)) := funext fun q ↦ Quotient.inductionOn q fun g ↦ by
      by_cases hg : g ∈ K
      · rw [conjOrbEval_mk, sphericalHeckeUnit_apply_of_mem _ _
          ((sl2EllipticGamma_conj_mem_hyperspecial_iff g).mpr hg),
          Set.indicator_of_mem ((hiff g).mpr hg)]
      · rw [conjOrbEval_mk, sphericalHeckeUnit_apply_of_notMem _ _
          (fun h ↦ hg ((sl2EllipticGamma_conj_mem_hyperspecial_iff g).mp h)),
          Set.indicator_of_notMem (fun h ↦ hg ((hiff g).mp h))]
  rw [orbitalIntegral_def, hfn]
  simpa [A, H, K, measureReal_def, hμ] using integral_indicator_const (μ := μ) (1 : ℂ) hAmeas

/-- **Sharpness Counterexample 1 ($\kappa$-Orbital Summation)**: $\gamma' \sim_{\mathrm{st}}
\gamma$ in $\mathrm{SL}_2(\mathbb{Q}_3)$, yet
$O_{\gamma'}(\mathbf{1}_K) \ne O_\gamma(\mathbf{1}_K)$. -/
theorem sharpness_kappa_summation_sl2 (μ : OrbitMeasure ℚ_[3] sl2Scheme3 sl2EllipticGamma)
    (μ' : OrbitMeasure ℚ_[3] sl2Scheme3 sl2EllipticGammaPrime)
    (hμ : μ (Quotient.mk (QuotientGroup.rightRel
        (centralizerSubgroup ℚ_[3] sl2Scheme3 sl2EllipticGamma)) ''
      (hyperspecialSubgroup ℚ_[3] sl2Scheme3 : Set _)) = 1) :
    IsStablyConjugate ℚ_[3] sl2Scheme3 sl2EllipticGamma sl2EllipticGammaPrime ∧
      orbitalIntegral ℚ_[3] sl2Scheme3 sl2EllipticGammaPrime
          (sphericalHeckeUnit ℚ_[3] sl2Scheme3) μ' ≠
        orbitalIntegral ℚ_[3] sl2Scheme3 sl2EllipticGamma
          (sphericalHeckeUnit ℚ_[3] sl2Scheme3) μ := by
  refine ⟨isStablyConjugate_sl2Elliptic, ?_⟩
  rw [orbitalIntegral_sl2EllipticGammaPrime_eq_zero μ',
    orbitalIntegral_sl2EllipticGamma_eq_one μ hμ]; norm_num

/-- **Sharpness Counterexample 2 (`IsStronglyRegularSemisimple`)**: $1 \in \mathrm{SL}_2(F)$ is
not strongly regular semisimple because $\mathrm{SL}_2(\overline{F})$ is non-abelian. -/
theorem not_isStronglyRegularSemisimple_sl2_one (F : Type u) [Field F] [ValuativeRel F] :
    ¬ IsStronglyRegularSemisimple F (SpecialLinear.finiteTypeCoordinateHopfAlgebra 𝒪[F] 2) 1 := by
  rintro ⟨I, hI, hcent⟩; let _ : Coalgebra.IsCocomm F (CommHopfAlgCat.quotient _ I) :=
    ((TauCeti.HopfIdeal.isMaximalTorus_iff F _ I).mp hI).1.isCocomm F _
  have hcomm := CommHopfAlgCat.instIsMulCommutativeQuotientPointsSubgroup
    (genericFiber F (SpecialLinear.finiteTypeCoordinateHopfAlgebra 𝒪[F] 2)).obj I
    (CommAlgCat.of F (AlgebraicClosure F))
  rw [show Subgroup.centralizer
      {geomPointsInclusion F (SpecialLinear.finiteTypeCoordinateHopfAlgebra 𝒪[F] 2) 1} = ⊤ by
    rw [map_one]; ext x; simp [Subgroup.mem_centralizer_iff]] at hcent
  let K := AlgebraicClosure F
  let A : SL(2, K) := ⟨Matrix.of ![![1, 1], ![0, 1]], by rw [Matrix.det_fin_two]; norm_num⟩
  let B : SL(2, K) := ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; norm_num⟩
  have hAB : A * B = B * A := by
    simpa using congrArg (sl2GeomPointsEquiv F) (congrArg Subtype.val
      (hcomm.is_comm.comm ⟨(sl2GeomPointsEquiv F).symm A, by rw [hcent]; trivial⟩
        ⟨(sl2GeomPointsEquiv F).symm B, by rw [hcent]; trivial⟩))
  have h00 : (A.1 * B.1) 0 0 = (B.1 * A.1) 0 0 :=
    congrFun (congrFun (congrArg Subtype.val hAB) 0) 0
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Negative witness for `IsUnramifiedEndoscopicMatching`: the non-regular identity element
$1 \in \mathrm{SL}_2(\mathbb{Q}_3)$ does not satisfy endoscopic matching. -/
theorem not_isUnramifiedEndoscopicMatching_sl2_one :
    ¬ IsUnramifiedEndoscopicMatching ℚ_[3] sl2Scheme3 sl2Scheme3 1 1 := by
  rintro ⟨IG, -, -, hIG, -, hcentG, -⟩
  exact not_isStronglyRegularSemisimple_sl2_one ℚ_[3] ⟨IG, hIG, hcentG⟩
end BaseCaseSL2AndSharpness
end AutomorphicForm
end
public noncomputable section
open CategoryTheory MeasureTheory TauCeti TauCeti.ClassFieldTheory ValuativeRel WithConv
open scoped BigOperators TensorProduct MonoidalCategory
namespace AutomorphicForm
section TateNakayamaKappa
private def localTateNakayamaFun (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (L : NormalLayer (AbsoluteGaloisGroup F)) {r : ℕ}
    (ρM : Representation ℤ L.Gal (Fin r → ℤ))
    (x : _root_.tateCohomology (Rep.of ρM) (-1)) :
    groupCohomology (Rep.of ρM ⊗ L.rep (unitsFormation F)) 1 :=
  let M : Rep ℤ L.Gal := Rep.of ρM; let C : Rep ℤ L.Gal := L.rep (unitsFormation F)
  ((_root_.TateCohomology.isoGroupCohomology 1).app (M ⊗ C)).hom
    (TauCeti.TateCohomology.cup M C (-1) 2 1 (by decide) x
      (((_root_.TateCohomology.isoGroupCohomology 2).app C).inv
        ((localClassFormation F).fundamentalClass L)))

private lemma localTateNakayamaFun_zero (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (L : NormalLayer (AbsoluteGaloisGroup F)) {r : ℕ}
    (ρM : Representation ℤ L.Gal (Fin r → ℤ)) :
    localTateNakayamaFun F L ρM 0 = 0 := by
  let M : Rep ℤ L.Gal := Rep.of ρM; let C : Rep ℤ L.Gal := L.rep (unitsFormation F)
  let cMap := TauCeti.TateCohomology.cup M C (-1) 2 1 (by decide)
  have hc0 : cMap 0 = 0 := AddMonoidHom.map_zero cMap.toAddMonoidHom
  dsimp only [localTateNakayamaFun]
  change ((_root_.TateCohomology.isoGroupCohomology 1).app (M ⊗ C)).hom.hom (cMap 0 _) = 0
  rw [hc0, LinearMap.zero_apply, map_zero]

private lemma rep_cohom_map_congr {G₁ G₂ : Type} [Group G₁] [Group G₂]
    {A : Rep ℤ G₁} {B : Rep ℤ G₂} {f₁ f₂ : G₁ →* G₂} (hf : f₁ = f₂)
    (φ₁ : Rep.res f₁ B ⟶ A) (φ₂ : Rep.res f₂ B ⟶ A)
    (hφ : φ₁.hom.toLinearMap = φ₂.hom.toLinearMap) (n : ℕ) :
    groupCohomology.map f₁ φ₁ n = groupCohomology.map f₂ φ₂ n := by
  subst hf; congr 1; exact Rep.hom_ext (Representation.IntertwiningMap.ext hφ)

private lemma rep_cohom_res_gen {Γ K : Type} [Group Γ] [Group K] (C : Rep ℤ Γ) (A : Rep ℤ K)
    (S : Subgroup Γ) (e : K ≃* ↥S) (j : K →* Γ) (hj : ∀ k, S.subtype (e k) = j k)
    (rIso : A ≅ Rep.res j C) (u : groupCohomology C 2)
    (hgen : ∀ y : groupCohomology A 2, ∃ m : ℤ, m • groupCohomology.map j rIso.inv 2 u = y)
    (x : groupCohomology (Rep.res S.subtype C) 2) :
    ∃ m : ℤ, m • groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype C)) 2 u = x := by
  let φInv : Rep.res e.toMonoidHom (Rep.res S.subtype C) ⟶ A :=
    Rep.ofHom ⟨rIso.inv.hom.toLinearMap, fun k ↦ LinearMap.ext fun v ↦ by
      change rIso.inv.hom (C.ρ (S.subtype (e k)) v) = _
      rw [hj k]; exact Rep.hom_comm_apply rIso.inv k v⟩
  let φHom : Rep.res e.symm.toMonoidHom A ⟶ Rep.res S.subtype C :=
    Rep.ofHom ⟨rIso.hom.hom.toLinearMap, fun s ↦ LinearMap.ext fun v ↦ by
      change rIso.hom.hom (A.ρ (e.symm s) v) = C.ρ (S.subtype s) (rIso.hom.hom v)
      rw [show S.subtype s = j (e.symm s) by rw [← hj (e.symm s), e.apply_symm_apply]]
      exact Rep.hom_comm_apply rIso.hom (e.symm s) v⟩
  let fInv := groupCohomology.map e.toMonoidHom φInv 2
  let fHom := groupCohomology.map e.symm.toMonoidHom φHom 2
  have hleft (y : groupCohomology (Rep.res S.subtype C) 2) : fHom (fInv y) = y := by
    let ψ : Rep.res (e.toMonoidHom.comp e.symm.toMonoidHom) (Rep.res S.subtype C) ⟶
        Rep.res S.subtype C :=
      Rep.ofHom ⟨((Rep.resFunctor e.symm.toMonoidHom).map φInv ≫ φHom).hom.toLinearMap,
        fun s ↦ ((Rep.resFunctor e.symm.toMonoidHom).map φInv ≫ φHom).hom.2 s⟩
    have hc1 : fInv ≫ fHom = groupCohomology.map (e.toMonoidHom.comp e.symm.toMonoidHom) ψ 2 :=
      (groupCohomology.map_comp e.toMonoidHom e.symm.toMonoidHom φInv φHom 2).symm
    let idS : Rep.res (MonoidHom.id ↥S) (Rep.res S.subtype C) ⟶ Rep.res S.subtype C :=
      𝟙 (Rep.res S.subtype C)
    have hc2 := rep_cohom_map_congr (MonoidHom.ext e.apply_symm_apply) ψ idS
      (LinearMap.ext fun v ↦ by
        exact LinearMap.congr_fun (congrArg (fun q ↦ q.hom.toLinearMap) rIso.inv_hom_id) v) 2
    change (fInv ≫ fHom) y = y; rw [hc1, hc2, groupCohomology.map_id]; rfl
  have hres : fInv (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype C)) 2 u) =
      groupCohomology.map j rIso.inv 2 u := by
    let ψ : Rep.res (S.subtype.comp e.toMonoidHom) C ⟶ A :=
      Rep.ofHom ⟨rIso.inv.hom.toLinearMap, fun k ↦ φInv.hom.2 k⟩
    have hc1 : groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype C)) 2 ≫ fInv =
        groupCohomology.map (S.subtype.comp e.toMonoidHom) ψ 2 :=
      (groupCohomology.map_comp S.subtype e.toMonoidHom (𝟙 _) φInv 2).symm
    have hc2 := rep_cohom_map_congr (MonoidHom.ext hj) ψ rIso.inv rfl 2
    change (groupCohomology.map S.subtype (𝟙 _) 2 ≫ fInv) u = _; rw [hc1, hc2]
  obtain ⟨m, hm⟩ := hgen (fInv x); exact ⟨m, by rw [← hleft x, ← hm, map_zsmul, ← hres, hleft]⟩

private theorem localTateNakayamaFun_bijective (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (L : NormalLayer (AbsoluteGaloisGroup F))
    {r : ℕ} (ρM : Representation ℤ L.Gal (Fin r → ℤ)) :
    Function.Bijective (localTateNakayamaFun F L ρM) := by
  let M : Rep ℤ L.Gal := Rep.of ρM; let C : Rep ℤ L.Gal := L.rep (unitsFormation F)
  let cf := localClassFormation F; let subIso (S : Subgroup L.Gal) [Fintype S] (n : ℕ) [NeZero n] :
      groupCohomology (Rep.res S.subtype C) n ≅ (L.subgroupLayer S).H (unitsFormation F) n :=
    ((_root_.TateCohomology.isoGroupCohomology n).app (Rep.res S.subtype C)).symm ≪≫
      (L.subgroupLayerTateIso (unitsFormation F) S n).symm ≪≫
      (L.subgroupLayer S).tateHIsoH (unitsFormation F) n
  have hcup := TauCeti.TateCohomology.cup_bijective_of_forall_isPGroup_of_lTensor_injective
    (M := M) C (cf.fundamentalClass L)
    (fun p _ S _ ↦ by
      let _ : Fintype S := Fintype.ofFinite S; have := cf.h1_subgroupLayer L S
      exact (ModuleCat.isZero_of_subsingleton _).of_iso (subIso S 1))
    (fun p _ S _ x ↦ rep_cohom_res_gen C ((L.subgroupLayer S).rep (unitsFormation F)) S
      (L.subgroupGalEquiv S) (L.subgroupRestriction S).galHom (L.subgroupGalEquiv_apply_coe S)
      ((L.subgroupRestriction S).repIso (unitsFormation F)) (cf.fundamentalClass L)
      (fun y ↦ by
        rw [← LayerRestriction.cohomologyRes_def]
        exact (cf.fundamentalClass_restrict_generates L S y).imp fun _ h ↦ h.symm) x)
    (fun p _ S _ ↦ by
      let _ : Fintype S := Fintype.ofFinite S
      exact (Nat.card_congr (subIso S 2).toLinearEquiv.toEquiv).trans
        (cf.card_H2_subgroupLayer L S))
    (fun f _ hf _ _ ↦ Module.Flat.lTensor_preserves_injective_linearMap (M := Fin r → ℤ) f hf)
    (-1) 1 (by decide)
  exact (ConcreteCategory.bijective_of_isIso
    ((_root_.TateCohomology.isoGroupCohomology 1).app (M ⊗ C)).hom).comp hcup

private def evalInvariantCharHNegOne {Γ : Type} [Group Γ] [Fintype Γ] {r : ℕ}
    (ρM : Representation ℤ Γ (Fin r → ℤ)) (s : Multiplicative (Fin r → ℤ) →* ℂˣ)
    (hs : ∀ (g : Γ) (v : Fin r → ℤ),
      s (Multiplicative.ofAdd (ρM g v)) = s (Multiplicative.ofAdd v)) :
    Multiplicative (_root_.tateCohomology (Rep.of ρM) (-1)) →* ℂˣ :=
  let M : Rep ℤ Γ := Rep.of ρM; let sAdd : (LinearMap.ker M.ρ.norm) →+ Additive ℂˣ :=
    { toFun x := Additive.ofMul (s (Multiplicative.ofAdd x.1))
      map_zero' := by change Additive.ofMul (s 1) = 0; rw [map_one]; rfl
      map_add' x y := by
        change Additive.ofMul (s (Multiplicative.ofAdd (x.1 + y.1))) = _
        rw [ofAdd_add, map_mul, ofMul_mul] }
  let Ksub := (Representation.Coinvariants.ker M.ρ).submoduleOf (LinearMap.ker M.ρ.norm)
  have hkill : ∀ y ∈ Ksub.toAddSubgroup, sAdd y = 0 := fun y hy ↦ by
    change y.1 ∈ Representation.Coinvariants.ker M.ρ at hy
    change Additive.ofMul (s (Multiplicative.ofAdd y.1)) = 0
    suffices s (Multiplicative.ofAdd y.1) = 1 by rw [this]; rfl
    exact Submodule.span_induction (p := fun v _ ↦ s (Multiplicative.ofAdd v) = 1) (fun _ hw ↦ by
        rcases Set.mem_range.mp hw with ⟨gv, rfl⟩
        rw [ofAdd_sub, map_div, hs gv.1 gv.2, div_self'])
      (map_one s)
      (fun _ _ _ _ hu hv ↦ by rw [ofAdd_add, map_mul, hu, hv, one_mul])
      (fun a u _ hu ↦ by
        change s (Multiplicative.ofAdd (a • u)) = 1; rw [ofAdd_zsmul, map_zpow, hu, one_zpow]) hy
  AddMonoidHom.toMultiplicative <| (QuotientAddGroup.lift Ksub.toAddSubgroup sAdd hkill).comp
      (TauCeti.TateCohomology.HNegOneIsoNormKernelQuotient M).toLinearEquiv.toAddMonoidHom

private lemma evalInvariantCharHNegOne_pow_card {Γ : Type} [Group Γ] [Fintype Γ] {r : ℕ}
    (ρM : Representation ℤ Γ (Fin r → ℤ)) (s : Multiplicative (Fin r → ℤ) →* ℂˣ)
    (hs : ∀ (g : Γ) (v : Fin r → ℤ),
      s (Multiplicative.ofAdd (ρM g v)) = s (Multiplicative.ofAdd v))
    (ξ : _root_.tateCohomology (Rep.of ρM) (-1)) :
    (evalInvariantCharHNegOne ρM s hs (Multiplicative.ofAdd ξ)) ^ Fintype.card Γ = 1 := by
  let M : Rep ℤ Γ := Rep.of ρM; rw [← map_pow, ← ofAdd_nsmul]
  suffices Fintype.card Γ • ξ = 0 by rw [this]; exact map_one _
  let iso := (TauCeti.TateCohomology.HNegOneIsoNormKernelQuotient M).toLinearEquiv
  apply iso.injective; rw [map_nsmul, map_zero]
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (iso ξ)
  rw [← hy]; change Submodule.Quotient.mk (Fintype.card Γ • y) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  change (Fintype.card Γ • y.1) ∈ Representation.Coinvariants.ker M.ρ
  have hnorm : ∑ g : Γ, M.ρ g y.1 = 0 := by
    simpa [Representation.norm] using LinearMap.mem_ker.mp y.2
  rw [show Fintype.card Γ • y.1 = -(∑ g : Γ, (M.ρ g y.1 - y.1)) by
    rw [Finset.sum_sub_distrib, hnorm, Finset.sum_const, Finset.card_univ, zero_sub, neg_neg]]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun g _ ↦
    Representation.Coinvariants.sub_mem_ker g y.1)

private lemma evalInvariantCharHNegOne_s_one {Γ : Type} [Group Γ] [Fintype Γ] {r : ℕ}
    (ρM : Representation ℤ Γ (Fin r → ℤ))
    (hs : ∀ (g : Γ) (v : Fin r → ℤ),
      (1 : Multiplicative (Fin r → ℤ) →* ℂˣ) (Multiplicative.ofAdd (ρM g v)) =
        (1 : Multiplicative (Fin r → ℤ) →* ℂˣ) (Multiplicative.ofAdd v))
    (ξ : _root_.tateCohomology (Rep.of ρM) (-1)) :
    evalInvariantCharHNegOne ρM 1 hs (Multiplicative.ofAdd ξ) = 1 := by
  let M : Rep ℤ Γ := Rep.of ρM
  let Ksub := (Representation.Coinvariants.ker M.ρ).submoduleOf (LinearMap.ker M.ρ.norm)
  let s1 : LinearMap.ker M.ρ.norm →+ Additive ℂˣ :=
    { toFun x := Additive.ofMul ((1 : Multiplicative (Fin r → ℤ) →* ℂˣ) (Multiplicative.ofAdd x.1))
      map_zero' := rfl
      map_add' _ _ := by change Additive.ofMul (1 : ℂˣ) = 0 + 0; simp }
  have hk : ∀ y ∈ Ksub.toAddSubgroup, s1 y = 0 := fun _ _ ↦ rfl
  let q := (TauCeti.TateCohomology.HNegOneIsoNormKernelQuotient M).toLinearEquiv ξ
  change Additive.toMul (QuotientAddGroup.lift Ksub.toAddSubgroup s1 hk q) = 1
  exact Quotient.inductionOn' q fun _ ↦ rfl

private lemma torusPointCoord_gal (F : Type) [Field F] [CharZero F] {Q : Type}
    [CommRing Q] [HopfAlgebra F Q]
    {r : ℕ} (ψ : (AlgebraicClosure F ⊗[F] Q) →ₐc[AlgebraicClosure F]
      MonoidAlgebra (AlgebraicClosure F) (Multiplicative (Fin r →₀ ℤ)))
    (hψ : Function.Bijective ψ) (σ : AbsoluteGaloisGroup F)
    (t : HopfAlgebra.points (R := F) (H := Q) (CommAlgCat.of F (AlgebraicClosure F)))
    (j : Fin r) :
    torusPointCoord F ψ hψ (galActPoint F σ t) j =
      ∑ i : Fin r, (charGalEquiv F ψ hψ (galToAlgClosure F σ⁻¹) (Finsupp.single j 1) i) •
        (σ • torusPointCoord F ψ hψ t i) := by
  let a : Fin r →₀ ℤ := charGalEquiv F ψ hψ (galToAlgClosure F σ⁻¹) (Finsupp.single j 1)
  have ha : a = ∑ i : Fin r, a i • Finsupp.single i 1 := by ext i; simp
  have hchar : torusPointCharEval F ψ hψ t (Multiplicative.ofAdd a) = ∏ i : Fin r,
        (torusPointCharEval F ψ hψ t (Multiplicative.ofAdd (Finsupp.single i 1))) ^ (a i) := by
    conv_lhs => rw [ha]
    rw [ofAdd_sum, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [ofAdd_zsmul, map_zpow]
  let φ : (AlgebraicClosure F)ˣ →* (SeparableClosure F)ˣ :=
    Units.map (sepClosureEquivAlgClosure F).symm.toRingEquiv.toRingHom.toMonoidHom
  apply Additive.toMul.injective; apply Units.ext
  have hlhs : ((Additive.toMul (torusPointCoord F ψ hψ (galActPoint F σ t) j) :
      (SeparableClosure F)ˣ) : SeparableClosure F) =
      σ (φ (torusPointCharEval F ψ hψ t (Multiplicative.ofAdd a))) := by
    change (sepClosureEquivAlgClosure F).symm (torusPointCharEval F ψ hψ (galActPoint F σ t) _) = _
    rw [torusPointCharEval_gal]
    have haEq : AddEquiv.toMultiplicative (charGalEquiv F ψ hψ (galToAlgClosure F σ⁻¹))
        (Multiplicative.ofAdd (Finsupp.single j 1)) = Multiplicative.ofAdd a := rfl
    rw [haEq]; change (sepClosureEquivAlgClosure F).symm
      (galToAlgClosure F σ (torusPointCharEval F ψ hψ t (Multiplicative.ofAdd a))) =
      σ ((sepClosureEquivAlgClosure F).symm (torusPointCharEval F ψ hψ t (Multiplicative.ofAdd a)))
    dsimp [galToAlgClosure, φ]; rw [(sepClosureEquivAlgClosure F).symm_apply_apply]
  rw [hlhs, hchar, map_prod, ← Units.coeHom_apply, map_prod, map_prod, toMul_sum,
    ← Units.coeHom_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Units.coeHom_apply, map_zpow, map_zpow₀, toMul_zsmul]; rfl

private lemma exists_splitting_layer (F : Type) [Field F] [CharZero F] [ValuativeRel F]
    (G H : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} 𝒪[F])
    (D : UnramifiedEndoscopicTorusDatum F G H) (hD : D.IsValid) (g : GeomPoints F G) :
    ∃ V : OpenNormalSubgroup (AbsoluteGaloisGroup F), (∀ v ∈ V, galActPoint F v g = g) ∧
      (∀ v ∈ V, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v) = AddEquiv.refl _) := by
  classical
  let e := AlgEquiv.ofBijective D.ψG.toAlgHom hD.2.2.1
  obtain ⟨SG, hSG⟩ := ((genericFiber F G).2 : Algebra.FiniteType F (genericFiber F G).obj).out
  choose sQ hsQ using fun j : Fin D.rank ↦ TensorProduct.exists_finset
      (e.symm (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single j 1)) 1))
  let S₁ := SG.image fun a ↦ (sepClosureEquivAlgClosure F).symm (g.ofConv a)
  let S₂ := Finset.univ.biUnion fun j ↦ (sQ j).image fun p ↦ (sepClosureEquivAlgClosure F).symm p.1
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_fixing_finset F (S₁ ∪ S₂)
  have hfixK (c : AlgebraicClosure F) (hc : (sepClosureEquivAlgClosure F).symm c ∈ S₁ ∪ S₂)
      (v : AbsoluteGaloisGroup F) (hv : v ∈ V) : galToAlgClosure F v c = c := by
    dsimp [galToAlgClosure]; rw [hV _ hc v hv, (sepClosureEquivAlgClosure F).apply_symm_apply]
  refine ⟨V, fun v hv ↦ WithConv.ofConv_injective <| AlgHom.ext fun a ↦ ?_, fun v hv ↦ ?_⟩
  · have ha : a ∈ Algebra.adjoin F (SG : Set (genericFiber F G).obj) := by rw [hSG]; trivial
    exact Algebra.adjoin_induction (fun x hx ↦ by
        rw [galActPoint, AlgHom.mapValue_apply]; change galToAlgClosure F v (g.ofConv x) = _
        exact hfixK (g.ofConv x) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)) v hv)
      (fun _ ↦ by rw [AlgHom.commutes, AlgHom.commutes])
      (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
      (fun _ _ _ _ hx hy ↦ by rw [map_mul, map_mul, hx, hy]) ha
  · have hsingle (j : Fin D.rank) :
        charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v) (Finsupp.single j 1) =
          Finsupp.single j 1 := Multiplicative.ofAdd.injective <|
        MonoidAlgebra.single_left_injective (one_ne_zero' (AlgebraicClosure F)) <|
          (charGalEquiv_single F D.ψG hD.2.2.1 (galToAlgClosure F v) _).symm.trans <| by
          have hfixZ : baseChangeSemilin F (galToAlgClosure F v)
              (e.symm (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single j 1)) 1)) =
              e.symm (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single j 1)) 1) := by
            rw [hsQ j, map_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
            change galToAlgClosure F v p.1 ⊗ₜ[F] p.2 = p.1 ⊗ₜ[F] p.2
            rw [hfixK p.1 (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hp⟩)) v hv]
          exact (congrArg e hfixZ).trans (e.apply_symm_apply _)
    refine AddEquiv.ext fun a ↦ ?_
    have ha : a = ∑ j : Fin D.rank, a j • Finsupp.single j 1 := by ext j; simp
    conv_lhs => rw [ha]
    simp only [map_sum, map_zsmul, hsingle]; exact ha.symm

private def liftLayerGal (F : Type) [Field F] (V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
    (γbar : (NormalLayer.ofOpenNormal V).Gal) : AbsoluteGaloisGroup F :=
  Quotient.out (NormalLayer.galOfOpenNormalEquiv V γbar)

private lemma liftLayerGal_rel (F : Type) [Field F]
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup F)) (σ : AbsoluteGaloisGroup F) :
    σ⁻¹ * liftLayerGal F V ((NormalLayer.galOfOpenNormalEquiv V).symm (QuotientGroup.mk σ)) ∈ V :=
  QuotientGroup.eq.mp <| by
    dsimp only [liftLayerGal]; rw [MulEquiv.apply_symm_apply]
    exact (Quotient.out_eq' (QuotientGroup.mk σ : AbsoluteGaloisGroup F ⧸ V.toSubgroup)).symm
section KappaDef
variable (F : Type) [Field F] [CharZero F] [ValuativeRel F]
  {G H : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} 𝒪[F]}
  (D : UnramifiedEndoscopicTorusDatum F G H) (hD : D.IsValid)
private def coweightGalAct (σ : AbsoluteGaloisGroup F) : (Fin D.rank → ℤ) →ₗ[ℤ] (Fin D.rank → ℤ) :=
  { toFun w j := ∑ i : Fin D.rank,
      charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F σ⁻¹) (Finsupp.single j 1) i * w i
    map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' a w := funext fun j ↦ by
      change ∑ i, _ * (a * w i) = a * ∑ i, _ * w i
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring }

private lemma coweightGalAct_one : coweightGalAct F D hD 1 = LinearMap.id :=
  LinearMap.ext fun w ↦ funext fun j ↦ by
    change ∑ i, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F 1⁻¹) (Finsupp.single j 1) i *
      w i = w j
    rw [inv_one, galToAlgClosure_one, charGalEquiv_refl]
    simp only [AddEquiv.refl_apply, Finsupp.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma coweightGalAct_mul (σ τ : AbsoluteGaloisGroup F) : coweightGalAct F D hD (σ * τ) =
      (coweightGalAct F D hD σ).comp (coweightGalAct F D hD τ) :=
  LinearMap.ext fun w ↦ funext fun j ↦ by
    have htr : charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F (σ * τ)⁻¹) =
        (charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F σ⁻¹)).trans
          (charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F τ⁻¹)) := by
      rw [mul_inv_rev, galToAlgClosure_mul, charGalEquiv_trans]
    let a := charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F σ⁻¹) (Finsupp.single j 1)
    have ha : a = ∑ k : Fin D.rank, a k • Finsupp.single k 1 := by ext k; simp
    have happ : charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F (σ * τ)⁻¹) (Finsupp.single j 1) =
        ∑ k : Fin D.rank, a k •
          charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F τ⁻¹) (Finsupp.single k 1) := by
      let gτ := charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F τ⁻¹)
      change (charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F (σ * τ)⁻¹)) (Finsupp.single j 1) =
        ∑ k : Fin D.rank, a k • gτ (Finsupp.single k 1)
      rw [htr]; change gτ a = _; conv_lhs => rw [ha]
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_zsmul gτ _ _
    have hcoeff (i : Fin D.rank) :
        (charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F (σ * τ)⁻¹) (Finsupp.single j 1)) i =
          ∑ k : Fin D.rank, a k *
            charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F τ⁻¹) (Finsupp.single k 1) i := by
      rw [happ]; exact map_sum (Finsupp.lapply (R := ℕ) i) _ _
    change ∑ i, (charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F (σ * τ)⁻¹)
      (Finsupp.single j 1)) i * w i =
      ∑ k, a k * (∑ i, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F τ⁻¹)
        (Finsupp.single k 1) i * w i)
    simp_rw [hcoeff, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm

private lemma coweightGalAct_eq_of_mem (V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
    (hVchar : ∀ v ∈ V, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v) = AddEquiv.refl _)
    {σ τ : AbsoluteGaloisGroup F} (h : τ⁻¹ * σ ∈ V) :
    coweightGalAct F D hD σ = coweightGalAct F D hD τ := by
  have hv : coweightGalAct F D hD (τ⁻¹ * σ) = LinearMap.id :=
    LinearMap.ext fun w ↦ funext fun j ↦ by
      change ∑ i, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F (τ⁻¹ * σ)⁻¹)
        (Finsupp.single j 1) i * w i = w j
      have hc (i : Fin D.rank) :
          charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F (τ⁻¹ * σ)⁻¹) (Finsupp.single j 1) i =
            if j = i then 1 else 0 := by
        rw [hVchar _ (V.toSubgroup.inv_mem h)]; exact Finsupp.single_apply
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [hc i, ite_eq_right hi.symm, zero_mul])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim), hc j, ite_eq_left rfl, one_mul]
  rw [show σ = τ * (τ⁻¹ * σ) by group, coweightGalAct_mul, hv, LinearMap.comp_id]

private def coweightLayerRep (V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
    (hVchar : ∀ v ∈ V, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v) = AddEquiv.refl _) :
    Representation ℤ (NormalLayer.ofOpenNormal V).Gal (Fin D.rank → ℤ) where
  toFun γbar := coweightGalAct F D hD (liftLayerGal F V γbar)
  map_one' := by
    have h0 := liftLayerGal_rel F V (1 : AbsoluteGaloisGroup F)
    have hq1 : (QuotientGroup.mk (1 : AbsoluteGaloisGroup F) :
        AbsoluteGaloisGroup F ⧸ V.toSubgroup) = 1 := rfl
    rw [hq1, map_one] at h0
    exact (coweightGalAct_eq_of_mem F D hD V hVchar h0).trans (coweightGalAct_one F D hD)
  map_mul' γ₁ γ₂ := by
    let σ₁ := liftLayerGal F V γ₁; let σ₂ := liftLayerGal F V γ₂
    have hmk : (NormalLayer.galOfOpenNormalEquiv V).symm (QuotientGroup.mk (σ₁ * σ₂)) =
        γ₁ * γ₂ := by
      have h1 : (QuotientGroup.mk σ₁ : AbsoluteGaloisGroup F ⧸ V.toSubgroup) =
          NormalLayer.galOfOpenNormalEquiv V γ₁ := Quotient.out_eq' _
      have h2 : (QuotientGroup.mk σ₂ : AbsoluteGaloisGroup F ⧸ V.toSubgroup) =
          NormalLayer.galOfOpenNormalEquiv V γ₂ := Quotient.out_eq' _
      rw [show (QuotientGroup.mk (σ₁ * σ₂) : AbsoluteGaloisGroup F ⧸ V.toSubgroup) =
        QuotientGroup.mk σ₁ * QuotientGroup.mk σ₂ from rfl, h1, h2, ← map_mul,
        MulEquiv.symm_apply_apply]
    have hrel := liftLayerGal_rel F V (σ₁ * σ₂); rw [hmk] at hrel
    exact (coweightGalAct_eq_of_mem F D hD V hVchar hrel).trans (coweightGalAct_mul F D hD σ₁ σ₂)

private lemma coweightLayerRep_mk (V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
    (hVchar : ∀ v ∈ V, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v) = AddEquiv.refl _)
    (σ : AbsoluteGaloisGroup F) :
    coweightLayerRep F D hD V hVchar
      ((NormalLayer.galOfOpenNormalEquiv V).symm (QuotientGroup.mk σ)) = coweightGalAct F D hD σ :=
  coweightGalAct_eq_of_mem F D hD V hVchar (liftLayerGal_rel F V σ)

private lemma coweightLayerRep_s_inv (V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
    (hVchar : ∀ v ∈ V, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v) = AddEquiv.refl _)
    (γbar : (NormalLayer.ofOpenNormal V).Gal) (w : Fin D.rank → ℤ) :
    D.s (Multiplicative.ofAdd (coweightLayerRep F D hD V hVchar γbar w)) =
      D.s (Multiplicative.ofAdd w) := by
  obtain ⟨q, rfl⟩ := (NormalLayer.galOfOpenNormalEquiv V).symm.surjective γbar
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q; rw [coweightLayerRep_mk]
  rcases hD.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, hgal, _⟩
  exact hgal (galToAlgClosure F σ⁻¹) (charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F σ⁻¹))
    (charGalEquiv_coeff F D.ψG hD.2.2.1 (galToAlgClosure F σ⁻¹)) w

private lemma torusCoord_mem_level (V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
    (hVchar : ∀ v ∈ V, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v) = AddEquiv.refl _)
    (t : HopfAlgebra.points (R := F) (H := CommHopfAlgCat.quotient (genericFiber F G).obj D.IG)
      (CommAlgCat.of F (AlgebraicClosure F)))
    (ht : ∀ v ∈ V, galActPoint F v t = t) (j : Fin D.rank) :
    unitsCoeffEquivUnitsFormation F (torusPointCoord F D.ψG hD.2.2.1 t j) ∈
      (unitsFormation F).level (NormalLayer.ofOpenNormal V).top := by
  refine (Formation.mem_level _).mpr fun v hv ↦ ?_
  have hvV : v ∈ V := by rwa [NormalLayer.top_ofOpenNormal] at hv
  rw [← unitsCoeffEquivUnitsFormation_smul]; congr 1
  have hg1 := torusPointCoord_gal F D.ψG hD.2.2.1 v t j; have hc (i : Fin D.rank) :
      charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v⁻¹) (Finsupp.single j 1) i =
        if j = i then 1 else 0 := by
    rw [hVchar v⁻¹ (V.toSubgroup.inv_mem hvV)]; exact Finsupp.single_apply
  have hsum : ∑ i : Fin D.rank,
      charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v⁻¹) (Finsupp.single j 1) i •
        (v • torusPointCoord F D.ψG hD.2.2.1 t i) = v • torusPointCoord F D.ψG hD.2.2.1 t j := by
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [hc i, ite_eq_right hi.symm, zero_smul])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim), hc j, ite_eq_left rfl, one_smul]
  exact (hsum.symm.trans hg1.symm).trans (congrArg (fun p ↦ torusPointCoord F D.ψG hD.2.2.1 p j)
    (ht v hvV))

private def embedTorusPoint (V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
    (hVchar : ∀ v ∈ V, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v) = AddEquiv.refl _)
    (t : HopfAlgebra.points (R := F) (H := CommHopfAlgCat.quotient (genericFiber F G).obj D.IG)
      (CommAlgCat.of F (AlgebraicClosure F)))
    (ht : ∀ v ∈ V, galActPoint F v t = t) :
    (Rep.of (coweightLayerRep F D hD V hVchar) ⊗
      (NormalLayer.ofOpenNormal V).rep (unitsFormation F) :
      Rep ℤ (NormalLayer.ofOpenNormal V).Gal).V :=
  ∑ j : Fin D.rank, (_root_.Pi.single j (1 : ℤ) : Fin D.rank → ℤ) ⊗ₜ[ℤ]
    (⟨unitsCoeffEquivUnitsFormation F (torusPointCoord F D.ψG hD.2.2.1 t j),
      torusCoord_mem_level F D hD V hVchar t ht j⟩ :
      ((NormalLayer.ofOpenNormal V).rep (unitsFormation F)).V)

private lemma embedTorusPoint_congr (V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
    (hVchar : ∀ v ∈ V, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v) = AddEquiv.refl _)
    {t₁ t₂ : HopfAlgebra.points (R := F) (H := CommHopfAlgCat.quotient (genericFiber F G).obj D.IG)
      (CommAlgCat.of F (AlgebraicClosure F))}
    (h : t₁ = t₂) (ht₁ : ∀ v ∈ V, galActPoint F v t₁ = t₁)
    (ht₂ : ∀ v ∈ V, galActPoint F v t₂ = t₂) :
    embedTorusPoint F D hD V hVchar t₁ ht₁ = embedTorusPoint F D hD V hVchar t₂ ht₂ := by
  subst h; rfl

private lemma embedTorusPoint_mul (V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
    (hVchar : ∀ v ∈ V, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v) = AddEquiv.refl _)
    (t₁ t₂ : HopfAlgebra.points (R := F) (H := CommHopfAlgCat.quotient (genericFiber F G).obj D.IG)
      (CommAlgCat.of F (AlgebraicClosure F)))
    (ht₁ : ∀ v ∈ V, galActPoint F v t₁ = t₁) (ht₂ : ∀ v ∈ V, galActPoint F v t₂ = t₂) :
    embedTorusPoint F D hD V hVchar (t₁ * t₂) (fun v hv ↦ by rw [map_mul, ht₁ v hv, ht₂ v hv]) =
      embedTorusPoint F D hD V hVchar t₁ ht₁ + embedTorusPoint F D hD V hVchar t₂ ht₂ := by
  dsimp only [embedTorusPoint]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TensorProduct.tmul_add]; congr 1; apply Subtype.ext
  change unitsCoeffEquivUnitsFormation F (torusPointCoord F D.ψG hD.2.2.1 (t₁ * t₂) j) = _
  rw [torusPointCoord_mul, map_add]; rfl

private lemma coweightGalAct_single (σ : AbsoluteGaloisGroup F) (j : Fin D.rank) :
    coweightGalAct F D hD σ (_root_.Pi.single j 1) = ∑ m : Fin D.rank,
      charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F σ⁻¹) (Finsupp.single m 1) j •
        (_root_.Pi.single m (1 : ℤ) : Fin D.rank → ℤ) := funext fun k ↦ by
  have hej : (_root_.Pi.single j (1 : ℤ) : Fin D.rank → ℤ) = fun i ↦ if i = j then 1 else 0 :=
    funext fun i ↦ _root_.Pi.single_apply j (1 : ℤ) i
  let b (m : Fin D.rank) :=
    charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F σ⁻¹) (Finsupp.single m 1)
  have hL : coweightGalAct F D hD σ (_root_.Pi.single j 1) k = b k j := by
    rw [hej]; change ∑ i : Fin D.rank, b k i * (if i = j then 1 else 0) = b k j
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [ite_eq_right hi, mul_zero])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim), ite_eq_left rfl, mul_one]
  have hR : (∑ m : Fin D.rank, b m j • (_root_.Pi.single m (1 : ℤ) : Fin D.rank → ℤ)) k =
      b k j := by
    rw [Finset.sum_apply, Finset.sum_eq_single k (fun m _ hm ↦ by
        rw [Pi.smul_apply, _root_.Pi.single_apply, ite_eq_right hm.symm, smul_zero])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim),
      Pi.smul_apply, _root_.Pi.single_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
  exact hL.trans hR.symm

private lemma tensor_sum_swap {r : ℕ} {W : Type} [AddCommGroup W] (a : Fin r → Fin r → ℤ)
    (u w : Fin r → W) (hw : ∀ k, ∑ j : Fin r, a k j • u j = w k) :
    ∑ j : Fin r, (∑ k : Fin r, a k j • (_root_.Pi.single k (1 : ℤ) : Fin r → ℤ)) ⊗ₜ[ℤ] u j =
      ∑ k : Fin r, (_root_.Pi.single k (1 : ℤ) : Fin r → ℤ) ⊗ₜ[ℤ] w k := by
  have h1 (j : Fin r) : (∑ k : Fin r, a k j • (_root_.Pi.single k (1 : ℤ) : Fin r → ℤ)) ⊗ₜ[ℤ] u j =
        ∑ k : Fin r, (_root_.Pi.single k (1 : ℤ) : Fin r → ℤ) ⊗ₜ[ℤ] (a k j • u j) :=
    (TensorProduct.sum_tmul _ _ _).trans <|
      Finset.sum_congr rfl fun _ _ ↦ TensorProduct.smul_tmul (R := ℤ) _ _ _
  simp_rw [h1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ (TensorProduct.tmul_sum _ _ _).symm.trans
    (congrArg (_ ⊗ₜ[ℤ] ·) (hw k))

private lemma embedTorusPoint_gal (V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
    (hVchar : ∀ v ∈ V, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v) = AddEquiv.refl _)
    (σ : AbsoluteGaloisGroup F)
    (t : HopfAlgebra.points (R := F) (H := CommHopfAlgCat.quotient (genericFiber F G).obj D.IG)
      (CommAlgCat.of F (AlgebraicClosure F)))
    (ht : ∀ v ∈ V, galActPoint F v t = t) :
    embedTorusPoint F D hD V hVchar (galActPoint F σ t) (fun v hv ↦ by
        rw [← galActPoint_mul_gal, show v * σ = σ * (σ⁻¹ * v * σ) by group,
          galActPoint_mul_gal, ht _ (V.isNormal'.conj_mem' v hv σ)]) =
      (Rep.of (coweightLayerRep F D hD V hVchar) ⊗
        (NormalLayer.ofOpenNormal V).rep (unitsFormation F) :
        Rep ℤ (NormalLayer.ofOpenNormal V).Gal).ρ
        ((NormalLayer.galOfOpenNormalEquiv V).symm (QuotientGroup.mk σ))
        (embedTorusPoint F D hD V hVchar t ht) := by
  let L := NormalLayer.ofOpenNormal V; let C : Rep ℤ L.Gal := L.rep (unitsFormation F)
  let γbar := (NormalLayer.galOfOpenNormalEquiv V).symm (QuotientGroup.mk σ)
  let gL : L.ground.toSubgroup :=
    ⟨σ, (NormalLayer.ground_ofOpenNormal V).symm ▸ OpenSubgroup.mem_top σ⟩
  have hmk : γbar = QuotientGroup.mk gL := (NormalLayer.galOfOpenNormalEquiv V).injective <| by
    dsimp only [γbar]; rw [MulEquiv.apply_symm_apply, NormalLayer.galOfOpenNormalEquiv_mk]
  let cj (j : Fin D.rank) : C.V :=
    ⟨unitsCoeffEquivUnitsFormation F (torusPointCoord F D.ψG hD.2.2.1 t j),
      torusCoord_mem_level F D hD V hVchar t ht j⟩
  have hcj (j : Fin D.rank) : (C.ρ γbar (cj j) : (unitsFormation F).obj.V) =
      unitsCoeffEquivUnitsFormation F (σ • torusPointCoord F D.ψG hD.2.2.1 t j) := by
    have h1 : (C.ρ γbar (cj j) : (unitsFormation F).obj.V) =
        (unitsFormation F).obj.ρ σ (cj j).1 := by rw [hmk]; rfl
    exact h1.trans (unitsCoeffEquivUnitsFormation_smul F σ _).symm
  let MC : Rep ℤ L.Gal := Rep.of (coweightLayerRep F D hD V hVchar) ⊗ C
  unfold embedTorusPoint; rw [map_sum (MC.ρ γbar)]; symm
  refine (Finset.sum_congr rfl fun j _ ↦ congrArg (· ⊗ₜ[ℤ] C.ρ γbar (cj j))
    ((DFunLike.congr_fun (coweightLayerRep_mk F D hD V hVchar σ) _).trans
      (coweightGalAct_single F D hD σ j))).trans
    (tensor_sum_swap _ (fun j ↦ C.ρ γbar (cj j)) _ fun k ↦ Subtype.ext ?_)
  have hR := (congrArg (unitsCoeffEquivUnitsFormation F)
    (torusPointCoord_gal F D.ψG hD.2.2.1 σ t k)).trans (map_sum _ _ _)
  refine (Submodule.coe_sum _ _ _).trans ((Finset.sum_congr rfl fun j _ ↦ ?_).trans hR.symm)
  exact (congrArg _ (hcj j)).trans (map_zsmul (unitsCoeffEquivUnitsFormation F) _ _).symm

private lemma quotientPointsHom_galAct (σ : AbsoluteGaloisGroup F)
    (t : HopfAlgebra.points (R := F) (H := CommHopfAlgCat.quotient (genericFiber F G).obj D.IG)
      (CommAlgCat.of F (AlgebraicClosure F))) :
    CommHopfAlgCat.quotientPointsHom (genericFiber F G).obj D.IG
      (CommAlgCat.of F (AlgebraicClosure F)) (galActPoint F σ t) =
      galActPoint F σ (CommHopfAlgCat.quotientPointsHom (genericFiber F G).obj D.IG
        (CommAlgCat.of F (AlgebraicClosure F)) t) :=
  WithConv.ofConv_injective <| AlgHom.ext fun a ↦ by
    let π := (CommHopfAlgCat.mkQuotient (genericFiber F G).obj D.IG).hom
    have hq (p) : (CommHopfAlgCat.quotientPointsHom (genericFiber F G).obj D.IG
        (CommAlgCat.of F (AlgebraicClosure F)) p).ofConv a = p.ofConv (π a) := by
      change (BialgHom.mapDomain π p).ofConv a = p.ofConv (π a); rw [BialgHom.mapDomain_apply]; rfl
    rw [hq, galActPoint, AlgHom.mapValue_apply, galActPoint, AlgHom.mapValue_apply]
    change galToAlgClosure F σ (t.ofConv (π a)) =
      galToAlgClosure F σ ((CommHopfAlgCat.quotientPointsHom _ _ _ t).ofConv a)
    rw [hq]

private lemma mem_torus_of_conj_eq (γ : LocalPoints F G)
    (hcent : CommHopfAlgCat.quotientPointsSubgroup (genericFiber F G).obj D.IG
      (CommAlgCat.of F (AlgebraicClosure F)) = Subgroup.centralizer {geomPointsInclusion F G γ})
    {γ' : LocalPoints F G} (g : GeomPoints F G)
    (hg : g⁻¹ * geomPointsInclusion F G γ * g = geomPointsInclusion F G γ')
    (σ : AbsoluteGaloisGroup F) :
    g * (galActPoint F σ g)⁻¹ ∈ CommHopfAlgCat.quotientPointsSubgroup
      (genericFiber F G).obj D.IG (CommAlgCat.of F (AlgebraicClosure F)) := by
  rw [hcent, Subgroup.mem_centralizer_iff]; intro y hy; rw [Set.mem_singleton_iff.mp hy]
  have hσg := congrArg (galActPoint F σ) hg
  rw [map_mul, map_mul, map_inv, galActPoint_geomInclusion, galActPoint_geomInclusion, ← hg] at hσg
  calc geomPointsInclusion F G γ * (g * (galActPoint F σ g)⁻¹)
      = g * (g⁻¹ * geomPointsInclusion F G γ * g) * (galActPoint F σ g)⁻¹ := by group
    _ = g * ((galActPoint F σ g)⁻¹ * geomPointsInclusion F G γ * galActPoint F σ g) *
          (galActPoint F σ g)⁻¹ := by rw [← hσg]
    _ = g * (galActPoint F σ g)⁻¹ * geomPointsInclusion F G γ := by group

private def mkH1Class {Γ : Type} [Group Γ] (A : Rep ℤ Γ) (f : Γ → A.V)
    (hf : ∀ g h, f (g * h) = A.ρ g (f h) + f g) : groupCohomology A 1 :=
  _root_.groupCohomology.H1π A ⟨f, (_root_.groupCohomology.mem_cocycles₁_iff f).mpr hf⟩

private lemma mkH1Class_eq_zero {Γ : Type} [Group Γ] (A : Rep ℤ Γ) (f : Γ → A.V)
    (hf : ∀ g h, f (g * h) = A.ρ g (f h) + f g) (x : A.V)
    (hx : ∀ g, A.ρ g x - x = f g) : mkH1Class A f hf = 0 :=
  (_root_.groupCohomology.H1π_eq_zero_iff _).mpr ⟨x, funext hx⟩

private def endoscopicInvH1 (γ : LocalPoints F G)
    (hcent : CommHopfAlgCat.quotientPointsSubgroup (genericFiber F G).obj D.IG
      (CommAlgCat.of F (AlgebraicClosure F)) = Subgroup.centralizer {geomPointsInclusion F G γ})
    {γ' : LocalPoints F G} (g : GeomPoints F G)
    (hg : g⁻¹ * geomPointsInclusion F G γ * g = geomPointsInclusion F G γ')
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
    (hVg : ∀ v ∈ V, galActPoint F v g = g)
    (hVchar : ∀ v ∈ V, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v) = AddEquiv.refl _) :
    groupCohomology (Rep.of (coweightLayerRep F D hD V hVchar) ⊗
      (NormalLayer.ofOpenNormal V).rep (unitsFormation F)) 1 :=
  let L := NormalLayer.ofOpenNormal V
  let MC : Rep ℤ L.Gal := Rep.of (coweightLayerRep F D hD V hVchar) ⊗ L.rep (unitsFormation F)
  let hqInj := CommHopfAlgCat.quotientPointsHom_injective (genericFiber F G).obj D.IG
    (CommAlgCat.of F (AlgebraicClosure F))
  let tCoc (σ : AbsoluteGaloisGroup F) := (mem_torus_of_conj_eq F D γ hcent g hg σ).choose
  have htCoc (σ) := (mem_torus_of_conj_eq F D γ hcent g hg σ).choose_spec
  have htFix (σ v) (hv : v ∈ V) : galActPoint F v (tCoc σ) = tCoc σ := hqInj <| by
    rw [quotientPointsHom_galAct, htCoc, map_mul, map_inv, hVg v hv, ← galActPoint_mul_gal,
      show v * σ = σ * (σ⁻¹ * v * σ) by group, galActPoint_mul_gal,
      hVg _ (V.isNormal'.conj_mem' v hv σ)]
  let f (γbar : L.Gal) : MC.V :=
    embedTorusPoint F D hD V hVchar (tCoc (liftLayerGal F V γbar)) (htFix _)
  have hf_mk (σ : AbsoluteGaloisGroup F) :
      f ((NormalLayer.galOfOpenNormalEquiv V).symm (QuotientGroup.mk σ)) =
        embedTorusPoint F D hD V hVchar (tCoc σ) (htFix σ) := by
    let σ' := liftLayerGal F V ((NormalLayer.galOfOpenNormalEquiv V).symm (QuotientGroup.mk σ))
    have htEq : tCoc σ' = tCoc σ := hqInj <| by
      have hs : σ' = σ * (σ⁻¹ * σ') := by group
      have hgs : galActPoint F σ' g = galActPoint F σ g := by
        rw [hs, galActPoint_mul_gal, hVg _ (liftLayerGal_rel F V σ)]
      rw [htCoc, htCoc, hgs]
    exact embedTorusPoint_congr F D hD V hVchar htEq _ _
  have hcoc : ∀ γ₁ γ₂ : L.Gal, f (γ₁ * γ₂) = (MC.ρ γ₁) (f γ₂) + f γ₁ := fun γ₁ γ₂ ↦ by
    obtain ⟨q₁, rfl⟩ := (NormalLayer.galOfOpenNormalEquiv V).symm.surjective γ₁
    obtain ⟨σ₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨q₂, rfl⟩ := (NormalLayer.galOfOpenNormalEquiv V).symm.surjective γ₂
    obtain ⟨σ₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    have htMul : tCoc (σ₁ * σ₂) = tCoc σ₁ * galActPoint F σ₁ (tCoc σ₂) := hqInj <| by
      rw [htCoc, map_mul, quotientPointsHom_galAct, htCoc, htCoc, map_mul, map_inv,
        galActPoint_mul_gal]; group
    have h12 : (NormalLayer.galOfOpenNormalEquiv V).symm (QuotientGroup.mk σ₁) *
        (NormalLayer.galOfOpenNormalEquiv V).symm (QuotientGroup.mk σ₂) =
        (NormalLayer.galOfOpenNormalEquiv V).symm (QuotientGroup.mk (σ₁ * σ₂)) :=
      (map_mul (NormalLayer.galOfOpenNormalEquiv V).symm _ _).symm
    have hL : f ((NormalLayer.galOfOpenNormalEquiv V).symm (QuotientGroup.mk σ₁) *
        (NormalLayer.galOfOpenNormalEquiv V).symm (QuotientGroup.mk σ₂)) =
        embedTorusPoint F D hD V hVchar (tCoc (σ₁ * σ₂)) (htFix _) :=
      (congrArg f h12).trans (hf_mk (σ₁ * σ₂))
    have hR1 := hf_mk σ₁
    have hR2 : (MC.ρ ((NormalLayer.galOfOpenNormalEquiv V).symm (QuotientGroup.mk σ₁)))
        (f ((NormalLayer.galOfOpenNormalEquiv V).symm (QuotientGroup.mk σ₂))) =
        embedTorusPoint F D hD V hVchar (galActPoint F σ₁ (tCoc σ₂)) (fun v hv ↦ by
            rw [← galActPoint_mul_gal, show v * σ₁ = σ₁ * (σ₁⁻¹ * v * σ₁) by group,
              galActPoint_mul_gal, htFix σ₂ _ (V.isNormal'.conj_mem' v hv σ₁)]) :=
      (congrArg (MC.ρ _) (hf_mk σ₂)).trans
      (embedTorusPoint_gal F D hD V hVchar σ₁ (tCoc σ₂) (htFix σ₂)).symm
    exact hL.trans <| (embedTorusPoint_congr F D hD V hVchar htMul _ _).trans <|
      (embedTorusPoint_mul F D hD V hVchar _ _ _ _).trans <|
        (add_comm _ _).trans (congrArg₂ (· + ·) hR2.symm hR1.symm)
  mkH1Class MC f hcoc

private lemma endoscopicInvH1_eq_zero_of_eq (γ : LocalPoints F G)
    (hcent : CommHopfAlgCat.quotientPointsSubgroup (genericFiber F G).obj D.IG
      (CommAlgCat.of F (AlgebraicClosure F)) = Subgroup.centralizer {geomPointsInclusion F G γ})
    (g : GeomPoints F G)
    (hg : g⁻¹ * geomPointsInclusion F G γ * g = geomPointsInclusion F G γ)
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
    (hVg : ∀ v ∈ V, galActPoint F v g = g)
    (hVchar : ∀ v ∈ V, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v) = AddEquiv.refl _) :
    endoscopicInvH1 F D hD γ hcent g hg V hVg hVchar = 0 := by
  have hqInj := CommHopfAlgCat.quotientPointsHom_injective (genericFiber F G).obj D.IG
    (CommAlgCat.of F (AlgebraicClosure F))
  obtain ⟨t₀, ht₀⟩ : g ∈ CommHopfAlgCat.quotientPointsSubgroup (genericFiber F G).obj D.IG
      (CommAlgCat.of F (AlgebraicClosure F)) := by
    rw [hcent, Subgroup.mem_centralizer_iff]; intro y hy; rw [Set.mem_singleton_iff.mp hy]
    calc geomPointsInclusion F G γ * g = g * (g⁻¹ * geomPointsInclusion F G γ * g) := by group
      _ = g * geomPointsInclusion F G γ := by rw [hg]
  have ht₀Fix (v) (hv : v ∈ V) : galActPoint F v t₀ = t₀ :=
    hqInj (by rw [quotientPointsHom_galAct, ht₀, hVg v hv])
  dsimp only [endoscopicInvH1]
  refine mkH1Class_eq_zero _ _ _ (-embedTorusPoint F D hD V hVchar t₀ ht₀Fix) fun γbar ↦ ?_
  let σ := liftLayerGal F V γbar
  have hmkσ : (NormalLayer.galOfOpenNormalEquiv V).symm (QuotientGroup.mk σ) = γbar := by
    have ho : (QuotientGroup.mk σ : AbsoluteGaloisGroup F ⧸ V.toSubgroup) =
      NormalLayer.galOfOpenNormalEquiv V γbar := Quotient.out_eq' _
    rw [ho, MulEquiv.symm_apply_apply]
  let t := (mem_torus_of_conj_eq F D γ hcent g hg σ).choose
  have ht : t * galActPoint F σ t₀ = t₀ := hqInj <| by
    rw [map_mul, (mem_torus_of_conj_eq F D γ hcent g hg σ).choose_spec,
      quotientPointsHom_galAct, ht₀, inv_mul_cancel_right]
  have htFix1 (v) (hv : v ∈ V) : galActPoint F v t = t := hqInj <| by
    rw [quotientPointsHom_galAct, (mem_torus_of_conj_eq F D γ hcent g hg σ).choose_spec,
      map_mul, map_inv, hVg v hv, ← galActPoint_mul_gal,
      show v * σ = σ * (σ⁻¹ * v * σ) by group, galActPoint_mul_gal,
      hVg _ (V.isNormal'.conj_mem' v hv σ)]
  have htFix2 (v) (hv : v ∈ V) : galActPoint F v (galActPoint F σ t₀) = galActPoint F σ t₀ := by
    rw [← galActPoint_mul_gal, show v * σ = σ * (σ⁻¹ * v * σ) by group,
      galActPoint_mul_gal, ht₀Fix _ (V.isNormal'.conj_mem' v hv σ)]
  have hsum := embedTorusPoint_mul F D hD V hVchar t (galActPoint F σ t₀) htFix1 htFix2
  have hlhs := embedTorusPoint_congr F D hD V hVchar ht
    (fun v hv ↦ by rw [map_mul, htFix1 v hv, htFix2 v hv]) ht₀Fix
  let MC : Rep ℤ (NormalLayer.ofOpenNormal V).Gal :=
    Rep.of (coweightLayerRep F D hD V hVchar) ⊗ (NormalLayer.ofOpenNormal V).rep (unitsFormation F)
  let x₀ := embedTorusPoint F D hD V hVchar t₀ ht₀Fix
  have hgal := (embedTorusPoint_gal F D hD V hVchar σ t₀ ht₀Fix).trans
    (congrArg (fun γ' ↦ (MC.ρ γ') x₀) hmkσ)
  have hadd : x₀ = embedTorusPoint F D hD V hVchar t htFix1 + (MC.ρ γbar) x₀ :=
    hlhs.symm.trans (hsum.trans (congrArg (_ + ·) hgal))
  change (MC.ρ γbar) (-x₀) - (-x₀) = _; rw [map_neg, sub_neg_eq_add, neg_add_eq_sub]
  exact (eq_sub_of_add_eq hadd.symm).symm
section KappaPublic
variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] (γ : LocalPoints F G)
  (hcent : CommHopfAlgCat.quotientPointsSubgroup (genericFiber F G).obj D.IG
    (CommAlgCat.of F (AlgebraicClosure F)) = Subgroup.centralizer {geomPointsInclusion F G γ})
/-- Canonical Langlands--Shelstad--Kottwitz endoscopic character
`κ_s(c) = ⟨inv(γ, γ_c), s⟩⁻¹ ∈ ℂ` on the stable conjugacy classes of `γ ∈ G(F)`, constructed via
the Tate--Nakayama isomorphism `Ĥ⁻¹(Gal(E/F), X_*(T_G)) ≃ H¹(Gal(E/F), T_G(E))` of local class
field theory (`localClassFormation F`). -/
def endoscopicKappa (c : StableConjClassQuot F G γ) : ℂ :=
  let hsc := isStablyConjugate_stableConjRep F G γ c
  let hsp := exists_splitting_layer F G H D hD hsc.choose; let V := hsp.choose
  let ρM := coweightLayerRep F D hD V hsp.choose_spec.2
  let tn := Equiv.ofBijective _ (localTateNakayamaFun_bijective F (NormalLayer.ofOpenNormal V) ρM)
  let ξ := tn.symm (endoscopicInvH1 F D hD γ hcent hsc.choose hsc.choose_spec V
    hsp.choose_spec.1 hsp.choose_spec.2)
  (((evalInvariantCharHNegOne ρM D.s (coweightLayerRep_s_inv F D hD V hsp.choose_spec.2)
    (Multiplicative.ofAdd ξ))⁻¹ : ℂˣ) : ℂ)
include γ hcent
/-- Basepoint normalization `κ_s([γ]) = 1` of the canonical endoscopic character. -/
@[simp] theorem endoscopicKappa_basepoint :
    endoscopicKappa F D hD γ hcent (stableConjBasepoint F G γ) = 1 := by
  have haux : ∀ {γ' : LocalPoints F G} (hγ' : γ = γ') (g : GeomPoints F G)
      (hg : g⁻¹ * geomPointsInclusion F G γ * g = geomPointsInclusion F G γ')
      (V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
      (hVg : ∀ v ∈ V, galActPoint F v g = g)
      (hVc : ∀ v ∈ V, charGalEquiv F D.ψG hD.2.2.1 (galToAlgClosure F v) = AddEquiv.refl _),
      (((evalInvariantCharHNegOne (coweightLayerRep F D hD V hVc) D.s
        (coweightLayerRep_s_inv F D hD V hVc)
        (Multiplicative.ofAdd ((Equiv.ofBijective _ (localTateNakayamaFun_bijective F
          (NormalLayer.ofOpenNormal V) (coweightLayerRep F D hD V hVc))).symm
          (endoscopicInvH1 F D hD γ hcent g hg V hVg hVc))))⁻¹ : ℂˣ) : ℂ) = 1 := by
    intro γ' hγ' g hg V hVg hVc; subst hγ'
    rw [endoscopicInvH1_eq_zero_of_eq F D hD γ hcent g hg V hVg hVc,
      (Equiv.symm_apply_eq _).mpr (localTateNakayamaFun_zero F _ _).symm,
      ofAdd_zero, map_one, inv_one, Units.val_one]
  exact haux (stableConjRep_basepoint F G γ).symm _ _ _ _ _

/-- Every value `κ_s(c)` of the canonical endoscopic character is a root of unity. -/
theorem exists_pow_eq_one_endoscopicKappa (c : StableConjClassQuot F G γ) :
    ∃ n : ℕ, 0 < n ∧ endoscopicKappa F D hD γ hcent c ^ n = 1 := by
  have haux : ∀ {Γ : Type} [Group Γ] [Fintype Γ] (ρM : Representation ℤ Γ (Fin D.rank → ℤ))
      (hs : ∀ g v, D.s (Multiplicative.ofAdd (ρM g v)) = D.s (Multiplicative.ofAdd v)) ξ,
      ∃ n : ℕ, 0 < n ∧ (((evalInvariantCharHNegOne ρM D.s hs
        (Multiplicative.ofAdd ξ))⁻¹ : ℂˣ) : ℂ) ^ n = 1 := fun {Γ} _ _ ρM hs ξ ↦
    ⟨Fintype.card Γ, Fintype.card_pos, by
      rw [← Units.val_pow_eq_pow_val, inv_pow, evalInvariantCharHNegOne_pow_card, inv_one,
        Units.val_one]⟩
  exact haux (coweightLayerRep F D hD _ _) (coweightLayerRep_s_inv F D hD _ _) _

/-- Every value `κ_s(c)` of the canonical endoscopic character lies on the complex unit circle. -/
@[simp] theorem norm_endoscopicKappa (c : StableConjClassQuot F G γ) :
    ‖endoscopicKappa F D hD γ hcent c‖ = 1 := by
  obtain ⟨n, hn, hpow⟩ := exists_pow_eq_one_endoscopicKappa F D hD γ hcent c
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp (by rw [← norm_pow, hpow, norm_one])

/-- For trivial endoscopy `s = 1`, the canonical endoscopic character is identically `1`. -/
theorem endoscopicKappa_eq_one_of_s_eq_one (hs : D.s = 1) (c : StableConjClassQuot F G γ) :
    endoscopicKappa F D hD γ hcent c = 1 := by
  dsimp only [endoscopicKappa]
  have h1 : ∀ {Γ : Type} [Group Γ] [Fintype Γ] (ρM : Representation ℤ Γ (Fin D.rank → ℤ))
      (s : Multiplicative (Fin D.rank → ℤ) →* ℂˣ), s = 1 →
      ∀ (hinv : ∀ g v, s (Multiplicative.ofAdd (ρM g v)) = s (Multiplicative.ofAdd v)) ξ,
      evalInvariantCharHNegOne ρM s hinv (Multiplicative.ofAdd ξ) = 1 := by
    rintro Γ _ _ ρM _ rfl hinv ξ; exact evalInvariantCharHNegOne_s_one ρM hinv ξ
  rw [h1 _ D.s hs, inv_one, Units.val_one]
end KappaPublic
end KappaDef
end TateNakayamaKappa
end AutomorphicForm
end
@[expose] public noncomputable section
open CategoryTheory MeasureTheory TauCeti ValuativeRel WithConv
open scoped BigOperators ENNReal MatrixGroups TensorProduct
namespace AutomorphicForm
/-! ### 2. Unramified Endoscopic Matching Context -/
section FundamentalLemmaPillar
end FundamentalLemmaPillar
section FundamentalLemmaCorollaries
variable (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (G H : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} 𝒪[F])
  (γ : LocalPoints F G) (γH : LocalPoints F H)
  (hG : TauCeti.reductiveCommHopfAlgPropertyOver 𝒪[F] G)
  (hH : TauCeti.reductiveCommHopfAlgPropertyOver 𝒪[F] H)
  (hγ : IsStronglyRegularSemisimple F G γ) (hγH : IsStronglyRegularSemisimple F H γH)
  (hmatch : IsUnramifiedEndoscopicMatching F G H γ γH)
include hG hH hγ hγH hmatch
end FundamentalLemmaCorollaries
end AutomorphicForm
