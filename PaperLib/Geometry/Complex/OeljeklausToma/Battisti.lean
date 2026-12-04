module

public import PaperLib.Geometry.Complex.OeljeklausToma.KahlerPotential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Chart
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.NumberTheory.NumberField.WorkedExamples.Cubic23.Invariants

/-!
# Battisti's Characterization of Locally Conformally Kähler Oeljeklaus–Toma Manifolds

Necessary and sufficient arithmetic criterion for an Oeljeklaus–Toma compact complex manifold
`otManifold σ hadm` (`0 < nrComplexPlaces K`) to admit a locally conformally Kähler (LCK) metric:
`otManifold σ hadm` admits a smooth LCK two-form if and only if every unit `u ∈ U` has constant
modulus across all complex places of `K`. The converse obstruction is proved via global
Kählerization on `otDomain K`, commutator vanishing of the Lee period on `𝓞 K`, and torus
averaging over the compact real torus `((RealPlace K → ℝ) × (ComplexPlace K → ℂ)) / 𝓞 K`. The same
torus-averaging identity with trivial homothety character proves Oeljeklaus and Toma's non-Kähler
theorem (Proposition 2.5) and yields a concrete LCK non-Kähler compact complex surface witness on
the cubic field of discriminant `-23`, all under standard Lean axioms.

## Main declarations

- `OeljeklausToma.equalComplexModuli_of_admitsLCK`: Battisti's torus-averaging obstruction
  showing that if `otManifold σ hadm` admits an LCK two-form then every unit `u ∈ U` has constant
  modulus across all complex places of `K`.
- `OeljeklausToma.admitsLCK_iff_equalComplexModuli`: Battisti's theorem characterizing existence of
  an LCK two-form on `otManifold σ hadm` via `‖σ.emb v₁ (u : K)‖ = ‖σ.emb v₂ (u : K)‖` for all
  `u ∈ U` and `v₁, v₂ : ComplexPlace K`.
- `OeljeklausToma.not_isKahler_otManifold`: no Oeljeklaus–Toma manifold with
  `0 < nrComplexPlaces K` admits a Kähler form (Oeljeklaus–Toma 2005, Proposition 2.5).
- `OeljeklausToma.exists_lck_not_kahler_otManifold_cubic23`: concrete compact complex surface
  witness of discriminant `-23` admitting an LCK metric and no Kähler metric.
-/

public section
noncomputable section

open NumberField NumberField.InfinitePlace MeasureTheory Set TopologicalSpace Filter
open scoped Manifold ContDiff ENNReal Topology TauCeti.ComplexManifold

namespace OeljeklausToma

/-! ### Exactness of closed `1`-forms on `otDomain K` and commutator vanishing on `𝓞 K` -/

/-- Exactness of every closed smooth `1`-form on `otDomain K`, obtained by pulling back along
`otLogDiffeomorph K` to the real vector space `otLogSpace K`. -/
private theorem exists_contMDiffMap_mextDeriv_eq_of_isClosed {K : Type*} [Field K] [NumberField K]
    {θ : TauCeti.SmoothForm 𝓘(ℝ, otModelSpace K) (otDomain K) ℝ 1} (hθ : θ.IsClosed) :
    ∃ f : C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, ℝ), ℝ⟯,
      θ = TauCeti.mextDerivₗ 𝓘(ℝ, otModelSpace K) 0 (TauCeti.SmoothForm.ofFunction f) := by
  let Φ := otLogDiffeomorph K
  let θ_log := TauCeti.SmoothForm.mpullback Φ Φ.contMDiff θ
  have hclosed_log : θ_log ∈ TauCeti.closedForms 𝓘(ℝ, otLogSpace K) (otLogSpace K) 1 := by
    rw [TauCeti.mem_closedForms]
    exact (TauCeti.SmoothForm.isClosed_def _).mp (hθ.mpullback Φ Φ.contMDiff)
  rw [← TauCeti.exactForms_succ_eq_closedForms_normedSpace (otLogSpace K) 0] at hclosed_log
  obtain ⟨g, hg_smooth, hg_d⟩ :=
    TauCeti.exists_contMDiff_mextDeriv_eq_of_mem_exactForms (I := 𝓘(ℝ, otLogSpace K)) hclosed_log
  let g_map : C^∞⟮𝓘(ℝ, otLogSpace K), otLogSpace K; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨g, hg_smooth⟩
  have hθ_log_eq : θ_log =
      TauCeti.mextDerivₗ 𝓘(ℝ, otLogSpace K) 0 (TauCeti.SmoothForm.ofFunction g_map) := by
    refine Subtype.ext ?_
    rw [TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.coe_ofFunction]
    exact hg_d.symm
  let f : C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨g ∘ Φ.symm, hg_smooth.comp Φ.symm.contMDiff⟩
  refine ⟨f, ?_⟩
  have hpb_symm := congrArg (TauCeti.SmoothForm.mpullback Φ.symm Φ.symm.contMDiff) hθ_log_eq
  rw [TauCeti.SmoothForm.mpullback_symm_mpullback,
    ← TauCeti.SmoothForm.mextDerivₗ_mpullback] at hpb_symm
  have hof : TauCeti.SmoothForm.mpullback Φ.symm Φ.symm.contMDiff
      (TauCeti.SmoothForm.ofFunction g_map) = TauCeti.SmoothForm.ofFunction f := by
    ext p u
    have hu : u = 0 := Subsingleton.elim _ _
    subst hu
    rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply,
      TauCeti.SmoothForm.coe_ofFunction, TauCeti.SmoothForm.coe_ofFunction,
      TauCeti.RoughForm.ofFunction_apply, TauCeti.RoughForm.ofFunction_apply]
    rfl
  rwa [hof] at hpb_symm

/-- Given an admissible subgroup `U ≤ (𝓞 K)ˣ`, there exists a unit `u₀ ∈ U` with `u₀ ≠ 1`. -/
private theorem exists_ne_one_of_isAdmissibleSubgroup {K : Type*} [Field K] [NumberField K]
    {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U) :
    ∃ u₀ : U, u₀ ≠ 1 := by
  have hrank : 0 < Module.finrank ℤ (Additive U) := by
    rw [hadm.finrank_additive]
    exact hadm.nrRealPlaces_pos
  have hnt : Nontrivial (Additive U) := Module.nontrivial_of_finrank_pos hrank
  obtain ⟨a, ha⟩ := exists_ne (0 : Additive U)
  exact ⟨Additive.toMul a, fun h1 ↦ ha (Additive.toMul.injective h1)⟩

/-- Any additive homomorphism `φ : 𝓞 K →+ ℝ` vanishing on `(u₀ - 1) * a` for all `a : 𝓞 K` (with
`u₀ ≠ 1`) vanishes identically on `𝓞 K`. -/
private theorem addMonoidHom_eq_zero_of_mul_unit_sub_one {K : Type*} [Field K] [NumberField K]
    {u₀ : (𝓞 K)ˣ} (hu₀ : u₀ ≠ 1) (φ : 𝓞 K →+ ℝ)
    (hvan : ∀ a : 𝓞 K, φ (((u₀ : 𝓞 K) - 1) * a) = 0) :
    ∀ a : 𝓞 K, φ a = 0 := by
  set d₀ : 𝓞 K := (u₀ : 𝓞 K) - 1
  have hd₀ : d₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hu₀ (Units.ext h)
  let I : Ideal (𝓞 K) := Ideal.span {d₀}
  have hI_ne : I ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp hd₀
  have : Finite (𝓞 K ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI_ne
  intro a
  let q : 𝓞 K ⧸ I := Ideal.Quotient.mk I a
  have hfin : IsOfFinAddOrder q := by
    rw [← isOfFinOrder_ofAdd_iff]
    exact isOfFinOrder_of_finite (Multiplicative.ofAdd q)
  obtain ⟨n, hn_pos, hnq⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  have hmem : n • a ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_nsmul]
    exact hnq
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
  have hφn : n • φ a = 0 := by
    rw [← map_nsmul, hb, hvan b]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  rw [nsmul_eq_mul] at hφn
  exact (mul_eq_zero.mp hφn).resolve_left hnR

/-- Given an `OTGroup σ hadm`-invariant smooth LCK pair `(τ, θ)` on `otDomain K`, global
Kählerization yields a Kähler form `η` on `otDomain K` that is strictly invariant under all
translations `⟨a, 1⟩` and scales by a positive homothety factor `χ u > 0` under each unit
`⟨0, u⟩`. -/
private theorem exists_homothetic_kahler_of_invariant_lck {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K) {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U)
    {τ : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otDomain K)}
    {θ : TauCeti.SmoothForm 𝓘(ℝ, otModelSpace K) (otDomain K) ℝ 1}
    (hτ_inv : ∀ g : OTGroup σ hadm,
      TauCeti.SmoothForm.mpullback (g • ·)
        (contMDiff_const_smul (I := 𝓘(ℝ, otModelSpace K)) g) τ = τ)
    (hθ_inv : ∀ g : OTGroup σ hadm,
      TauCeti.SmoothForm.mpullback (g • ·)
        (contMDiff_const_smul (I := 𝓘(ℝ, otModelSpace K)) g) θ = θ)
    (hLCK : τ.IsLocallyConformallyKahlerWith (otModelSpace K) θ) :
    ∃ (η : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otDomain K)) (χ : U → ℝ),
      η.IsKahler (otModelSpace K) ∧
      (∀ u : U, 0 < χ u) ∧
      (∀ a : 𝓞 K, TauCeti.SmoothForm.mpullback ((⟨a, 1⟩ : OTGroup σ hadm) • ·)
        (contMDiff_const_smul (I := 𝓘(ℝ, otModelSpace K)) (⟨a, 1⟩ : OTGroup σ hadm)) η = η) ∧
      (∀ u : U, TauCeti.SmoothForm.mpullback ((⟨0, u⟩ : OTGroup σ hadm) • ·)
        (contMDiff_const_smul (I := 𝓘(ℝ, otModelSpace K)) (⟨0, u⟩ : OTGroup σ hadm)) η =
        χ u • η) := by
  obtain ⟨f, hf_θ⟩ := exists_contMDiffMap_mextDeriv_eq_of_isClosed hLCK.isClosed_leeForm
  let p₀ : otDomain K := otDomainBasepoint K
  let c : OTGroup σ hadm → ℝ := fun g ↦ f (g • p₀) - f p₀
  have hf_shift (g : OTGroup σ hadm) (p : otDomain K) : f (g • p) = f p + c g := by
    let hgR : ContMDiff 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, otModelSpace K) ∞ (g • · : otDomain K → _) :=
      contMDiff_const_smul (I := 𝓘(ℝ, otModelSpace K)) g
    let gMap : C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, otModelSpace K), otDomain K⟯ :=
      ⟨(g • ·), hgR⟩
    let hdiff : C^∞⟮𝓘(ℝ, otModelSpace K), otDomain K; 𝓘(ℝ, ℝ), ℝ⟯ := f.comp gMap - f
    have hd0 : TauCeti.mextDerivₗ 𝓘(ℝ, otModelSpace K) 0 (TauCeti.SmoothForm.ofFunction hdiff) =
        0 := by
      have hof_sub : TauCeti.SmoothForm.ofFunction hdiff =
          TauCeti.SmoothForm.mpullback (g • ·) hgR (TauCeti.SmoothForm.ofFunction f) -
            TauCeti.SmoothForm.ofFunction f := by
        ext q v
        have hv : v = 0 := Subsingleton.elim _ _
        subst hv
        rw [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
          TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply,
          TauCeti.SmoothForm.coe_ofFunction, TauCeti.SmoothForm.coe_ofFunction,
          TauCeti.RoughForm.ofFunction_apply, TauCeti.RoughForm.ofFunction_apply,
          TauCeti.RoughForm.ofFunction_apply]
        rfl
      rw [hof_sub, map_sub, TauCeti.SmoothForm.mextDerivₗ_mpullback, ← hf_θ, hθ_inv g, sub_self]
    have hclosed : TauCeti.SmoothForm.ofFunction hdiff ∈
        TauCeti.closedForms 𝓘(ℝ, otModelSpace K) (otDomain K) 0 := by
      rw [TauCeti.mem_closedForms, ← TauCeti.mextDerivₗ_apply, hd0]
      rfl
    have hloc :
        IsLocallyConstant (fun q : otDomain K ↦ (TauCeti.SmoothForm.ofFunction hdiff).1 q 0) :=
      (TauCeti.mem_closedForms_zero_iff (I := 𝓘(ℝ, otModelSpace K))
        (TauCeti.SmoothForm.ofFunction hdiff)).mp hclosed
    have hfun : (fun q : otDomain K ↦ (TauCeti.SmoothForm.ofFunction hdiff).1 q 0) =
        (hdiff : otDomain K → ℝ) := TauCeti.SmoothForm.ofFunction_apply_zero hdiff
    rw [hfun] at hloc
    have hconst : hdiff p = hdiff p₀ := hloc.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ p) (Set.mem_univ p₀)
    have h1 : f (g • p) - f p = f (g • p₀) - f p₀ := hconst
    dsimp only [c]
    linarith
  have hc_mul (g₁ g₂ : OTGroup σ hadm) : c (g₁ * g₂) = c g₁ + c g₂ := by
    have h1 := hf_shift (g₁ * g₂) p₀
    have h2 : f ((g₁ * g₂) • p₀) = f (g₁ • (g₂ • p₀)) := by rw [mul_smul]
    rw [hf_shift g₁ (g₂ • p₀), hf_shift g₂ p₀] at h2
    linarith
  have hc_one : c 1 = 0 := by
    dsimp only [c]; rw [one_smul, sub_self]
  let φ : 𝓞 K →+ ℝ :=
    { toFun := fun a ↦ c ⟨a, 1⟩
      map_zero' := hc_one
      map_add' := fun a b ↦ by
        have hmul : (⟨a, 1⟩ : OTGroup σ hadm) * ⟨b, 1⟩ = ⟨a + b, 1⟩ := by
          ext
          · simp [OTGroup.mul_trans]
          · simp
        rw [← hmul, hc_mul] }
  obtain ⟨u₀, hu₀⟩ := exists_ne_one_of_isAdmissibleSubgroup hadm
  have hφ_van : ∀ a : 𝓞 K, φ (((u₀.1 : 𝓞 K) - 1) * a) = 0 := by
    intro a
    have hcomm : (⟨((u₀.1 : 𝓞 K) - 1) * a, 1⟩ : OTGroup σ hadm) * ⟨a, 1⟩ * ⟨0, u₀⟩ =
        (⟨0, u₀⟩ : OTGroup σ hadm) * ⟨a, 1⟩ := by
      ext
      · simp [OTGroup.mul_trans]
        ring
      · simp
    have h1 := congrArg c hcomm
    rw [hc_mul, hc_mul, hc_mul] at h1
    change c ⟨((u₀.1 : 𝓞 K) - 1) * a, 1⟩ = 0
    linarith
  have hφ_zero : ∀ a : 𝓞 K, c ⟨a, 1⟩ = 0 :=
    addMonoidHom_eq_zero_of_mul_unit_sub_one (fun h ↦ hu₀ (Subtype.ext h)) φ hφ_van
  let η : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otDomain K) :=
    TauCeti.SmoothForm.funSMulₗ (-f).exp τ
  have hη_kahler : η.IsKahler (otModelSpace K) :=
    TauCeti.SmoothTwoForm.isKahler_exp_neg_smul_of_exact hLCK hf_θ
  have hη_pb (g : OTGroup σ hadm) :
      TauCeti.SmoothForm.mpullback (g • ·)
        (contMDiff_const_smul (I := 𝓘(ℝ, otModelSpace K)) g) η =
      Real.exp (-c g) • η := by
    let hgR : ContMDiff 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, otModelSpace K) ∞ (g • · : otDomain K → _) :=
      contMDiff_const_smul (I := 𝓘(ℝ, otModelSpace K)) g
    change TauCeti.SmoothForm.mpullback (g • ·) hgR (TauCeti.SmoothForm.funSMulₗ (-f).exp τ) = _
    rw [TauCeti.SmoothForm.mpullback_funSMulₗ (g • ·) hgR (-f).exp τ, hτ_inv g]
    ext p v
    rw [TauCeti.SmoothForm.coe_funSMulₗ, TauCeti.SmoothForm.smul_toRoughForm, Pi.smul_apply,
      TauCeti.SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply]
    have h1 : ((-f).exp.comp ⟨(g • ·), hgR⟩) p = Real.exp (-f (g • p)) :=
      ContMDiffMap.exp_apply (-f) (g • p)
    have h2 : (-f).exp p = Real.exp (-f p) := ContMDiffMap.exp_apply (-f) p
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, h1, h2, hf_shift g p, neg_add_rev, Real.exp_add]
    ring
  refine ⟨η, fun u ↦ Real.exp (-c ⟨0, u⟩), hη_kahler, fun u ↦ Real.exp_pos _, fun a ↦ ?_,
    fun u ↦ hη_pb ⟨0, u⟩⟩
  rw [hη_pb ⟨a, 1⟩, hφ_zero a, neg_zero, Real.exp_zero, one_smul]

/-! ### Torus coordinates, periodic descent, and closed-form averaging -/

/-- Translation coordinate space `V_trans = (RealPlace K → ℝ) × (ComplexPlace K → ℂ)`. -/
private abbrev VTrans (K : Type*) [Field K] :=
  (RealPlace K → ℝ) × (ComplexPlace K → ℂ)

/-- Basis index type of the ring of integers `𝓞 K` over `ℤ`. -/
private abbrev LatIdx (K : Type*) [Field K] [NumberField K] :=
  Module.Free.ChooseBasisIndex ℤ (𝓞 K)

/-- Canonical `ℝ`-linear inclusion of translation coordinates `(x, ζ)` into `otModelSpace K`. -/
private def transEmb (K : Type*) [Field K] : VTrans K →L[ℝ] otModelSpace K :=
  (ContinuousLinearMap.pi fun w : RealPlace K ↦
    Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) w).comp
      (ContinuousLinearMap.fst ℝ (RealPlace K → ℝ) (ComplexPlace K → ℂ)))).prod
    (ContinuousLinearMap.snd ℝ (RealPlace K → ℝ) (ComplexPlace K → ℂ))

/-- Vertical purely-imaginary embedding `(RealPlace K → ℝ) →L[ℝ] otModelSpace K`. -/
private def vertEmb (K : Type*) [Field K] : (RealPlace K → ℝ) →L[ℝ] otModelSpace K :=
  (ContinuousLinearMap.pi fun w : RealPlace K ↦
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.proj (R := ℝ) w)).prod 0

/-- Ambient point `(x + i y, ζ)` in `otModelSpace K` with imaginary part `y` and translation
coordinate `τ = (x, ζ)`. -/
private def otPt {K : Type*} [Field K] (y : RealPlace K → ℝ) (τ : VTrans K) : otModelSpace K :=
  vertEmb K y + transEmb K τ

private theorem otPt_mem_otDomain {K : Type*} [Field K] [NumberField K]
    {y : RealPlace K → ℝ} (hy : ∀ w : RealPlace K, 0 < y w) (τ : VTrans K) :
    otPt y τ ∈ (otDomain K : Set (otModelSpace K)) := by
  intro w
  change (((Complex.I * (y w : ℂ)) + (τ.1 w : ℂ))).im > 0
  simp [hy w]

/-- Continuous `ℝ`-linear isomorphism identifying `(LatIdx K → ℝ)` with `VTrans K` via
`translationBasis σ`. -/
private def latToTrans {K : Type*} [Field K] [NumberField K] (σ : ComplexEmbeddingChoice K) :
    (LatIdx K → ℝ) ≃L[ℝ] VTrans K :=
  (translationBasis σ).equivFun.symm.toContinuousLinearEquiv

/-- Standard projection `(LatIdx K → ℝ) →+ UnitAddTorus (LatIdx K)`. -/
private def torusQuot (K : Type*) [Field K] [NumberField K] :
    (LatIdx K → ℝ) →+ UnitAddTorus (LatIdx K) :=
  AddMonoidHom.pi fun i ↦
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      (Pi.evalAddMonoidHom (fun _ : LatIdx K ↦ ℝ) i)

private theorem continuous_torusQuot (K : Type*) [Field K] [NumberField K] :
    Continuous (torusQuot K) :=
  continuous_pi fun i ↦ continuous_quotient_mk'.comp (continuous_apply i)

private theorem torusQuot_eq_iff {K : Type*} [Field K] [NumberField K]
    {t₁ t₂ : LatIdx K → ℝ} :
    torusQuot K t₁ = torusQuot K t₂ ↔ ∀ i : LatIdx K, ∃ n : ℤ, (n : ℝ) = t₁ i - t₂ i := by
  constructor
  · intro h i
    have hi : (t₁ i : UnitAddCircle) = (t₂ i : UnitAddCircle) := congrFun h i
    rw [QuotientAddGroup.eq] at hi
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hi
    refine ⟨-n, ?_⟩
    simp only [Int.cast_neg, zsmul_eq_mul, mul_one] at hn ⊢
    linarith
  · intro h
    funext i
    obtain ⟨n, hn⟩ := h i
    change (t₁ i : UnitAddCircle) = (t₂ i : UnitAddCircle)
    rw [QuotientAddGroup.eq]
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
    linarith

private theorem latToTrans_sub_mem_iff {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K) {t₁ t₂ : LatIdx K → ℝ} :
    latToTrans σ t₁ - latToTrans σ t₂ ∈ translationSubmodule σ ↔
      torusQuot K t₁ = torusQuot K t₂ := by
  rw [torusQuot_eq_iff, ← map_sub]
  have hmem : ∀ v : LatIdx K → ℝ, latToTrans σ v ∈ translationSubmodule σ ↔
      ∀ i : LatIdx K, ∃ n : ℤ, (n : ℝ) = v i := by
    intro v
    change latToTrans σ v ∈ Submodule.span ℤ (Set.range (translationBasis σ)) ↔ _
    rw [Submodule.mem_span_range_iff_exists_fun]
    have hrepr_sum (c : LatIdx K → ℤ) (i : LatIdx K) :
        (translationBasis σ).repr (∑ j : LatIdx K, c j • translationBasis σ j) i = (c i : ℝ) := by
      have hz : (∑ j : LatIdx K, c j • translationBasis σ j) =
          ∑ j : LatIdx K, (c j : ℝ) • translationBasis σ j :=
        Finset.sum_congr rfl fun j _ ↦ (Int.cast_smul_eq_zsmul ℝ (c j) _).symm
      have hsum_apply (s : Finset (LatIdx K)) (f : LatIdx K → LatIdx K →₀ ℝ) :
          (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
        classical
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha]
      rw [hz, map_sum, hsum_apply]
      have hterm (j : LatIdx K) :
          (translationBasis σ).repr ((c j : ℝ) • translationBasis σ j) i =
            if j = i then (c i : ℝ) else 0 := by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      simp_rw [hterm]
      simp
    have hrepr_v (i : LatIdx K) : (translationBasis σ).repr (latToTrans σ v) i = v i := by
      change (translationBasis σ).equivFun ((translationBasis σ).equivFun.symm v) i = v i
      rw [LinearEquiv.apply_symm_apply]
    constructor
    · rintro ⟨c, hc⟩ i
      refine ⟨c i, ?_⟩
      have h := congrArg (fun z ↦ (translationBasis σ).repr z i) hc
      rwa [hrepr_sum, hrepr_v] at h
    · intro hv
      choose c hc using hv
      refine ⟨c, (translationBasis σ).repr.injective ?_⟩
      ext i
      rw [hrepr_sum, hrepr_v, hc i]
  exact hmem (t₁ - t₂)

private theorem exists_mem_unitCube_torusQuot_eq {K : Type*} [Field K] [NumberField K]
    (x : UnitAddTorus (LatIdx K)) :
    ∃ t ∈ Set.univ.pi (fun _ : LatIdx K ↦ Set.Icc (0 : ℝ) 1), torusQuot K t = x := by
  have h1 (i : LatIdx K) : ∃ r ∈ Set.Icc (0 : ℝ) 1, (r : UnitAddCircle) = x i := by
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    obtain ⟨r, hr, hreq⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) (x i)
    exact ⟨r, Set.Ico_subset_Icc_self hr, hreq⟩
  choose t ht_mem ht_eq using h1
  exact ⟨t, fun i _ ↦ ht_mem i, funext ht_eq⟩

private theorem continuous_of_comp_torusQuot {K : Type*} [Field K] [NumberField K]
    {Y : Type*} [TopologicalSpace Y] {g : UnitAddTorus (LatIdx K) → Y}
    (hg : Continuous (g ∘ torusQuot K)) : Continuous g := by
  rw [continuous_iff_isClosed]
  intro s hs
  let C : Set (LatIdx K → ℝ) := Set.univ.pi fun _ : LatIdx K ↦ Set.Icc (0 : ℝ) 1
  have hC_cpt : IsCompact C := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hpre : g ⁻¹' s = torusQuot K '' (C ∩ (g ∘ torusQuot K) ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      obtain ⟨t, htC, rfl⟩ := exists_mem_unitCube_torusQuot_eq (K := K) x
      exact ⟨t, ⟨htC, hx⟩, rfl⟩
    · rintro ⟨t, ⟨_, hts⟩, rfl⟩
      exact hts
  rw [hpre]
  exact (hC_cpt.inter_right (hs.preimage hg)).image (continuous_torusQuot K) |>.isClosed

/-- Descend a `translationSubmodule σ`-periodic function `F : VTrans K → ℝ` to a function on the
compact real torus `UnitAddTorus (LatIdx K)`. -/
private def descendToTorus {K : Type*} [Field K] [NumberField K] (σ : ComplexEmbeddingChoice K)
    (F : VTrans K → ℝ) : UnitAddTorus (LatIdx K) → ℝ :=
  fun x ↦ F (latToTrans σ (Classical.choose (exists_mem_unitCube_torusQuot_eq (K := K) x)))

private theorem descendToTorus_torusQuot {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K) {F : VTrans K → ℝ}
    (hper : ∀ (τ : VTrans K) (a : 𝓞 K),
      F (τ + (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K))) = F τ)
    (t : LatIdx K → ℝ) :
    descendToTorus σ F (torusQuot K t) = F (latToTrans σ t) := by
  dsimp only [descendToTorus]
  set t' := Classical.choose (exists_mem_unitCube_torusQuot_eq (K := K) (torusQuot K t))
  have ht' : torusQuot K t' = torusQuot K t :=
    (Classical.choose_spec (exists_mem_unitCube_torusQuot_eq (K := K) (torusQuot K t))).2
  have hsub : latToTrans σ t' - latToTrans σ t ∈ translationSubmodule σ :=
    (latToTrans_sub_mem_iff σ).mpr ht'
  obtain ⟨a, ha⟩ := (mem_translationSubmodule_iff σ).mp hsub
  have heq : latToTrans σ t' =
      latToTrans σ t + (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K)) := by
    rw [ha]; abel
  rw [heq, hper]

private theorem fderiv_periodic_shift {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K) {F : VTrans K → ℝ} (hF : ContDiff ℝ 2 F)
    (hper : ∀ (τ : VTrans K) (a : 𝓞 K),
      F (τ + (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K))) = F τ)
    (ξ : VTrans K) (τ : VTrans K) (a : 𝓞 K) :
    fderiv ℝ F (τ + (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K))) ξ = fderiv ℝ F τ ξ := by
  set shift : VTrans K := (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K))
  have hcomp : F ∘ (fun z : VTrans K ↦ z + shift) = F := funext fun z ↦ hper z a
  have hshift : HasFDerivAt (fun z : VTrans K ↦ z + shift) (ContinuousLinearMap.id ℝ _) τ :=
    (hasFDerivAt_id τ).add_const shift
  have hd1 : HasFDerivAt (F ∘ (fun z : VTrans K ↦ z + shift))
      ((fderiv ℝ F (τ + shift)).comp (ContinuousLinearMap.id ℝ _)) τ :=
    (hF.differentiable (by simp) (τ + shift)).hasFDerivAt.comp τ hshift
  rw [hcomp, ContinuousLinearMap.comp_id] at hd1
  exact congrArg (fun L : VTrans K →L[ℝ] ℝ ↦ L ξ) hd1.fderiv.symm

/-- The integral over `UnitAddTorus (LatIdx K)` of the directional derivative of a smooth
`translationSubmodule σ`-periodic function `F : VTrans K → ℝ` along any direction `ξ : VTrans K`
vanishes identically. -/
private theorem integral_torus_fderiv_eq_zero {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K) {F : VTrans K → ℝ}
    (hF : ContDiff ℝ 2 F)
    (hper : ∀ (τ : VTrans K) (a : 𝓞 K),
      F (τ + (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K))) = F τ)
    (ξ : VTrans K) :
    ∫ x : UnitAddTorus (LatIdx K),
      descendToTorus σ (fun τ ↦ fderiv ℝ F τ ξ) x = 0 := by
  let v : LatIdx K → ℝ := (latToTrans σ).symm ξ
  have hv : latToTrans σ v = ξ := (latToTrans σ).apply_symm_apply ξ
  have hper_df := fderiv_periodic_shift σ hF hper ξ
  let G : UnitAddTorus (LatIdx K) → ℝ := descendToTorus σ F
  let DG : UnitAddTorus (LatIdx K) → ℝ := descendToTorus σ (fun τ ↦ fderiv ℝ F τ ξ)
  have hG_comp : G ∘ torusQuot K = F ∘ latToTrans σ :=
    funext fun t ↦ descendToTorus_torusQuot σ hper t
  have hDG_comp : DG ∘ torusQuot K = (fun τ ↦ fderiv ℝ F τ ξ) ∘ latToTrans σ :=
    funext fun t ↦ descendToTorus_torusQuot σ (F := fun τ ↦ fderiv ℝ F τ ξ) hper_df t
  have hG_cont : Continuous G := continuous_of_comp_torusQuot (K := K) <| by
    rw [hG_comp]; exact hF.continuous.comp (latToTrans σ).continuous
  have hDG_cont : Continuous DG := continuous_of_comp_torusQuot (K := K) <| by
    rw [hDG_comp]
    have hcont_fd : Continuous (fun τ : VTrans K ↦ fderiv ℝ F τ ξ) :=
      ((ContinuousLinearMap.apply ℝ ℝ ξ).continuous).comp (hF.continuous_fderiv (by simp))
    exact hcont_fd.comp (latToTrans σ).continuous
  -- Bound `‖DG‖` uniformly on the compact torus.
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hDG_cont.continuousOn
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Set.mem_univ _))
  -- Define `H(s) = ∫ x, G (x + torusQuot K (s • v))`.
  let φ : ℝ → UnitAddTorus (LatIdx K) → ℝ := fun s x ↦ G (x + torusQuot K (s • v))
  let φ' : ℝ → UnitAddTorus (LatIdx K) → ℝ := fun s x ↦ DG (x + torusQuot K (s • v))
  have hH_const (s : ℝ) : (∫ x : UnitAddTorus (LatIdx K), φ s x) = ∫ x, G x := by
    dsimp only [φ]
    have : Measure.IsAddRightInvariant (volume : Measure (UnitAddTorus (LatIdx K))) := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
      infer_instance
    exact MeasureTheory.integral_add_right_eq_self G (torusQuot K (s • v))
  have hH_deriv0 : HasDerivAt (fun s : ℝ ↦ ∫ x : UnitAddTorus (LatIdx K), φ s x) 0 0 := by
    have hEq : (fun s : ℝ ↦ ∫ x : UnitAddTorus (LatIdx K), φ s x) = fun _ ↦ ∫ x, G x :=
      funext hH_const
    rw [hEq]
    exact hasDerivAt_const 0 _
  have hφ_deriv (x : UnitAddTorus (LatIdx K)) (s : ℝ) :
      HasDerivAt (fun r : ℝ ↦ φ r x) (φ' s x) s := by
    obtain ⟨t, _, rfl⟩ := exists_mem_unitCube_torusQuot_eq (K := K) x
    have hfun : (fun r : ℝ ↦ φ r (torusQuot K t)) = fun r ↦ F (latToTrans σ t + r • ξ) := by
      funext r
      dsimp only [φ, G]
      rw [← map_add, descendToTorus_torusQuot σ hper, map_add, map_smul, hv]
    have hval : φ' s (torusQuot K t) = fderiv ℝ F (latToTrans σ t + s • ξ) ξ := by
      dsimp only [φ', DG]
      rw [← map_add, descendToTorus_torusQuot σ hper_df, map_add, map_smul, hv]
    rw [hfun, hval]
    have hline : HasDerivAt (fun r : ℝ ↦ latToTrans σ t + r • ξ) ξ s := by
      simpa using (hasDerivAt_id s).smul_const ξ |>.const_add (latToTrans σ t)
    exact (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (LatIdx K))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  have hH_deriv1 : HasDerivAt (fun s : ℝ ↦ ∫ x : UnitAddTorus (LatIdx K), φ s x)
      (∫ x : UnitAddTorus (LatIdx K), φ' 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 zero_lt_one)
      ?_ ?_ ?_ ?_ (integrable_const M) ?_).2
    · exact Eventually.of_forall fun s ↦
        (hG_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · exact (hG_cont.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (hDG_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · exact Eventually.of_forall fun x s _ ↦ hM _ (Set.mem_univ _)
    · exact Eventually.of_forall fun x s _ ↦ hφ_deriv x s
  have heq : (∫ x : UnitAddTorus (LatIdx K), φ' 0 x) = 0 := hH_deriv1.unique hH_deriv0
  simpa [φ', DG] using heq

/-- Continuous additive automorphism of `UnitAddTorus (LatIdx K)` induced by multiplication by a
unit `u ∈ (𝓞 K)ˣ` on the translation lattice `translationSubmodule σ`. -/
private def torusUnitAut {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K) {U : Subgroup (𝓞 K)ˣ} (_hadm : IsAdmissibleSubgroup U)
    (u : U) : UnitAddTorus (LatIdx K) →+ UnitAddTorus (LatIdx K) := by
  let A_u : VTrans K →L[ℝ] VTrans K :=
    (ContinuousLinearMap.pi fun w : RealPlace K ↦
      (realEmb w ((u : (𝓞 K)ˣ) : K)) •
        ((ContinuousLinearMap.proj (R := ℝ) w).comp
          (ContinuousLinearMap.fst ℝ (RealPlace K → ℝ) (ComplexPlace K → ℂ)))).prod
    (ContinuousLinearMap.pi fun v : ComplexPlace K ↦
      ((σ.emb v ((u : (𝓞 K)ˣ) : K) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
        ((ContinuousLinearMap.proj (R := ℝ) v).comp
          (ContinuousLinearMap.snd ℝ (RealPlace K → ℝ) (ComplexPlace K → ℂ))))
  let M_u : (LatIdx K → ℝ) →+ (LatIdx K → ℝ) :=
    ((latToTrans σ).symm.toContinuousLinearMap.comp (A_u.comp (latToTrans σ).toContinuousLinearMap))
      |>.toLinearMap.toAddMonoidHom
  have hM_ker (t : LatIdx K → ℝ) (ht : torusQuot K t = 0) : torusQuot K (M_u t) = 0 := by
    have ht' : latToTrans σ t ∈ translationSubmodule σ := by
      have h := (latToTrans_sub_mem_iff σ (t₁ := t) (t₂ := 0)).mpr (by simpa using ht)
      simpa using h
    obtain ⟨a, ha⟩ := (mem_translationSubmodule_iff σ).mp ht'
    have hA : A_u (latToTrans σ t) =
        (fun w ↦ realEmb w (((u.1 : 𝓞 K) * a : 𝓞 K) : K),
         fun v ↦ σ.emb v (((u.1 : 𝓞 K) * a : 𝓞 K) : K)) := by
      rw [← ha]
      refine Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_)
      · change realEmb w ((u : (𝓞 K)ˣ) : K) * realEmb w (a : K) = _; simp [map_mul]
      · change σ.emb v ((u : (𝓞 K)ˣ) : K) * σ.emb v (a : K) = _; simp [map_mul]
    have hmem : latToTrans σ (M_u t) ∈ translationSubmodule σ := by
      change latToTrans σ ((latToTrans σ).symm (A_u (latToTrans σ t))) ∈ translationSubmodule σ
      rw [(latToTrans σ).apply_symm_apply, hA]
      exact (mem_translationSubmodule_iff σ).mpr ⟨(u.1 : 𝓞 K) * a, rfl⟩
    have hq := (latToTrans_sub_mem_iff σ (t₁ := M_u t) (t₂ := 0)).mp (by simpa using hmem)
    simpa using hq
  exact
    { toFun := fun x ↦
        torusQuot K (M_u (Classical.choose (exists_mem_unitCube_torusQuot_eq (K := K) x)))
      map_zero' :=
        hM_ker _ (Classical.choose_spec (exists_mem_unitCube_torusQuot_eq (K := K) 0)).2
      map_add' := fun x y ↦ by
        set tx := Classical.choose (exists_mem_unitCube_torusQuot_eq (K := K) x)
        set ty := Classical.choose (exists_mem_unitCube_torusQuot_eq (K := K) y)
        set txy := Classical.choose (exists_mem_unitCube_torusQuot_eq (K := K) (x + y))
        have htx : torusQuot K tx = x :=
          (Classical.choose_spec (exists_mem_unitCube_torusQuot_eq (K := K) x)).2
        have hty : torusQuot K ty = y :=
          (Classical.choose_spec (exists_mem_unitCube_torusQuot_eq (K := K) y)).2
        have htxy : torusQuot K txy = x + y :=
          (Classical.choose_spec (exists_mem_unitCube_torusQuot_eq (K := K) (x + y))).2
        have hdiff : torusQuot K (txy - (tx + ty)) = 0 := by
          rw [map_sub, map_add, htxy, htx, hty, sub_self]
        have hMdiff := hM_ker _ hdiff
        rw [map_sub, map_add, map_sub, map_add, sub_eq_zero] at hMdiff
        exact hMdiff }

private theorem torusUnitAut_torusQuot {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K) {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U)
    (u : U) (t : LatIdx K → ℝ) :
    torusUnitAut σ hadm u (torusQuot K t) =
      torusQuot K ((latToTrans σ).symm
        (fun w ↦ realEmb w ((u : (𝓞 K)ˣ) : K) * (latToTrans σ t).1 w,
         fun v ↦ σ.emb v ((u : (𝓞 K)ˣ) : K) * (latToTrans σ t).2 v)) := by
  dsimp only [torusUnitAut]
  set t' := Classical.choose (exists_mem_unitCube_torusQuot_eq (K := K) (torusQuot K t))
  have ht' : torusQuot K t' = torusQuot K t :=
    (Classical.choose_spec (exists_mem_unitCube_torusQuot_eq (K := K) (torusQuot K t))).2
  have hsub : latToTrans σ t' - latToTrans σ t ∈ translationSubmodule σ :=
    (latToTrans_sub_mem_iff σ).mpr ht'
  obtain ⟨a, ha⟩ := (mem_translationSubmodule_iff σ).mp hsub
  have heq : latToTrans σ t' =
      latToTrans σ t + (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K)) := by
    rw [ha]; abel
  apply (latToTrans_sub_mem_iff σ).mp
  simp only [LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  refine (mem_translationSubmodule_iff σ).mpr ⟨(u.1 : 𝓞 K) * a, ?_⟩
  refine Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_)
  · change realEmb w (((u.1 : 𝓞 K) * a : 𝓞 K) : K) =
      realEmb w ((u : (𝓞 K)ˣ) : K) * (latToTrans σ t').1 w -
        realEmb w ((u : (𝓞 K)ˣ) : K) * (latToTrans σ t).1 w
    rw [heq]
    simp only [Prod.fst_add, Pi.add_apply, map_mul]
    ring
  · change σ.emb v (((u.1 : 𝓞 K) * a : 𝓞 K) : K) =
      σ.emb v ((u : (𝓞 K)ˣ) : K) * (latToTrans σ t').2 v -
        σ.emb v ((u : (𝓞 K)ˣ) : K) * (latToTrans σ t).2 v
    rw [heq]
    simp only [Prod.snd_add, Pi.add_apply, map_mul]
    ring

private theorem continuous_torusUnitAut {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K) {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U)
    (u : U) : Continuous (torusUnitAut σ hadm u) := by
  refine continuous_of_comp_torusQuot (K := K) ?_
  have hfun : (torusUnitAut σ hadm u) ∘ torusQuot K =
      fun t ↦ torusQuot K ((latToTrans σ).symm
        (fun w ↦ realEmb w ((u : (𝓞 K)ˣ) : K) * (latToTrans σ t).1 w,
         fun v ↦ σ.emb v ((u : (𝓞 K)ˣ) : K) * (latToTrans σ t).2 v)) :=
    funext (torusUnitAut_torusQuot σ hadm u)
  rw [hfun]
  refine (continuous_torusQuot K).comp ((latToTrans σ).symm.continuous.comp ?_)
  exact Continuous.prodMk
    (continuous_pi fun w ↦ continuous_const.mul ((continuous_apply w).comp
      (continuous_fst.comp (latToTrans σ).continuous)))
    (continuous_pi fun v ↦ continuous_const.mul ((continuous_apply v).comp
      (continuous_snd.comp (latToTrans σ).continuous)))

private theorem torusUnitAut_comp_inv {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K) {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U)
    (u : U) (x : UnitAddTorus (LatIdx K)) :
    torusUnitAut σ hadm u (torusUnitAut σ hadm u⁻¹ x) = x := by
  obtain ⟨t, _, rfl⟩ := exists_mem_unitCube_torusQuot_eq (K := K) x
  rw [torusUnitAut_torusQuot σ hadm u⁻¹ t, torusUnitAut_torusQuot σ hadm u]
  congr 1
  apply (latToTrans σ).injective
  rw [(latToTrans σ).apply_symm_apply]
  simp only [(latToTrans σ).apply_symm_apply]
  have h1 : (((u : (𝓞 K)ˣ) : K) * (((u⁻¹ : U) : (𝓞 K)ˣ) : K)) = 1 := by
    have hu : ((u : (𝓞 K)ˣ) : 𝓞 K) * ((((u : (𝓞 K)ˣ)⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) = 1 :=
      Units.mul_inv (u : (𝓞 K)ˣ)
    rw [← map_mul]
    exact (congrArg (algebraMap (𝓞 K) K) hu).trans (map_one _)
  refine Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_)
  · change realEmb w ((u : (𝓞 K)ˣ) : K) * (realEmb w (((u⁻¹ : U) : (𝓞 K)ˣ) : K) *
      (latToTrans σ t).1 w) = (latToTrans σ t).1 w
    rw [← mul_assoc, ← map_mul, h1, map_one, one_mul]
  · change σ.emb v ((u : (𝓞 K)ˣ) : K) * (σ.emb v (((u⁻¹ : U) : (𝓞 K)ˣ) : K) *
      (latToTrans σ t).2 v) = (latToTrans σ t).2 v
    rw [← mul_assoc, ← map_mul, h1, map_one, one_mul]

private def torusUnitMeasEquiv {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K) {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U)
    (u : U) : UnitAddTorus (LatIdx K) ≃ᵐ UnitAddTorus (LatIdx K) :=
  Homeomorph.toMeasurableEquiv
    { toFun := torusUnitAut σ hadm u
      invFun := torusUnitAut σ hadm u⁻¹
      left_inv := fun x ↦ by simpa using torusUnitAut_comp_inv σ hadm u⁻¹ x
      right_inv := torusUnitAut_comp_inv σ hadm u
      continuous_toFun := continuous_torusUnitAut σ hadm u
      continuous_invFun := continuous_torusUnitAut σ hadm u⁻¹ }

private theorem measurePreserving_torusUnitMeasEquiv {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K) {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U)
    (u : U) :
    MeasurePreserving (torusUnitMeasEquiv σ hadm u) volume volume := by
  have hsurj : Function.Surjective (torusUnitAut σ hadm u) :=
    fun x ↦ ⟨torusUnitAut σ hadm u⁻¹ x, torusUnitAut_comp_inv σ hadm u x⟩
  have : Measure.IsAddHaarMeasure (volume : Measure (UnitAddTorus (LatIdx K))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  exact (torusUnitAut σ hadm u).measurePreserving (continuous_torusUnitAut σ hadm u) hsurj rfl

/-- Complex scalar scaling identity for any `ℝ`-alternating `2`-form on a complex vector space:
`A(α • ξ, i (α • ξ)) = ‖α‖^2 * A(ξ, i ξ)`. -/
private theorem alternating_complex_smul_I {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E [⋀^Fin 2]→L[ℝ] ℝ) (α : ℂ) (ξ : E) :
    A ![α • ξ, Complex.I • (α • ξ)] = ‖α‖ ^ 2 * A ![ξ, Complex.I • ξ] := by
  have h1 : α • ξ = α.re • ξ + α.im • (Complex.I • ξ) := by
    have hα : α = (α.re : ℂ) + (α.im : ℂ) * Complex.I := (Complex.re_add_im α).symm
    conv_lhs => rw [hα]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have h2 : Complex.I • (α • ξ) = (-α.im) • ξ + α.re • (Complex.I • ξ) := by
    rw [smul_smul]
    have hIα : Complex.I * α = (-α.im : ℂ) + (α.re : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hIα, add_smul, mul_smul]
    have hneg : ((-α.im : ℂ) • ξ) = (-α.im : ℝ) • ξ := by
      simp [Complex.coe_smul]
    rw [hneg, Complex.coe_smul]
  have hswap : A ![Complex.I • ξ, ξ] = -A ![ξ, Complex.I • ξ] := by
    have hs := A.map_swap ![ξ, Complex.I • ξ] (show (0 : Fin 2) ≠ 1 by decide)
    change A.toAlternatingMap ![Complex.I • ξ, ξ] = -A.toAlternatingMap ![ξ, Complex.I • ξ]
    rw [← hs]
    congr 1
    ext i; fin_cases i <;> rfl
  have hdiag1 : A ![ξ, ξ] = 0 := A.map_eq_zero_of_eq ![ξ, ξ] (i := 0) (j := 1) rfl (by decide)
  have hdiag2 : A ![Complex.I • ξ, Complex.I • ξ] = 0 :=
    A.map_eq_zero_of_eq ![Complex.I • ξ, Complex.I • ξ] (i := 0) (j := 1) rfl (by decide)
  have hupd0 (x y w : E) : Function.update ![x, w] 0 y = ![y, w] := by funext i; fin_cases i <;> rfl
  have hupd1 (u x y : E) : Function.update ![u, x] 1 y = ![u, y] := by funext i; fin_cases i <;> rfl
  have hlinL (a b : ℝ) (u₁ u₂ w : E) :
      A ![a • u₁ + b • u₂, w] = a * A ![u₁, w] + b * A ![u₂, w] := by
    have hadd := A.map_update_add ![u₁, w] 0 (a • u₁) (b • u₂)
    have hs1 := A.map_update_smul ![u₁, w] 0 a u₁
    have hs2 := A.map_update_smul ![u₁, w] 0 b u₂
    simp only [hupd0, smul_eq_mul] at hadd hs1 hs2
    rw [hadd, hs1, hs2]
  have hlinR (a b : ℝ) (u w₁ w₂ : E) :
      A ![u, a • w₁ + b • w₂] = a * A ![u, w₁] + b * A ![u, w₂] := by
    have hadd := A.map_update_add ![u, w₁] 1 (a • w₁) (b • w₂)
    have hs1 := A.map_update_smul ![u, w₁] 1 a w₁
    have hs2 := A.map_update_smul ![u, w₁] 1 b w₂
    simp only [hupd1, smul_eq_mul] at hadd hs1 hs2
    rw [hadd, hs1, hs2]
  rw [h2, h1, hlinL, hlinR, hlinR, hdiag1, hdiag2, hswap, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

/-- Pointwise closedness identity integrated over the real torus: for a closed `𝓞 K`-periodic
`2`-form `Ω` on `otDomain K`, the torus integral of `D_hvec (Ω(i y + τ)(η₁, η₂))` vanishes. -/
private theorem torusAvg_deriv_integral_eq_zero {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K)
    {Ω : otModelSpace K → (otModelSpace K) [⋀^Fin 2]→L[ℝ] ℝ}
    (hΩ_smooth : ContDiffOn ℝ ∞ Ω (otDomain K : Set (otModelSpace K)))
    (hΩ_closed : ∀ p : otDomain K, extDeriv Ω p.1 = 0)
    (hΩ_trans : ∀ (p : otDomain K) (a : 𝓞 K) (ξ ζ : otModelSpace K),
      Ω (p.1 + transEmb K (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K))) ![ξ, ζ] =
        Ω p.1 ![ξ, ζ])
    {y : RealPlace K → ℝ} (hy : ∀ w, 0 < y w) (hvec : otModelSpace K) (ξ₁ ξ₂ : VTrans K) :
    (∫ x : UnitAddTorus (LatIdx K),
      descendToTorus σ (fun τ ↦ fderiv ℝ (fun q ↦ Ω q ![transEmb K ξ₁, transEmb K ξ₂])
        (otPt y τ) hvec) x) = 0 := by
  let η₁ : otModelSpace K := transEmb K ξ₁
  let η₂ : otModelSpace K := transEmb K ξ₂
  have hΩ_cd2 (q : otDomain K) : ContDiffAt ℝ 2 Ω q.1 :=
    (hΩ_smooth.of_le (by simp)).contDiffAt ((otDomain K).isOpen.mem_nhds q.2)
  have hper_y (a b : otModelSpace K) (τ : VTrans K) (c : 𝓞 K) :
      Ω (otPt y (τ + (fun w ↦ realEmb w (c : K), fun v ↦ σ.emb v (c : K)))) ![a, b] =
        Ω (otPt y τ) ![a, b] := by
    have hsum : otPt y (τ + (fun w ↦ realEmb w (c : K), fun v ↦ σ.emb v (c : K))) =
        otPt y τ + transEmb K (fun w ↦ realEmb w (c : K), fun v ↦ σ.emb v (c : K)) := by
      simp [otPt, map_add, add_assoc]
    rw [hsum]
    exact hΩ_trans ⟨otPt y τ, otPt_mem_otDomain hy τ⟩ c a b
  have hper_d (τ : VTrans K) (c : 𝓞 K) :
      fderiv ℝ (fun q ↦ Ω q ![η₁, η₂])
        (otPt y (τ + (fun w ↦ realEmb w (c : K), fun v ↦ σ.emb v (c : K)))) hvec =
      fderiv ℝ (fun q ↦ Ω q ![η₁, η₂]) (otPt y τ) hvec := by
    set shift := transEmb K (fun w ↦ realEmb w (c : K), fun v ↦ σ.emb v (c : K))
    have hsum : otPt y (τ + (fun w ↦ realEmb w (c : K), fun v ↦ σ.emb v (c : K))) =
        otPt y τ + shift := by simp [otPt, map_add, add_assoc, shift]
    rw [hsum]
    have hev : (fun q ↦ Ω (q + shift) ![η₁, η₂]) =ᶠ[𝓝 (otPt y τ)] (fun q ↦ Ω q ![η₁, η₂]) := by
      filter_upwards [(otDomain K).isOpen.mem_nhds (otPt_mem_otDomain hy τ)] with q hq
      exact hΩ_trans ⟨q, hq⟩ c η₁ η₂
    have hd_q : DifferentiableAt ℝ (fun q ↦ Ω q ![η₁, η₂]) (otPt y τ + shift) := by
      have hp : otPt y τ + shift ∈ (otDomain K : Set (otModelSpace K)) := by
        rw [← hsum]; exact otPt_mem_otDomain hy _
      exact ((ContinuousAlternatingMap.apply ℝ (otModelSpace K) ℝ
        ![η₁, η₂]).differentiableAt).comp _ ((hΩ_cd2 ⟨_, hp⟩).differentiableAt (by simp))
    have hshift : HasFDerivAt (fun q : otModelSpace K ↦ q + shift)
        (ContinuousLinearMap.id ℝ _) (otPt y τ) := (hasFDerivAt_id _).add_const shift
    have hd_shift : HasFDerivAt ((fun q ↦ Ω q ![η₁, η₂]) ∘ fun q ↦ q + shift)
        ((fderiv ℝ (fun q ↦ Ω q ![η₁, η₂]) (otPt y τ + shift)).comp
          (ContinuousLinearMap.id ℝ _)) (otPt y τ) :=
      hd_q.hasFDerivAt.comp (otPt y τ) hshift
    rw [ContinuousLinearMap.comp_id] at hd_shift
    exact congrArg (fun L : otModelSpace K →L[ℝ] ℝ ↦ L hvec)
      (hd_shift.congr_of_eventuallyEq hev.symm).fderiv.symm
  let F₁ : VTrans K → ℝ := fun τ ↦ Ω (otPt y τ) ![hvec, η₂]
  let F₂ : VTrans K → ℝ := fun τ ↦ Ω (otPt y τ) ![hvec, η₁]
  have hF_cd (a b : otModelSpace K) : ContDiff ℝ 2 (fun τ : VTrans K ↦ Ω (otPt y τ) ![a, b]) := by
    have hpt : ContDiff ℝ 2 (fun τ : VTrans K ↦ otPt y τ) :=
      contDiff_const.add (transEmb K).contDiff
    exact ((ContinuousAlternatingMap.apply ℝ (otModelSpace K) ℝ
      ![a, b]).contDiff.comp_contDiffOn (hΩ_smooth.of_le (by simp))).comp_contDiff hpt
      (otPt_mem_otDomain hy)
  have hF₁_cd : ContDiff ℝ 2 F₁ := hF_cd hvec η₂
  have hF₂_cd : ContDiff ℝ 2 F₂ := hF_cd hvec η₁
  have hF₁_per := hper_y hvec η₂
  have hF₂_per := hper_y hvec η₁
  have hpt_id (x : UnitAddTorus (LatIdx K)) :
      descendToTorus σ (fun τ ↦ fderiv ℝ (fun q ↦ Ω q ![η₁, η₂]) (otPt y τ) hvec) x =
        descendToTorus σ (fun τ ↦ fderiv ℝ F₁ τ ξ₁) x -
          descendToTorus σ (fun τ ↦ fderiv ℝ F₂ τ ξ₂) x := by
    obtain ⟨t, _, rfl⟩ := exists_mem_unitCube_torusQuot_eq (K := K) x
    rw [descendToTorus_torusQuot σ hper_d,
      descendToTorus_torusQuot σ (fderiv_periodic_shift σ hF₁_cd hF₁_per ξ₁),
      descendToTorus_torusQuot σ (fderiv_periodic_shift σ hF₂_cd hF₂_per ξ₂)]
    set τ := latToTrans σ t
    set p : otDomain K := ⟨otPt y τ, otPt_mem_otDomain hy τ⟩
    have hdΩ : DifferentiableAt ℝ Ω p.1 := (hΩ_cd2 p).differentiableAt (by simp)
    have h0 := congrArg (fun A : (otModelSpace K) [⋀^Fin 3]→L[ℝ] ℝ ↦ A ![hvec, η₁, η₂])
      (hΩ_closed p)
    rw [extDeriv_apply hdΩ ![hvec, η₁, η₂], Fin.sum_univ_three] at h0
    have hr0 : (0 : Fin 3).removeNth ![hvec, η₁, η₂] = ![η₁, η₂] := by funext i; fin_cases i <;> rfl
    have hr1 : (1 : Fin 3).removeNth ![hvec, η₁, η₂] = ![hvec, η₂] := by
      funext i; fin_cases i <;> rfl
    have hr2 : (2 : Fin 3).removeNth ![hvec, η₁, η₂] = ![hvec, η₁] := by
      funext i; fin_cases i <;> rfl
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, even_two, Even.neg_pow, one_pow, hr0, hr1, hr2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h0
    have hchain (a b : otModelSpace K) (ξ : VTrans K) :
        fderiv ℝ (fun z : VTrans K ↦ Ω (otPt y z) ![a, b]) τ ξ =
          fderiv ℝ (fun q ↦ Ω q ![a, b]) p.1 (transEmb K ξ) := by
      have hd_ab : DifferentiableAt ℝ (fun q ↦ Ω q ![a, b]) p.1 :=
        ((ContinuousAlternatingMap.apply ℝ (otModelSpace K) ℝ ![a, b]).differentiableAt).comp
          p.1 hdΩ
      have hpt_fd : HasFDerivAt (fun z : VTrans K ↦ otPt y z) (transEmb K) τ := by
        simpa [otPt] using (transEmb K).hasFDerivAt.const_add (vertEmb K y)
      exact congrArg (fun L : VTrans K →L[ℝ] ℝ ↦ L ξ) (hd_ab.hasFDerivAt.comp τ hpt_fd).fderiv
    rw [hchain hvec η₂ ξ₁, hchain hvec η₁ ξ₂]
    change fderiv ℝ (fun q ↦ Ω q ![η₁, η₂]) p.1 hvec =
      fderiv ℝ (fun q ↦ Ω q ![hvec, η₂]) p.1 η₁ - fderiv ℝ (fun q ↦ Ω q ![hvec, η₁]) p.1 η₂
    linarith
  have hcont_d {F : VTrans K → ℝ} (hF : ContDiff ℝ 2 F)
      (hFp : ∀ (τ : VTrans K) (a : 𝓞 K),
        F (τ + (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K))) = F τ)
      (ξ : VTrans K) :
      Continuous (descendToTorus σ (fun τ ↦ fderiv ℝ F τ ξ)) := by
    refine continuous_of_comp_torusQuot (K := K) ?_
    have hcomp : descendToTorus σ (fun τ ↦ fderiv ℝ F τ ξ) ∘ torusQuot K =
        (fun τ ↦ fderiv ℝ F τ ξ) ∘ latToTrans σ :=
      funext fun t ↦ descendToTorus_torusQuot σ (fderiv_periodic_shift σ hF hFp ξ) t
    rw [hcomp]
    exact (((ContinuousLinearMap.apply ℝ ℝ ξ).continuous).comp
      (hF.continuous_fderiv (by simp))).comp (latToTrans σ).continuous
  have hint₁ : Integrable (descendToTorus σ (fun τ ↦ fderiv ℝ F₁ τ ξ₁)) volume :=
    (hcont_d hF₁_cd hF₁_per ξ₁).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint₂ : Integrable (descendToTorus σ (fun τ ↦ fderiv ℝ F₂ τ ξ₂)) volume :=
    (hcont_d hF₂_cd hF₂_per ξ₂).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [show (fun x ↦ descendToTorus σ (fun τ ↦ fderiv ℝ (fun q ↦ Ω q ![η₁, η₂]) (otPt y τ) hvec) x) =
        fun x ↦ descendToTorus σ (fun τ ↦ fderiv ℝ F₁ τ ξ₁) x -
          descendToTorus σ (fun τ ↦ fderiv ℝ F₂ τ ξ₂) x from funext hpt_id,
    integral_sub hint₁ hint₂,
    integral_torus_fderiv_eq_zero σ hF₁_cd hF₁_per ξ₁,
    integral_torus_fderiv_eq_zero σ hF₂_cd hF₂_per ξ₂, sub_self]

/-- For a smooth closed `2`-form `Ω` on `otDomain K` that is invariant under all
`𝓞 K`-translations, the torus average `y ↦ ∫_T Ω(i y + τ)(η₁, η₂)` is independent of `y > 0`
for any two translation-direction vectors `η₁, η₂`. -/
private theorem torusAvg_const_of_closed {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K)
    {Ω : otModelSpace K → (otModelSpace K) [⋀^Fin 2]→L[ℝ] ℝ}
    (hΩ_smooth : ContDiffOn ℝ ∞ Ω (otDomain K : Set (otModelSpace K)))
    (hΩ_closed : ∀ p : otDomain K, extDeriv Ω p.1 = 0)
    (hΩ_trans : ∀ (p : otDomain K) (a : 𝓞 K) (ξ ζ : otModelSpace K),
      Ω (p.1 + transEmb K (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K))) ![ξ, ζ] =
        Ω p.1 ![ξ, ζ])
    {y₀ y₁ : RealPlace K → ℝ} (hy₀ : ∀ w, 0 < y₀ w) (hy₁ : ∀ w, 0 < y₁ w)
    (ξ₁ ξ₂ : VTrans K) :
    (∫ x : UnitAddTorus (LatIdx K),
      descendToTorus σ (fun τ ↦ Ω (otPt y₁ τ) ![transEmb K ξ₁, transEmb K ξ₂]) x) =
    (∫ x : UnitAddTorus (LatIdx K),
      descendToTorus σ (fun τ ↦ Ω (otPt y₀ τ) ![transEmb K ξ₁, transEmb K ξ₂]) x) := by
  have hper_y {y : RealPlace K → ℝ} (hy : ∀ w, 0 < y w) (ξ ζ : otModelSpace K) :
      ∀ (τ : VTrans K) (a : 𝓞 K),
        Ω (otPt y (τ + (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K)))) ![ξ, ζ] =
          Ω (otPt y τ) ![ξ, ζ] := by
    intro τ a
    have hsum : otPt y (τ + (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K))) =
        otPt y τ + transEmb K (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K)) := by
      simp [otPt, map_add, add_assoc]
    rw [hsum]
    exact hΩ_trans ⟨otPt y τ, otPt_mem_otDomain hy τ⟩ a ξ ζ
  let yLine (r : ℝ) : RealPlace K → ℝ := (1 - r) • y₀ + r • y₁
  have hyLine_pos (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (w : RealPlace K) : 0 < yLine r w := by
    change 0 < (1 - r) * y₀ w + r * y₁ w
    by_cases h0 : r = 0
    · subst h0; simp [hy₀ w]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
      nlinarith [hy₀ w, hy₁ w]
  have hopen_r : IsOpen {r : ℝ | ∀ w : RealPlace K, 0 < yLine r w} := by
    have heq : {r : ℝ | ∀ w : RealPlace K, 0 < yLine r w} =
        ⋂ w : RealPlace K, {r : ℝ | 0 < yLine r w} := by ext r; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun w ↦
      isOpen_lt continuous_const (by
        change Continuous fun r : ℝ ↦ (1 - r) * y₀ w + r * y₁ w
        fun_prop)
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ {r : ℝ | ∀ w : RealPlace K, 0 < yLine r w} :=
    fun r ⟨hr0, hr1⟩ ↦ hyLine_pos r hr0 hr1
  let hvec : otModelSpace K := vertEmb K (y₁ - y₀)
  let η₁ : otModelSpace K := transEmb K ξ₁
  let η₂ : otModelSpace K := transEmb K ξ₂
  let Ψ : ℝ → UnitAddTorus (LatIdx K) → ℝ := fun s x ↦
    descendToTorus σ (fun τ ↦ Ω (otPt (yLine s) τ) ![η₁, η₂]) x
  let Ψ' : ℝ → UnitAddTorus (LatIdx K) → ℝ := fun s x ↦
    descendToTorus σ (fun τ ↦ fderiv ℝ (fun q ↦ Ω q ![η₁, η₂]) (otPt (yLine s) τ) hvec) x
  let Φ : ℝ → ℝ := fun r ↦ ∫ x : UnitAddTorus (LatIdx K), Ψ r x
  have hΩ_cd2 (q : otDomain K) : ContDiffAt ℝ 2 Ω q.1 :=
    (hΩ_smooth.of_le (by simp)).contDiffAt ((otDomain K).isOpen.mem_nhds q.2)
  have hcd_ev : ContDiffOn ℝ 2 (fun q ↦ Ω q ![η₁, η₂]) (otDomain K : Set (otModelSpace K)) :=
    (ContinuousAlternatingMap.apply ℝ (otModelSpace K) ℝ ![η₁, η₂]).contDiff.comp_contDiffOn
      (hΩ_smooth.of_le (by simp))
  have hderiv_Φ (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt Φ 0 r := by
    have hr_open : {s : ℝ | ∀ w : RealPlace K, 0 < yLine s w} ∈ 𝓝 r :=
      hopen_r.mem_nhds (hIcc_sub hr)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hr_open
    let K_r : Set ℝ := Metric.closedBall r (δ / 2)
    have hKr_sub : K_r ⊆ {s : ℝ | ∀ w : RealPlace K, 0 < yLine s w} := fun s hs ↦
      hδ_sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hs).trans_lt (by linarith)))
    have hper_d (s : ℝ) (hs : ∀ w, 0 < yLine s w) (τ : VTrans K) (a : 𝓞 K) :
        fderiv ℝ (fun q ↦ Ω q ![η₁, η₂])
          (otPt (yLine s) (τ + (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K)))) hvec =
        fderiv ℝ (fun q ↦ Ω q ![η₁, η₂]) (otPt (yLine s) τ) hvec := by
      set shift := transEmb K (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K))
      have hsum : otPt (yLine s) (τ + (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K))) =
          otPt (yLine s) τ + shift := by simp [otPt, map_add, add_assoc, shift]
      rw [hsum]
      have hev : (fun q ↦ Ω (q + shift) ![η₁, η₂]) =ᶠ[𝓝 (otPt (yLine s) τ)]
          (fun q ↦ Ω q ![η₁, η₂]) := by
        filter_upwards [(otDomain K).isOpen.mem_nhds (otPt_mem_otDomain hs τ)] with q hq
        exact hΩ_trans ⟨q, hq⟩ a η₁ η₂
      have hd_q : DifferentiableAt ℝ (fun q ↦ Ω q ![η₁, η₂]) (otPt (yLine s) τ + shift) := by
        have hp : otPt (yLine s) τ + shift ∈ (otDomain K : Set (otModelSpace K)) := by
          rw [← hsum]; exact otPt_mem_otDomain hs _
        exact ((ContinuousAlternatingMap.apply ℝ (otModelSpace K) ℝ
          ![η₁, η₂]).differentiableAt).comp _ ((hΩ_cd2 ⟨_, hp⟩).differentiableAt (by simp))
      have hshift : HasFDerivAt (fun q : otModelSpace K ↦ q + shift)
          (ContinuousLinearMap.id ℝ _) (otPt (yLine s) τ) :=
        (hasFDerivAt_id _).add_const shift
      have hd_shift : HasFDerivAt ((fun q ↦ Ω q ![η₁, η₂]) ∘ fun q ↦ q + shift)
          ((fderiv ℝ (fun q ↦ Ω q ![η₁, η₂]) (otPt (yLine s) τ + shift)).comp
            (ContinuousLinearMap.id ℝ _)) (otPt (yLine s) τ) :=
        hd_q.hasFDerivAt.comp (otPt (yLine s) τ) hshift
      rw [ContinuousLinearMap.comp_id] at hd_shift
      exact congrArg (fun L : otModelSpace K →L[ℝ] ℝ ↦ L hvec)
        (hd_shift.congr_of_eventuallyEq hev.symm).fderiv.symm
    have hΨ_cont (s : ℝ) (hs : ∀ w, 0 < yLine s w) : Continuous (Ψ s) := by
      refine continuous_of_comp_torusQuot (K := K) ?_
      have hcomp : Ψ s ∘ torusQuot K = fun t ↦ Ω (otPt (yLine s) (latToTrans σ t)) ![η₁, η₂] :=
        funext fun t ↦
          descendToTorus_torusQuot σ (F := fun τ ↦ Ω (otPt (yLine s) τ) ![η₁, η₂])
            (hper_y hs η₁ η₂) t
      rw [hcomp]
      have hpt_cont : Continuous (fun t : LatIdx K → ℝ ↦ otPt (yLine s) (latToTrans σ t)) :=
        continuous_const.add ((transEmb K).continuous.comp (latToTrans σ).continuous)
      exact continuous_iff_continuousAt.mpr fun t ↦
        ContinuousAt.comp (f := fun t : LatIdx K → ℝ ↦ otPt (yLine s) (latToTrans σ t))
          ((ContinuousAlternatingMap.apply ℝ (otModelSpace K) ℝ
            ![η₁, η₂]).continuous.continuousAt.comp
            ((hΩ_cd2 ⟨_, otPt_mem_otDomain hs (latToTrans σ t)⟩).continuousAt))
          hpt_cont.continuousAt
    have hΨ'_cont_prod : ContinuousOn (fun p : ℝ × UnitAddTorus (LatIdx K) ↦ Ψ' p.1 p.2)
        (K_r ×ˢ Set.univ) := by
      let C : Set (LatIdx K → ℝ) := Set.univ.pi fun _ : LatIdx K ↦ Set.Icc (0 : ℝ) 1
      have hC_cpt : IsCompact C := isCompact_univ_pi fun _ ↦ isCompact_Icc
      let G_raw : ℝ × (LatIdx K → ℝ) → ℝ := fun p ↦
        fderiv ℝ (fun q ↦ Ω q ![η₁, η₂]) (otPt (yLine p.1) (latToTrans σ p.2)) hvec
      have hG_cont : ContinuousOn G_raw (K_r ×ˢ C) := by
        intro p hp
        have hmem : otPt (yLine p.1) (latToTrans σ p.2) ∈ (otDomain K : Set (otModelSpace K)) :=
          otPt_mem_otDomain (hKr_sub hp.1) (latToTrans σ p.2)
        have hfd_cont : ContinuousAt (fun q ↦ fderiv ℝ (fun z ↦ Ω z ![η₁, η₂]) q hvec)
            (otPt (yLine p.1) (latToTrans σ p.2)) :=
          ((ContinuousLinearMap.apply ℝ ℝ hvec).continuous.continuousAt).comp
            ((hcd_ev.continuousOn_fderiv_of_isOpen (otDomain K).isOpen (by simp)).continuousAt
              ((otDomain K).isOpen.mem_nhds hmem))
        have hmap_cont : Continuous (fun q : ℝ × (LatIdx K → ℝ) ↦
            otPt (yLine q.1) (latToTrans σ q.2)) := by
          have hy_cont : Continuous yLine := by
            change Continuous fun s : ℝ ↦ (1 - s) • y₀ + s • y₁
            fun_prop
          exact ((vertEmb K).continuous.comp (hy_cont.comp continuous_fst)).add
            ((transEmb K).continuous.comp ((latToTrans σ).continuous.comp continuous_snd))
        exact (hfd_cont.comp (f := fun q : ℝ × (LatIdx K → ℝ) ↦
          otPt (yLine q.1) (latToTrans σ q.2)) hmap_cont.continuousAt).continuousWithinAt
      let Q : ℝ × (LatIdx K → ℝ) → ℝ × UnitAddTorus (LatIdx K) := fun p ↦ (p.1, torusQuot K p.2)
      have hQ_cont : Continuous Q :=
        continuous_fst.prodMk ((continuous_torusQuot K).comp continuous_snd)
      have hcomp_eq : ∀ p ∈ K_r ×ˢ C, Ψ' (Q p).1 (Q p).2 = G_raw p := fun p hp ↦
        descendToTorus_torusQuot σ (hper_d p.1 (hKr_sub hp.1)) p.2
      have hK_cpt : IsCompact (K_r ×ˢ C) := (isCompact_closedBall r (δ / 2)).prod hC_cpt
      rw [continuousOn_iff_isClosed]
      intro S hS
      have hsub : {p ∈ K_r ×ˢ Set.univ | Ψ' p.1 p.2 ∈ S} =
          Q '' {p ∈ K_r ×ˢ C | G_raw p ∈ S} := by
        ext ⟨s, x⟩
        constructor
        · rintro ⟨⟨hs, _⟩, hxS⟩
          obtain ⟨t, htC, rfl⟩ := exists_mem_unitCube_torusQuot_eq (K := K) x
          refine ⟨(s, t), ⟨⟨hs, htC⟩, ?_⟩, rfl⟩
          rwa [← hcomp_eq (s, t) ⟨hs, htC⟩]
        · rintro ⟨⟨s', t⟩, ⟨⟨hs', htC⟩, hG⟩, hEq⟩
          have hs_eq : s' = s := congrArg Prod.fst hEq
          have hx_eq : torusQuot K t = x := congrArg Prod.snd hEq
          subst hs_eq; subst hx_eq
          exact ⟨⟨hs', Set.mem_univ _⟩, by rwa [hcomp_eq (s', t) ⟨hs', htC⟩]⟩
      have hclosed_pre : IsClosed {p ∈ K_r ×ˢ C | G_raw p ∈ S} := by
        have h1 := continuousOn_iff_isClosed.mp hG_cont S hS
        obtain ⟨T, hT_closed, hT_eq⟩ := h1
        have heq_set : {p ∈ K_r ×ˢ C | G_raw p ∈ S} = (K_r ×ˢ C) ∩ T := by
          ext p; simpa [Set.mem_inter_iff] using congrFun (congrArg Membership.mem hT_eq) p
        rw [heq_set]
        exact hK_cpt.isClosed.inter hT_closed
      have hclosed_img : IsClosed (Q '' {p ∈ K_r ×ˢ C | G_raw p ∈ S}) :=
        (hK_cpt.of_isClosed_subset hclosed_pre fun p hp ↦ hp.1).image hQ_cont |>.isClosed
      refine ⟨Q '' {p ∈ K_r ×ˢ C | G_raw p ∈ S}, hclosed_img, ?_⟩
      ext p
      rw [← hsub]
      simp [and_comm]
    obtain ⟨M, hM⟩ :=
      ((isCompact_closedBall r (δ / 2)).prod isCompact_univ).exists_bound_of_continuousOn
        hΨ'_cont_prod
    have hΨ_deriv (x : UnitAddTorus (LatIdx K)) (s : ℝ) (hs : s ∈ Metric.ball r (δ / 2)) :
        HasDerivAt (fun u ↦ Ψ u x) (Ψ' s x) s := by
      obtain ⟨t, _, rfl⟩ := exists_mem_unitCube_torusQuot_eq (K := K) x
      have hs_pos : ∀ w, 0 < yLine s w := hKr_sub (Metric.ball_subset_closedBall hs)
      have hfun : (fun u ↦ Ψ u (torusQuot K t)) =ᶠ[𝓝 s]
          fun u ↦ Ω (otPt (yLine u) (latToTrans σ t)) ![η₁, η₂] := by
        filter_upwards [hopen_r.mem_nhds hs_pos] with u hu
        exact descendToTorus_torusQuot σ (F := fun τ ↦ Ω (otPt (yLine u) τ) ![η₁, η₂])
          (hper_y hu η₁ η₂) t
      have hval : Ψ' s (torusQuot K t) =
          fderiv ℝ (fun q ↦ Ω q ![η₁, η₂]) (otPt (yLine s) (latToTrans σ t)) hvec :=
        descendToTorus_torusQuot σ (hper_d s hs_pos) t
      rw [hval]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hfun
      have hd_q : DifferentiableAt ℝ (fun q ↦ Ω q ![η₁, η₂]) (otPt (yLine s) (latToTrans σ t)) :=
        ((ContinuousAlternatingMap.apply ℝ (otModelSpace K) ℝ ![η₁, η₂]).differentiableAt).comp _
          ((hΩ_cd2 ⟨_, otPt_mem_otDomain hs_pos (latToTrans σ t)⟩).differentiableAt (by simp))
      have hline : HasDerivAt (fun u : ℝ ↦ otPt (yLine u) (latToTrans σ t)) hvec s := by
        have heq_line : (fun u : ℝ ↦ otPt (yLine u) (latToTrans σ t)) =
            fun u ↦ otPt y₀ (latToTrans σ t) + u • hvec := by
          funext u
          simp only [otPt, yLine, hvec, map_add, map_sub, map_smul, sub_smul, one_smul, smul_sub]
          abel
        rw [heq_line]
        simpa using ((hasDerivAt_id s).smul_const hvec).const_add (otPt y₀ (latToTrans σ t))
      exact hd_q.hasFDerivAt.comp_hasDerivAt s hline
    have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (LatIdx K))) := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
      infer_instance
    have hcont_r : Continuous (Ψ' r) := by
      refine continuous_of_comp_torusQuot (K := K) ?_
      have hcomp : Ψ' r ∘ torusQuot K =
          fun t ↦ fderiv ℝ (fun q ↦ Ω q ![η₁, η₂]) (otPt (yLine r) (latToTrans σ t)) hvec :=
        funext fun t ↦ descendToTorus_torusQuot σ
          (F := fun τ ↦ fderiv ℝ (fun q ↦ Ω q ![η₁, η₂]) (otPt (yLine r) τ) hvec)
          (hper_d r (hIcc_sub hr)) t
      rw [hcomp]
      have hpt_cont : Continuous (fun t : LatIdx K → ℝ ↦ otPt (yLine r) (latToTrans σ t)) :=
        continuous_const.add ((transEmb K).continuous.comp (latToTrans σ).continuous)
      exact continuous_iff_continuousAt.mpr fun t ↦
        ContinuousAt.comp (f := fun t : LatIdx K → ℝ ↦ otPt (yLine r) (latToTrans σ t))
          (((ContinuousLinearMap.apply ℝ ℝ hvec).continuous.continuousAt).comp
            ((hcd_ev.continuousOn_fderiv_of_isOpen (otDomain K).isOpen (by simp)).continuousAt
              ((otDomain K).isOpen.mem_nhds (otPt_mem_otDomain (hIcc_sub hr) (latToTrans σ t)))))
          hpt_cont.continuousAt
    have hΦ_deriv : HasDerivAt Φ (∫ x : UnitAddTorus (LatIdx K), Ψ' r x) r := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds r (half_pos hδ_pos)) ?_ ?_ ?_ ?_ (integrable_const M) ?_).2
      · filter_upwards [Metric.ball_mem_nhds r (half_pos hδ_pos)] with s hs
        exact (hΨ_cont s (hKr_sub (Metric.ball_subset_closedBall hs))).aestronglyMeasurable
      · exact (hΨ_cont r (hIcc_sub hr)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact hcont_r.aestronglyMeasurable
      · exact Eventually.of_forall fun x s hs ↦
          hM (s, x) ⟨Metric.ball_subset_closedBall hs, Set.mem_univ x⟩
      · exact Eventually.of_forall fun x s hs ↦ hΨ_deriv x s hs
    have h_int_zero : (∫ x : UnitAddTorus (LatIdx K), Ψ' r x) = 0 :=
      torusAvg_deriv_integral_eq_zero σ hΩ_smooth hΩ_closed hΩ_trans (hIcc_sub hr) hvec ξ₁ ξ₂
    rwa [h_int_zero] at hΦ_deriv
  have hΦ_const : Φ 1 = Φ 0 := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Φ (fun _ ↦ 0) (zero_lt_one : (0 : ℝ) < 1)
      (fun r hr ↦ (hderiv_Φ r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ hderiv_Φ r (Set.Ioo_subset_Icc_self hr))
    linarith
  simpa [Φ, Ψ, yLine, η₁, η₂] using hΦ_const

/-- Core Battisti torus-averaging theorem: if `η` is a smooth Kähler form on `otDomain K` that is
invariant under all `𝓞 K`-translations and scales by `χ u > 0` under each unit `u ∈ U`, then for
every `u ∈ U` and every complex place `v : ComplexPlace K`, `‖σ.emb v (u : K)‖ ^ 2 = χ u`. -/
private theorem norm_sq_complexEmb_eq_of_homothetic_kahler {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K) {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U)
    {η : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otDomain K)} {χ : U → ℝ}
    (hη : η.IsKahler (otModelSpace K))
    (hη_trans : ∀ a : 𝓞 K, TauCeti.SmoothForm.mpullback ((⟨a, 1⟩ : OTGroup σ hadm) • ·)
      (contMDiff_const_smul (I := 𝓘(ℝ, otModelSpace K)) (⟨a, 1⟩ : OTGroup σ hadm)) η = η)
    (hη_unit : ∀ u : U, TauCeti.SmoothForm.mpullback ((⟨0, u⟩ : OTGroup σ hadm) • ·)
      (contMDiff_const_smul (I := 𝓘(ℝ, otModelSpace K)) (⟨0, u⟩ : OTGroup σ hadm)) η =
      χ u • η) :
    ∀ (u : U) (v : ComplexPlace K), ‖σ.emb v ((u : (𝓞 K)ˣ) : K)‖ ^ 2 = χ u := by
  let x₀ : otDomain K := otDomainBasepoint K
  let Ω : otModelSpace K → (otModelSpace K) [⋀^Fin 2]→L[ℝ] ℝ :=
    TauCeti.RoughForm.inChartAt (I := 𝓘(ℝ, otModelSpace K)) η.1 x₀
  have htarget : (extChartAt 𝓘(ℝ, otModelSpace K) x₀).target =
      (otDomain K : Set (otModelSpace K)) :=
    TopologicalSpace.Opens.extChartAt_opens_target (otDomain K) x₀
  have hΩ_smooth : ContDiffOn ℝ ∞ Ω (otDomain K : Set (otModelSpace K)) := by
    have h := η.isSmoothForm.contDiffOn_inChartAt_interior_target x₀
    rwa [htarget, (otDomain K).isOpen.interior_eq] at h
  have hΩ_eval (p : otDomain K) (ξ ζ : otModelSpace K) :
      Ω p.1 ![ξ, ζ] = η.1 p ![ξ, ζ] := by
    have hchart : extChartAt 𝓘(ℝ, otModelSpace K) x₀ = extChartAt 𝓘(ℝ, otModelSpace K) p := by
      simp [extChartAt, Opens.chartAt_eq]
    have hself : extChartAt 𝓘(ℝ, otModelSpace K) p p = p.1 := by
      simp [extChartAt, Opens.chartAt_eq]
    have hin : Ω = TauCeti.RoughForm.inChartAt (I := 𝓘(ℝ, otModelSpace K)) η.1 p := by
      ext z v
      simp only [Ω, TauCeti.RoughForm.inChartAt_apply]
      generalize extChartAt 𝓘(ℝ, otModelSpace K) x₀ = e at hchart ⊢
      subst hchart
      rfl
    rw [hin, ← hself, TauCeti.RoughForm.inChartAt_extChartAt_self]
    rfl
  have hΩ_closed (p : otDomain K) : extDeriv Ω p.1 = 0 := by
    have hp_int : p.1 ∈ interior (extChartAt 𝓘(ℝ, otModelSpace K) x₀).target := by
      rw [htarget, (otDomain K).isOpen.interior_eq]
      exact p.2
    rw [← (η.isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq_extDeriv x₀ hp_int,
      (TauCeti.SmoothForm.isClosed_def _).mp hη.isClosed, TauCeti.RoughForm.inChartAt_zero]
    rfl
  let unitLin (u : U) : otModelSpace K →L[ℝ] otModelSpace K :=
    (ContinuousLinearMap.pi fun w : RealPlace K ↦
      (realEmb w ((u : (𝓞 K)ˣ) : K)) •
        ((ContinuousLinearMap.proj (R := ℝ) w).comp
          (ContinuousLinearMap.fst ℝ (RealPlace K → ℂ) (ComplexPlace K → ℂ)))).prod
    (ContinuousLinearMap.pi fun v : ComplexPlace K ↦
      ((σ.emb v ((u : (𝓞 K)ˣ) : K) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
        ((ContinuousLinearMap.proj (R := ℝ) v).comp
          (ContinuousLinearMap.snd ℝ (RealPlace K → ℂ) (ComplexPlace K → ℂ))))
  have hmf_g (g : OTGroup σ hadm) (p : otDomain K) (ξ : otModelSpace K) :
      mfderiv 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, otModelSpace K) (g • · : otDomain K → _) p ξ =
        unitLin g.unit ξ := by
    let amb : otModelSpace K → otModelSpace K :=
      fun q ↦ unitLin g.unit q +
        transEmb K (fun w ↦ realEmb w (g.trans : K), fun v ↦ σ.emb v (g.trans : K))
    have hcomp : (Subtype.val : otDomain K → otModelSpace K) ∘ (g • ·) = amb ∘ Subtype.val := by
      funext q
      refine Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_)
      · change ((g • q).1.1 w) = _
        rw [OTGroup.coe_smul_fst]
        simp [amb, unitLin, transEmb, Complex.real_smul]
      · change ((g • q).1.2 v) = _
        rw [OTGroup.coe_smul_snd]
        simp [amb, unitLin, transEmb]
    have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := 𝓘(ℝ, otModelSpace K))
      (J := 𝓘(ℝ, otModelSpace K)) (U := otDomain K) (f := (g • ·)) (x := p) ξ
    have h2 := TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, otModelSpace K))
      (J := 𝓘(ℝ, otModelSpace K)) (U := otDomain K) (f := amb) (x := p) ξ
    rw [← h1, hcomp, h2]
    have hd : HasFDerivAt amb (unitLin g.unit) p.1 :=
      (unitLin g.unit).hasFDerivAt.add_const _
    rw [mfderiv_eq_fderiv, hd.fderiv]
    rfl
  have hΩ_trans (p : otDomain K) (a : 𝓞 K) (ξ ζ : otModelSpace K) :
      Ω (p.1 + transEmb K (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K))) ![ξ, ζ] =
        Ω p.1 ![ξ, ζ] := by
    let g : OTGroup σ hadm := ⟨a, 1⟩
    have hpt : (g • p).1 =
        p.1 + transEmb K (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K)) := by
      refine Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_)
      · rw [OTGroup.coe_smul_fst]; simp [g, transEmb]
      · rw [OTGroup.coe_smul_snd]; simp [g, transEmb]
    have hunit1 (z : otModelSpace K) : unitLin (1 : U) z = z := by
      refine Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_)
      · simp [unitLin]
      · simp [unitLin]
    have hpb := congrArg (fun α : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otDomain K) ↦
      α.1 p ![ξ, ζ]) (hη_trans a)
    rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply] at hpb
    have hvec : (fun i : Fin 2 ↦ mfderiv 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, otModelSpace K)
        ((⟨a, 1⟩ : OTGroup σ hadm) • ·) p (![ξ, ζ] i)) = ![ξ, ζ] := by
      ext i; fin_cases i <;> simp [hmf_g ⟨a, 1⟩ p, hunit1] <;> rfl
    have hpb' : (η.1 (g • p)) ![ξ, ζ] = η.1 p ![ξ, ζ] := by
      have h := congrArg (η.1 (g • p)) hvec
      exact h.symm.trans hpb
    rw [← hpt, hΩ_eval (g • p), hΩ_eval p]
    exact hpb'
  have hΩ_unit (p : otDomain K) (u : U) (ξ ζ : otModelSpace K) :
      Ω (unitLin u p.1) ![unitLin u ξ, unitLin u ζ] = χ u * Ω p.1 ![ξ, ζ] := by
    let g : OTGroup σ hadm := ⟨0, u⟩
    have hpt : (g • p).1 = unitLin u p.1 := by
      refine Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_)
      · rw [OTGroup.coe_smul_fst]; simp [g, unitLin, Complex.real_smul]
      · rw [OTGroup.coe_smul_snd]; simp [g, unitLin]
    have hpb := congrArg (fun α : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otDomain K) ↦
      α.1 p ![ξ, ζ]) (hη_unit u)
    rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply,
      TauCeti.SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul] at hpb
    have hvec : (fun i : Fin 2 ↦ mfderiv 𝓘(ℝ, otModelSpace K) 𝓘(ℝ, otModelSpace K)
        ((⟨0, u⟩ : OTGroup σ hadm) • ·) p (![ξ, ζ] i)) = ![unitLin u ξ, unitLin u ζ] := by
      ext i; fin_cases i <;> simp [hmf_g ⟨0, u⟩ p] <;> rfl
    have hpb' : (η.1 (g • p)) ![unitLin u ξ, unitLin u ζ] = χ u * η.1 p ![ξ, ζ] := by
      have h := congrArg (η.1 (g • p)) hvec
      exact h.symm.trans hpb
    rw [← hpt, hΩ_eval (g • p), hΩ_eval p]
    exact hpb'
  let Ωbar (y : RealPlace K → ℝ) (ξ ζ : otModelSpace K) : ℝ :=
    ∫ x : UnitAddTorus (LatIdx K),
      descendToTorus σ (fun τ ↦ Ω (otPt y τ) ![ξ, ζ]) x
  have hper_y {y : RealPlace K → ℝ} (hy : ∀ w, 0 < y w) (ξ ζ : otModelSpace K) :
      ∀ (τ : VTrans K) (a : 𝓞 K),
        Ω (otPt y (τ + (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K)))) ![ξ, ζ] =
          Ω (otPt y τ) ![ξ, ζ] := by
    intro τ a
    have hsum : otPt y (τ + (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K))) =
        otPt y τ + transEmb K (fun w ↦ realEmb w (a : K), fun v ↦ σ.emb v (a : K)) := by
      simp [otPt, map_add, add_assoc]
    rw [hsum]
    exact hΩ_trans ⟨otPt y τ, otPt_mem_otDomain hy τ⟩ a ξ ζ
  have hΩbar_const {y₀ y₁ : RealPlace K → ℝ} (hy₀ : ∀ w, 0 < y₀ w) (hy₁ : ∀ w, 0 < y₁ w)
      (ξ₁ ξ₂ : VTrans K) :
      Ωbar y₁ (transEmb K ξ₁) (transEmb K ξ₂) = Ωbar y₀ (transEmb K ξ₁) (transEmb K ξ₂) :=
    torusAvg_const_of_closed σ hΩ_smooth hΩ_closed hΩ_trans hy₀ hy₁ ξ₁ ξ₂
  -- Step B: Scaling of `Ωbar` under units `u : U` via Haar measure preservation of `torusUnitAut`.
  have hΩbar_unit {y : RealPlace K → ℝ} (hy : ∀ w, 0 < y w) (u : U) (ξ ζ : otModelSpace K) :
      Ωbar (fun w ↦ realEmb w ((u : (𝓞 K)ˣ) : K) * y w) (unitLin u ξ) (unitLin u ζ) =
        χ u * Ωbar y ξ ζ := by
    have hyu : ∀ w, 0 < realEmb w ((u : (𝓞 K)ˣ) : K) * y w := fun w ↦
      mul_pos (realEmb_pos_of_isTotallyPositive
        (mem_totallyPositiveIntegerUnits.mp (hadm.le_totallyPositive u.2)) w) (hy w)
    let F_L : UnitAddTorus (LatIdx K) → ℝ :=
      descendToTorus σ (fun τ ↦ Ω (otPt (fun w ↦ realEmb w ((u : (𝓞 K)ˣ) : K) * y w) τ)
        ![unitLin u ξ, unitLin u ζ])
    have hmp := measurePreserving_torusUnitMeasEquiv σ hadm u
    have hcomp_val (x : UnitAddTorus (LatIdx K)) :
        F_L (torusUnitMeasEquiv σ hadm u x) =
          χ u * descendToTorus σ (fun τ ↦ Ω (otPt y τ) ![ξ, ζ]) x := by
      obtain ⟨t, _, rfl⟩ := exists_mem_unitCube_torusQuot_eq (K := K) x
      change descendToTorus σ (fun τ ↦ Ω (otPt (fun w ↦ realEmb w ((u : (𝓞 K)ˣ) : K) * y w) τ)
        ![unitLin u ξ, unitLin u ζ]) (torusUnitAut σ hadm u (torusQuot K t)) = _
      rw [torusUnitAut_torusQuot σ hadm u t,
        descendToTorus_torusQuot σ
          (F := fun τ ↦ Ω (otPt (fun w ↦ realEmb w ((u : (𝓞 K)ˣ) : K) * y w) τ)
            ![unitLin u ξ, unitLin u ζ])
          (hper_y hyu (unitLin u ξ) (unitLin u ζ)),
        descendToTorus_torusQuot σ (F := fun τ ↦ Ω (otPt y τ) ![ξ, ζ]) (hper_y hy ξ ζ),
        (latToTrans σ).apply_symm_apply]
      have hpt_eq : otPt (fun w ↦ realEmb w ((u : (𝓞 K)ˣ) : K) * y w)
            (fun w ↦ realEmb w ((u : (𝓞 K)ˣ) : K) * (latToTrans σ t).1 w,
             fun v ↦ σ.emb v ((u : (𝓞 K)ˣ) : K) * (latToTrans σ t).2 v) =
          unitLin u (otPt y (latToTrans σ t)) := by
        refine Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_)
        · change Complex.I * ((realEmb w ((u : (𝓞 K)ˣ) : K) * y w : ℝ) : ℂ) +
              ((realEmb w ((u : (𝓞 K)ˣ) : K) * (latToTrans σ t).1 w : ℝ) : ℂ) =
            (realEmb w ((u : (𝓞 K)ˣ) : K)) •
              (Complex.I * (y w : ℂ) + ((latToTrans σ t).1 w : ℂ))
          rw [Complex.real_smul]
          push_cast; ring
        · simp [otPt, transEmb, vertEmb, unitLin]
      rw [hpt_eq]
      exact hΩ_unit ⟨otPt y (latToTrans σ t), otPt_mem_otDomain hy (latToTrans σ t)⟩ u ξ ζ
    change ∫ x, F_L x = χ u * ∫ x, descendToTorus σ (fun τ ↦ Ω (otPt y τ) ![ξ, ζ]) x
    rw [← hmp.integral_comp' (g := F_L)]
    simp_rw [hcomp_val]
    exact MeasureTheory.integral_const_mul (χ u) _
  -- Step C: Strict positivity of `Ωbar y₀ (ξ, i ξ)` for nonzero `ξ`.
  have hΩbar_pos {y : RealPlace K → ℝ} (hy : ∀ w, 0 < y w) {ξ : otModelSpace K} (hξ : ξ ≠ 0) :
      0 < Ωbar y ξ (Complex.I • ξ) := by
    let F_pos : UnitAddTorus (LatIdx K) → ℝ :=
      descendToTorus σ (fun τ ↦ Ω (otPt y τ) ![ξ, Complex.I • ξ])
    have hcont : Continuous F_pos := by
      refine continuous_of_comp_torusQuot (K := K) ?_
      have hcomp : F_pos ∘ torusQuot K = fun t ↦ Ω (otPt y (latToTrans σ t)) ![ξ, Complex.I • ξ] :=
        funext fun t ↦ descendToTorus_torusQuot σ
          (F := fun τ ↦ Ω (otPt y τ) ![ξ, Complex.I • ξ]) (hper_y hy ξ (Complex.I • ξ)) t
      rw [hcomp]
      have hpt_cont : Continuous (fun t : LatIdx K → ℝ ↦ otPt y (latToTrans σ t)) :=
        continuous_const.add ((transEmb K).continuous.comp (latToTrans σ).continuous)
      exact continuous_iff_continuousAt.mpr fun t ↦
        ContinuousAt.comp (f := fun t : LatIdx K → ℝ ↦ otPt y (latToTrans σ t))
          ((ContinuousAlternatingMap.apply ℝ (otModelSpace K) ℝ
            ![ξ, Complex.I • ξ]).continuous.continuousAt.comp
            ((hΩ_smooth.contDiffAt ((otDomain K).isOpen.mem_nhds
              (otPt_mem_otDomain hy (latToTrans σ t)))).continuousAt))
          hpt_cont.continuousAt
    have hpos_pt (x : UnitAddTorus (LatIdx K)) : 0 < F_pos x := by
      obtain ⟨t, _, rfl⟩ := exists_mem_unitCube_torusQuot_eq (K := K) x
      dsimp only [F_pos]
      rw [descendToTorus_torusQuot σ (F := fun τ ↦ Ω (otPt y τ) ![ξ, Complex.I • ξ])
        (hper_y hy ξ (Complex.I • ξ))]
      let p : otDomain K := ⟨otPt y (latToTrans σ t), otPt_mem_otDomain hy (latToTrans σ t)⟩
      rw [hΩ_eval p]
      let ξ' : TangentSpace 𝓘(ℝ, otModelSpace K) p := ξ
      have htame := TauCeti.SmoothTwoForm.tames_iff.mp hη.tames p ξ' hξ
      have hJ : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (otModelSpace K)
          (otDomain K)).toEndomorphism p ξ' = Complex.I • ξ :=
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := otModelSpace K) p ξ'
      dsimp only at htame
      rw [TauCeti.SmoothBundleForm.eval₂_apply] at htame
      simpa [ξ', hJ] using htame
    obtain ⟨x_min, _, hx_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (LatIdx K))) := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
      infer_instance
    have hint : Integrable F_pos volume :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle : (∫ _ : UnitAddTorus (LatIdx K), F_pos x_min) ≤ ∫ x, F_pos x :=
      MeasureTheory.integral_mono (integrable_const _) hint fun x ↦ hx_min (Set.mem_univ x)
    have hconst_int : (∫ _ : UnitAddTorus (LatIdx K), F_pos x_min) = F_pos x_min := by
      simp
    linarith [hpos_pt x_min]
  -- Step D: Evaluate on the complex-place coordinate vector `ξ_v = (0, Pi.single v 1)`.
  classical
  intro u v
  let y₀ : RealPlace K → ℝ := fun _ ↦ 1
  have hy₀ : ∀ w, 0 < y₀ w := fun _ ↦ zero_lt_one
  have hyu : ∀ w, 0 < realEmb w ((u : (𝓞 K)ˣ) : K) * y₀ w := fun w ↦
    mul_pos (realEmb_pos_of_isTotallyPositive
      (mem_totallyPositiveIntegerUnits.mp (hadm.le_totallyPositive u.2)) w) zero_lt_one
  let ξ_trans : VTrans K := (0, Pi.single (M := fun _ : ComplexPlace K ↦ ℂ) v (1 : ℂ))
  let Iξ_trans : VTrans K := (0, Pi.single (M := fun _ : ComplexPlace K ↦ ℂ) v Complex.I)
  let ξ_v : otModelSpace K := transEmb K ξ_trans
  have hIξ_v : transEmb K Iξ_trans = Complex.I • ξ_v := by
    refine Prod.ext (funext fun w ↦ by simp [ξ_v, transEmb, ξ_trans, Iξ_trans])
      (funext fun v' ↦ ?_)
    change Pi.single (M := fun _ : ComplexPlace K ↦ ℂ) v Complex.I v' =
      Complex.I * Pi.single (M := fun _ : ComplexPlace K ↦ ℂ) v (1 : ℂ) v'
    by_cases hv : v' = v
    · subst hv; simp
    · simp [Pi.single_eq_of_ne hv]
  have hξ_v_ne : ξ_v ≠ 0 := by
    intro h0
    have hv := congrFun (congrArg Prod.snd h0) v
    simp [ξ_v, transEmb, ξ_trans] at hv
  have hunit_ξ : unitLin u ξ_v = σ.emb v ((u : (𝓞 K)ˣ) : K) • ξ_v := by
    refine Prod.ext (funext fun w ↦ by simp [unitLin, ξ_v, transEmb, ξ_trans])
      (funext fun v' ↦ ?_)
    change σ.emb v' ((u : (𝓞 K)ˣ) : K) * Pi.single (M := fun _ : ComplexPlace K ↦ ℂ) v (1 : ℂ) v' =
      σ.emb v ((u : (𝓞 K)ˣ) : K) * Pi.single (M := fun _ : ComplexPlace K ↦ ℂ) v (1 : ℂ) v'
    by_cases hv : v' = v
    · subst hv; simp
    · simp [Pi.single_eq_of_ne hv]
  have hunit_Iξ : unitLin u (Complex.I • ξ_v) =
      Complex.I • (σ.emb v ((u : (𝓞 K)ˣ) : K) • ξ_v) := by
    refine Prod.ext (funext fun w ↦ by simp [unitLin, ξ_v, transEmb, ξ_trans])
      (funext fun v' ↦ ?_)
    change σ.emb v' ((u : (𝓞 K)ˣ) : K) *
        (Complex.I * Pi.single (M := fun _ : ComplexPlace K ↦ ℂ) v (1 : ℂ) v') =
      Complex.I * (σ.emb v ((u : (𝓞 K)ˣ) : K) *
        Pi.single (M := fun _ : ComplexPlace K ↦ ℂ) v (1 : ℂ) v')
    by_cases hv : v' = v
    · subst hv; ring
    · simp [Pi.single_eq_of_ne hv]
  have hscale_avg :
      Ωbar (fun w ↦ realEmb w ((u : (𝓞 K)ˣ) : K) * y₀ w) (unitLin u ξ_v)
        (unitLin u (Complex.I • ξ_v)) =
      ‖σ.emb v ((u : (𝓞 K)ˣ) : K)‖ ^ 2 *
        Ωbar (fun w ↦ realEmb w ((u : (𝓞 K)ˣ) : K) * y₀ w) ξ_v (Complex.I • ξ_v) := by
    rw [hunit_ξ, hunit_Iξ]
    dsimp only [Ωbar]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    obtain ⟨t, _, rfl⟩ := exists_mem_unitCube_torusQuot_eq (K := K) x
    dsimp only
    rw [descendToTorus_torusQuot σ
          (F := fun τ ↦ Ω (otPt (fun w ↦ realEmb w ((u : (𝓞 K)ˣ) : K) * y₀ w) τ)
            ![σ.emb v ((u : (𝓞 K)ˣ) : K) • ξ_v,
              Complex.I • (σ.emb v ((u : (𝓞 K)ˣ) : K) • ξ_v)])
          (hper_y hyu _ _),
        descendToTorus_torusQuot σ
          (F := fun τ ↦ Ω (otPt (fun w ↦ realEmb w ((u : (𝓞 K)ˣ) : K) * y₀ w) τ)
            ![ξ_v, Complex.I • ξ_v])
          (hper_y hyu _ _)]
    exact alternating_complex_smul_I _ (σ.emb v ((u : (𝓞 K)ˣ) : K)) ξ_v
  have h1 := hΩbar_unit hy₀ u ξ_v (Complex.I • ξ_v)
  have h2 := hΩbar_const hy₀ hyu ξ_trans Iξ_trans
  rw [hIξ_v] at h2
  rw [hscale_avg, h2] at h1
  have hpos := hΩbar_pos hy₀ hξ_v_ne
  exact mul_right_cancel₀ hpos.ne' h1

/-! ### Battisti's theorem and Oeljeklaus–Toma non-Kählerity -/

/-- **Necessity of equal complex moduli for LCK existence on Oeljeklaus–Toma manifolds**
(Battisti in Dubickas 2014, Appendix Theorem A.1): if `otManifold σ hadm` admits a smooth LCK
two-form, then every unit `u ∈ U` satisfies `‖σ.emb v₁ (u : K)‖ = ‖σ.emb v₂ (u : K)‖` for all
complex places `v₁, v₂ : ComplexPlace K`. -/
theorem equalComplexModuli_of_admitsLCK {K : Type*} [Field K] [NumberField K]
    (σ : ComplexEmbeddingChoice K) {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U)
    (hLCK : ∃ τ : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otManifold σ hadm),
      τ.IsLocallyConformallyKahler (otModelSpace K)) :
    ∀ u ∈ U, ∀ v₁ v₂ : ComplexPlace K, ‖σ.emb v₁ (u : K)‖ = ‖σ.emb v₂ (u : K)‖ := by
  obtain ⟨τ, θ, hτ_inv, hθ_inv, hpair⟩ :=
    TauCeti.SmoothTwoForm.exists_isLocallyConformallyKahler_quotient_iff.mp hLCK
  obtain ⟨η, χ, hη_k, -, hη_trans, hη_unit⟩ :=
    exists_homothetic_kahler_of_invariant_lck σ hadm hτ_inv hθ_inv hpair
  have hsq := norm_sq_complexEmb_eq_of_homothetic_kahler σ hadm hη_k hη_trans hη_unit
  intro u hu v₁ v₂
  have heq_sq : ‖σ.emb v₁ (u : K)‖ ^ 2 = ‖σ.emb v₂ (u : K)‖ ^ 2 :=
    (hsq ⟨u, hu⟩ v₁).trans (hsq ⟨u, hu⟩ v₂).symm
  nlinarith [norm_nonneg (σ.emb v₁ (u : K)), norm_nonneg (σ.emb v₂ (u : K))]

/-- **Battisti's LCK characterization for Oeljeklaus–Toma manifolds** (Dubickas 2014, Appendix by
L. Battisti, Theorem A.1): for a number field `K` with `0 < nrComplexPlaces K`, complex embedding
choice `σ`, and admissible unit subgroup `U ≤ (𝓞 K)ˣ`, the compact complex manifold
`otManifold σ hadm` admits a smooth locally conformally Kähler two-form if and only if every unit
`u ∈ U` has constant modulus across all complex places of `K`. -/
theorem admitsLCK_iff_equalComplexModuli {K : Type*} [Field K] [NumberField K]
    (ht : 0 < nrComplexPlaces K) (σ : ComplexEmbeddingChoice K)
    {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U) :
    (∃ τ : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otManifold σ hadm),
      τ.IsLocallyConformallyKahler (otModelSpace K)) ↔
      ∀ u ∈ U, ∀ v₁ v₂ : ComplexPlace K, ‖σ.emb v₁ (u : K)‖ = ‖σ.emb v₂ (u : K)‖ :=
  ⟨equalComplexModuli_of_admitsLCK σ hadm, admitsLCK_of_equalComplexModuli ht σ hadm⟩

/-- **Oeljeklaus–Toma (2005), Proposition 2.5**: no Oeljeklaus–Toma manifold `otManifold σ hadm`
with `0 < nrComplexPlaces K` admits a Kähler two-form. -/
theorem not_isKahler_otManifold {K : Type*} [Field K] [NumberField K]
    (ht : 0 < nrComplexPlaces K) (σ : ComplexEmbeddingChoice K)
    {U : Subgroup (𝓞 K)ˣ} (hadm : IsAdmissibleSubgroup U)
    (τ : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otManifold σ hadm)) :
    ¬ τ.IsKahler (otModelSpace K) := by
  intro hK
  have hπ := isLocalDiffeomorph_quotientMk_otManifold σ hadm
  let η : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K) (otDomain K) := TauCeti.SmoothForm.mpullback
    (Quotient.mk (MulAction.orbitRel (OTGroup σ hadm) (otDomain K)))
    (hπ.restrictScalars ℝ).contMDiff τ
  have hη_k : η.IsKahler (otModelSpace K) := hK.mpullback_of_isLocalDiffeomorph hπ
  have hη_inv : ∀ g : OTGroup σ hadm,
      TauCeti.SmoothForm.mpullback (g • ·)
        (contMDiff_const_smul (I := 𝓘(ℝ, otModelSpace K)) g) η = η :=
    (TauCeti.SmoothForm.exists_mpullback_quotientMk_eq_iff η).mp ⟨τ, rfl⟩
  have hsq := norm_sq_complexEmb_eq_of_homothetic_kahler σ hadm (χ := fun _ : U ↦ (1 : ℝ)) hη_k
    (fun a ↦ hη_inv ⟨a, 1⟩) (fun u ↦ by simpa using hη_inv ⟨0, u⟩)
  obtain ⟨v₀⟩ := (nonempty_complexPlace_iff K).mpr ht
  have hsum_zero (u : (𝓞 K)ˣ) (hu : u ∈ U) :
      ∑ w : RealPlace K, realLogMap K (Additive.ofMul u) w = 0 := by
    have hmod : ∀ v₁ v₂ : ComplexPlace K, ‖σ.emb v₁ (u : K)‖ = ‖σ.emb v₂ (u : K)‖ := by
      intro v₁ v₂
      have h1 := (hsq ⟨u, hu⟩ v₁).trans (hsq ⟨u, hu⟩ v₂).symm
      nlinarith [norm_nonneg (σ.emb v₁ (u : K)), norm_nonneg (σ.emb v₂ (u : K))]
    have hprod := prod_realEmb_eq_inv_norm_pow σ hadm hu hmod (v₀ := v₀)
    rw [hsq ⟨u, hu⟩ v₀, one_pow, mul_one] at hprod
    have hpos (w : RealPlace K) : 0 < realEmb w (u : K) :=
      realEmb_pos_of_isTotallyPositive
        (mem_totallyPositiveIntegerUnits.mp (hadm.le_totallyPositive hu)) w
    have hexp : Real.exp (∑ w : RealPlace K, realLogMap K (Additive.ofMul u) w) = 1 := by
      rw [Real.exp_sum]
      refine (Finset.prod_congr rfl fun w _ ↦ ?_).trans hprod
      rw [realLogMap_apply_of_totallyPositive (hadm.le_totallyPositive hu) w,
        Real.exp_log (hpos w)]
    exact Real.exp_injective (hexp.trans Real.exp_zero.symm)
  -- Contradict `hadm.span_realLogSubmodule` via the trace functional `∑ w, x w`.
  let trMap : (RealPlace K → ℝ) →ₗ[ℝ] ℝ := ∑ w : RealPlace K, LinearMap.proj w
  have hle_ker : Submodule.span ℝ (realLogSubmodule U : Set (RealPlace K → ℝ)) ≤
      LinearMap.ker trMap := by
    rw [Submodule.span_le]
    rintro x hx
    obtain ⟨u, hu, rfl⟩ := mem_realLogSubmodule.mp hx
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [trMap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply]
    exact hsum_zero u hu
  rw [hadm.span_realLogSubmodule] at hle_ker
  have hmem : (fun _ : RealPlace K ↦ (1 : ℝ)) ∈ LinearMap.ker trMap := hle_ker Submodule.mem_top
  rw [LinearMap.mem_ker] at hmem
  simp only [trMap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply] at hmem
  rw [Finset.sum_const, Finset.card_univ, card_realPlace, nsmul_eq_mul, mul_one] at hmem
  exact Nat.cast_ne_zero.mpr hadm.nrRealPlaces_pos.ne' hmem

/-- **Concrete LCK non-Kähler compact complex surface witness**: for the cubic field `K` defined
by `X³ - X² + 1` (discriminant `-23`, signature `(1, 1)`), there exists an Oeljeklaus–Toma compact
complex surface admitting a smooth LCK two-form and no Kähler two-form. -/
theorem exists_lck_not_kahler_otManifold_cubic23 {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = Polynomial.X ^ 3 - Polynomial.X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ∃ (U : Subgroup (𝓞 K)ˣ) (hadm : IsAdmissibleSubgroup U),
      (∃ τ : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K)
          (otManifold (defaultComplexEmbeddingChoice K) hadm),
        τ.IsLocallyConformallyKahler (otModelSpace K)) ∧
      (∀ τ : TauCeti.SmoothTwoForm 𝓘(ℝ, otModelSpace K)
          (otManifold (defaultComplexEmbeddingChoice K) hadm),
        ¬ τ.IsKahler (otModelSpace K)) := by
  have ht : nrComplexPlaces K = 1 := TauCeti.NumberField.Cubic23.nrComplexPlaces_eq_one hmin hgen
  obtain ⟨U, hadm, τ, hτ⟩ := exists_lck_otManifold_cubic23 hmin hgen
  exact ⟨U, hadm, ⟨τ, hτ⟩, fun η ↦ not_isKahler_otManifold (by omega) _ hadm η⟩

end OeljeklausToma
