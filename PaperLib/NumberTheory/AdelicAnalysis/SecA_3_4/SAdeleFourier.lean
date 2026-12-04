module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_4.ArchimedeanFourier
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_4.FiniteTamagawa

import Mathlib.MeasureTheory.Integral.Pi

/-!
# The `S`-Local Additive Character, Tamagawa Measure, and Fourier Self-Duality

For a number field `F` and a finite set `S` of finite places of `F`, this module assembles the
finite-`S` and global `S`-local standard additive characters (`finSAddChar`, `sAddChar`), additive
Tamagawa measures (`finSAddTamagawa`, `sAddTamagawa`), Fourier transforms (`finSFourierTransform`,
`sFourierTransform`), and `S`-local Schwartz--Bruhat space (`sSchwartz`).

It proves self-duality of `ν_{S_f}` and `ν_S = ν_∞ ⊗ ν_{S_f}` with respect to `ψ_{S_f}` and
`ψ_S` (Remark A.3.4.2):
1. Non-Archimedean `S`-product Fourier inversion (`finSFourierTransform_inversion`), preservation of
   `TauCeti.localSchwartz` (`finSFourierTransform_mem_localSchwartz`), and Plancherel isometry
   (`finSFourierTransform_plancherel`, `finSFourierTransform_sesq_plancherel`).
2. Joint `S`-local Fourier inversion (`sFourierTransform_inversion`,
   `sFourierTransform_inversion_tensor`) and Plancherel isometry (`sFourierTransform_plancherel`,
   `sFourierTransform_sesq_plancherel`) on `𝔸_{F,S}` for `sSchwartz F S`.

## Main declarations

- `AdelicAnalysis.finSAddChar`, `AdelicAnalysis.sAddChar`: standard continuous nontrivial unitary
  additive characters on `∏_{v ∈ S} F_v` and `𝔸_{F,S}`.
- `AdelicAnalysis.finSAddTamagawa`, `AdelicAnalysis.sAddTamagawa`: `S`-local additive Tamagawa
  measures `ν_{S_f}` and `ν_S = ν_∞ × ν_{S_f}` (Definition A.3.4.1(1)).
- `AdelicAnalysis.finSFourierTransform`, `AdelicAnalysis.sFourierTransform`: Fourier transforms wrt
  `ψ_{S_f}` and `ψ_S`.
- `AdelicAnalysis.sSchwartz`: `S`-local Schwartz--Bruhat space `𝒮(𝔸_{F,S})`.
- `AdelicAnalysis.finSFourierTransform_inversion`, `AdelicAnalysis.finSFourierTransform_plancherel`,
  `AdelicAnalysis.sFourierTransform_inversion`, `AdelicAnalysis.sFourierTransform_plancherel`:
  self-duality of `ν_{S_f}` and `ν_S`.

## Source correspondence

- Definition A.3.4.1(1): `AdelicAnalysis.sAddTamagawa`.
- Remark A.3.4.2 (self-duality of `ν_S` wrt `ψ_S`): `AdelicAnalysis.sAddChar`,
  `AdelicAnalysis.sFourierTransform`, `AdelicAnalysis.sFourierTransform_inversion`,
  `AdelicAnalysis.sFourierTransform_plancherel`.
-/

public section

noncomputable section

open Filter IsDedekindDomain MeasureTheory Measure NumberField NumberField.InfinitePlace
  Set Topology ValuativeRel
open scoped ComplexConjugate ENNReal FourierTransform NNReal NumberField Pointwise Real
  SchwartzMap

namespace AdelicAnalysis

section CharactersAndMeasures

variable (F : Type*) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

/-! ### Part 1: Finite-`S` and joint `S`-local characters and additive Tamagawa measures -/

/-- The standard smooth unitary additive character `ψ_{S_f} = ∏_{v ∈ S} ψ_v` on
`∏_{v ∈ S} F_v`. -/
def finSAddChar : AddChar ((v : S) → v.1.adicCompletion F) ℂ where
  toFun x := ∏ v : S, finiteAddChar v.1 (x v)
  map_zero_eq_one' := Finset.prod_eq_one fun v _ ↦ AddChar.map_zero_eq_one (finiteAddChar v.1)
  map_add_eq_mul' x y := by
    simp only [Pi.add_apply, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

/-- Definitional formula for `finSAddChar`. -/
theorem finSAddChar_def (x : (v : S) → v.1.adicCompletion F) :
    finSAddChar F S x = ∏ v : S, finiteAddChar v.1 (x v) := by
  rw [finSAddChar]
  rfl

@[simp]
theorem finSAddChar_apply (x : (v : S) → v.1.adicCompletion F) :
    finSAddChar F S x = ∏ v : S, finiteAddChar v.1 (x v) :=
  finSAddChar_def F S x

/-- `finSAddChar F S` is continuous. -/
@[continuity, fun_prop]
theorem continuous_finSAddChar : Continuous (finSAddChar F S) := by
  have h : (finSAddChar F S : ((v : S) → v.1.adicCompletion F) → ℂ) =
      fun x ↦ ∏ v : S, finiteAddChar v.1 (x v) :=
    funext (finSAddChar_apply F S)
  rw [h]
  exact continuous_finsetProd _ fun v _ ↦
    (continuous_finiteAddChar v.1).comp (continuous_apply v)

/-- `finSAddChar F S` takes values on the unit circle. -/
theorem norm_finSAddChar (x : (v : S) → v.1.adicCompletion F) :
    ‖finSAddChar F S x‖ = 1 := by
  rw [finSAddChar_apply, norm_prod]
  exact Finset.prod_eq_one fun v _ ↦ norm_finiteAddChar v.1 (x v)

/-- The standard `S`-local unitary additive character `ψ_S = ∏_{v ∈ S ∪ ∞} ψ_v` on
`SAdeleRing F S`. -/
def sAddChar : AddChar (SAdeleRing F S) ℂ where
  toFun x := infAddChar F x.1 * finSAddChar F S x.2
  map_zero_eq_one' := by
    simp only [Prod.fst_zero, Prod.snd_zero, AddChar.map_zero_eq_one, mul_one]
  map_add_eq_mul' x y := by
    simp only [Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]
    ring

/-- Definitional formula for `sAddChar`. -/
theorem sAddChar_def (x : SAdeleRing F S) :
    sAddChar F S x = infAddChar F x.1 * finSAddChar F S x.2 := by
  rw [sAddChar]
  rfl

@[simp]
theorem sAddChar_apply (x : SAdeleRing F S) :
    sAddChar F S x = infAddChar F x.1 * finSAddChar F S x.2 :=
  sAddChar_def F S x

/-- `sAddChar F S` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sAddChar : Continuous (sAddChar F S) := by
  have h : (sAddChar F S : SAdeleRing F S → ℂ) =
      fun x ↦ infAddChar F x.1 * finSAddChar F S x.2 :=
    funext (sAddChar_apply F S)
  rw [h]
  exact ((continuous_infAddChar F).comp continuous_fst).mul
    ((continuous_finSAddChar F S).comp continuous_snd)

/-- `sAddChar F S` takes values on the unit circle. -/
theorem norm_sAddChar (x : SAdeleRing F S) : ‖sAddChar F S x‖ = 1 := by
  rw [sAddChar_apply, norm_mul, norm_infAddChar, norm_finSAddChar, mul_one]

/-- `sAddChar F S` is nontrivial on `SAdeleRing F S`. -/
theorem exists_sAddChar_ne_one : ∃ x : SAdeleRing F S, sAddChar F S x ≠ 1 := by
  classical
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  obtain ⟨z, hz⟩ := exists_archimedeanAddChar_ne_one w
  refine ⟨(Pi.single w z, 0), ?_⟩
  rw [sAddChar_apply, AddChar.map_zero_eq_one, mul_one, infAddChar_apply]
  rw [Finset.prod_eq_single w (fun w' _ hw' ↦ by
    change archimedeanAddChar w' (Pi.single w z w') = 1
    rw [Pi.single_eq_of_ne hw', AddChar.map_zero_eq_one])
    (fun h ↦ (h (Finset.mem_univ w)).elim)]
  change archimedeanAddChar w (Pi.single w z w) ≠ 1
  rwa [Pi.single_eq_same]

/-- The finite-`S` additive Tamagawa measure `ν_{S_f} = ⨂_{v ∈ S} ν_v` on
`∏_{v ∈ S} F_v`. -/
def finSAddTamagawa : Measure ((v : S) → v.1.adicCompletion F) :=
  Measure.pi fun v : S ↦ finiteAddTamagawa v.1

/-- Definitional formula for `finSAddTamagawa`. -/
theorem finSAddTamagawa_def :
    finSAddTamagawa F S = Measure.pi fun v : S ↦ finiteAddTamagawa v.1 := by
  rw [finSAddTamagawa]

/-- `finSAddTamagawa F S` is an additive Haar measure on `∏_{v ∈ S} F_v`. -/
instance isAddHaarMeasure_finSAddTamagawa : IsAddHaarMeasure (finSAddTamagawa F S) := by
  rw [finSAddTamagawa_def]
  exact Measure.pi.isAddHaarMeasure _

/-- `finSAddTamagawa F S` is `σ`-finite. -/
instance sigmaFinite_finSAddTamagawa : SigmaFinite (finSAddTamagawa F S) :=
  inferInstanceAs <| SigmaFinite (Measure.pi fun v : S ↦ finiteAddTamagawa v.1)

/-- **Definition A.3.4.1(1):** The `S`-local additive Tamagawa measure
`ν_S = ⨂_{v ∈ S} ν_v = ν_∞ ⊗ ν_{S_f}` on `𝔸_{F,S}`. -/
def sAddTamagawa : Measure (SAdeleRing F S) :=
  (infAddTamagawa F).prod (finSAddTamagawa F S)

/-- Definitional formula for `sAddTamagawa`. -/
theorem sAddTamagawa_def : sAddTamagawa F S = (infAddTamagawa F).prod (finSAddTamagawa F S) := by
  rw [sAddTamagawa]

/-- `sAddTamagawa F S` is an additive Haar measure on `SAdeleRing F S`. -/
instance isAddHaarMeasure_sAddTamagawa : IsAddHaarMeasure (sAddTamagawa F S) := by
  rw [sAddTamagawa_def]
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- `sAddTamagawa F S` is `σ`-finite. -/
instance sigmaFinite_sAddTamagawa : SigmaFinite (sAddTamagawa F S) := by
  rw [sAddTamagawa_def]
  infer_instance

/-- Fourier transform on `∏_{v ∈ S} F_v` with respect to `finSAddChar F S` and
`finSAddTamagawa F S`. -/
def finSFourierTransform (f : ((v : S) → v.1.adicCompletion F) → ℂ)
    (y : (v : S) → v.1.adicCompletion F) : ℂ :=
  ∫ x, f x * finSAddChar F S (x * y) ∂(finSAddTamagawa F S)

/-- Definitional formula for `finSFourierTransform`. -/
theorem finSFourierTransform_def (f : ((v : S) → v.1.adicCompletion F) → ℂ)
    (y : (v : S) → v.1.adicCompletion F) :
    finSFourierTransform F S f y = ∫ x, f x * finSAddChar F S (x * y) ∂(finSAddTamagawa F S) := by
  rw [finSFourierTransform]

/-- The `S`-local Fourier transform on `SAdeleRing F S` with respect to `sAddChar F S` and
`sAddTamagawa F S` (Remark A.3.4.2). -/
def sFourierTransform (f : SAdeleRing F S → ℂ) (y : SAdeleRing F S) : ℂ :=
  ∫ x, f x * sAddChar F S (x * y) ∂(sAddTamagawa F S)

/-- Definitional formula for `sFourierTransform`. -/
theorem sFourierTransform_def (f : SAdeleRing F S → ℂ) (y : SAdeleRing F S) :
    sFourierTransform F S f y = ∫ x, f x * sAddChar F S (x * y) ∂(sAddTamagawa F S) := by
  rw [sFourierTransform]

end CharactersAndMeasures

/-! ### Part 2: Non-Archimedean `S`-Product Self-Duality on `∏_{v ∈ S} F_v` -/

section FiniteSProduct

variable (F : Type*) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- Compact open neighborhood subgroup `∏_{v ∈ S} ϖ_v^n 𝒪_v` of `0` in `∏_{v ∈ S} F_v`. -/
def finSBox (n : ℤ) : AddSubgroup ((v : S) → v.1.adicCompletion F) :=
  AddSubgroup.pi Set.univ fun v ↦ TauCeti.valuationBallAddSubgroup (v.1.adicCompletion F) n

@[simp]
theorem mem_finSBox_iff {n : ℤ} {x : (v : S) → v.1.adicCompletion F} :
    x ∈ finSBox F S n ↔ ∀ v : S, x v ∈ TauCeti.valuationBall (v.1.adicCompletion F) n := by
  simp [finSBox, AddSubgroup.mem_pi]

theorem finSBox_antitone : Antitone (finSBox F S) :=
  fun _ _ hmn _ hx ↦ (mem_finSBox_iff F S).mpr fun v ↦
    ((mem_finSBox_iff F S).mp hx v).imp id (WithZero.exp_le_exp.mpr hmn).trans

private lemma isOpen_valuationBall (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    IsOpen (TauCeti.valuationBall (v.adicCompletion F) n) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := v.adicCompletion F) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ n]
  exact Valuation.isOpen_integer.smul₀ (Units.ne_zero _)

private lemma isCompact_valuationBall (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    IsCompact (TauCeti.valuationBall (v.adicCompletion F) n) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := v.adicCompletion F) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ n]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall (v.adicCompletion F) 1).image
    (continuous_const_smul _)

theorem isOpen_finSBox (n : ℤ) :
    IsOpen (finSBox F S n : Set ((v : S) → v.1.adicCompletion F)) := by
  have hpi :
      (finSBox F S n : Set ((v : S) → v.1.adicCompletion F)) =
        Set.univ.pi fun v : S ↦ TauCeti.valuationBall (v.1.adicCompletion F) n := by
    ext x
    simp [mem_finSBox_iff]
  rw [hpi]
  exact isOpen_set_pi Set.finite_univ fun v _ ↦ isOpen_valuationBall F v.1 n

theorem isCompact_finSBox (n : ℤ) :
    IsCompact (finSBox F S n : Set ((v : S) → v.1.adicCompletion F)) := by
  have hpi :
      (finSBox F S n : Set ((v : S) → v.1.adicCompletion F)) =
        Set.univ.pi fun v : S ↦ TauCeti.valuationBall (v.1.adicCompletion F) n := by
    ext x
    simp [mem_finSBox_iff]
  rw [hpi]
  exact isCompact_univ_pi fun v ↦ isCompact_valuationBall F v.1 n

private lemma exists_valuationBall_subset_nhds_zero (v : HeightOneSpectrum (𝓞 F))
    {U : Set (v.adicCompletion F)} (hU : U ∈ 𝓝 (0 : v.adicCompletion F)) :
    ∃ n : ℤ, TauCeti.valuationBall (v.adicCompletion F) n ⊆ U := by
  let e : (Fin 1 → v.adicCompletion F) ≃ₜ v.adicCompletion F :=
    Homeomorph.funUnique (Fin 1) (v.adicCompletion F)
  have hU1 : (e ⁻¹' U) ∈ 𝓝 (0 : Fin 1 → v.adicCompletion F) :=
    e.continuous.continuousAt.preimage_mem_nhds (by simpa [e] using hU)
  obtain ⟨n, hn⟩ := TauCeti.exists_localLatticeBox_subset_of_mem_nhds_zero hU1
  refine ⟨n, fun x hx ↦ ?_⟩
  have hmem : (fun _ : Fin 1 ↦ x) ∈ TauCeti.localLatticeBox (v.adicCompletion F) 1 n :=
    TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hx
  simpa [e] using hn hmem

private lemma exists_finSBox_subset_of_mem_nhds_zero
    {U : Set ((v : S) → v.1.adicCompletion F)}
    (hU : U ∈ 𝓝 (0 : (v : S) → v.1.adicCompletion F)) :
    ∃ n : ℤ, (finSBox F S n : Set ((v : S) → v.1.adicCompletion F)) ⊆ U := by
  classical
  by_cases hS : Nonempty S
  · rw [nhds_pi, Filter.mem_pi'] at hU
    rcases hU with ⟨_, t, ht, hsub⟩
    choose n hn using fun v : S ↦ exists_valuationBall_subset_nhds_zero F v.1 (ht v)
    refine ⟨Finset.univ.sup' Finset.univ_nonempty n, fun x hx ↦ hsub fun v _ ↦ hn v ?_⟩
    exact (mem_finSBox_iff F S).mp
      (finSBox_antitone F S (Finset.le_sup' n (Finset.mem_univ v)) hx) v
  · rw [not_nonempty_iff] at hS
    exact ⟨0, fun x _ ↦ Subsingleton.elim x 0 ▸ mem_of_mem_nhds hU⟩

private lemma exists_coset_representatives_finSBox
    {K : Set ((v : S) → v.1.adicCompletion F)} (hK : IsCompact K) (n : ℤ) :
    ∃ s : Finset ((v : S) → v.1.adicCompletion F),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint (a +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F)))
          (b +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F)))) ∧
      ∀ x ∈ K, ∃ a ∈ s, x ∈ a +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F)) := by
  classical
  let q : ((v : S) → v.1.adicCompletion F) →
      ((v : S) → v.1.adicCompletion F) ⧸ finSBox F S n := QuotientAddGroup.mk
  have hdisc : DiscreteTopology (((v : S) → v.1.adicCompletion F) ⧸ finSBox F S n) := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have himg : q '' (finSBox F S n : Set ((v : S) → v.1.adicCompletion F)) =
        {(0 : ((v : S) → v.1.adicCompletion F) ⧸ finSBox F S n)} := by
      ext y; simp only [mem_image, SetLike.mem_coe, mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ (QuotientAddGroup.eq_zero_iff x).mpr hx,
        fun hy ↦ hy ▸ ⟨0, (finSBox F S n).zero_mem, rfl⟩⟩
    rw [← himg]
    exact QuotientAddGroup.isOpenMap_coe _ (isOpen_finSBox F S n)
  have hfin_q : (q '' K).Finite := (hK.image continuous_quotient_mk').finite_of_discrete
  have hrep : ∀ c : ((v : S) → v.1.adicCompletion F) ⧸ finSBox F S n,
      ∃ a : (v : S) → v.1.adicCompletion F, q a = c := Quotient.exists_rep
  choose rep hrep_spec using hrep
  refine ⟨hfin_q.toFinset.image rep, fun a ha b hb hab ↦ ?_, fun x hxK ↦ ?_⟩
  · rw [Set.disjoint_left]; intro x hxa hxb
    rcases Finset.mem_image.mp ha with ⟨ca, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨cb, _, rfl⟩
    rcases hxa with ⟨ua, hua, rfl⟩; rcases hxb with ⟨ub, hub, heq⟩
    dsimp only at heq; rw [vadd_eq_add, vadd_eq_add] at heq
    have h1 : -rep ca + rep cb = ua - ub := by
      calc -rep ca + rep cb = (rep cb + ub) - rep ca - ub := by abel
        _ = (rep ca + ua) - rep ca - ub := by rw [heq]
        _ = ua - ub := by abel
    have hq_eq : q (rep ca) = q (rep cb) :=
      QuotientAddGroup.eq.mpr (h1 ▸ (finSBox F S n).sub_mem hua hub)
    rw [hrep_spec ca, hrep_spec cb] at hq_eq; exact hab (congrArg rep hq_eq)
  · have hqx : q x ∈ hfin_q.toFinset := hfin_q.mem_toFinset.mpr ⟨x, hxK, rfl⟩
    refine ⟨rep (q x), Finset.mem_image_of_mem rep hqx, -rep (q x) + x,
      QuotientAddGroup.eq.mp (hrep_spec (q x)), ?_⟩
    dsimp only; rw [vadd_eq_add]; abel

private lemma sum_coset_indicator_of_mem {α : Type*} [Add α]
    {s : Finset α} {L : Set α}
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (a +ᵥ L) (b +ᵥ L))
    (c : α → ℂ) {a x : α} (ha : a ∈ s) (hxa : x ∈ a +ᵥ L) :
    (∑ b ∈ s, c b • (b +ᵥ L).indicator (fun _ ↦ (1 : ℂ))) x = c a := by
  classical
  rw [Finset.sum_apply, Finset.sum_eq_single a]
  · rw [Pi.smul_apply, Set.indicator_of_mem hxa, smul_eq_mul, mul_one]
  · intro b hb hba
    rw [Pi.smul_apply, Set.indicator_of_notMem
      (Set.disjoint_left.mp (hdisj a ha b hb hba.symm) hxa), smul_zero]
  · exact fun ha' ↦ (ha' ha).elim

private lemma sum_coset_indicator_of_notMem {α : Type*} [Add α]
    {s : Finset α} {L : Set α} (c : α → ℂ) {x : α} (hx : ∀ a ∈ s, x ∉ a +ᵥ L) :
    (∑ b ∈ s, c b • (b +ᵥ L).indicator (fun _ ↦ (1 : ℂ))) x = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun a ha ↦ by
    rw [Pi.smul_apply, Set.indicator_of_notMem (hx a ha), smul_zero]

private lemma exists_coset_sum_of_mem_finS_localSchwartz
    {f : ((v : S) → v.1.adicCompletion F) → ℂ}
    (hf : f ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F)) :
    ∃ (n : ℤ) (s : Finset ((v : S) → v.1.adicCompletion F)),
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        Disjoint (a +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F)))
          (b +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F)))) ∧
      f = ∑ a ∈ s, f a •
        ((a +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F))).indicator
          fun _ ↦ (1 : ℂ)) := by
  classical
  rcases TauCeti.mem_localSchwartz_iff.mp hf with ⟨hf_lc, hf_supp⟩
  have hconst_nhds (x : (v : S) → v.1.adicCompletion F) :
      ∃ m : ℤ, ∀ u ∈ finSBox F S m, f (x + u) = f x := by
    have hev : {y : (v : S) → v.1.adicCompletion F | f y = f x} ∈ 𝓝 (x + 0) := by
      rw [add_zero]; exact hf_lc.eventually_eq x
    have hcont : ContinuousAt (fun u : (v : S) → v.1.adicCompletion F ↦ x + u) 0 :=
      (continuous_const.add continuous_id).continuousAt
    obtain ⟨m, hm⟩ := exists_finSBox_subset_of_mem_nhds_zero F S (hcont.preimage_mem_nhds hev)
    exact ⟨m, fun u hu ↦ hm hu⟩
  choose m hm using hconst_nhds
  obtain ⟨t₀, -, ht₀_cov⟩ := hf_supp.isCompact.elim_nhds_subcover
    (fun x ↦ x +ᵥ (finSBox F S (m x) : Set ((v : S) → v.1.adicCompletion F))) fun x _ ↦
    ((isOpen_finSBox F S (m x)).vadd x).mem_nhds ⟨0, zero_mem _, add_zero x⟩
  let n : ℤ := (insert (0 : (v : S) → v.1.adicCompletion F) t₀).sup'
    (Finset.insert_nonempty _ t₀) m
  have hf_inv (x : (v : S) → v.1.adicCompletion F) {u : (v : S) → v.1.adicCompletion F}
      (hu : u ∈ finSBox F S n) : f (x + u) = f x := by
    by_cases hx_cov : ∃ z ∈ t₀, x ∈ z +ᵥ (finSBox F S (m z) : Set ((v : S) → v.1.adicCompletion F))
    · rcases hx_cov with ⟨z, hz, v, hv, rfl⟩
      have hu_mz := finSBox_antitone F S (Finset.le_sup' m (Finset.mem_insert_of_mem hz)) hu
      change f ((z + v) + u) = f (z + v)
      rw [add_assoc, hm z (v + u) ((finSBox F S (m z)).add_mem hv hu_mz), hm z v hv]
    · have hx0 : f x = 0 := by_contra fun hfx ↦ by
        rcases mem_iUnion₂.mp (ht₀_cov (subset_tsupport f hfx)) with ⟨z, hz, hxz⟩
        exact hx_cov ⟨z, hz, hxz⟩
      have hxu0 : f (x + u) = 0 := by_contra fun hfxu ↦ by
        rcases mem_iUnion₂.mp (ht₀_cov (subset_tsupport f hfxu)) with ⟨z, hz, v, hv, hzv⟩
        have hu_mz :=
          finSBox_antitone F S (Finset.le_sup' m (Finset.mem_insert_of_mem hz)) hu
        refine hx_cov ⟨z, hz, v - u, (finSBox F S (m z)).sub_mem hv hu_mz, ?_⟩
        dsimp only at hzv ⊢; rw [vadd_eq_add] at hzv ⊢
        calc z + (v - u) = (z + v) - u := by abel
          _ = (x + u) - u := by rw [hzv]
          _ = x := by abel
      rw [hxu0, hx0]
  obtain ⟨s, hdisj, hcov⟩ := exists_coset_representatives_finSBox F S hf_supp.isCompact n
  refine ⟨n, s, hdisj, funext fun x ↦ ?_⟩
  by_cases hxs : ∃ a ∈ s, x ∈ a +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F))
  · rcases hxs with ⟨a, ha, hxa⟩
    rw [sum_coset_indicator_of_mem hdisj f ha hxa]
    rcases hxa with ⟨u, hu, rfl⟩; exact hf_inv a hu
  · push Not at hxs
    rw [sum_coset_indicator_of_notMem f hxs]
    exact by_contra fun hfx ↦ by
      rcases hcov x (subset_tsupport f hfx) with ⟨a, ha, h⟩; exact hxs a ha h

private lemma finSFourierTransform_prod (g : (v : S) → v.1.adicCompletion F → ℂ)
    (y : (v : S) → v.1.adicCompletion F) :
    finSFourierTransform F S (fun x ↦ ∏ v : S, g v (x v)) y =
      ∏ v : S, finiteFourierTransform v.1 (g v) (y v) := by
  rw [finSFourierTransform_def, finSAddTamagawa_def]
  have hpt :
      (fun x : (v : S) → v.1.adicCompletion F ↦
        (∏ v : S, g v (x v)) * finSAddChar F S (x * y)) =
      fun x : (v : S) → v.1.adicCompletion F ↦
        ∏ v : S, (g v (x v) * finiteAddChar v.1 (x v * y v)) := by
    funext x
    rw [finSAddChar_apply, ← Finset.prod_mul_distrib]
    rfl
  rw [integral_congr_ae (Eventually.of_forall fun x ↦ congrFun hpt x)]
  simp_rw [finiteFourierTransform_def]
  exact integral_fintype_prod_eq_prod (μ := fun v : S ↦ finiteAddTamagawa v.1)
    (fun v z ↦ g v z * finiteAddChar v.1 (z * y v))

private lemma finSFourierTransform_prod_bwd (g : (v : S) → v.1.adicCompletion F → ℂ)
    (x : (v : S) → v.1.adicCompletion F) :
    ∫ y, (∏ v : S, g v (y v)) * finSAddChar F S (-(y * x)) ∂(finSAddTamagawa F S) =
      ∏ v : S, ∫ yv, g v yv * finiteAddChar v.1 (-(yv * x v)) ∂(finiteAddTamagawa v.1) := by
  rw [finSAddTamagawa_def]
  have hpt :
      (fun y : (v : S) → v.1.adicCompletion F ↦
        (∏ v : S, g v (y v)) * finSAddChar F S (-(y * x))) =
      fun y : (v : S) → v.1.adicCompletion F ↦
        ∏ v : S, (g v (y v) * finiteAddChar v.1 (-(y v * x v))) := by
    funext y
    rw [finSAddChar_apply, ← Finset.prod_mul_distrib]
    rfl
  rw [integral_congr_ae (Eventually.of_forall fun y ↦ congrFun hpt y)]
  exact integral_fintype_prod_eq_prod (μ := fun v : S ↦ finiteAddTamagawa v.1)
    (fun v z ↦ g v z * finiteAddChar v.1 (-(z * x v)))

private lemma mem_localSchwartz_fin_prod {g : (v : S) → v.1.adicCompletion F → ℂ}
    (hg : ∀ v : S, g v ∈ TauCeti.localSchwartz (v.1.adicCompletion F)) :
    (fun x : (v : S) → v.1.adicCompletion F ↦ ∏ v : S, g v (x v)) ∈
      TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F) := by
  rw [TauCeti.mem_localSchwartz_iff]
  refine ⟨?_, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hprod_ev : ∀ v : S, ∀ᶠ yv in 𝓝 (x v), g v yv = g v (x v) :=
      fun v ↦ (TauCeti.mem_localSchwartz_iff.mp (hg v)).1.eventually_eq (x v)
    have hfilt : ∀ᶠ y in 𝓝 x, ∀ v : S, g v (y v) = g v (x v) :=
      Filter.eventually_all.mpr fun v ↦
        (continuous_apply v).continuousAt.tendsto.eventually (hprod_ev v)
    filter_upwards [hfilt] with y hy
    exact Finset.prod_congr rfl fun v _ ↦ hy v
  · let K : Set ((v : S) → v.1.adicCompletion F) :=
      Set.univ.pi fun v : S ↦ tsupport (g v)
    have hK : IsCompact K :=
      isCompact_univ_pi fun v ↦ (TauCeti.mem_localSchwartz_iff.mp (hg v)).2.isCompact
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx v _ ↦ ?_
    rw [Function.mem_support] at hx
    exact subset_tsupport (g v) fun hgv0 ↦ hx (Finset.prod_eq_zero (Finset.mem_univ v) hgv0)

private lemma coset_indicator_eq_prod (a : (v : S) → v.1.adicCompletion F) (n : ℤ) :
    ((a +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F))).indicator fun _ ↦ (1 : ℂ)) =
      fun x ↦ ∏ v : S,
        ((a v +ᵥ TauCeti.valuationBall (v.1.adicCompletion F) n).indicator fun _ ↦ (1 : ℂ))
          (x v) := by
  funext x
  have hmem :
      x ∈ a +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F)) ↔
        ∀ v : S, x v ∈ a v +ᵥ TauCeti.valuationBall (v.1.adicCompletion F) n := by
    simp only [mem_vadd_set, vadd_eq_add, SetLike.mem_coe, mem_finSBox_iff]
    refine ⟨fun ⟨u, hu, hux⟩ v ↦ ⟨u v, hu v, congrFun hux v⟩, fun h ↦ ?_⟩
    choose u hu hux using h
    exact ⟨u, hu, funext hux⟩
  by_cases hx : x ∈ a +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F))
  · rw [Set.indicator_of_mem hx]
    symm
    exact Finset.prod_eq_one fun v _ ↦ Set.indicator_of_mem (hmem.mp hx v) _
  · rw [Set.indicator_of_notMem hx]
    have hex : ∃ v : S, x v ∉ a v +ᵥ TauCeti.valuationBall (v.1.adicCompletion F) n := by
      by_contra h
      push Not at h
      exact hx (hmem.mpr h)
    rcases hex with ⟨v, hv⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ v) (Set.indicator_of_notMem hv _)

private lemma coset_indicator_coord_mem_localSchwartz (v : HeightOneSpectrum (𝓞 F))
    (a : v.adicCompletion F) (n : ℤ) :
    ((a +ᵥ TauCeti.valuationBall (v.adicCompletion F) n).indicator fun _ ↦ (1 : ℂ)) ∈
      TauCeti.localSchwartz (v.adicCompletion F) :=
  TauCeti.localSchwartz_indicator_isCompact_isOpen
    ((isCompact_valuationBall F v n).vadd a) ((isOpen_valuationBall F v n).vadd a) 1

private lemma finSFourierTransform_add
    {f g : ((v : S) → v.1.adicCompletion F) → ℂ}
    (hf : f ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F))
    (hg : g ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F)) :
    finSFourierTransform F S (f + g) =
      finSFourierTransform F S f + finSFourierTransform F S g := by
  ext y
  rw [Pi.add_apply, finSFourierTransform_def, finSFourierTransform_def, finSFourierTransform_def]
  have hint (h : ((v : S) → v.1.adicCompletion F) → ℂ)
      (hh : h ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F)) :
      Integrable (fun x ↦ h x * finSAddChar F S (x * y)) (finSAddTamagawa F S) := by
    rcases TauCeti.mem_localSchwartz_iff.mp hh with ⟨hlc, hsupp⟩
    exact (hlc.continuous.mul ((continuous_finSAddChar F S).comp
      (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport hsupp.mul_right
  simp_rw [Pi.add_apply, add_mul]
  exact integral_add (hint f hf) (hint g hg)

private lemma finSFourierTransform_smul (c : ℂ)
    (f : ((v : S) → v.1.adicCompletion F) → ℂ) :
    finSFourierTransform F S (c • f) = c • finSFourierTransform F S f := by
  ext y
  simp only [finSFourierTransform_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

private lemma finSFourierTransform_sum {ι : Type*} (t : Finset ι)
    (g : ι → ((v : S) → v.1.adicCompletion F) → ℂ)
    (hg : ∀ i ∈ t, g i ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F)) :
    finSFourierTransform F S (∑ i ∈ t, g i) = ∑ i ∈ t, finSFourierTransform F S (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    ext y
    rw [Finset.sum_empty, Finset.sum_empty, finSFourierTransform_def]
    simp
  | @insert a t ha ih =>
    have hgt : ∀ i ∈ t, g i ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, finSFourierTransform_add F S (hg a (Finset.mem_insert_self a t))
      (sum_mem hgt), ih hgt, Finset.sum_insert ha]

private lemma integrable_finS_char_neg_of_mem_localSchwartz
    {g : ((v : S) → v.1.adicCompletion F) → ℂ}
    (hg : g ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F))
    (x : (v : S) → v.1.adicCompletion F) :
    Integrable (fun y ↦ g y * finSAddChar F S (-(y * x))) (finSAddTamagawa F S) := by
  rcases TauCeti.mem_localSchwartz_iff.mp hg with ⟨hlc, hsupp⟩
  exact (hlc.continuous.mul ((continuous_finSAddChar F S).comp
    (continuous_id.mul continuous_const).neg)).integrable_of_hasCompactSupport hsupp.mul_right

/-- Every non-Archimedean `S`-product Schwartz--Bruhat function is integrable under
`finSAddTamagawa F S`. -/
theorem integrable_of_mem_finSLocalSchwartz
    {f : ((v : S) → v.1.adicCompletion F) → ℂ}
    (hf : f ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F)) :
    Integrable f (finSAddTamagawa F S) :=
  TauCeti.localSchwartz_integrable (finSAddTamagawa F S) hf

/-- Every non-Archimedean `S`-product Schwartz--Bruhat function is square-integrable under
`finSAddTamagawa F S`. -/
theorem memLp_two_of_mem_finSLocalSchwartz
    {f : ((v : S) → v.1.adicCompletion F) → ℂ}
    (hf : f ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F)) :
    MemLp f 2 (finSAddTamagawa F S) :=
  TauCeti.localSchwartz_memLp (finSAddTamagawa F S) hf

/-- `finSFourierTransform F S` preserves `TauCeti.localSchwartz` on `∏_{v ∈ S} F_v`. -/
theorem finSFourierTransform_mem_localSchwartz
    {f : ((v : S) → v.1.adicCompletion F) → ℂ}
    (hf : f ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F)) :
    finSFourierTransform F S f ∈
      TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F) := by
  obtain ⟨n, s, _, hf_eq⟩ := exists_coset_sum_of_mem_finS_localSchwartz F S hf
  have hterm (a : (v : S) → v.1.adicCompletion F) :
      (f a • ((a +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F))).indicator
        fun _ ↦ (1 : ℂ))) ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F) :=
    (TauCeti.localSchwartz _).smul_mem (f a)
      (TauCeti.localSchwartz_indicator_isCompact_isOpen
        ((isCompact_finSBox F S n).vadd a) ((isOpen_finSBox F S n).vadd a) 1)
  rw [hf_eq, finSFourierTransform_sum F S s _ fun a _ ↦ hterm a]
  refine sum_mem fun a _ ↦ ?_
  rw [finSFourierTransform_smul, coset_indicator_eq_prod]
  refine (TauCeti.localSchwartz _).smul_mem (f a) ?_
  have hprod_eq :
      finSFourierTransform F S (fun x ↦ ∏ v : S,
          ((a v +ᵥ TauCeti.valuationBall (v.1.adicCompletion F) n).indicator
            fun _ ↦ (1 : ℂ)) (x v)) =
        fun y ↦ ∏ v : S,
          finiteFourierTransform v.1
            ((a v +ᵥ TauCeti.valuationBall (v.1.adicCompletion F) n).indicator fun _ ↦ (1 : ℂ))
            (y v) :=
    funext (finSFourierTransform_prod F S _)
  rw [hprod_eq]
  exact mem_localSchwartz_fin_prod F S fun v ↦
    finiteFourierTransform_mem_localSchwartz v.1
      (coset_indicator_coord_mem_localSchwartz F v.1 (a v) n)

/-- **Non-Archimedean `S`-product Fourier inversion:** for any Schwartz--Bruhat function
`f ∈ TauCeti.localSchwartz`, inversion holds wrt `finSAddTamagawa F S` and `finSAddChar F S`. -/
theorem finSFourierTransform_inversion
    {f : ((v : S) → v.1.adicCompletion F) → ℂ}
    (hf : f ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F))
    (x : (v : S) → v.1.adicCompletion F) :
    ∫ y, finSFourierTransform F S f y * finSAddChar F S (-(y * x))
      ∂(finSAddTamagawa F S) = f x := by
  obtain ⟨n, s, _, hf_eq⟩ := exists_coset_sum_of_mem_finS_localSchwartz F S hf
  have hterm (a : (v : S) → v.1.adicCompletion F) :
      (f a • ((a +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F))).indicator
        fun _ ↦ (1 : ℂ))) ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F) :=
    (TauCeti.localSchwartz _).smul_mem (f a)
      (TauCeti.localSchwartz_indicator_isCompact_isOpen
        ((isCompact_finSBox F S n).vadd a) ((isOpen_finSBox F S n).vadd a) 1)
  have hF_sum :
      finSFourierTransform F S f =
        ∑ a ∈ s, finSFourierTransform F S
          (f a • ((a +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F))).indicator
            fun _ ↦ (1 : ℂ))) := by
    conv_lhs => rw [hf_eq]
    exact finSFourierTransform_sum F S s _ fun a _ ↦ hterm a
  have hF_term_mem (a : (v : S) → v.1.adicCompletion F) :
      finSFourierTransform F S
          (f a • ((a +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F))).indicator
            fun _ ↦ (1 : ℂ))) ∈
        TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F) :=
    finSFourierTransform_mem_localSchwartz F S (hterm a)
  rw [hF_sum]
  have hsum_fn :
      (fun y : (v : S) → v.1.adicCompletion F ↦
        (∑ a ∈ s, finSFourierTransform F S
          (f a • ((a +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F))).indicator
            fun _ ↦ (1 : ℂ)))) y * finSAddChar F S (-(y * x))) =
      fun y ↦ ∑ a ∈ s,
        finSFourierTransform F S
          (f a • ((a +ᵥ (finSBox F S n : Set ((v : S) → v.1.adicCompletion F))).indicator
            fun _ ↦ (1 : ℂ))) y * finSAddChar F S (-(y * x)) := by
    funext y; rw [Finset.sum_apply, Finset.sum_mul]
  rw [integral_congr_ae (Eventually.of_forall fun y ↦ congrFun hsum_fn y),
    integral_finsetSum s fun a _ ↦
      integrable_finS_char_neg_of_mem_localSchwartz F S (hF_term_mem a) x]
  conv_rhs => rw [hf_eq, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [finSFourierTransform_smul, coset_indicator_eq_prod]
  have hmul_smul :
      (fun y : (v : S) → v.1.adicCompletion F ↦
        (f a • finSFourierTransform F S (fun z ↦ ∏ v : S,
            ((a v +ᵥ TauCeti.valuationBall (v.1.adicCompletion F) n).indicator
              fun _ ↦ (1 : ℂ)) (z v))) y * finSAddChar F S (-(y * x))) =
      fun y ↦ f a * (finSFourierTransform F S (fun z ↦ ∏ v : S,
          ((a v +ᵥ TauCeti.valuationBall (v.1.adicCompletion F) n).indicator
            fun _ ↦ (1 : ℂ)) (z v)) y * finSAddChar F S (-(y * x))) := by
    funext y; simp [smul_eq_mul, mul_assoc]
  rw [integral_congr_ae (Eventually.of_forall fun y ↦ congrFun hmul_smul y), integral_const_mul]
  have hprod_ft :
      (fun y : (v : S) → v.1.adicCompletion F ↦
        finSFourierTransform F S (fun z ↦ ∏ v : S,
          ((a v +ᵥ TauCeti.valuationBall (v.1.adicCompletion F) n).indicator
            fun _ ↦ (1 : ℂ)) (z v)) y) =
      fun y ↦ ∏ v : S, finiteFourierTransform v.1
        ((a v +ᵥ TauCeti.valuationBall (v.1.adicCompletion F) n).indicator fun _ ↦ (1 : ℂ))
        (y v) :=
    funext (finSFourierTransform_prod F S _)
  simp_rw [hprod_ft]
  rw [finSFourierTransform_prod_bwd F S _ x]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  exact finiteFourierTransform_inversion v.1
    (coset_indicator_coord_mem_localSchwartz F v.1 (a v) n) (x v)

/-- Sesquilinear Plancherel identity for `finSFourierTransform F S` on `TauCeti.localSchwartz`. -/
theorem finSFourierTransform_sesq_plancherel
    {f g : ((v : S) → v.1.adicCompletion F) → ℂ}
    (hf : f ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F))
    (hg : g ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F)) :
    ∫ y, finSFourierTransform F S f y * conj (finSFourierTransform F S g y)
      ∂(finSAddTamagawa F S) = ∫ x, f x * conj (g x) ∂(finSAddTamagawa F S) := by
  let kernel : ((v : S) → v.1.adicCompletion F) → ((v : S) → v.1.adicCompletion F) → ℂ :=
    fun x y ↦ f x * (conj (finSFourierTransform F S g y) * finSAddChar F S (x * y))
  have hint_prod :
      Integrable (Function.uncurry kernel)
        ((finSAddTamagawa F S).prod (finSAddTamagawa F S)) := by
    have hFg_s := finSFourierTransform_mem_localSchwartz F S hg
    have hf_s := TauCeti.mem_localSchwartz_iff.mp hf
    have hFg_s' := TauCeti.mem_localSchwartz_iff.mp hFg_s
    have hcont : Continuous (Function.uncurry kernel) :=
      (hf_s.1.continuous.comp continuous_fst).mul
        ((Complex.continuous_conj.comp (hFg_s'.1.continuous.comp continuous_snd)).mul
          ((continuous_finSAddChar F S).comp (continuous_fst.mul continuous_snd)))
    have hsupp : HasCompactSupport (Function.uncurry kernel) :=
      HasCompactSupport.of_support_subset_isCompact
        (hf_s.2.isCompact.prod hFg_s'.2.isCompact) fun p hp ↦ by
          rw [Function.mem_support] at hp
          refine ⟨subset_tsupport f fun hf0 ↦ hp ?_,
            subset_tsupport (finSFourierTransform F S g) fun hg0 ↦ hp ?_⟩
          · change f p.1 * (conj (finSFourierTransform F S g p.2) * finSAddChar F S (p.1 * p.2)) = 0
            rw [hf0, zero_mul]
          · change f p.1 * (conj (finSFourierTransform F S g p.2) * finSAddChar F S (p.1 * p.2)) = 0
            rw [hg0, map_zero, zero_mul, mul_zero]
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hswap := integral_integral_swap hint_prod
  have hL :
      (∫ x, ∫ y, kernel x y ∂(finSAddTamagawa F S) ∂(finSAddTamagawa F S)) =
        ∫ x, f x * conj (g x) ∂(finSAddTamagawa F S) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [kernel]
    rw [integral_const_mul]
    congr 1
    have hconj_eq :
        ∫ y, conj (finSFourierTransform F S g y) * finSAddChar F S (x * y)
            ∂(finSAddTamagawa F S) =
          conj (∫ y, finSFourierTransform F S g y * finSAddChar F S (-(y * x))
            ∂(finSAddTamagawa F S)) := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      have hunit : finSAddChar F S (x * y) * finSAddChar F S (-(y * x)) = 1 := by
        rw [← AddChar.map_add_eq_mul, mul_comm y x, add_neg_cancel, AddChar.map_zero_eq_one]
      have hconj_norm :
          conj (finSAddChar F S (-(y * x))) * finSAddChar F S (-(y * x)) = 1 := by
        rw [Complex.conj_mul', norm_finSAddChar, Complex.ofReal_one, one_pow]
      have hne : finSAddChar F S (-(y * x)) ≠ 0 := fun h0 ↦ by
        have hn := norm_finSAddChar F S (-(y * x))
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      have hchar_eq : finSAddChar F S (x * y) = conj (finSAddChar F S (-(y * x))) :=
        mul_right_cancel₀ hne (hunit.trans hconj_norm.symm)
      dsimp only
      rw [hchar_eq, (starRingEnd ℂ).map_mul]
    rw [hconj_eq, finSFourierTransform_inversion F S hg x]
  have hR :
      (∫ y, ∫ x, kernel x y ∂(finSAddTamagawa F S) ∂(finSAddTamagawa F S)) =
        ∫ y, finSFourierTransform F S f y * conj (finSFourierTransform F S g y)
          ∂(finSAddTamagawa F S) := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hpt (x : (v : S) → v.1.adicCompletion F) :
        kernel x y =
          conj (finSFourierTransform F S g y) * (f x * finSAddChar F S (x * y)) := by
      dsimp only [kernel]; ring
    simp_rw [hpt, integral_const_mul, ← finSFourierTransform_def, mul_comm]
  exact hR.symm.trans (hswap.symm.trans hL)

/-- **Plancherel isometry** for `finSFourierTransform F S` on `TauCeti.localSchwartz` with respect
to `finSAddTamagawa F S`. -/
theorem finSFourierTransform_plancherel
    {f : ((v : S) → v.1.adicCompletion F) → ℂ}
    (hf : f ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F)) :
    ∫ y, ‖finSFourierTransform F S f y‖ ^ 2 ∂(finSAddTamagawa F S) =
      ∫ x, ‖f x‖ ^ 2 ∂(finSAddTamagawa F S) := by
  have h := finSFourierTransform_sesq_plancherel F S hf hf
  have hreal :
      (∫ y, ((‖finSFourierTransform F S f y‖ ^ 2 : ℝ) : ℂ) ∂(finSAddTamagawa F S)) =
        ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂(finSAddTamagawa F S) := by
    simpa [Complex.mul_conj', Complex.ofReal_pow] using h
  rw [integral_complex_ofReal, integral_complex_ofReal] at hreal
  exact Complex.ofReal_injective hreal

end FiniteSProduct

/-! ### Part 3: Joint `S`-Local Fourier Self-Duality on `𝔸_{F,S}` -/

section JointSAdeleFourier

variable (F : Type*) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- The `S`-local Schwartz--Bruhat space `𝒮(𝔸_{F,S})` on `SAdeleRing F S = F_∞ × ∏_{v ∈ S} F_v`,
defined as the `ℂ`-linear span of pure tensors `(x_∞, x_f) ↦ f_∞(x_∞) * f_f(x_f)` with
`f_∞ ∈ infSchwartz F` and `f_f ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F)`. -/
def sSchwartz : Submodule ℂ (SAdeleRing F S → ℂ) :=
  Submodule.span ℂ {h : SAdeleRing F S → ℂ |
    ∃ (f : InfiniteAdeleRing F → ℂ) (g : ((v : S) → v.1.adicCompletion F) → ℂ),
      f ∈ infSchwartz F ∧ g ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F) ∧
      h = fun x ↦ f x.1 * g x.2}

/-- Every pure tensor `f_∞ ⊗ f_f` belongs to `sSchwartz F S`. -/
theorem mul_mem_sSchwartz {f : InfiniteAdeleRing F → ℂ}
    {g : ((v : S) → v.1.adicCompletion F) → ℂ}
    (hf : f ∈ infSchwartz F)
    (hg : g ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F)) :
    (fun x : SAdeleRing F S ↦ f x.1 * g x.2) ∈ sSchwartz F S :=
  Submodule.subset_span ⟨f, g, hf, hg, rfl⟩

/-- Every `S`-local Schwartz--Bruhat function is continuous. -/
theorem continuous_of_mem_sSchwartz {f : SAdeleRing F S → ℂ} (hf : f ∈ sSchwartz F S) :
    Continuous f := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨f₁, f₂, hf₁, hf₂, rfl⟩
    exact ((continuous_of_mem_infSchwartz F hf₁).comp continuous_fst).mul
      (((TauCeti.mem_localSchwartz_iff.mp hf₂).1.continuous).comp continuous_snd)
  | zero => exact continuous_zero
  | add _ _ _ _ hf₁ hf₂ => exact hf₁.add hf₂
  | smul c _ _ hf₁ => exact continuous_const.mul hf₁

/-- Every `S`-local Schwartz--Bruhat function is integrable with respect to `sAddTamagawa F S`. -/
theorem integrable_of_mem_sSchwartz {f : SAdeleRing F S → ℂ} (hf : f ∈ sSchwartz F S) :
    Integrable f (sAddTamagawa F S) := by
  rw [sAddTamagawa_def]
  induction hf using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨f₁, f₂, hf₁, hf₂, rfl⟩
    exact (integrable_of_mem_infSchwartz F hf₁).mul_prod
      (integrable_of_mem_finSLocalSchwartz F S hf₂)
  | zero => exact integrable_zero _ _ _
  | add _ _ _ _ hf₁ hf₂ => exact hf₁.add hf₂
  | smul c _ _ hf₁ => exact hf₁.const_mul c

/-- Every `S`-local Schwartz--Bruhat function is square-integrable with respect to
`sAddTamagawa F S`. -/
theorem memLp_two_of_mem_sSchwartz {f : SAdeleRing F S → ℂ} (hf : f ∈ sSchwartz F S) :
    MemLp f 2 (sAddTamagawa F S) := by
  rw [sAddTamagawa_def]
  induction hf using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨f₁, f₂, hf₁, hf₂, rfl⟩
    have hm1 := memLp_two_of_mem_infSchwartz F hf₁
    have hm2 := memLp_two_of_mem_finSLocalSchwartz F S hf₂
    have hsq1 : Integrable (fun x ↦ ‖f₁ x‖ ^ 2) (infAddTamagawa F) :=
      (memLp_two_iff_integrable_sq_norm hm1.aestronglyMeasurable).mp hm1
    have hsq2 : Integrable (fun x ↦ ‖f₂ x‖ ^ 2) (finSAddTamagawa F S) :=
      (memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).mp hm2
    have hmul : Integrable (fun x : SAdeleRing F S ↦ ‖f₁ x.1‖ ^ 2 * ‖f₂ x.2‖ ^ 2)
        ((infAddTamagawa F).prod (finSAddTamagawa F S)) :=
      hsq1.mul_prod hsq2
    have hae : AEStronglyMeasurable (fun x : SAdeleRing F S ↦ f₁ x.1 * f₂ x.2)
        ((infAddTamagawa F).prod (finSAddTamagawa F S)) :=
      (hm1.aestronglyMeasurable.comp_fst).mul (hm2.aestronglyMeasurable.comp_snd)
    have hpt : (fun x : SAdeleRing F S ↦ ‖f₁ x.1 * f₂ x.2‖ ^ 2) =
        fun x ↦ ‖f₁ x.1‖ ^ 2 * ‖f₂ x.2‖ ^ 2 := by
      funext x; rw [norm_mul, mul_pow]
    rw [memLp_two_iff_integrable_sq_norm hae, hpt]
    exact hmul
  | zero => exact MemLp.zero
  | add _ _ _ _ hf₁ hf₂ => exact hf₁.add hf₂
  | smul c _ _ hf₁ => exact hf₁.const_smul c

/-- Additivity of `sFourierTransform F S` on `sSchwartz F S`. -/
theorem sFourierTransform_add {f g : SAdeleRing F S → ℂ}
    (hf : f ∈ sSchwartz F S) (hg : g ∈ sSchwartz F S) :
    sFourierTransform F S (f + g) = sFourierTransform F S f + sFourierTransform F S g := by
  ext y
  rw [Pi.add_apply, sFourierTransform_def, sFourierTransform_def, sFourierTransform_def]
  have hint (h : SAdeleRing F S → ℂ) (hh : h ∈ sSchwartz F S) :
      Integrable (fun x ↦ h x * sAddChar F S (x * y)) (sAddTamagawa F S) := by
    refine (integrable_of_mem_sSchwartz F S hh).norm.mono
      ((integrable_of_mem_sSchwartz F S hh).aestronglyMeasurable.mul
        ((continuous_sAddChar F S).comp (continuous_id.mul continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_sAddChar, mul_one, norm_norm]
  simp_rw [Pi.add_apply, add_mul]
  exact integral_add (hint f hf) (hint g hg)

/-- Complex-scalar homogeneity of `sFourierTransform F S`. -/
theorem sFourierTransform_smul (c : ℂ) (f : SAdeleRing F S → ℂ) :
    sFourierTransform F S (c • f) = c • sFourierTransform F S f := by
  ext y
  simp only [sFourierTransform_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- The `S`-local Fourier transform of a pure tensor factors into the product of the Archimedean
and finite-`S` Fourier transforms. -/
theorem sFourierTransform_tensor (f : InfiniteAdeleRing F → ℂ)
    (g : ((v : S) → v.1.adicCompletion F) → ℂ) (y : SAdeleRing F S) :
    sFourierTransform F S (fun x ↦ f x.1 * g x.2) y =
      infFourierTransform F f y.1 * finSFourierTransform F S g y.2 := by
  rw [sFourierTransform_def, sAddTamagawa_def, infFourierTransform_def, finSFourierTransform_def]
  have hpt :
      (fun x : SAdeleRing F S ↦ (f x.1 * g x.2) * sAddChar F S (x * y)) =
      fun x : SAdeleRing F S ↦
        (f x.1 * infAddChar F (x.1 * y.1)) * (g x.2 * finSAddChar F S (x.2 * y.2)) := by
    funext x
    rw [sAddChar_apply]
    change (f x.1 * g x.2) * (infAddChar F (x.1 * y.1) * finSAddChar F S (x.2 * y.2)) = _
    ring
  rw [integral_congr_ae (Eventually.of_forall fun x ↦ congrFun hpt x)]
  exact integral_prod_mul (μ := infAddTamagawa F) (ν := finSAddTamagawa F S)
    (fun x₁ ↦ f x₁ * infAddChar F (x₁ * y.1))
    (fun x₂ ↦ g x₂ * finSAddChar F S (x₂ * y.2))

/-- `sFourierTransform F S` preserves the `S`-local Schwartz--Bruhat space `sSchwartz F S`. -/
theorem sFourierTransform_mem_sSchwartz {f : SAdeleRing F S → ℂ} (hf : f ∈ sSchwartz F S) :
    sFourierTransform F S f ∈ sSchwartz F S := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨f₁, f₂, hf₁, hf₂, rfl⟩
    have hfn : sFourierTransform F S (fun x ↦ f₁ x.1 * f₂ x.2) =
        fun y ↦ infFourierTransform F f₁ y.1 * finSFourierTransform F S f₂ y.2 :=
      funext (sFourierTransform_tensor F S f₁ f₂)
    rw [hfn]
    exact mul_mem_sSchwartz F S (infFourierTransform_mem_infSchwartz F hf₁)
      (finSFourierTransform_mem_localSchwartz F S hf₂)
  | zero =>
    rw [show sFourierTransform F S 0 = 0 from funext fun _ ↦ by simp [sFourierTransform_def]]
    exact zero_mem _
  | add f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    rw [sFourierTransform_add F S hf₁ hf₂]
    exact add_mem ih₁ ih₂
  | smul c f₁ hf₁ ih₁ =>
    rw [sFourierTransform_smul]
    exact Submodule.smul_mem _ c ih₁

/-- **Self-duality on pure tensors:** Fourier inversion holds for every pure tensor
`f_∞ ⊗ f_f` under `sAddTamagawa F S`. -/
theorem sFourierTransform_inversion_tensor {f : InfiniteAdeleRing F → ℂ}
    {g : ((v : S) → v.1.adicCompletion F) → ℂ}
    (hf : f ∈ infSchwartz F)
    (hg : g ∈ TauCeti.localSchwartz ((v : S) → v.1.adicCompletion F))
    (x : SAdeleRing F S) :
    ∫ y, sFourierTransform F S (fun z ↦ f z.1 * g z.2) y * sAddChar F S (-(y * x))
      ∂(sAddTamagawa F S) = f x.1 * g x.2 := by
  have hF_eq :
      (fun y : SAdeleRing F S ↦
        sFourierTransform F S (fun z ↦ f z.1 * g z.2) y * sAddChar F S (-(y * x))) =
      fun y ↦
        (infFourierTransform F f y.1 * infAddChar F (-(y.1 * x.1))) *
          (finSFourierTransform F S g y.2 * finSAddChar F S (-(y.2 * x.2))) := by
    funext y
    rw [sFourierTransform_tensor, sAddChar_apply]
    change (infFourierTransform F f y.1 * finSFourierTransform F S g y.2) *
      (infAddChar F (-(y.1 * x.1)) * finSAddChar F S (-(y.2 * x.2))) = _
    ring
  rw [integral_congr_ae (Eventually.of_forall fun y ↦ congrFun hF_eq y), sAddTamagawa_def]
  rw [integral_prod_mul (μ := infAddTamagawa F) (ν := finSAddTamagawa F S)
    (fun y₁ ↦ infFourierTransform F f y₁ * infAddChar F (-(y₁ * x.1)))
    (fun y₂ ↦ finSFourierTransform F S g y₂ * finSAddChar F S (-(y₂ * x.2)))]
  rw [infFourierTransform_inversion F (continuous_of_mem_infSchwartz F hf)
      (integrable_of_mem_infSchwartz F hf)
      (integrable_of_mem_infSchwartz F (infFourierTransform_mem_infSchwartz F hf)) x.1,
    finSFourierTransform_inversion F S hg x.2]

private lemma integrable_sFourierTransform_mul_char_neg {f : SAdeleRing F S → ℂ}
    (hf : f ∈ sSchwartz F S) (x : SAdeleRing F S) :
    Integrable (fun y ↦ sFourierTransform F S f y * sAddChar F S (-(y * x)))
      (sAddTamagawa F S) := by
  have hFf := integrable_of_mem_sSchwartz F S (sFourierTransform_mem_sSchwartz F S hf)
  have hc : Continuous (fun y : SAdeleRing F S ↦ sAddChar F S (-(y * x))) :=
    (continuous_sAddChar F S).comp (continuous_id.mul continuous_const).neg
  refine hFf.norm.mono (hFf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_sAddChar, mul_one, norm_norm]

/-- **Self-duality of `ν_S = sAddTamagawa F S` (Remark A.3.4.2, Fourier inversion):**
for every `S`-local Schwartz--Bruhat function `f ∈ sSchwartz F S`, Fourier inversion holds with
respect to `sAddChar F S` and `sAddTamagawa F S` itself. -/
theorem sFourierTransform_inversion {f : SAdeleRing F S → ℂ} (hf : f ∈ sSchwartz F S)
    (x : SAdeleRing F S) :
    ∫ y, sFourierTransform F S f y * sAddChar F S (-(y * x)) ∂(sAddTamagawa F S) = f x := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨f₁, f₂, hf₁, hf₂, rfl⟩
    exact sFourierTransform_inversion_tensor F S hf₁ hf₂ x
  | zero => simp [sFourierTransform_def]
  | add f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    rw [sFourierTransform_add F S hf₁ hf₂]
    have hpt :
        (fun y : SAdeleRing F S ↦
          (sFourierTransform F S f₁ + sFourierTransform F S f₂) y * sAddChar F S (-(y * x))) =
        fun y ↦
          sFourierTransform F S f₁ y * sAddChar F S (-(y * x)) +
            sFourierTransform F S f₂ y * sAddChar F S (-(y * x)) := by
      funext y; simp [add_mul]
    rw [integral_congr_ae (Eventually.of_forall fun y ↦ congrFun hpt y),
      integral_add (integrable_sFourierTransform_mul_char_neg F S hf₁ x)
        (integrable_sFourierTransform_mul_char_neg F S hf₂ x),
      ih₁, ih₂]
    rfl
  | smul c f₁ hf₁ ih₁ =>
    rw [sFourierTransform_smul]
    have hpt :
        (fun y : SAdeleRing F S ↦
          (c • sFourierTransform F S f₁) y * sAddChar F S (-(y * x))) =
        fun y ↦ c * (sFourierTransform F S f₁ y * sAddChar F S (-(y * x))) := by
      funext y; simp [smul_eq_mul, mul_assoc]
    rw [integral_congr_ae (Eventually.of_forall fun y ↦ congrFun hpt y), integral_const_mul, ih₁]
    rfl

/-- Sesquilinear Plancherel identity for `sFourierTransform F S` on `sSchwartz F S`. -/
theorem sFourierTransform_sesq_plancherel {f g : SAdeleRing F S → ℂ}
    (hf : f ∈ sSchwartz F S) (hg : g ∈ sSchwartz F S) :
    ∫ y, sFourierTransform F S f y * conj (sFourierTransform F S g y) ∂(sAddTamagawa F S) =
      ∫ x, f x * conj (g x) ∂(sAddTamagawa F S) := by
  have hf_int := integrable_of_mem_sSchwartz F S hf
  have hFg_int := integrable_of_mem_sSchwartz F S (sFourierTransform_mem_sSchwartz F S hg)
  let kernel : SAdeleRing F S → SAdeleRing F S → ℂ :=
    fun x y ↦ f x * (conj (sFourierTransform F S g y) * sAddChar F S (x * y))
  have hprod_int :
      Integrable (Function.uncurry kernel) ((sAddTamagawa F S).prod (sAddTamagawa F S)) := by
    have hmul := hf_int.norm.mul_prod hFg_int.norm
    have hconj : AEStronglyMeasurable
        (fun p : SAdeleRing F S × SAdeleRing F S ↦ conj (sFourierTransform F S g p.2))
        ((sAddTamagawa F S).prod (sAddTamagawa F S)) :=
      Complex.continuous_conj.comp_aestronglyMeasurable hFg_int.aestronglyMeasurable.comp_snd
    have hchar : AEStronglyMeasurable
        (fun p : SAdeleRing F S × SAdeleRing F S ↦ sAddChar F S (p.1 * p.2))
        ((sAddTamagawa F S).prod (sAddTamagawa F S)) :=
      ((continuous_sAddChar F S).comp (continuous_fst.mul continuous_snd)).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable (Function.uncurry kernel)
        ((sAddTamagawa F S).prod (sAddTamagawa F S)) :=
      (hf_int.aestronglyMeasurable.comp_fst).mul (hconj.mul hchar)
    refine hmul.mono hmeas (Eventually.of_forall fun p ↦ ?_)
    change ‖f p.1 * (conj (sFourierTransform F S g p.2) * sAddChar F S (p.1 * p.2))‖ ≤
      ‖‖f p.1‖ * ‖sFourierTransform F S g p.2‖‖
    rw [norm_mul, norm_mul, norm_sAddChar, mul_one, Complex.norm_conj, norm_mul, norm_norm,
      norm_norm]
  have hswap := integral_integral_swap hprod_int
  have hL :
      (∫ x, ∫ y, kernel x y ∂(sAddTamagawa F S) ∂(sAddTamagawa F S)) =
        ∫ x, f x * conj (g x) ∂(sAddTamagawa F S) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [kernel]
    rw [integral_const_mul]
    congr 1
    have hconj_eq :
        ∫ y, conj (sFourierTransform F S g y) * sAddChar F S (x * y) ∂(sAddTamagawa F S) =
          conj (∫ y, sFourierTransform F S g y * sAddChar F S (-(y * x))
            ∂(sAddTamagawa F S)) := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      have hunit : sAddChar F S (x * y) * sAddChar F S (-(y * x)) = 1 := by
        rw [← AddChar.map_add_eq_mul, mul_comm y x, add_neg_cancel, AddChar.map_zero_eq_one]
      have hconj_norm :
          conj (sAddChar F S (-(y * x))) * sAddChar F S (-(y * x)) = 1 := by
        rw [Complex.conj_mul', norm_sAddChar, Complex.ofReal_one, one_pow]
      have hne : sAddChar F S (-(y * x)) ≠ 0 := fun h0 ↦ by
        have hn := norm_sAddChar F S (-(y * x))
        rw [h0, norm_zero] at hn
        exact zero_ne_one hn
      have hchar_eq : sAddChar F S (x * y) = conj (sAddChar F S (-(y * x))) :=
        mul_right_cancel₀ hne (hunit.trans hconj_norm.symm)
      dsimp only
      rw [hchar_eq, (starRingEnd ℂ).map_mul]
    rw [hconj_eq, sFourierTransform_inversion F S hg x]
  have hR :
      (∫ y, ∫ x, kernel x y ∂(sAddTamagawa F S) ∂(sAddTamagawa F S)) =
        ∫ y, sFourierTransform F S f y * conj (sFourierTransform F S g y)
          ∂(sAddTamagawa F S) := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hpt (x : SAdeleRing F S) :
        kernel x y = conj (sFourierTransform F S g y) * (f x * sAddChar F S (x * y)) := by
      dsimp only [kernel]; ring
    simp_rw [hpt, integral_const_mul, ← sFourierTransform_def, mul_comm]
  exact hR.symm.trans (hswap.symm.trans hL)

/-- **Self-duality of `ν_S = sAddTamagawa F S` (Remark A.3.4.2, Plancherel isometry):**
for every `S`-local Schwartz--Bruhat function `f ∈ sSchwartz F S`, the `L²` norm is preserved by
`sFourierTransform F S`. -/
theorem sFourierTransform_plancherel {f : SAdeleRing F S → ℂ} (hf : f ∈ sSchwartz F S) :
    ∫ y, ‖sFourierTransform F S f y‖ ^ 2 ∂(sAddTamagawa F S) =
      ∫ x, ‖f x‖ ^ 2 ∂(sAddTamagawa F S) := by
  have h := sFourierTransform_sesq_plancherel F S hf hf
  have hreal :
      (∫ y, ((‖sFourierTransform F S f y‖ ^ 2 : ℝ) : ℂ) ∂(sAddTamagawa F S)) =
        ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂(sAddTamagawa F S) := by
    simpa [Complex.mul_conj', Complex.ofReal_pow] using h
  rw [integral_complex_ofReal, integral_complex_ofReal] at hreal
  exact Complex.ofReal_injective hreal

end JointSAdeleFourier

end AdelicAnalysis
